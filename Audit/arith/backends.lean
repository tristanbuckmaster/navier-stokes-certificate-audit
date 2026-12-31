import Audit.Common.BallMatrix
import Audit.Common.Library
import Audit.Common.Sum
import Audit.Common.MatrixCallsLong
import Audit.Common.MatrixCallsLow
import NSOrbit.Proofs.Rnd31Main
import NSOrbit.Statements.Rnd5aDefsA

/-!
# `arith/backends.py`: the matrix operations with balls

Page: `backends.md`. In the order of this file: the functions that round nothing (`data`, `adjoint`, `mid`), `table`,
and at the end the functions that calculate: `scale`, `accumulate`, `add_into`, `evaluate`, `product`, `product_nt`,
`mm`, `hm`. The models and proofs of the last group stand in `Audit/Common/MatrixCalls.lean` and
`Audit/Common/MatrixCallsLong.lean`.

A call returns also its mark where one of its kernels can set a bit in the fault word on the card: `true` if a bit was
set (see `Audit.Common.FaultWord`). With the mark on, nothing is claimed.

`mm.placeholder` and `evaluate_sub.placeholder` are older **stand-ins**, any result that the contract on the page
allows. Files of `cells/` still use them; the theorems of this file do not. A theorem that rests on them is
"proved except for `mm`, `evaluate`". `mm.exists_result` and `evaluate_sub.exists_result` belong to the stand-ins.
-/

open NSOrbit NSOrbit.KitFloat Common
open scoped Matrix

namespace arith.backends

variable {k : Kind} {l m n : ℕ}

/-- `BallBackend.data`, lines 215-218: stored numbers as balls with low word 0 and radius 0. -/
noncomputable irreducible_def BallBackend.data (a : Arr k m n) : BallMat k m n := fun i j => .point (a i j)

/-- 1. The high words are `a`, the low words and radii are 0 (`BallOf.point`). 2. The result encloses the exact matrix of
the stored numbers; a part that is not finite counts as 0 there. 3. A finite entry stands for this one number. -/
theorem BallBackend.data.contract (a : Arr k m n) :
    (∀ i j, BallBackend.data a i j = .point (a i j)) ∧
    EnclosesMat (BallBackend.data a) a.exact ∧
    ∀ i j z, (a i j).IsFin → (BallBackend.data a i j).Encloses z → z = (a i j).val := by
  have e : ∀ i j, BallBackend.data a i j = .point (a i j) := fun i j => by rw [BallBackend.data_def]
  exact ⟨e, fun i j => e i j ▸ BallOf.point_encloses (a i j),
    fun i j z h1 h2 => BallOf.eq_of_point_encloses (e i j ▸ h2) h1⟩

/-- `BallBackend.evaluate`, lines 228-229, PLACEHOLDER for a difference `A - B` with a real `B`: any result with the
properties 1 and 2 of the page. Both are claimed only if `A` and `B` enclose matrices, as the page assumes. It sets no
bit in the fault word. The contract of `BallBackend.evaluate` is more general:
it covers every expression. A caller that needs another one needs its own placeholder. -/
def BallBackend.evaluate_sub.placeholder (A : BallMat k m n) (B : BallMat .real m n) : Prog (BallMat k m n) :=
  Prog.any fun D =>
    ∀ X Y, EnclosesMat A X → EnclosesMat B Y → EnclosesMat D (X - Y) ∧
      ∀ i j, (D i j).rad.IsFin → (A i j).rad.IsFin ∧ (B i j).rad.IsFin

/-- The contract can be met. -/
theorem BallBackend.evaluate_sub.exists_result (A : BallMat k m n) (B : BallMat .real m n) :
    ∃ D, D ∈ BallBackend.evaluate_sub.placeholder A B :=
  ⟨fun _ _ => .unknown k, fun _ _ hA hB => ⟨fun i j => BallOf.unknown_encloses k fun hk => by
    rw [Matrix.sub_apply, Complex.sub_im, (hA i j).im_eq_zero hk, (hB i j).im_eq_zero rfl, sub_zero],
    fun _ _ h => absurd h (BallOf.not_isFin_unknown k)⟩⟩

/-- `BallBackend.mm`, lines 292-297, PLACEHOLDER for two factors of one type: any product and any mark with the
properties 1 and 3 of the page. If the mark is off and both factors enclose matrices, as the page assumes:
the result encloses the product; and if all its radii are finite, then all high words and radii of the left factor
are finite, and those of the right factor too if there are at most 2,000,000 columns.
"Encloses" is that of `Audit.Common.Ball`; it says something also for an infinite high word beside a finite radius. The
page supplies this in its conclusion 4.
Not covered: one real and one complex factor. `closing_factor` does not need it, but other callers do. -/
def BallBackend.mm.placeholder (A : BallMat k m l) (B : BallMat k l n) : Prog (BallMat k m n × Bool) :=
  Prog.any fun (P, fault) => fault = false →
    ∀ X Y, EnclosesMat A X → EnclosesMat B Y → EnclosesMat P (X * Y) ∧
      ((∀ i j, (P i j).rad.IsFin) →
        (0 < n → ∀ i s, (A i s).hi.IsFin ∧ (A i s).rad.IsFin) ∧
        (0 < m → n ≤ 2000000 → ∀ s j, (B s j).hi.IsFin ∧ (B s j).rad.IsFin))

/-- The contract can be met without a fault. -/
theorem BallBackend.mm.exists_result (A : BallMat k m l) (B : BallMat k l n) :
    ∃ P, (P, false) ∈ BallBackend.mm.placeholder A B :=
  ⟨fun _ _ => .unknown k, fun _ _ _ hA hB => ⟨fun i j => BallOf.unknown_encloses k fun hk => by
    rw [Matrix.mul_apply, Complex.im_sum]
    exact Finset.sum_eq_zero fun s _ => by
      rw [Complex.mul_im, (hA i s).im_eq_zero hk, (hB s j).im_eq_zero hk, mul_zero, zero_mul, add_zero], fun h =>
    ⟨fun hn i _ => absurd (h i ⟨0, hn⟩) (BallOf.not_isFin_unknown k),
      fun hm _ _ j => absurd (h ⟨0, hm⟩ j) (BallOf.not_isFin_unknown k)⟩⟩⟩

/-- `BallBackend.adjoint`, lines 323-324: rows and columns exchanged, imaginary words with the other sign. -/
irreducible_def BallBackend.adjoint (A : BallMat k m n) : BallMat k n m := fun i j => (A j i).conj

/-- The result encloses the conjugate transpose, and each radius stays with its entry. -/
theorem BallBackend.adjoint.contract (A : BallMat k m n) :
    (∀ X, EnclosesMat A X → EnclosesMat (BallBackend.adjoint A) Xᴴ) ∧
    ∀ i j, (BallBackend.adjoint A i j).rad = (A j i).rad := by
  have e : ∀ i j, BallBackend.adjoint A i j = (A j i).conj := fun i j => by rw [BallBackend.adjoint_def]
  exact ⟨fun _ h i j => e i j ▸ BallOf.conj_encloses (h j i), fun i j => e i j ▸ BallOf.rad_conj (A j i)⟩

/-- `BallBackend.mid`, lines 346-347: the high words. -/
irreducible_def BallBackend.mid (A : BallMat k m n) : Arr k m n := fun i j => (A i j).hi

/-- The result holds the high words. Nothing is said about low words and radii. -/
theorem BallBackend.mid.contract (A : BallMat k m n) : ∀ i j, BallBackend.mid A i j = (A i j).hi := by
  intro i j; rw [BallBackend.mid_def]

end arith.backends

#print axioms arith.backends.BallBackend.data.contract
#print axioms arith.backends.BallBackend.evaluate_sub.exists_result
#print axioms arith.backends.BallBackend.mm.exists_result
#print axioms arith.backends.BallBackend.adjoint.contract
#print axioms arith.backends.BallBackend.mid.contract

open NSOrbit.Rnd1b


/-! ## `BallBackend.table` -/

/-! ### To be replaced by `Audit/Common`: `float` of a number of FLINT, also of one that is too large -/

/-- `float(y)` of an exact number of FLINT as `Assumptions.md`, section 8, L3 has it, also for a number that is too large
for a double: a finite result is within the relative error `2 u`, or `η` near 0, of `y`. Nothing is said about a result
that is not finite. `Common.Arb.toDouble` claims nothing at all above `Ω/2`; that is not enough for a function that tests
its result and not its argument. -/
def Arb.floatL3 (y : ℝ) : Prog Float64Val := Prog.any fun f => f.IsFin → |f.val - y| ≤ max (2 * u * |y|) etaMin

/-- The nearest double is one of the results. -/
theorem Arb.lit_mem_floatL3 (M : ArithModel) (y : ℝ) : lit M y ∈ Arb.floatL3 y := by
  intro hf
  have h : |M.rn y| ≤ omegaMax := (roundRNVal_isFin_iff M).1 hf
  have hv : (lit M y).val = M.rn y := roundRNVal_val M hf
  rw [hv]
  have he := abs_rn_sub_le M y
  rcases le_total (etaMin / 2) (u * |y|) with h | h
  · exact le_max_of_le_left (by linarith)
  · exact le_max_of_le_right (by linarith)

/-- A stored number is converted to itself. -/
theorem Arb.self_mem_floatL3 (f : Float64Val) : f ∈ Arb.floatL3 f.val := fun _ => by
  rw [sub_self, abs_zero]
  exact le_max_of_le_right etaMin_nonneg

namespace arith.backends

variable {m n : ℕ}

/-- `BallBackend.table`, lines 196-207, one entry. If `v` is exactly 0 (middle and radius 0), so is the ball.
The Arb ball computed for `v - hi` contains `t - hi` for every `t` of `v`; `y` is an upper bound of `|v - hi - lo|`. -/
noncomputable irreducible_def BallBackend.table.entry (M : ArithModel) (v : Arb) : Prog RealBall :=
  open Classical in
  if v.mid = 0 ∧ v.rad = 0 then pure (exactBall float64Zero) else do
    let hi ← Arb.floatL3 v.mid
    let d ← Prog.any fun d : Arb => ∀ t, v.Contains t → d.Contains (t - hi.val)
    let lo ← Arb.floatL3 d.mid
    let y ← Prog.any fun y : ℝ => ∀ t, v.Contains t → |t - hi.val - lo.val| ≤ y
    let err ← Arb.floatL3 y
    pure ⟨hi, lo, M.add_rn (M.mul_rn err (lit M (1 + 2 ^ (-50 : ℤ)))) (lit M (1 / 10 ^ 320))⟩

/-- `BallBackend.table`, lines 186-213: all entries, then the test of lines 208-211. The copy to the card is exact
(`Assumptions.md`, section 8, L12 (a)). -/
noncomputable irreducible_def BallBackend.table (M : ArithModel) (X : Fin m → Fin n → Arb) :
    Prog (BallMat .real m n) := do
  let a ← Prog.each fun i => Prog.each fun j => BallBackend.table.entry M (X i j)
  Prog.require (∀ i j, BackendTableTest M (a i j))
  pure (show BallMat .real m n from a)

private lemma up50 (M : ArithModel) : lit M (1 + 2 ^ (-50 : ℤ)) = float64OneAddPow2Neg50 := by
  have h : IsFloat64 (1 + (2 : ℝ) ^ (-50 : ℤ)) := RoundingProductsAux.isFloat64_one_add_pow2_neg50
  have e : M.rn (1 + (2 : ℝ) ^ (-50 : ℤ)) = 1 + (2 : ℝ) ^ (-50 : ℤ) := rn_of_isFloat64 M h
  have hf : (lit M (1 + 2 ^ (-50 : ℤ))).IsFin := (roundRNVal_isFin_iff M).2 (by rw [e]; exact h.2)
  unfold float64OneAddPow2Neg50
  unfold lit roundRNVal
  rw [dif_pos (by rw [e]; exact h.2)]
  simp only [e]

private lemma tiny320 (M : ArithModel) : lit M (1 / 10 ^ 320) = heldRat M (1 / 10 ^ 320) := by
  unfold lit heldRat
  congr 1
  push_cast
  rfl

/-- One entry that passes the test: by `rnd_31`, its radius exceeds the distance by `2 η`. -/
private lemma table_radius (M : ArithModel) {v : Arb} {x : ℝ} {hi lo err : Float64Val} {y : ℝ} (hv : v.Contains x)
    (hy : ∀ t, v.Contains t → |t - hi.val - lo.val| ≤ y) (herr : err ∈ Arb.floatL3 y)
    (hhi : hi.IsFin) (hlo : lo.IsFin)
    (hr : (M.add_rn (M.mul_rn err (lit M (1 + 2 ^ (-50 : ℤ)))) (lit M (1 / 10 ^ 320))).IsFin) :
    |x - hi.val - lo.val| + 2 * etaMin ≤
      (M.add_rn (M.mul_rn err (lit M (1 + 2 ^ (-50 : ℤ)))) (lit M (1 / 10 ^ 320))).val := by
  have errf : err.IsFin := (mul_rn_isFin_args M (add_rn_isFin_args M hr).1).1
  have hb := herr errf
  set d := |x - hi.val - lo.val| with hd
  have hdy : d ≤ y := hy x hv
  have hy0 : 0 ≤ y := le_trans (abs_nonneg _) hdy
  classical
  -- an Arb library that gives these numbers
  let L : ArithLibsV5 := { NSOrbit.Rnd5a.exactHLibOps M with
    arbUpper := fun b => if b = (d, 0) then y else b.1 + b.2
    arbFloat := fun z => if z = y then err.val else z }
  let A : ArbOps :=
    { subFloat := fun _ w h => (w.1 - h, w.2)
      absBall := fun w => (|w.1|, w.2)
      div := fun _ w z => (0, (|w.1| + w.2) / (|z.1| - z.2))
      cosPi := fun _ _ => (0, 1)
      sinPi := fun _ _ => (0, 1) }
  have hA : ArbOpsContain A := by
    refine ⟨fun _ w h z hz => ?_, fun w z hz => ?_, fun _ w z a b hz ha hb => ?_, fun _ _ z _ => ?_,
      fun _ _ z _ => ?_⟩
    · show |z - h - (w.1 - h)| ≤ w.2
      rw [show z - h - (w.1 - h) = z - w.1 by ring]; exact hz
    · show |(|z|) - (|w.1|)| ≤ w.2
      exact le_trans (abs_abs_sub_abs_le_abs_sub _ _) hz
    · show |a / b - 0| ≤ (|w.1| + w.2) / (|z.1| - z.2)
      rw [sub_zero, abs_div]
      have hz2 : z.2 < |z.1| := by
        by_contra h
        exact hz (show |0 - z.1| ≤ z.2 by rw [zero_sub, abs_neg]; exact not_lt.1 h)
      have h1 : |a| ≤ |w.1| + w.2 := by
        have h2 := abs_sub_abs_le_abs_sub a w.1
        have h3 : |a - w.1| ≤ w.2 := ha
        linarith
      have h4 : |z.1| - z.2 ≤ |b| := by
        have h2 := abs_sub_abs_le_abs_sub z.1 b
        have h3 : |b - z.1| ≤ z.2 := hb
        rw [abs_sub_comm] at h2
        linarith
      exact div_le_div₀ (le_trans (abs_nonneg _) h1) h1 (sub_pos.2 hz2) h4
    · show |Real.cos (Real.pi * z) - 0| ≤ 1
      rw [sub_zero]; exact Real.abs_cos_le_one _
    · show |Real.sin (Real.pi * z) - 0| ≤ 1
      rw [sub_zero]; exact Real.abs_sin_le_one _
  have hup : ∀ mid rad : ℝ, 0 ≤ rad → ∀ t : ℝ, |t - mid| ≤ rad → t ≤ L.arbUpper (mid, rad) := by
    intro mid rad _ t ht
    show t ≤ if (mid, rad) = (d, 0) then y else mid + rad
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ h
      have : t - d = 0 := abs_nonpos_iff.1 ht
      linarith
    · have := (abs_le.1 ht).2; linarith
  have hflt : ∀ z : ℝ, ((2 : ℝ) ^ (-1022 : ℤ) ≤ |z| → |L.arbFloat z - z| ≤ 2 * u * |z|) ∧
      (|z| < (2 : ℝ) ^ (-1022 : ℤ) → |L.arbFloat z - z| ≤ etaMin) := by
    intro z
    have key : 2 * u * (2 : ℝ) ^ (-1022 : ℤ) = etaMin := by
      rw [u_eq, etaMin, ← zpow_one_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]; norm_num
    have hu2 : (0 : ℝ) ≤ 2 * u := mul_nonneg zero_le_two u_nonneg
    show (_ → |(if z = y then err.val else z) - z| ≤ _) ∧ (_ → |(if z = y then err.val else z) - z| ≤ _)
    split_ifs with h
    · subst h
      constructor
      · intro big
        refine hb.trans (max_le le_rfl ?_)
        rw [← key]
        exact mul_le_mul_of_nonneg_left big hu2
      · intro small
        refine hb.trans (max_le ?_ le_rfl)
        rw [← key]
        exact mul_le_mul_of_nonneg_left small.le hu2
    · rw [sub_self, abs_zero]
      exact ⟨fun _ => mul_nonneg hu2 (abs_nonneg _), fun _ => etaMin_nonneg⟩
  obtain ⟨h, hh, rfl⟩ := exists_finite_of_isFin hhi
  obtain ⟨l, hl, rfl⟩ := exists_finite_of_isFin hlo
  obtain ⟨e, he, rfl⟩ := exists_finite_of_isFin errf
  obtain ⟨r, hr', er⟩ := exists_finite_of_isFin hr
  have mem : ArbMem x (x, 0) := show |x - x| ≤ (0 : ℝ) by rw [sub_self, abs_zero]
  have old : arbPairRad M L A 300 (x, 0) (.finite h hh) (.finite l hl) = .finite r hr' := by
    have hU : L.arbUpper (A.absBall (A.subFloat 300 (A.subFloat 300 (x, 0) h) l)) = y := by
      show (if (|x - h - l|, (0 : ℝ)) = (d, 0) then y else _) = y
      rw [if_pos (by rw [hd]; rfl)]
    have hF : L.arbFloat y = e := by
      show (if y = y then e else y) = e
      rw [if_pos rfl]
    have hH : heldOfReal e = .finite e he := by unfold heldOfReal; rw [dif_pos he]
    unfold arbPairRad
    simp only [hU, hF, hH]
    rw [← up50 M, ← tiny320 M]
    exact er
  have := rnd_31 M L A 300 (x, 0) x (.finite h hh) (.finite l hl) r hr' hup hflt hA mem trivial trivial old
  rw [er, hd]
  exact this

private lemma table_entry_spec (M : ArithModel) {v : Arb} {x : ℝ} (hv : v.Contains x) {a : RealBall}
    (ha : a ∈ BallBackend.table.entry M v) (test : BackendTableTest M a) :
    Encloses a x ∧ (v.mid = 0 ∧ v.rad = 0 → a = exactBall float64Zero) ∧
      (¬ (v.mid = 0 ∧ v.rad = 0) → |x - (a.hi.val + a.lo.val)| + 2 * etaMin ≤ a.rad.val) := by
  obtain ⟨th, tl, tr, tn, -⟩ := test
  rw [BallBackend.table.entry_def] at ha
  split_ifs at ha with h0
  · have hx : x = 0 := by
      have h : |x - v.mid| ≤ v.rad := hv
      rw [h0.1, h0.2, sub_zero] at h
      exact abs_nonpos_iff.1 h
    have ea : a = exactBall float64Zero := ha
    refine ⟨?_, fun _ => ea, fun h => absurd h0 h⟩
    rw [ea, hx]
    exact encloses_point (h := float64Zero) trivial
  · obtain ⟨hi, -, d, -, lo, -, y, hy, err, herr, e⟩ := ha
    have ea : a = ⟨hi, lo, M.add_rn (M.mul_rn err (lit M (1 + 2 ^ (-50 : ℤ)))) (lit M (1 / 10 ^ 320))⟩ := e
    subst ea
    have bound := table_radius M hv hy herr th tl tr
    rw [sub_sub] at bound
    refine ⟨?_, fun h => absurd h h0, fun _ => bound⟩
    refine Encloses.of_rounded_test M th tl tr ?_ bound
    -- the test of line 209
    change |lo.val| ≤ M.rn (u * |hi.val|)
    change leF lo.abs (M.mul_rn float64Pow2Neg53 hi.abs) at tn
    obtain ⟨h, hh, rfl⟩ := exists_finite_of_isFin th
    obtain ⟨l, hl, rfl⟩ := exists_finite_of_isFin tl
    have hp : float64Pow2Neg53.IsFin := trivial
    have hab : (Float64Val.finite h hh).abs.IsFin := isFin_abs_iff.2 trivial
    have hm : (M.mul_rn float64Pow2Neg53 (Float64Val.finite h hh).abs).IsFin := by
      refine (mul_rn_isFin_iff M).2 ⟨hp, hab, abs_rn_le_omegaMax M ?_⟩
      rw [val_abs]
      show abs ((2 : ℝ) ^ (-53 : ℤ) * abs h) ≤ omegaMax
      rw [abs_mul, abs_abs, abs_of_nonneg (zpow_nonneg zero_le_two _)]
      exact le_trans (mul_le_of_le_one_left (abs_nonneg _) (by norm_num)) hh.2
    have ev := mul_rn_val M hm
    rw [val_abs] at ev
    obtain ⟨w, hw, ew⟩ := exists_finite_of_isFin hm
    rw [ew] at tn ev
    have t : |l| ≤ w := tn
    have : w = M.rn (u * |h|) := by
      have e2 : float64Pow2Neg53.val = u := by rw [u_eq]; rfl
      rw [e2] at ev; exact ev
    exact this ▸ t

/-- **Contract of `BallBackend.table`.** `X` holds Arb balls around the numbers `x` (supplied by the callers). If the
call returns: (1) the result encloses the matrix of the `x`; (2) all words are finite and the pair passes the test;
(3) an `x` stored exactly as 0 gives the ball `(0, 0, 0)`, otherwise the radius is at least `|x - (h + l)| + 2 η`. -/
theorem BallBackend.table.contract (M : ArithModel) {X : Fin m → Fin n → Arb} {x : Fin m → Fin n → ℝ}
    (contains : ∀ i j, (X i j).Contains (x i j)) {P : BallMat .real m n} (returned : P ∈ BallBackend.table M X) :
    EnclosesMat P (fun i j => (x i j : ℂ)) ∧
    ∀ i j, let a : RealBall := P i j
      (a.hi.IsFin ∧ a.lo.IsFin ∧ a.rad.IsFin) ∧
      ((X i j).mid = 0 ∧ (X i j).rad = 0 → a = exactBall float64Zero) ∧
      (¬ ((X i j).mid = 0 ∧ (X i j).rad = 0) → |x i j - (a.hi.val + a.lo.val)| + 2 * etaMin ≤ a.rad.val) := by
  rw [BallBackend.table_def] at returned
  obtain ⟨a, ha, _u, test, e⟩ := returned
  have eP : P = a := e
  subst eP
  have spec := fun i j => table_entry_spec M (contains i j) (ha i j) (test i j)
  refine ⟨fun i j => ⟨?_, Complex.ofReal_im _⟩, fun i j => ⟨⟨(test i j).1, (test i j).2.1, (test i j).2.2.1⟩,
    (spec i j).2⟩⟩
  exact (spec i j).1

/-- There is a result if every ball is an exact double. -/
theorem BallBackend.table.exists_result (M : ArithModel) (X : Fin m → Fin n → Arb)
    (exact_ : ∀ i j, (X i j).rad = 0 ∧ IsFloat64 (X i j).mid) : ∃ P, P ∈ BallBackend.table M X := by
  have tiny : (lit M (1 / 10 ^ 320)).IsFin ∧ 0 ≤ (lit M (1 / 10 ^ 320)).val := by
    obtain ⟨h1, h2⟩ := lit_val M (x := 1 / 10 ^ 320) (by
      rw [abs_of_nonneg (by positivity)]
      refine le_trans ?_ (le_trans one_le_two two_le_omegaMax)
      exact div_le_self zero_le_one (one_le_pow₀ (by norm_num)))
    exact ⟨h1, h2 ▸ rn_nonneg M (by positivity)⟩
  have entry : ∀ i j, ∃ a, a ∈ BallBackend.table.entry M (X i j) ∧ BackendTableTest M a := by
    intro i j
    have zero_le : ∀ h : Float64Val, h.IsFin → NormalisedTest M h float64Zero := by
      intro h hh
      obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin hh
      have hm : (M.mul_rn float64Pow2Neg53 (Float64Val.finite v hv).abs).IsFin := by
        refine (mul_rn_isFin_iff M).2 ⟨trivial, isFin_abs_iff.2 trivial, abs_rn_le_omegaMax M ?_⟩
        rw [val_abs]
        show abs ((2 : ℝ) ^ (-53 : ℤ) * abs v) ≤ omegaMax
        rw [abs_mul, abs_abs, abs_of_nonneg (zpow_nonneg zero_le_two _)]
        exact le_trans (mul_le_of_le_one_left (abs_nonneg _) (by norm_num)) hv.2
      have ev := mul_rn_val M hm
      rw [val_abs] at ev
      obtain ⟨w, hw, ew⟩ := exists_finite_of_isFin hm
      rw [ew] at ev
      show leF float64Zero.abs (M.mul_rn float64Pow2Neg53 (Float64Val.finite v hv).abs)
      rw [ew]
      obtain ⟨z, hz, ez⟩ := exists_finite_of_isFin (isFin_abs_iff.2 (show float64Zero.IsFin from trivial))
      have z0 : z = 0 := by
        have h := val_abs float64Zero
        rw [ez] at h
        exact h.trans (abs_zero)
      rw [ez]
      show z ≤ w
      rw [z0]
      change w = _ at ev
      rw [ev]
      exact rn_nonneg M (mul_nonneg (zpow_nonneg zero_le_two _) (abs_nonneg _))
    rw [BallBackend.table.entry_def]
    split_ifs with h0
    · refine ⟨_, rfl, trivial, trivial, trivial, zero_le float64Zero trivial, ?_⟩
      show (0 : ℝ) ≤ 0
      exact le_rfl
    · obtain ⟨er, ef⟩ := exact_ i j
      let hi : Float64Val := .finite (X i j).mid ef
      have rad : M.add_rn (M.mul_rn float64Zero (lit M (1 + 2 ^ (-50 : ℤ)))) (lit M (1 / 10 ^ 320)) =
          lit M (1 / 10 ^ 320) := by
        have h50 : (lit M (1 + 2 ^ (-50 : ℤ))).IsFin := by rw [up50]; trivial
        obtain ⟨t, ht, et⟩ := exists_finite_of_isFin tiny.1
        rw [mul_rn_zero_left M h50, et, M.add_rn_eq]
        have e0 : M.rn (0 + t) = t := by rw [zero_add]; exact rn_of_isFloat64 M ht
        show roundRNVal M.rn M.rn_mem (0 + t) = .finite t ht
        unfold roundRNVal
        rw [dif_pos (by rw [e0]; exact ht.2)]
        simp only [e0]
      refine ⟨⟨hi, float64Zero, lit M (1 / 10 ^ 320)⟩, ?_, trivial, trivial, tiny.1, zero_le hi trivial, ?_⟩
      · refine ⟨hi, Arb.self_mem_floatL3 hi, ⟨0, 0, le_rfl⟩, ?_, float64Zero, Arb.self_mem_floatL3 float64Zero,
          0, ?_, float64Zero, Arb.self_mem_floatL3 float64Zero, ?_⟩
        · intro t ht
          have h : |t - (X i j).mid| ≤ (X i j).rad := ht
          rw [er] at h
          show |t - (X i j).mid - 0| ≤ 0
          rwa [sub_zero]
        · intro t ht
          have h : |t - (X i j).mid| ≤ (X i j).rad := ht
          rw [er] at h
          show |t - (X i j).mid - 0| ≤ 0
          rwa [sub_zero]
        · show (⟨hi, float64Zero, lit M (1 / 10 ^ 320)⟩ : RealBall) = _
          rw [rad]
      · obtain ⟨t, ht, et⟩ := exists_finite_of_isFin tiny.1
        show leF float64Zero (lit M (1 / 10 ^ 320))
        have := tiny.2
        rw [et] at this ⊢
        exact this
  choose a ha test using entry
  refine ⟨a, ?_⟩
  rw [BallBackend.table_def]
  exact ⟨a, fun i j => ha i j, (), test, rfl⟩

end arith.backends

#print axioms arith.backends.BallBackend.table.contract
#print axioms arith.backends.BallBackend.table.exists_result

/-! ## The functions that calculate -/

namespace arith.backends

/-- A finite conjugate has finite words before. -/
private lemma conj_hi_fin : {k : Kind} → (a : BallOf k) → a.conj.hi.IsFin → a.hi.IsFin
  | .real, _, h => h
  | .complex, a, h => by
    refine ⟨h.1, ?_⟩
    have h2 : (ComplexBall.ihi a).neg.IsFin := h.2
    show (ComplexBall.ihi a).IsFin
    cases e : ComplexBall.ihi a <;> rw [e] at h2 <;> trivial

/-! ### `scale`, lines 220-226 -/

/-- `BallBackend.scale`, lines 220-226, with a fraction `f`, and the `evaluate` of its caller. -/
noncomputable def BallBackend.scale (M : ArithModel) {k : Kind} {m n : ℕ} (f : ℚ) (A : BallMat k m n) :
    Prog (BallMat k m n) :=
  arith.MatrixCalls.scale M f A

/-- The same with a complex constant `re + i im`. -/
noncomputable def BallBackend.scaleC (M : ArithModel) {k : Kind} {m n : ℕ} (re im : ℚ) (A : BallMat k m n) :
    Prog (BallMat .complex m n) :=
  arith.MatrixCalls.scaleC M re im A

/-- The result encloses `c A`, for a real and for a complex constant. Existence: `MatrixCalls.exists_scale`,
`exists_scaleC`. -/
theorem BallBackend.scale.contract (M : ArithModel) {k : Kind} {m n : ℕ} (A : BallMat k m n) :
    (∀ (f : ℚ) (out : BallMat k m n), out ∈ BallBackend.scale M f A →
      ∀ X, EnclosesMat A X → EnclosesMat out ((f : ℂ) • X)) ∧
    ∀ (re im : ℚ) (out : BallMat .complex m n), out ∈ BallBackend.scaleC M re im A →
      ∀ X, EnclosesMat A X → EnclosesMat out ((⟨(re : ℝ), (im : ℝ)⟩ : ℂ) • X) :=
  ⟨fun f _ h => arith.MatrixCalls.scale.contract M f A h,
    fun re im _ h => arith.MatrixCalls.scaleC.contract M re im A h⟩

/-! ### `accumulate`, lines 316-318 -/

/-- `BallBackend.accumulate`, lines 316-318, with a fraction `f`: `T[a, b] += f X`. For the switch `adjoint` take
`BallBackend.adjoint X` for `X` (by reading; `MatrixCalls.accumulate`). -/
noncomputable def BallBackend.accumulate (M : ArithModel) (keepLow : Bool) {k : Kind} {m n p q : ℕ}
    (T : BallMat .complex m n) (a : Fin p → Fin m) (b : Fin q → Fin n) (X : BallMat k p q) (f : ℚ) :
    Prog (BallMat .complex m n × Bool) :=
  arith.MatrixCalls.accumulate M keepLow T a b X f

/-- Mark off and lists without repeats: the other places are unchanged, and the result encloses `T + f X` at the listed
places. Existence: `MatrixCalls.exists_accumulate`. -/
theorem BallBackend.accumulate.contract (M : ArithModel) (keepLow : Bool) {k : Kind} {m n p q : ℕ}
    (T : BallMat .complex m n) (a : Fin p → Fin m) (b : Fin q → Fin n) (X : BallMat k p q) (f : ℚ)
    {out : BallMat .complex m n × Bool} (h : out ∈ BallBackend.accumulate M keepLow T a b X f) :
    out.2 = false → Function.Injective a → Function.Injective b →
    (∀ i j, (i ∉ Set.range a ∨ j ∉ Set.range b) → out.1 i j = T i j) ∧
    ∀ Y Z, EnclosesMat T Y → EnclosesMat X Z → EnclosesMat out.1 (Y + (f : ℂ) • Cells.scatter a b Z) :=
  arith.MatrixCalls.accumulate.contract M keepLow T a b X f h

/-! ### `add_into`, lines 338-344 -/

/-- `BallBackend.add_into`, lines 338-344, into a complex matrix: `S[a, b] += X`. -/
noncomputable def BallBackend.add_into (M : ArithModel) {k : Kind} {m n p q : ℕ} (T : BallMat .complex m n)
    (a : Fin p → Fin m) (b : Fin q → Fin n) (X : BallMat k p q) : Prog (BallMat .complex m n × Bool) :=
  arith.MatrixCalls.add_into M T a b X

/-- The same for a real `S` and a real `X` (`cells/cell_geometry.py:604`). -/
noncomputable def BallBackend.add_into_real (M : ArithModel) {m n p q : ℕ} (T : BallMat .real m n)
    (a : Fin p → Fin m) (b : Fin q → Fin n) (X : BallMat .real p q) : Prog (BallMat .real m n × Bool) :=
  arith.MatrixCalls.add_into_real M T a b X

/-- Mark off and lists without repeats: the other places are unchanged, and the result encloses `S + X` at the listed
places; into a complex and into a real matrix. Existence: `MatrixCalls.exists_add_into`, `exists_add_into_real`; for
an `X` without an entry the program stops with an error (page), though the model has a result. -/
theorem BallBackend.add_into.contract (M : ArithModel) {m n p q : ℕ} (a : Fin p → Fin m) (b : Fin q → Fin n) :
    (∀ (k : Kind) (T : BallMat .complex m n) (X : BallMat k p q) (out : BallMat .complex m n × Bool),
      out ∈ BallBackend.add_into M T a b X → out.2 = false → Function.Injective a → Function.Injective b →
      (∀ i j, (i ∉ Set.range a ∨ j ∉ Set.range b) → out.1 i j = T i j) ∧
      ∀ Y Z, EnclosesMat T Y → EnclosesMat X Z → EnclosesMat out.1 (Y + ((1 : ℚ) : ℂ) • Cells.scatter a b Z)) ∧
    ∀ (T : BallMat .real m n) (X : BallMat .real p q) (out : BallMat .real m n × Bool),
      out ∈ BallBackend.add_into_real M T a b X → out.2 = false → Function.Injective a → Function.Injective b →
      (∀ i j, (i ∉ Set.range a ∨ j ∉ Set.range b) → out.1 i j = T i j) ∧
      ∀ Y Z, EnclosesMat T Y → EnclosesMat X Z → EnclosesMat out.1 (Y + Cells.scatter a b Z) :=
  ⟨fun _ T X _ h => arith.MatrixCalls.add_into.contract M T a b X h,
    fun T X _ h => arith.MatrixCalls.add_into_real.contract M T a b X h⟩

/-! ### `evaluate`, lines 228-229, of a sum and a difference -/

/-- `BallBackend.evaluate`, lines 228-229, of the expression `P + Q`, or with `minus` of `P - Q`. Other expressions are
not modelled here. -/
def BallBackend.evaluate (M : ArithModel) (minus : Bool) {k₁ k₂ : Kind} {m n : ℕ} (P : BallMat k₁ m n)
    (Q : BallMat k₂ m n) : Prog (BallMat (Kind.join k₁ k₂) m n) :=
  arith.MatrixCallsLong.evaluate M minus P Q

/-- Conclusions 1 and 2 of the page for `P ± Q`: the result encloses the exact value; where its radius is finite, the
radii of `P` and `Q` are finite and so are the high words of their real parts, all high words if the two have one
type. -/
theorem BallBackend.evaluate.contract (M : ArithModel) (minus : Bool) {k₁ k₂ : Kind} {m n : ℕ} {P : BallMat k₁ m n}
    {Q : BallMat k₂ m n} {D : BallMat (Kind.join k₁ k₂) m n} (h : D ∈ BallBackend.evaluate M minus P Q) :
    (∀ X Y, EnclosesMat P X → EnclosesMat Q Y → EnclosesMat D (if minus then X - Y else X + Y)) ∧
    ∀ i j, (D i j).rad.IsFin → (P i j).rad.IsFin ∧ (Q i j).rad.IsFin ∧
      arith.MatrixCallsLong.realFin k₁ (P i j) ∧ arith.MatrixCallsLong.realFin k₂ (Q i j) ∧
      (k₁ = k₂ → (P i j).hi.IsFin ∧ (Q i j).hi.IsFin) :=
  arith.MatrixCallsLong.evaluate.contract M minus h

/-- For matrices without an entry the program stops with an error (page); the model has a result there too. -/
theorem BallBackend.evaluate.has_result (M : ArithModel) (minus : Bool) {k₁ k₂ : Kind} {m n : ℕ}
    (P : BallMat k₁ m n) (Q : BallMat k₂ m n) : ∃ D, D ∈ BallBackend.evaluate M minus P Q :=
  arith.MatrixCallsLong.evaluate.exists_result M minus P Q

/-! ### `product`, lines 239-242 -/

/-- `BallBackend.product`, lines 239-242, on two operands, with the `evaluate` of its caller. -/
noncomputable def BallBackend.product (M : ArithModel) (S : arith.MatrixCallsLong.Backend) {k : Kind} {m n L : ℕ}
    (a : arith.MatrixCallsLong.IntOperand k m L) (b : arith.MatrixCallsLong.IntOperand k n L) :
    Prog (BallMat k m n × Bool) :=
  arith.MatrixCallsLong.product M S a b

/-- The operands are those of `A` and `B`, with the same length `L ≥ 1`. Mark off, `A`, `B` enclose `X`, `Y`: the
result encloses `X Yᵀ`, without conjugation; the low words are small, the high words and all words of the operands are
finite, and where a radius is finite so are the radii of the two rows (`MatrixCallsLong.Entry`); with `sharp` on all
radii of the two rows are finite. "Enclose" is that of `Audit.Common.Ball`. For factors that enclose only in the weaker
sense (`|l| <= 2u|h|`, `cells/elimination.py:207`) see `product.contract_low`, `product_nt.contract_low` and
`mm.contract_low` below; `hm` has no such theorem. -/
theorem BallBackend.product.contract (M : ArithModel) (S : arith.MatrixCallsLong.Backend)
    (fits : arith.MatrixCallsLong.BackendFits S) {k : Kind} {m n L : ℕ} (len : 0 < L) {A : BallMat k m L}
    {B : BallMat k n L} {a : arith.MatrixCallsLong.IntOperand k m L} {b : arith.MatrixCallsLong.IntOperand k n L}
    (ha : a ∈ arith.MatrixCallsLong.IntegerOperand M (S.plan (arith.residue_product.complexKind k)) S.bits A)
    (hb : b ∈ arith.MatrixCallsLong.IntegerOperand M (S.plan (arith.residue_product.complexKind k)) S.bits B)
    {out : BallMat k m n × Bool} (h : out ∈ BallBackend.product M S a b) (no_report : out.2 = false)
    {X : Matrix (Fin m) (Fin L) ℂ} {Y : Matrix (Fin n) (Fin L) ℂ} (hX : EnclosesMat A X) (hY : EnclosesMat B Y) :
    EnclosesMat out.1 (X * Yᵀ) ∧ arith.MatrixCallsLong.Concluded A B out.1 X Y ∧
      (S.sharp = true → ∀ (i : Fin m) (j : Fin n) t, (A i t).rad.IsFin ∧ (B j t).rad.IsFin) := by
  have r := arith.MatrixCallsLong.product.contract M S fits len ha hb h no_report hX hY
  exact ⟨r.1.encloses, r.1, r.2⟩

/-! ### `product_nt`, lines 247-287 (`lower` off) -/

/-- `BallBackend.product_nt`, lines 247-287: `X Yᵀ` by the integer products, for all four pairs of types. `lower` is
off, as at every call. -/
noncomputable def BallBackend.product_nt (M : ArithModel) (S : arith.MatrixCallsLong.Backend) {k₁ k₂ : Kind}
    {m n L : ℕ} (X : BallMat k₁ m L) (Y : BallMat k₂ n L) : Prog (BallMat (Kind.join k₁ k₂) m n × Bool) :=
  arith.MatrixCallsLong.longWay M S k₁ k₂ X Y

/-- Mark off, `X`, `Y` enclose `A`, `B`: the result encloses `A Bᵀ`, without conjugation; low words small, high words
finite; all words of the rows of `X`, `Y` are finite, and where a radius is finite so are their radii. -/
theorem BallBackend.product_nt.contract (M : ArithModel) (S : arith.MatrixCallsLong.Backend)
    (fits : arith.MatrixCallsLong.BackendFits S) {k₁ k₂ : Kind} {m n L : ℕ} {X : BallMat k₁ m L}
    {Y : BallMat k₂ n L} {out : BallMat (Kind.join k₁ k₂) m n × Bool} (h : out ∈ BallBackend.product_nt M S X Y)
    (no_report : out.2 = false) {A : Matrix (Fin m) (Fin L) ℂ} {B : Matrix (Fin n) (Fin L) ℂ}
    (hX : EnclosesMat X A) (hY : EnclosesMat Y B) :
    EnclosesMat out.1 (A * Bᵀ) ∧ arith.MatrixCallsLong.Concluded X Y out.1 A B := by
  have r := arith.MatrixCallsLong.longWay.contract M S fits k₁ k₂ h no_report hX hY
  exact ⟨r.encloses, r⟩

/-- The model has a result under `size`. Nothing about its mark. For a factor without a row the page says that the card
may refuse the empty job; the program then has no result, though the model has one. -/
theorem BallBackend.product_nt.has_result (M : ArithModel) (S : arith.MatrixCallsLong.Backend) {k₁ k₂ : Kind}
    {m n L : ℕ} (X : BallMat k₁ m L) (Y : BallMat k₂ n L)
    (size : 0 < L ∨ max m n ≤ arith.MatrixCallsLong.blockRows L) : ∃ out, out ∈ BallBackend.product_nt M S X Y :=
  arith.MatrixCallsLong.longWay.exists_result M S k₁ k₂ X Y size

/-! ### `mm`, lines 292-297, and `hm`, lines 299-309, all sizes -/

/-- `BallBackend.mm`, lines 292-297: `A B`, by the short product or by `product_nt` of `A` and `Bᵀ`. -/
noncomputable def BallBackend.mm (M : ArithModel) (S : arith.MatrixCallsLong.Backend) (dispatch : Bool) (smw : ℕ)
    {k₁ k₂ : Kind} {m K n : ℕ} (A : BallMat k₁ m K) (B : BallMat k₂ K n) :
    Prog (BallMat (Kind.join k₁ k₂) m n × Bool) :=
  arith.MatrixCalls.mm M dispatch smw (BallBackend.product_nt M S A (fun i j => B j i)) A B

/-- **`mm`, for all sizes.** Mark off, `A`, `B` enclose `X`, `Y`: the result encloses `X Y`; where a radius is finite,
the high words and radii of the row of `A` are finite, and those of the column of `B` on the long way and if there are
at most 2,000,000 columns. On the long way the low words are also small and the high words finite. For the short way
see `mm.contract_words` below. -/
theorem BallBackend.mm.contract (M : ArithModel) (S : arith.MatrixCallsLong.Backend)
    (fits : arith.MatrixCallsLong.BackendFits S) (dispatch : Bool) (smw : ℕ) {k₁ k₂ : Kind} {m K n : ℕ}
    (A : BallMat k₁ m K) (B : BallMat k₂ K n) {out : BallMat (Kind.join k₁ k₂) m n × Bool}
    (h : out ∈ BallBackend.mm M S dispatch smw A B) :
    out.2 = false → ∀ X Y, EnclosesMat A X → EnclosesMat B Y → EnclosesMat out.1 (X * Y) ∧
      (∀ i j, (out.1 i j).rad.IsFin → (∀ s, (A i s).hi.IsFin ∧ (A i s).rad.IsFin) ∧
        (¬arith.MatrixCalls.mm_short k₁ k₂ dispatch smw m K n ∨ n ≤ 2000000 →
          ∀ s, (B s j).hi.IsFin ∧ (B s j).rad.IsFin)) ∧
      (¬arith.MatrixCalls.mm_short k₁ k₂ dispatch smw m K n →
        ∀ i j, (PairOf.mk (out.1 i j).hi (out.1 i j).lo).Low u ∧ (out.1 i j).hi.IsFin) := by
  intro nr X Y hX hY
  by_cases short : arith.MatrixCalls.mm_short k₁ k₂ dispatch smw m K n
  · have r := arith.MatrixCalls.mm.contract M dispatch smw _ A B short h nr X Y hX hY
    exact ⟨r.1, fun i j f => ⟨(r.2 i j f).1, fun c => (r.2 i j f).2 (c.resolve_left fun long => long short)⟩,
      fun long => absurd short long⟩
  · unfold BallBackend.mm arith.MatrixCalls.mm at h
    rw [if_neg short] at h
    have c := (BallBackend.product_nt.contract M S fits h nr (B := Yᵀ) hX (fun i j => hY j i)).2
    refine ⟨?_, fun i j f => ⟨fun s => ?_, fun _ s => ?_⟩, fun _ i j => ⟨(c i j).low, (c i j).high⟩⟩
    · have e := c.encloses
      rwa [Matrix.transpose_transpose] at e
    · exact ⟨((c i j).words s).1.1, ((c i j).radii f s).1⟩
    · exact ⟨((c i j).words s).2.1, ((c i j).radii f s).2⟩

/-- A result exists for all sizes, apart from the test of the one-pass sum on the short way. -/
theorem BallBackend.mm.has_result (M : ArithModel) (S : arith.MatrixCallsLong.Backend) (dispatch : Bool) (smw : ℕ)
    {k₁ k₂ : Kind} {m K n : ℕ} (A : BallMat k₁ m K) (B : BallMat k₂ K n)
    (direct : arith.MatrixCalls.mm_short k₁ k₂ dispatch smw m K n → 2000000 < n → K < 2048 ∧ m < 262144) :
    ∃ out, out ∈ BallBackend.mm M S dispatch smw A B := by
  by_cases short : arith.MatrixCalls.mm_short k₁ k₂ dispatch smw m K n
  · obtain ⟨P, hP⟩ := arith.MatrixCalls.exists_mm M dispatch smw
      (BallBackend.product_nt M S A (fun i j => B j i)) A B short (direct short)
    exact ⟨_, hP⟩
  · have len : 0 < K := by
      refine Nat.pos_of_ne_zero fun z => short (Or.inl ?_)
      rw [z]
      exact Nat.zero_le _
    unfold BallBackend.mm arith.MatrixCalls.mm
    rw [if_neg short]
    exact BallBackend.product_nt.has_result M S _ _ (Or.inl len)

/-- `BallBackend.hm`, lines 299-309: `A^* B`, by the short product or by `product_nt` of `A^*` and `Bᵀ`. -/
noncomputable def BallBackend.hm (M : ArithModel) (S : arith.MatrixCallsLong.Backend) (dispatch : Bool) (smw : ℕ)
    {k₁ k₂ : Kind} {m K n : ℕ} (A : BallMat k₁ K m) (B : BallMat k₂ K n) :
    Prog (BallMat (Kind.join k₁ k₂) m n × Bool) :=
  arith.MatrixCalls.hm M dispatch smw
    (BallBackend.product_nt M S (BallBackend.adjoint A) (fun i j => B j i)) A B

/-- **`hm`, for all sizes.** The same as `mm.contract` for `X^* Y`; the columns of `A` take the place of its rows. -/
theorem BallBackend.hm.contract (M : ArithModel) (S : arith.MatrixCallsLong.Backend)
    (fits : arith.MatrixCallsLong.BackendFits S) (dispatch : Bool) (smw : ℕ) {k₁ k₂ : Kind} {m K n : ℕ}
    (A : BallMat k₁ K m) (B : BallMat k₂ K n) {out : BallMat (Kind.join k₁ k₂) m n × Bool}
    (h : out ∈ BallBackend.hm M S dispatch smw A B) :
    out.2 = false → ∀ X Y, EnclosesMat A X → EnclosesMat B Y → EnclosesMat out.1 (Xᴴ * Y) ∧
      (∀ i j, (out.1 i j).rad.IsFin → (∀ s, (A s i).hi.IsFin ∧ (A s i).rad.IsFin) ∧
        (¬arith.MatrixCalls.hm_short dispatch smw K m n ∨ n ≤ 2000000 →
          ∀ s, (B s j).hi.IsFin ∧ (B s j).rad.IsFin)) ∧
      (¬arith.MatrixCalls.hm_short dispatch smw K m n →
        ∀ i j, (PairOf.mk (out.1 i j).hi (out.1 i j).lo).Low u ∧ (out.1 i j).hi.IsFin) := by
  intro nr X Y hX hY
  by_cases short : arith.MatrixCalls.hm_short dispatch smw K m n
  · have r := arith.MatrixCalls.hm.contract M dispatch smw _ A B short h nr X Y hX hY
    exact ⟨r.1, fun i j f => ⟨(r.2 i j f).1, fun c => (r.2 i j f).2 (c.resolve_left fun long => long short)⟩,
      fun long => absurd short long⟩
  · unfold BallBackend.hm arith.MatrixCalls.hm at h
    rw [if_neg short] at h
    have c := (BallBackend.product_nt.contract M S fits h nr (B := Yᵀ)
      ((BallBackend.adjoint.contract A).1 X hX) (fun i j => hY j i)).2
    have adj : ∀ i s, BallBackend.adjoint A i s = (A s i).conj := fun i s => by rw [BallBackend.adjoint_def]
    refine ⟨?_, fun i j f => ⟨fun s => ?_, fun _ s => ?_⟩, fun _ i j => ⟨(c i j).low, (c i j).high⟩⟩
    · have e := c.encloses
      rwa [Matrix.transpose_transpose] at e
    · have w := ((c i j).words s).1.1
      have r := ((c i j).radii f s).1
      rw [adj] at w r
      rw [BallOf.rad_conj] at r
      exact ⟨conj_hi_fin _ w, r⟩
    · exact ⟨((c i j).words s).2.1, ((c i j).radii f s).2⟩

theorem BallBackend.hm.has_result (M : ArithModel) (S : arith.MatrixCallsLong.Backend) (dispatch : Bool) (smw : ℕ)
    {k₁ k₂ : Kind} {m K n : ℕ} (A : BallMat k₁ K m) (B : BallMat k₂ K n)
    (direct : arith.MatrixCalls.hm_short dispatch smw K m n → 2000000 < n → K < 2048 ∧ m < 262144) :
    ∃ out, out ∈ BallBackend.hm M S dispatch smw A B := by
  by_cases short : arith.MatrixCalls.hm_short dispatch smw K m n
  · obtain ⟨P, hP⟩ := arith.MatrixCalls.exists_hm M dispatch smw
      (BallBackend.product_nt M S (BallBackend.adjoint A) (fun i j => B j i)) A B short (direct short)
    exact ⟨_, hP⟩
  · have len : 0 < K := by
      refine Nat.pos_of_ne_zero fun z => short ?_
      unfold arith.MatrixCalls.hm_short
      split_ifs with d
      · refine Or.inr ⟨d, by omega, ?_⟩
        rw [z, Nat.zero_mul, Nat.zero_mul]
        exact Nat.zero_le _
      · omega
    unfold BallBackend.hm arith.MatrixCalls.hm
    rw [if_neg short]
    exact BallBackend.product_nt.has_result M S _ _ (Or.inl len)

/-! ### What the contracts above do not say (`Audit.Common.MatrixCallsLow`)

`LowEncloses x z`: the ball encloses `z` in the weaker sense (`EnclosesLow`; a real ball only real `z`). -/

/-- **`product`, factors in the weaker sense.** As `product.contract`. The factors need to enclose only once all their
high words are known to be finite (the program reports the others). -/
theorem BallBackend.product.contract_low (M : ArithModel) (S : arith.MatrixCallsLong.Backend)
    (fits : arith.MatrixCallsLong.BackendFits S) {k : Kind} {m n L : ℕ} (len : 0 < L) {A : BallMat k m L}
    {B : BallMat k n L} {a : arith.MatrixCallsLong.IntOperand k m L} {b : arith.MatrixCallsLong.IntOperand k n L}
    (ha : a ∈ arith.MatrixCallsLong.IntegerOperand M (S.plan (arith.residue_product.complexKind k)) S.bits A)
    (hb : b ∈ arith.MatrixCallsLong.IntegerOperand M (S.plan (arith.residue_product.complexKind k)) S.bits B)
    {out : BallMat k m n × Bool} (h : out ∈ BallBackend.product M S a b) (no_report : out.2 = false)
    {X : Matrix (Fin m) (Fin L) ℂ} {Y : Matrix (Fin n) (Fin L) ℂ} (hX : arith.MatrixCallsLow.LowOnFinite A X)
    (hY : arith.MatrixCallsLow.LowOnFinite B Y) :
    EnclosesMat out.1 (X * Yᵀ) ∧ arith.MatrixCallsLong.Concluded A B out.1 X Y ∧
      (S.sharp = true → ∀ (i : Fin m) (j : Fin n) t, (A i t).rad.IsFin ∧ (B j t).rad.IsFin) := by
  have r := arith.MatrixCallsLow.product.contract_low M S fits len ha hb h no_report hX hY
  exact ⟨r.1.encloses, r.1, r.2⟩

/-- **`product_nt`, factors in the weaker sense.** As `product_nt.contract`. -/
theorem BallBackend.product_nt.contract_low (M : ArithModel) (S : arith.MatrixCallsLong.Backend)
    (fits : arith.MatrixCallsLong.BackendFits S) {k₁ k₂ : Kind} {m n L : ℕ} {X : BallMat k₁ m L}
    {Y : BallMat k₂ n L} {out : BallMat (Kind.join k₁ k₂) m n × Bool} (h : out ∈ BallBackend.product_nt M S X Y)
    (no_report : out.2 = false) {A : Matrix (Fin m) (Fin L) ℂ} {B : Matrix (Fin n) (Fin L) ℂ}
    (hX : arith.MatrixCallsLow.LowOnFinite X A) (hY : arith.MatrixCallsLow.LowOnFinite Y B) :
    EnclosesMat out.1 (A * Bᵀ) ∧ arith.MatrixCallsLong.Concluded X Y out.1 A B := by
  have r := arith.MatrixCallsLow.longWay.contract_low M S fits k₁ k₂ h no_report hX hY
  exact ⟨r.encloses, r⟩

/-- **`mm`, factors in the weaker sense, all sizes.** `n <= 2000000` is needed only on the short way (the one-pass sum
needs small low words). The result encloses `X Y` in the full sense; where a radius is finite its low words are small,
its high words finite, and so are the high words and radii of the row of `A` and of the column of `B`. -/
theorem BallBackend.mm.contract_low (M : ArithModel) (S : arith.MatrixCallsLong.Backend)
    (fits : arith.MatrixCallsLong.BackendFits S) (dispatch : Bool) (smw : ℕ) {k₁ k₂ : Kind} {m K n : ℕ}
    (A : BallMat k₁ m K) (B : BallMat k₂ K n) {out : BallMat (Kind.join k₁ k₂) m n × Bool}
    (h : out ∈ BallBackend.mm M S dispatch smw A B) (no_report : out.2 = false)
    (size : arith.MatrixCalls.mm_short k₁ k₂ dispatch smw m K n → n ≤ 2000000)
    {X : Matrix (Fin m) (Fin K) ℂ} {Y : Matrix (Fin K) (Fin n) ℂ}
    (hX : arith.MatrixCallsLow.LowEnclosesMat A X) (hY : arith.MatrixCallsLow.LowEnclosesMat B Y) :
    EnclosesMat out.1 (X * Y) ∧
    ∀ i j, (out.1 i j).rad.IsFin → (PairOf.mk (out.1 i j).hi (out.1 i j).lo).Low u ∧ (out.1 i j).hi.IsFin ∧
      (∀ s, (A i s).hi.IsFin ∧ (A i s).rad.IsFin) ∧ ∀ s, (B s j).hi.IsFin ∧ (B s j).rad.IsFin :=
  arith.MatrixCallsLow.mm.contract_low M S fits dispatch smw A B h no_report size hX hY

/-- **`mm`, the words of the result on both ways** (page, conclusions 1 and 4): where a radius is finite the low words
are at most `u |h|`; the high words are finite on the long way, and on the short way for `n <= 2000000`. -/
theorem BallBackend.mm.contract_words (M : ArithModel) (S : arith.MatrixCallsLong.Backend)
    (fits : arith.MatrixCallsLong.BackendFits S) (dispatch : Bool) (smw : ℕ) {k₁ k₂ : Kind} {m K n : ℕ}
    (A : BallMat k₁ m K) (B : BallMat k₂ K n) {out : BallMat (Kind.join k₁ k₂) m n × Bool}
    (h : out ∈ BallBackend.mm M S dispatch smw A B) (no_report : out.2 = false)
    {X : Matrix (Fin m) (Fin K) ℂ} {Y : Matrix (Fin K) (Fin n) ℂ} (hX : EnclosesMat A X) (hY : EnclosesMat B Y)
    (i : Fin m) (j : Fin n) (fin : (out.1 i j).rad.IsFin) :
    (PairOf.mk (out.1 i j).hi (out.1 i j).lo).Low u ∧
      (¬arith.MatrixCalls.mm_short k₁ k₂ dispatch smw m K n ∨ n ≤ 2000000 → (out.1 i j).hi.IsFin) := by
  by_cases short : arith.MatrixCalls.mm_short k₁ k₂ dispatch smw m K n
  · have r := arith.MatrixCallsLow.mm.short_words M dispatch smw _ A B short h hX hY i j fin
    exact ⟨r.1, fun c => r.2 (c.resolve_left fun long => long short)⟩
  · have r := (BallBackend.mm.contract M S fits dispatch smw A B h no_report X Y hX hY).2.2 short i j
    exact ⟨r.1, fun _ => r.2⟩

/-- **`hm`, the words of the result on both ways.** As `mm.contract_words`. -/
theorem BallBackend.hm.contract_words (M : ArithModel) (S : arith.MatrixCallsLong.Backend)
    (fits : arith.MatrixCallsLong.BackendFits S) (dispatch : Bool) (smw : ℕ) {k₁ k₂ : Kind} {m K n : ℕ}
    (A : BallMat k₁ K m) (B : BallMat k₂ K n) {out : BallMat (Kind.join k₁ k₂) m n × Bool}
    (h : out ∈ BallBackend.hm M S dispatch smw A B) (no_report : out.2 = false)
    {X : Matrix (Fin K) (Fin m) ℂ} {Y : Matrix (Fin K) (Fin n) ℂ} (hX : EnclosesMat A X) (hY : EnclosesMat B Y)
    (i : Fin m) (j : Fin n) (fin : (out.1 i j).rad.IsFin) :
    (PairOf.mk (out.1 i j).hi (out.1 i j).lo).Low u ∧
      (¬arith.MatrixCalls.hm_short dispatch smw K m n ∨ n ≤ 2000000 → (out.1 i j).hi.IsFin) := by
  by_cases short : arith.MatrixCalls.hm_short dispatch smw K m n
  · have r := arith.MatrixCallsLow.hm.short_words M dispatch smw _ A B short h hX hY i j fin
    exact ⟨r.1, fun c => r.2 (c.resolve_left fun long => long short)⟩
  · have r := (BallBackend.hm.contract M S fits dispatch smw A B h no_report X Y hX hY).2.2 short i j
    exact ⟨r.1, fun _ => r.2⟩

/-- **`accumulate`, place by place** (`MatrixCallsLow.accumulate.contract_place`): places outside of the lists are
unchanged; every place is unchanged or a finite high word there shows that the old words of that part were finite; at a
listed place `t + f x` is enclosed, in the full or the weaker sense as the old ball was, place by place; for `f ≠ 0`
in the full sense also after a ball in the weaker sense, unless the entry of `X` is stored as exactly 0; and for `f ≠ 0` a
finite new radius shows that the old radius and the radius and high words of the entry of `X` were finite. -/
theorem BallBackend.accumulate.contract_place (M : ArithModel) (keepLow : Bool) {k : Kind} {m n p q : ℕ}
    (T : BallMat .complex m n) (a : Fin p → Fin m) (b : Fin q → Fin n) (X : BallMat k p q) (f : ℚ)
    {out : BallMat .complex m n × Bool} (h : out ∈ BallBackend.accumulate M keepLow T a b X f)
    (no_report : out.2 = false) (inj_a : Function.Injective a) (inj_b : Function.Injective b) :
    (∀ r c, (r ∉ Set.range a ∨ c ∉ Set.range b) → out.1 r c = T r c) ∧
    (∀ r c, arith.MatrixCallsLow.KeptC (T r c) (out.1 r c)) ∧
    (∀ i j (x : ℂ), (X i j).Encloses x →
      (∀ t, EnclosesC (T (a i) (b j)) t →
        EnclosesC (out.1 (a i) (b j)) (t + (f : ℂ) * x)) ∧
      (∀ t, arith.kernels.balls.EnclosesLow (T (a i) (b j)) t →
        arith.kernels.balls.EnclosesLow (out.1 (a i) (b j)) (t + (f : ℂ) * x))) ∧
    (f ≠ 0 → ∀ i j (x : ℂ), (X i j).Encloses x →
      ¬((X i j).hi = arith.MatrixCalls.zeroNum k ∧ (X i j).rad = float64Zero) →
      ∀ t, arith.kernels.balls.EnclosesLow (T (a i) (b j)) t → EnclosesC (out.1 (a i) (b j)) (t + (f : ℂ) * x)) ∧
    (f ≠ 0 → ∀ i j, (out.1 (a i) (b j)).rad.IsFin →
      (T (a i) (b j)).rad.IsFin ∧ (X i j).rad.IsFin ∧ (X i j).hi.IsFin) :=
  arith.MatrixCallsLow.accumulate.contract_place M keepLow T a b X f h no_report inj_a inj_b

/-- **`add_into`, the radius** (into a complex and into a real matrix): a finite radius at a listed place shows that the
old radius there and the radius and high words of the entry of `X` were finite. -/
theorem BallBackend.add_into.contract_radius (M : ArithModel) {m n p q : ℕ} (a : Fin p → Fin m) (b : Fin q → Fin n)
    (inj_a : Function.Injective a) (inj_b : Function.Injective b) :
    (∀ (k : Kind) (T : BallMat .complex m n) (X : BallMat k p q) (out : BallMat .complex m n × Bool),
      out ∈ BallBackend.add_into M T a b X → out.2 = false → ∀ i j, (out.1 (a i) (b j)).rad.IsFin →
      (T (a i) (b j)).rad.IsFin ∧ (X i j).rad.IsFin ∧ (X i j).hi.IsFin) ∧
    ∀ (T : BallMat .real m n) (X : BallMat .real p q) (out : BallMat .real m n × Bool),
      out ∈ BallBackend.add_into_real M T a b X → out.2 = false → ∀ i j, (out.1 (a i) (b j)).rad.IsFin →
      (T (a i) (b j)).rad.IsFin ∧ (X i j).rad.IsFin ∧ (X i j).hi.IsFin :=
  ⟨fun _ T X _ h nr i j f => arith.MatrixCallsLow.add_into.contract_radius M T a b X h nr inj_a inj_b i j f,
    fun T X _ h nr i j f => arith.MatrixCallsLow.add_into_real.contract_radius M T a b X h nr inj_a inj_b i j f⟩

/-- **`scale`, the radius**, for a fraction and for a complex pair of fractions: for a factor other than 0 a finite
radius of the result shows that the radius of `X` was finite; so were the high words of `X`, unless the factor is 1,
-1, i or -i. -/
theorem BallBackend.scale.contract_radius (M : ArithModel) {k : Kind} {m n : ℕ} (A : BallMat k m n) :
    (∀ (f : ℚ) (out : BallMat k m n), out ∈ BallBackend.scale M f A → f ≠ 0 → ∀ i j, (out i j).rad.IsFin →
      (A i j).rad.IsFin ∧ (f ≠ 1 → f ≠ -1 → (A i j).hi.IsFin)) ∧
    ∀ (re im : ℚ) (out : BallMat .complex m n), out ∈ BallBackend.scaleC M re im A → ¬(re = 0 ∧ im = 0) →
      ∀ i j, (out i j).rad.IsFin → (A i j).rad.IsFin ∧
        (¬(re = 0 ∧ (im = 1 ∨ im = -1)) → ¬(im = 0 ∧ (re = 1 ∨ re = -1)) → (A i j).hi.IsFin) :=
  ⟨fun f _ h f0 i j r => arith.MatrixCallsLow.scale.contract_radius M f A h f0 i j r,
    fun re im _ h f0 i j r => arith.MatrixCallsLow.scaleC.contract_radius M re im A h f0 i j r⟩

/-- **`product_nt` can end without a report,** so the hypotheses of its contracts can hold. For `24 <= bits <= 110`
there is a backend with the plans of the program that meets `BackendFits`, here with `sharp` off, as at
`cells/elimination.py:466-467`; with it `product_nt` has a run without a report on two matrices of real zeros with rows
of the same length `L >= 1` and at most `blockRows L` rows each. Nothing is shown about complex factors, other entries,
more rows or `sharp` on. -/
theorem BallBackend.product_nt.clean_run (M : ArithModel) {bits : ℕ} (low : 24 ≤ bits) (high : bits ≤ 110) :
    ∃ S : arith.MatrixCallsLong.Backend, arith.MatrixCallsLong.BackendFits S ∧ S.bits = bits ∧ S.sharp = false ∧
      ∀ m n L : ℕ, 0 < L → max m n ≤ arith.MatrixCallsLong.blockRows L →
        ∃ out, out ∈ BallBackend.product_nt M S (arith.MatrixCallsLong.zeros .real m L)
          (arith.MatrixCallsLong.zeros .real n L) ∧ out.2 = false := by
  obtain ⟨r, r40, -, -, fits⟩ := arith.MatrixCallsLow.exists_backendOf M low high false
  exact ⟨_, fits, rfl, rfl, fun m n L len one => arith.MatrixCallsLow.longWay.zero_run M _ fits rfl len one⟩

end arith.backends

#print axioms arith.backends.BallBackend.scale.contract
#print axioms arith.backends.BallBackend.accumulate.contract
#print axioms arith.backends.BallBackend.add_into.contract
#print axioms arith.backends.BallBackend.evaluate.contract
#print axioms arith.backends.BallBackend.product.contract
#print axioms arith.backends.BallBackend.product_nt.contract
#print axioms arith.backends.BallBackend.mm.contract
#print axioms arith.backends.BallBackend.hm.contract
#print axioms arith.backends.BallBackend.mm.has_result
#print axioms arith.backends.BallBackend.hm.has_result
#print axioms arith.backends.BallBackend.product.contract_low
#print axioms arith.backends.BallBackend.product_nt.contract_low
#print axioms arith.backends.BallBackend.mm.contract_low
#print axioms arith.backends.BallBackend.mm.contract_words
#print axioms arith.backends.BallBackend.hm.contract_words
#print axioms arith.backends.BallBackend.accumulate.contract_place
#print axioms arith.backends.BallBackend.add_into.contract_radius
#print axioms arith.backends.BallBackend.scale.contract_radius
#print axioms arith.backends.BallBackend.product_nt.clean_run
