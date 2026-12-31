import Audit.defect.ProjectedBoundSteps
import Audit.Common.MatrixCallsLow

/-!
# `centre_harmonics`, lines 331-347 of `defect/projected.py`: what is made of the balls

`centreEntry` is lines 333-336 and the last term of line 347 for one component, one node and one label: the two real
balls `s1`, `s2` of the product (real and imaginary part) give `mids` and `rads`. `upperW` is `upper` (lines 340-343)
for one ball. The contracts are items 1 and 2 of the page for one entry; `ProjectedCentreContract.lean` has the whole.

Outside: the loops over chunks and components, `torus_samples`, `torus_matrix`, `node_ball` and `weights` (their
balls are hypotheses), `evaluate_batch`, the first call (`g.dry`), `sums` and the returned number 0. The page's
formula `F = (1/n_s) Σ_s ...` for the exact coefficient (the torus resolves all Fourier numbers) is in
`ProjectedBoundCentreExact.lean`.

The library specifications (complex and real division by a number, modulus of a complex array) are written into the
program, with `η = etaMin = 2^-1074` for the absolute losses.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd1b Common
open scoped ComplexConjugate
open arith.balls (MiddleFits)
open arith.MatrixCallsLow (RowsFitLow)

namespace defect.projected.Bound

lemma abs_facts {a : Float64Val} (h : a.abs.IsFin) : a.IsFin ∧ a.abs.val = |a.val| := by
  cases a with
  | finite x hx => exact ⟨trivial, rfl⟩
  | posInf => exact h.elim
  | negInf => exact h.elim
  | nan => exact h.elim

/-- `|a - x| + b` of one part: the low word and the radius (line 336). -/
noncomputable def lowRad (M : ArithModel) (s : RealBall) : Float64Val := M.add_rn (s.lo.abs) s.rad

/-- Lines 333-336 and `rads + 4 * U * mids.abs()` (line 347), for one entry; `n` is `n_samples`. -/
def centreEntry (M : ArithModel) (n : ℕ) (s1 s2 : RealBall) : Prog (CF × Float64Val) := do
  -- line 335: `torch.view_as_complex(hi) / n_samples`
  let m ← Prog.any fun m : CF => CFin m → s1.hi.IsFin ∧ s2.hi.IsFin ∧
    |m.1.val - s1.hi.val / n| ≤ 39 / 10 * u * |s1.hi.val / n| + etaMin ∧
    |m.2.val - s2.hi.val / n| ≤ 39 / 10 * u * |s2.hi.val / n| + etaMin
  -- line 336: `(lo.abs() + rad).sum(2) / n_samples`, at most two roundings in the division
  let e : Float64Val := M.add_rn (lowRad M s1) (lowRad M s2)
  let q ← Prog.any fun q : Float64Val => q.IsFin → e.IsFin ∧ 0 ≤ q.val ∧ (1 - u) ^ 2 * (e.val / n) - etaMin ≤ q.val
  -- line 347: `mids.abs()`, within 1 %
  let a ← Prog.any fun a : Float64Val => a.IsFin → CFin m ∧ 0 ≤ a.val ∧ 99 / 100 * ‖cv m‖ - etaMin ≤ a.val
  return (m, M.add_rn q (M.mul_rn (lit M (4 * u)) a))

lemma lit_four_u (M : ArithModel) : (lit M (4 * u)).IsFin ∧ (lit M (4 * u)).val = 4 * u := by
  have rep : IsFloat64Unbounded (4 * u) := by
    refine ⟨1, -51, by norm_num, by norm_num, ?_⟩
    rw [u_eq]; norm_num
  have om : |4 * u| ≤ omegaMax := by
    rw [abs_of_nonneg (mul_nonneg (by norm_num) u_nonneg)]
    refine le_trans ?_ two_le_omegaMax
    rw [u_eq]; norm_num
  obtain ⟨f, v⟩ := lit_val M om
  exact ⟨f, v.trans (rn_of_unbounded M rep)⟩

/-- Item 1 of the page for one entry: `n * F = Σ_1 + i Σ_2`, and the balls `s1`, `s2` enclose the two sums. -/
theorem centreEntry.contract (M : ArithModel) {n : ℕ} (n0 : 0 < n) {s1 s2 : RealBall} {S1 S2 : ℝ}
    (enc1 : _root_.Encloses s1 S1) (enc2 : _root_.Encloses s2 S2)
    {m : CF} {rads : Float64Val} (out : (m, rads) ∈ centreEntry M n s1 s2) (fin : rads.IsFin) :
    CFin m ∧ 0 ≤ rads.val ∧
      ‖(⟨S1 / n, S2 / n⟩ : ℂ) - cv m‖ ≤ (1 + 6 * u) * rads.val + 16 * etaMin := by
  unfold centreEntry at out
  simp only [Prog.mem_bind, Prog.mem_pure] at out
  obtain ⟨m', hm, q, hq, a, ha, eq⟩ := out
  obtain ⟨em, rfl⟩ := Prod.mk.inj eq
  subst m'
  have args := add_rn_isFin_args M fin
  obtain ⟨ef, q0, ql⟩ := hq args.1
  have pargs := mul_rn_isFin_args M args.2
  obtain ⟨mf, a0, al⟩ := ha pargs.2
  obtain ⟨h1f, h2f, d1, d2⟩ := hm mf
  have eargs := add_rn_isFin_args M ef
  have u0 := u_nonneg
  have us : u ≤ 1 / 100000 := by rw [u_eq]; norm_num
  have v0 : (0 : ℝ) ≤ 1 - u := by linarith only [us]
  have eta0 := etaMin_nonneg
  have n0' : (0 : ℝ) < n := by exact_mod_cast n0
  -- one part: the radius
  have part : ∀ (s : RealBall) (S : ℝ), _root_.Encloses s S → s.hi.IsFin → (lowRad M s).IsFin →
      0 ≤ (lowRad M s).val ∧ ∃ x, 0 ≤ x ∧ |S - s.hi.val| ≤ x ∧ (1 - u) * x ≤ (lowRad M s).val := by
    intro s S enc hf lf
    have la := add_rn_isFin_args M lf
    obtain ⟨lof, lov⟩ := abs_facts la.1
    have wide := enc.2
    have rf := la.2
    have key : 0 ≤ s.rad.val ∧ |S - (s.hi.val + s.lo.val)| ≤ s.rad.val := by
      unfold WideValidReal at wide
      obtain ⟨hi, lo, rad⟩ := s
      cases rad with
      | finite r rr =>
        cases hi with
        | finite h hh =>
          cases lo with
          | finite l ll => exact ⟨wide.1, wide.2.2⟩
          | posInf => exact wide.2.elim
          | negInf => exact wide.2.elim
          | nan => exact wide.2.elim
        | posInf => exact hf.elim
        | negInf => exact hf.elim
        | nan => exact hf.elim
      | posInf => exact rf.elim
      | negInf => exact rf.elim
      | nan => exact rf.elim
    have x0 : 0 ≤ |s.lo.val| + s.rad.val := add_nonneg (abs_nonneg _) key.1
    have low := one_sub_mul_le_add_rn M lf (a := s.lo.abs) (b := s.rad) (by rw [lov]; exact x0)
    rw [lov] at low
    refine ⟨?_, _, x0, ?_, low⟩
    · exact (mul_nonneg v0 x0).trans low
    have t := abs_add_le (S - (s.hi.val + s.lo.val)) s.lo.val
    have e : S - (s.hi.val + s.lo.val) + s.lo.val = S - s.hi.val := by ring
    rw [e] at t
    linarith only [t, key.2]
  obtain ⟨l10, x1, x10, g1, r1⟩ := part s1 S1 enc1 h1f eargs.1
  obtain ⟨l20, x2, x20, g2, r2⟩ := part s2 S2 enc2 h2f eargs.2
  have esum := one_sub_mul_le_add_rn M ef (add_nonneg l10 l20)
  have eX : (1 - u) ^ 2 * (x1 + x2) ≤ (M.add_rn (lowRad M s1) (lowRad M s2)).val := by
    refine le_trans ?_ esum
    have := mul_le_mul_of_nonneg_left (add_le_add r1 r2) v0
    linear_combination this
  set E := (x1 + x2) / n with hE
  have E0 : 0 ≤ E := div_nonneg (add_nonneg x10 x20) n0'.le
  have qE : (1 - u) ^ 4 * E - etaMin ≤ q.val := by
    refine le_trans (sub_le_sub_right ?_ _) ql
    have d := div_le_div_of_nonneg_right eX n0'.le
    have := mul_le_mul_of_nonneg_left d (sq_nonneg (1 - u))
    refine le_trans (le_of_eq ?_) this
    rw [hE]; ring
  -- the middle
  set H : ℂ := ⟨s1.hi.val / n, s2.hi.val / n⟩ with hH
  have mid : ‖H - cv m‖ ≤ 39 / 10 * u * ‖H‖ + 2 * etaMin := by
    have c0 : (0 : ℝ) ≤ 39 / 10 * u := mul_nonneg (by norm_num) u0
    have sp : H - cv m = ((39 / 10 * u : ℝ) : ℂ) * 0 + (H - cv m) := by simp
    have b : ∀ (x y : ℝ), |y - x| ≤ 39 / 10 * u * |x| + etaMin →
        ∃ z w : ℝ, x - y = z + w ∧ |z| ≤ 39 / 10 * u * |x| ∧ |w| ≤ etaMin := by
      intro x y h
      have h' : |x - y| ≤ 39 / 10 * u * |x| + etaMin := by rwa [abs_sub_comm]
      have p : 0 ≤ 39 / 10 * u * |x| := mul_nonneg c0 (abs_nonneg _)
      refine ⟨max (-(39 / 10 * u * |x|)) (min (x - y) (39 / 10 * u * |x|)),
        x - y - max (-(39 / 10 * u * |x|)) (min (x - y) (39 / 10 * u * |x|)), by ring, ?_, ?_⟩
      · exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith only [p]) (min_le_right _ _)⟩
      · have q := abs_le.1 h'
        rcases le_total (x - y) (39 / 10 * u * |x|) with c | c
        · rw [min_eq_left c]
          rcases le_total (-(39 / 10 * u * |x|)) (x - y) with d | d
          · rw [max_eq_right d, sub_self, abs_zero]; exact eta0
          · rw [max_eq_left d]
            exact abs_le.2 ⟨by linarith only [q.1], by linarith only [d, eta0]⟩
        · rw [min_eq_right c, max_eq_right (by linarith only [p])]
          exact abs_le.2 ⟨by linarith only [c, eta0], by linarith only [q.2]⟩
    obtain ⟨z1, w1, s1e, z1b, w1b⟩ := b _ _ d1
    obtain ⟨z2, w2, s2e, z2b, w2b⟩ := b _ _ d2
    have split : H - cv m = (⟨z1, z2⟩ : ℂ) + ⟨w1, w2⟩ := by
      apply Complex.ext
      · simpa [hH, cv] using s1e
      · simpa [hH, cv] using s2e
    have zn : ‖(⟨z1, z2⟩ : ℂ)‖ ≤ 39 / 10 * u * ‖H‖ := by
      have sq : ‖(⟨z1, z2⟩ : ℂ)‖ ^ 2 ≤ (39 / 10 * u * ‖H‖) ^ 2 := by
        rw [mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
          Complex.normSq_apply]
        have a1 := pow_le_pow_left₀ (abs_nonneg z1) z1b 2
        have a2 := pow_le_pow_left₀ (abs_nonneg z2) z2b 2
        rw [sq_abs, mul_pow, sq_abs] at a1 a2
        simp only [hH]
        linear_combination a1 + a2
      exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg c0 (norm_nonneg _)) sq
    have wn : ‖(⟨w1, w2⟩ : ℂ)‖ ≤ 2 * etaMin := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      linarith only [w1b, w2b]
    rw [split]
    exact (norm_add_le _ _).trans (add_le_add zn wn)
  -- the last two operations
  have four := lit_four_u M
  have c40 : (0 : ℝ) ≤ 4 * u := mul_nonneg (by norm_num) u0
  have tv : (1 - u) * (4 * u * a.val) - etaMin / 2 ≤ (M.mul_rn (lit M (4 * u)) a).val ∧
      0 ≤ (M.mul_rn (lit M (4 * u)) a).val := by
    rw [mul_rn_val M args.2, four.2]
    exact ⟨rn_ge M (mul_nonneg c40 a0), rn_nonneg M (mul_nonneg c40 a0)⟩
  have rsum := one_sub_mul_le_add_rn M fin (add_nonneg q0 tv.2)
  have r0 : 0 ≤ (M.add_rn q (M.mul_rn (lit M (4 * u)) a)).val :=
    (mul_nonneg v0 (add_nonneg q0 tv.2)).trans rsum
  refine ⟨mf, r0, ?_⟩
  set N := ‖H‖ with hN
  have N0 : 0 ≤ N := norm_nonneg _
  set t := (M.mul_rn (lit M (4 * u)) a).val with ht
  set R := (M.add_rn q (M.mul_rn (lit M (4 * u)) a)).val with hR
  have mm : (1 - 39 / 10 * u) * N - 2 * etaMin ≤ ‖cv m‖ := by
    have tri := norm_le_norm_add_norm_sub' H (cv m)
    linarith only [tri, mid, hN]
  have aN : 99 / 100 * ((1 - 39 / 10 * u) * N) - 3 * etaMin ≤ a.val := by
    have := mul_le_mul_of_nonneg_left mm (by norm_num : (0 : ℝ) ≤ 99 / 100)
    linarith only [this, al, eta0]
  have tN : 394 / 100 * u * N - etaMin ≤ t := by
    refine le_trans ?_ tv.1
    have c : (0 : ℝ) ≤ (1 - u) * (4 * u) := mul_nonneg v0 c40
    have := mul_le_mul_of_nonneg_left aN c
    have k : 394 / 100 * u ≤ (1 - u) * (4 * u) * (99 / 100 * (1 - 39 / 10 * u)) := by
      have k' : (394 : ℝ) / 100 ≤ (1 - u) * 4 * (99 / 100 * (1 - 39 / 10 * u)) := by
        rw [u_eq]; norm_num
      have := mul_le_mul_of_nonneg_right k' u0
      linear_combination this
    have kN := mul_le_mul_of_nonneg_right k N0
    have small : (1 - u) * (4 * u) * (3 * etaMin) ≤ etaMin / 2 := by
      have s : (1 - u) * (4 * u) * 3 ≤ 1 / 2 := by rw [u_eq]; norm_num
      have := mul_le_mul_of_nonneg_right s eta0
      linear_combination this
    linear_combination this + kN + small
  have RR : (1 - u) ^ 5 * E + (1 - u) * (394 / 100 * u * N) - 3 * etaMin ≤ R := by
    refine le_trans ?_ rsum
    have := mul_le_mul_of_nonneg_left (add_le_add qE tN) v0
    have k : (1 - u) * (2 * etaMin) ≤ 3 * etaMin := by
      have := mul_le_mul_of_nonneg_right (show (1 - u) * 2 ≤ 3 by linarith only [u0]) eta0
      linear_combination this
    linear_combination this + k
  have gain : E + 39 / 10 * u * N - 4 * etaMin ≤ (1 + 6 * u) * R := by
    have c6 : (0 : ℝ) ≤ 1 + 6 * u := by linarith only [u0]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left RR c6)
    have k1 : (1 : ℝ) ≤ (1 + 6 * u) * (1 - u) ^ 5 := by rw [u_eq]; norm_num
    have k2 : (39 : ℝ) / 10 ≤ (1 + 6 * u) * (1 - u) * (394 / 100) := by rw [u_eq]; norm_num
    have k3 : (1 + 6 * u) * 3 ≤ 4 := by rw [u_eq]; norm_num
    have a1 := mul_le_mul_of_nonneg_right k1 E0
    have a2 := mul_le_mul_of_nonneg_right k2 (mul_nonneg u0 N0)
    have a3 := mul_le_mul_of_nonneg_right k3 eta0
    linear_combination a1 + a2 + a3
  have rad : ‖(⟨S1 / n, S2 / n⟩ : ℂ) - H‖ ≤ E := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have e1 : |S1 / n - s1.hi.val / n| ≤ x1 / n := by
      rw [← sub_div, abs_div, abs_of_pos n0']
      exact div_le_div_of_nonneg_right g1 n0'.le
    have e2 : |S2 / n - s2.hi.val / n| ≤ x2 / n := by
      rw [← sub_div, abs_div, abs_of_pos n0']
      exact div_le_div_of_nonneg_right g2 n0'.le
    rw [hE, add_div]
    exact add_le_add (by simpa [hH] using e1) (by simpa [hH] using e2)
  have tri := norm_sub_le_norm_sub_add_norm_sub (⟨S1 / n, S2 / n⟩ : ℂ) H (cv m)
  linarith only [tri, rad, mid, gain, hN, eta0]

/-- Item 1 with the product of line 334: `ball_product` of the rows `a` (the samples of one component at the nodes of
the chunk) and `b` (the columns of `torus_matrix`, real and imaginary parts). The hypotheses are those of
`ball_product.contract_low`. -/
theorem centre_harmonics.entry_enclosed (M : ArithModel) {m k : ℕ} {ι : Type} [Fintype ι] (ns : 0 < Fintype.card ι)
    {a : Fin m → ι → RealBall} {b : Fin k → ι → RealBall} {A : Fin m → ι → ℂ} {B : Fin k → ι → ℂ}
    {h l : Arr .real m k} {row1 row2 radA : Fin m → Float64Val} {col1 col2 radB : Fin k → Float64Val}
    (left : RowsFitLow (k := .real) a A radA) (right : RowsFitLow (k := .real) b B radB)
    (product : MiddleFits (k := .real) h l row1 row2 col1 col2 fun i j =>
      ∑ t, arith.balls.midpoint (k := .real) (a i t) * arith.balls.midpoint (k := .real) (b j t))
    (norm_a : ∀ i, ∑ t, ‖arith.balls.midpoint (k := .real) (a i t)‖ ^ 2 ≤ (row2 i).val ^ 2)
    (norm_b : ∀ j, ∑ t, ‖arith.balls.midpoint (k := .real) (b j t)‖ ^ 2 ≤ (col1 j).val ^ 2)
    (i : Fin m) (j1 j2 : Fin k) {mids : CF} {rads : Float64Val}
    (out : (mids, rads) ∈ centreEntry M (Fintype.card ι)
      (arith.balls.ball_product M (k := .real) h l row1 row2 radA col1 col2 radB i j1)
      (arith.balls.ball_product M (k := .real) h l row1 row2 radA col1 col2 radB i j2))
    (fin : rads.IsFin) :
    CFin mids ∧ 0 ≤ rads.val ∧
      ‖(∑ t, A i t * (B j1 t + Complex.I * B j2 t)) / (Fintype.card ι : ℂ) - cv mids‖
        ≤ (1 + 6 * u) * rads.val + 16 * etaMin := by
  have p1 := (arith.MatrixCallsLow.ball_product.contract_low M (ka := .real) (kb := .real) left right product norm_a norm_b
    i j1).2.2.2
  have p2 := (arith.MatrixCallsLow.ball_product.contract_low M (ka := .real) (kb := .real) left right product norm_a norm_b
    i j2).2.2.2
  have r1 : (∑ t, A i t * B j1 t).im = 0 := p1.2
  have r2 : (∑ t, A i t * B j2 t).im = 0 := p2.2
  have c := centreEntry.contract M ns p1.1 p2.1 out fin
  have e : (∑ t, A i t * (B j1 t + Complex.I * B j2 t)) / (Fintype.card ι : ℂ)
      = ⟨(∑ t, A i t * B j1 t).re / (Fintype.card ι : ℕ), (∑ t, A i t * B j2 t).re / (Fintype.card ι : ℕ)⟩ := by
    have s : ∑ t, A i t * (B j1 t + Complex.I * B j2 t)
        = (∑ t, A i t * B j1 t) + Complex.I * ∑ t, A i t * B j2 t := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ => by ring
    have w : ∀ z : ℂ, z.im = 0 → z = (z.re : ℂ) := fun z hz => Complex.ext rfl (by simpa using hz)
    have q : ∀ x y : ℝ, ((x : ℂ) + Complex.I * (y : ℂ)) / (Fintype.card ι : ℂ)
        = ⟨x / (Fintype.card ι : ℕ), y / (Fintype.card ι : ℕ)⟩ := by
      intro x y
      rw [← Complex.ofReal_natCast]
      apply Complex.ext
      · rw [Complex.div_ofReal_re]; simp
      · rw [Complex.div_ofReal_im]; simp
    rw [s, w _ r1, w _ r2, q]
    simp only [Complex.ofReal_re]
  rw [e]
  exact c

/-! ### The weights, lines 340-346 -/

/-- `upper`, lines 340-343, for one ball. `1 + 8 * U` is exact in Python. -/
noncomputable def upperW (M : ArithModel) (s : RealBall) : Float64Val :=
  M.mul_rn (M.add_rn (M.add_rn s.hi (s.lo.abs)) s.rad) (lit M (1 + 8 * u))

/-- Item 2 for one ball: `X` is the exact number. `high` is used for a negative high word (page: by hand from the
way the product of two balls is made). -/
theorem upperW.contract (M : ArithModel) {s : RealBall} {X : ℝ} (fin : (upperW M s).IsFin)
    (X0 : 1 / (10 ^ 100) ^ 1 ≤ X) (enc : X ≤ s.hi.val + s.lo.val + s.rad.val) (rad0 : 0 ≤ s.rad.val)
    (high : 0 ≤ s.hi.val ∨ X ≤ s.hi.val + s.rad.val) :
    (1 + 3 * u) * X ≤ (upperW M s).val := by
  have u0 := u_nonneg
  have us : u ≤ 1 / 100000 := by rw [u_eq]; norm_num
  have v0 : (0 : ℝ) ≤ 1 - u := by linarith only [us]
  have X00 : 0 ≤ X := le_trans (by positivity) X0
  unfold upperW at fin ⊢
  have margs := mul_rn_isFin_args M fin
  have a2 := add_rn_isFin_args M margs.1
  have a1 := add_rn_isFin_args M a2.1
  obtain ⟨lof, lov⟩ := abs_facts a1.2
  have hir : IsFloat64Unbounded s.hi.val := isFloat64Unbounded_val a1.1
  set a := M.add_rn s.hi (s.lo.abs) with hha
  set bb := M.add_rn a s.rad with hhb
  have av : a.val = M.rn (s.hi.val + |s.lo.val|) := by rw [hha, add_rn_val M a2.1, lov]
  have ahi : s.hi.val ≤ a.val := by
    rw [av]; exact le_rn_of_le M hir (le_add_of_nonneg_right (abs_nonneg _))
  have le_abs : s.lo.val ≤ |s.lo.val| := le_abs_self _
  have bX : (1 - u) ^ 2 * X ≤ bb.val := by
    have sq1 : (1 - u) ^ 2 ≤ 1 - u := by
      rw [sq]; exact mul_le_of_le_one_left v0 (by linarith only [u0])
    rcases high with hh | hh
    · have s0 : 0 ≤ s.hi.val + |s.lo.val| := add_nonneg hh (abs_nonneg _)
      have al : (1 - u) * (s.hi.val + |s.lo.val|) ≤ a.val := by
        have := one_sub_mul_le_add_rn M a2.1 (a := s.hi) (b := s.lo.abs) (by rwa [lov])
        rwa [lov] at this
      have a0 : 0 ≤ a.val := (mul_nonneg v0 s0).trans al
      have bl := one_sub_mul_le_add_rn M margs.1 (a := a) (b := s.rad) (add_nonneg a0 rad0)
      refine le_trans ?_ bl
      have t : (1 - u) * X ≤ a.val + s.rad.val := by
        have h1 := mul_le_mul_of_nonneg_left (show X ≤ s.hi.val + |s.lo.val| + s.rad.val by
          linarith only [enc, le_abs]) v0
        have h2 : (1 - u) * s.rad.val ≤ s.rad.val := mul_le_of_le_one_left rad0 (by linarith only [u0])
        linear_combination h1 + al + h2
      have := mul_le_mul_of_nonneg_left t v0
      linear_combination this
    · have t : X ≤ a.val + s.rad.val := by linarith only [hh, ahi]
      have bl := one_sub_mul_le_add_rn M margs.1 (a := a) (b := s.rad) (X00.trans t)
      refine le_trans ?_ bl
      exact (mul_le_mul_of_nonneg_right sq1 X00).trans (mul_le_mul_of_nonneg_left t v0)
  have bb0 : 0 ≤ bb.val := (mul_nonneg (sq_nonneg _) X00).trans bX
  have rep : IsFloat64Unbounded (1 + 8 * u) := by
    refine ⟨2 ^ 50 + 1, -50, by norm_num, by norm_num, ?_⟩
    rw [u_eq]; norm_num
  have om : |1 + 8 * u| ≤ omegaMax := by
    rw [abs_of_nonneg (by linarith only [u0])]
    refine le_trans ?_ two_le_omegaMax
    linarith only [us]
  have c8 : (lit M (1 + 8 * u)).val = 1 + 8 * u := (lit_val M om).2.trans (rn_of_unbounded M rep)
  have c80 : (0 : ℝ) ≤ 1 + 8 * u := by linarith only [u0]
  rw [mul_rn_val M fin, c8]
  refine le_trans ?_ (rn_ge M (mul_nonneg bb0 c80))
  have step : (1 - u) ^ 3 * (1 + 8 * u) * X ≤ (1 - u) * (bb.val * (1 + 8 * u)) := by
    have := mul_le_mul_of_nonneg_right bX (mul_nonneg v0 c80)
    linear_combination this
  have k : 1 + 4 * u ≤ (1 - u) ^ 3 * (1 + 8 * u) := by rw [u_eq]; norm_num
  have kX := mul_le_mul_of_nonneg_right k X00
  have tiny : etaMin / 2 ≤ u * X := by
    have e : etaMin / 2 ≤ u * (1 / (10 ^ 100) ^ 1) := by
      have c : ((10 : ℝ) ^ 100) ^ 1 ≤ 2 ^ 400 := by
        rw [pow_one, show (2 : ℝ) ^ 400 = (2 ^ 4) ^ 100 by rw [← pow_mul]]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) 100
      have d : u * (1 / 2 ^ 400) = (2 : ℝ) ^ (-453 : ℤ) := by
        rw [show (-453 : ℤ) = -53 + -400 by norm_num, zpow_add₀ (two_ne_zero' ℝ), u_eq,
          zpow_neg (2 : ℝ) 400, one_div]
        rfl
      rw [etaMin_half_eq]
      refine (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1075 : ℤ) ≤ -453)).trans (d.ge.trans ?_)
      exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) c) u0
    exact e.trans (mul_le_mul_of_nonneg_left X0 u0)
  linarith only [step, kX, tiny]

#print axioms centre_harmonics.entry_enclosed
#print axioms upperW.contract

end defect.projected.Bound
