import Audit.Common.Lengths.Keys
import Audit.Common.Lengths.Rows
import Audit.Common.KernelOrder

/-!
# The lengths in the pairings: two kinds of rows, and one call

Page: `Common/Lengths.md`. **This is not the theorem `Common.Lengths.lengths_suffice`** (`Suffice.lean`). Here are:
* `velocity_rows`, `velocityW_rows`: for two of the eight kinds of rows, from the data through `values_of_one_key` to the
  length of the real row and the error length that `cell_linear` computes (`ResultOrder.lean`: the same when the kernel
  takes the operands of the velocity formulas in another order);
* `call_of_short_rows`: the last step. A call of `add_pairing` whose rows are within the limits of their kinds encloses
  its exact number up to a loss of `7·10^98 / 10^157`. That the rows are within their limits is **assumed**
  there; for all eight kinds it is `Common.Lengths.rows` (`Suffice.lean`).

The factor `-(i w / 2)` of the rows of "kappa_tests" (`orbit/box.py:864-865`) is written as the program builds it,
`times_i(scale2(-1/2, v·w))`, by hand from `Exact.__mul__` and `Ball.__mul__` of `arith/balls.py`.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd1b Common arith.kernels.balls orbit.tables orbit.box

namespace Common.Lengths

variable (M M0 : ArithModel) (kl : Bool) (C : Cell)

/-- The ball that line 864-865 makes of `r`, the ball of `v·w`. -/
noncomputable def kappaRow (r : BallOf .complex) : BallOf .complex :=
  BallOf.timesI (BallOf.scale2 M kl (lit M (-(2 ^ (-1 : ℤ)))) r)

/-- The velocity of one key, in the coarse form `3·10^26`. -/
private lemma vel_size (it : Fin C.Nt) (ix : Fin C.Nx) (K : Key C.Nt C.Nx) (H : KeyData M C it ix K) (c : Fin 3) :
    BoundC (K.vel M kl it ix c) (3 * 10 ^ 26) := by
  have h := ((values_of_one_key M kl C it ix K H).2 c).1
  refine Bnd.mono (k := .complex) h ?_
  exact mul_le_of_le_one_right (by norm_num) (sig_range C it H.e).2

/-- `kappaRow` of `v·w`, the product in either order, from a size of `v`. -/
lemma kappaRow_size {Nt Nx : ℕ} (K : Key Nt Nx) (j1 : |K.j1| ≤ 100) (j2 : |K.j2| ≤ 100) {v r : BallOf .complex}
    (hv : BoundC v (3 * 10 ^ 26))
    (hr : r ∈ AnyOrder.mul M ({v} : Set (BallOf .complex)) ({K.wb M} : Set (BallOf .real))) :
    BoundC (kappaRow M kl r) (32 * 10 ^ 27) := by
  have h1 : |(K.j1 : ℝ)| ≤ 100 := by exact_mod_cast j1
  have h2 : |(K.j2 : ℝ)| ≤ 100 := by exact_mod_cast j2
  have w : Bnd (k := .real) (K.wb M) 203 := by
    refine numb M (X := 200) ?_ (by norm_num) (by norm_num)
    exact (abs_sub _ _).trans (by linarith)
  have hv' : Bnd (k := .complex) v (3 * 10 ^ 26) := hv
  have p4 := P400_ge
  have l1 : (3 * 10 ^ 26 : ℝ) ≤ P400 := le_trans (by norm_num) p4
  have l2' : (203 : ℝ) ≤ P400 := le_trans (by norm_num) p4
  have gl := grow_le
  have t : tiny ≤ 1 / 10 ^ 100 := le_trans tiny_le (by norm_num)
  have prod : grow * (3 * 10 ^ 26 * 203) + tiny * (1 + 3 * 10 ^ 26 + 203) ≤ 62 * 10 ^ 27 := by
    have a := mul_le_mul_of_nonneg_right gl (show (0 : ℝ) ≤ 3 * 10 ^ 26 * 203 by norm_num)
    have b := mul_le_mul_of_nonneg_right t (show (0 : ℝ) ≤ 1 + 3 * 10 ^ 26 + 203 by norm_num)
    have e : (1 + 1 / 10 ^ 9 : ℝ) * (3 * 10 ^ 26 * 203) + 1 / 10 ^ 100 * (1 + 3 * 10 ^ 26 + 203) ≤ 62 * 10 ^ 27 := by
      norm_num
    linarith
  have m : Bnd (k := .complex) r (62 * 10 ^ 27) := by
    obtain ⟨a, ha, b, hb, rfl | rfl⟩ := hr
    · rw [Set.mem_singleton_iff] at ha hb
      subst ha hb
      exact Bnd.mono (k := .complex) (bnd_mul M (k₁ := .complex) (k₂ := .real) hv' w l1 l2') prod
    · rw [Set.mem_singleton_iff] at ha hb
      subst ha hb
      have e : grow * (203 * (3 * 10 ^ 26)) + tiny * (1 + 203 + 3 * 10 ^ 26) =
          grow * (3 * 10 ^ 26 * 203) + tiny * (1 + 3 * 10 ^ 26 + 203) := by ring
      exact Bnd.mono (k := .complex) (mul_RC_size M w hv' l2' l1) (e.le.trans prod)
  obtain ⟨ff, fv⟩ := lit_float M (x := -(2 ^ (-1 : ℤ)))
    (NSOrbit.KitFloat.isFloat64_neg (isFloat64_zpow (by norm_num) (by norm_num)))
  have fa : |(lit M (-(2 ^ (-1 : ℤ)))).val| = 1 / 2 := by rw [fv]; norm_num
  have sc := bnd_scale2 M kl ff (by rw [fa]; exact le_trans (by norm_num) p4) m (le_trans (by norm_num) p4)
  refine Bnd.mono (k := .complex) (bnd_timesI sc) ?_
  rw [fa]
  have a := mul_le_mul_of_nonneg_right gl (show (0 : ℝ) ≤ 1 / 2 * (62 * 10 ^ 27) by norm_num)
  have e : (1 + 1 / 10 ^ 9 : ℝ) * (1 / 2 * (62 * 10 ^ 27)) + 1 / 10 ^ 100 ≤ 32 * 10 ^ 27 := by norm_num
  linarith

/-- The step from a size of the entries to the kind `velocity`. `N`: complex entries; the real row has `2N`. -/
lemma velocity_rows_of_size {N : ℕ} (small : N ≤ 10 ^ 8) (v : Fin N → BallOf .complex)
    (size : ∀ i, BoundC (v i) (3 * 10 ^ 26)) {z : Fin N → ComplexF} {err : Float64Val}
    (result : (z, err) ∈ cell_linear M (fun i => (v i : ComplexBall))) :
    l2 (fun j => (realRow z j).val) ≤ RowKind.velocity.limit ∧
      (err.IsFin → err.val ≤ RowKind.velocity.limit) := by
  have h := cell_linear_lengths M (le_trans small (by norm_num)) _ (A := 3 * 10 ^ 26) (by norm_num) size result
  have r := cell_linear_real_row M small _ (A := 3 * 10 ^ 26) (by norm_num) size result
  have a : (14143 : ℝ) * (3 * 10 ^ 26) ≤ 10 ^ 32 := by norm_num
  have b : (16000 : ℝ) * (3 * 10 ^ 26) + 1 ≤ 10 ^ 32 := by norm_num
  exact ⟨r.trans a, fun f => (h.2.2 f).trans b⟩

/-- The step from a size of the entries to the kind `velocityW`. -/
lemma velocityW_rows_of_size {N : ℕ} (small : N ≤ 10 ^ 8) (v : Fin N → BallOf .complex)
    (size : ∀ i, BoundC (v i) (32 * 10 ^ 27)) {z : Fin N → ComplexF} {err : Float64Val}
    (result : (z, err) ∈ cell_linear M (fun i => (v i : ComplexBall))) :
    l2 (fun j => (realRow z j).val) ≤ RowKind.velocityW.limit ∧
      (err.IsFin → err.val ≤ RowKind.velocityW.limit) := by
  have h := cell_linear_lengths M (le_trans small (by norm_num)) _ (A := 32 * 10 ^ 27) (by norm_num) size result
  have r := cell_linear_real_row M small _ (A := 32 * 10 ^ 27) (by norm_num) size result
  have a : (14143 : ℝ) * (32 * 10 ^ 27) ≤ 10 ^ 35 := by norm_num
  have b : (16000 : ℝ) * (32 * 10 ^ 27) + 1 ≤ 10 ^ 35 := by norm_num
  exact ⟨r.trans a, fun f => (h.2.2 f).trans b⟩

/-- **The rows of the kind `velocity`** (:862): slots 0 to 2 of tangents and forces. Entry `i` of the complex row is the
component `comp i` of the velocity of the key `K i` at the node `(it i, ix i)`. -/
theorem velocity_rows {N : ℕ} (small : N ≤ 10 ^ 8) (it : Fin N → Fin C.Nt) (ix : Fin N → Fin C.Nx)
    (K : Fin N → Key C.Nt C.Nx) (comp : Fin N → Fin 3) (H : ∀ i, KeyData M C (it i) (ix i) (K i))
    {z : Fin N → ComplexF} {err : Float64Val}
    (result : (z, err) ∈ cell_linear M (fun i => ((K i).vel M kl (it i) (ix i) (comp i) : ComplexBall))) :
    l2 (fun j => (realRow z j).val) ≤ RowKind.velocity.limit ∧
      (err.IsFin → err.val ≤ RowKind.velocity.limit) :=
  velocity_rows_of_size M small _ (fun i => vel_size M kl C (it i) (ix i) (K i) (H i) (comp i)) result

/-- **The rows of the kind `velocityW`** (:864-865): the velocity of the tangents times `-(i w / 2)`. `r i`: the ball
of the product of the velocity with the ball of `w = j₁ - j₂`, the operands in either order. -/
theorem velocityW_rows {N : ℕ} (small : N ≤ 10 ^ 8) (it : Fin N → Fin C.Nt) (ix : Fin N → Fin C.Nx)
    (K : Fin N → Key C.Nt C.Nx) (comp : Fin N → Fin 3) (H : ∀ i, KeyData M C (it i) (ix i) (K i))
    (r : Fin N → BallOf .complex)
    (hr : ∀ i, r i ∈ AnyOrder.mul M ({(K i).vel M kl (it i) (ix i) (comp i)} : Set (BallOf .complex))
      ({(K i).wb M} : Set (BallOf .real)))
    {z : Fin N → ComplexF} {err : Float64Val}
    (result : (z, err) ∈ cell_linear M (fun i => (kappaRow M kl (r i) : ComplexBall))) :
    l2 (fun j => (realRow z j).val) ≤ RowKind.velocityW.limit ∧
      (err.IsFin → err.val ≤ RowKind.velocityW.limit) :=
  velocityW_rows_of_size M small _ (fun i => kappaRow_size M kl (K i) (H i).j1 (H i).j2
    (vel_size M kl C (it i) (ix i) (K i) (H i) (comp i)) (hr i)) result

/-- **The last step only.** `ka`, `kc`: the kinds of the two tables of rows. The hypotheses `short_a`, `short_c` say that
the rows are within the limits (`Common.Lengths.rows`, `Suffice.lean`). Then every finite entry of the result encloses its number with a loss of at most `7·10^98 / 10^157`. -/
theorem call_of_short_rows (lastError : List Bool → Prog ℤ) {R J n Nout : ℕ} (ka kc : RowKind)
    {a : Fin R → Fin n → Float64Val} {err_a : Fin R → Float64Val} {c : Fin J → Fin n → Float64Val}
    {err_c : Fin J → Float64Val} {rows : Fin R → Fin Nout} {acc out : Fin Nout → Fin J → Float64Val × Float64Val}
    (result : out ∈ add_pairing M M0 lastError a err_a c err_c rows acc) (inj : Function.Injective rows)
    (last_reported : ∀ l s, s ∈ lastError (l ++ [false]) → s ≠ 0)
    (kept : ∀ s, s ∈ lastError [false, true] → s ≠ 0)
    (err_a0 : ∀ i, NonNegOrInf (err_a i)) (err_c0 : ∀ j, NonNegOrInf (err_c j))
    (P0 : ∀ i j, NonNegOrInf (acc (rows i) j).2)
    (short_a : ∀ i, (err_a i).IsFin → l2 (fun l => (a i l).val) ≤ ka.limit ∧ (err_a i).val ≤ ka.limit)
    (short_c : ∀ j, (err_c j).IsFin → l2 (fun l => (c j l).val) ≤ kc.limit ∧ (err_c j).val ≤ kc.limit)
    (i : Fin R) (j : Fin J) (fin : (out (rows i) j).2.IsFin) (α γ : Fin n → ℝ)
    (ha : l2 (fun l => (a i l).val - α l) ≤ (1 + 2 / 10 ^ 8) * (err_a i).val + 1 / 10 ^ 157)
    (hc : l2 (fun l => (c j l).val - γ l) ≤ (1 + 2 / 10 ^ 8) * (err_c j).val + 1 / 10 ^ 157) :
    ∃ loss : ℝ, 0 ≤ loss ∧ loss ≤ 7 * 10 ^ 98 / 10 ^ 157 ∧
      ∀ S lam : ℝ, |S - (acc (rows i) j).1.val| ≤ (1 - 3 / 10 ^ 7) * (acc (rows i) j).2.val + lam →
        |S + ∑ l, α l * γ l - (out (rows i) j).1.val|
          ≤ (1 - 3 / 10 ^ 7) * (out (rows i) j).2.val + lam + loss := by
  have h := ((add_pairing.contract M M0 lastError result inj last_reported kept err_a0 err_c0 P0).2 i j).2 fin
  obtain ⟨-, -, -, fa, fc, -, -, -, h⟩ := h
  have sa := short_a i fa
  have sc := short_c j fc
  have la := RowKind.limit_le ka
  have lc := RowKind.limit_le kc
  obtain ⟨loss, l0, l1, -, -, step⟩ := h α γ (10 ^ 98) ha hc (one_le_pow₀ (by norm_num))
    (fun _ _ => ⟨sc.1.trans lc.2, sc.2.trans lc.2⟩) (fun _ _ => ⟨sa.1.trans la.2, sa.2.trans la.2⟩)
  exact ⟨loss, l0, l1, step⟩

end Common.Lengths
