import Audit.arith.kernels.balls
import Audit.arith.kernels.exact_arith
import Audit.Common.Assumptions
import NSOrbit.Statements.RoundingProducts
import NSOrbit.Proofs.Rnd25Main

/-!
# `arith/kernels/short_products.cuh`: products of ball matrices in two passes

Page: `short_products.md`. `M` is the rounded arithmetic of the card.

The parts (`load_size`, ..., `entry_radius`) are definitions with small exact facts about them. The contract of the
function is `tile_product.contract`; `tile_product.once` says that no address is written twice by one block. They use
`part_ball.result` (one sum, steps 1 to 6 of the page), `part_ball.ordered` (conclusion 6) and `merge.result`
(step 7).

The two kernels that start `tile_product`, `short_product_two_pass` and `short_product_staged`, are not in `LEAN_SCOPE.md`
(they only start it on a grid of blocks): they have no definition and no contract.

The model, against the list "Assumes" of the page:
* Numbers of rows, columns, blocks and places are whole numbers without a limit. That they fit into 32 or 64 bits is not
  part of these theorems. The definitions follow the program only under item 3 of the page.
* `M ≥ 1`, `N ≥ 1`, `count ≥ 1` (item 2) are not needed: without them nothing is written.
* A block reads all its numbers from one memory (item 7, for both passes). This also uses item 6: no output array
  overlaps an input, so the radius stored first (lines 178-188) does not change what the second pass reads.
* The vote of the 32 threads is the statement "one of them says yes". The barrier and the shared memory are
  `Assume.cuda.write_shared` and `read_shared` (item 9).
* A block computes a list of writes.
* The template values are `whole_form` (4 rows, 2 columns for a thread, one sum) and `split_form` (2 rows, 1 column,
  the sum cut into four parts). No other values are compiled.
-/

open NSOrbit NSOrbit.KitFloat Common
open arith.kernels.exact_arith arith.kernels.balls
open Assume.cuda (write_shared read_shared exists_write_shared exists_read_shared)
open scoped Classical

-- two lemmas of the old proof of RND-25 on the sum on the grid: the bounds of the state after whole groups and inside
-- a group. RND-25 itself gives only the bounds of the end; the order of the two numbers at each call needs the state.
open private groups_ind group_fold_ind from NSOrbit.Proofs.Rnd25Main

namespace arith.kernels.short_products

/-! ### A lemma on calls, for others too -/

/-- A loop has a result if every step has one. -/
lemma exists_foldlM {α σ : Type} {f : σ → α → Prog σ} (h : ∀ s x, ∃ t, t ∈ f s x) :
    ∀ (l : List α) (s : σ), ∃ r, r ∈ l.foldlM f s
  | [], s => Prog.exists_pure s
  | x :: l, s => by
    rw [List.foldlM_cons]
    exact Prog.exists_bind (h s x) fun a _ => exists_foldlM h l a

/-! ### The parts: loads -/

/-- `load_size`, lines 23-31: the size `m` of the high words, rounded upwards, and the radius. -/
noncomputable def load_size (M : ArithModel) (cx : Bool) (m : Memory) (A : BallArray) (p : ℤ) :
    Float64Val × Float64Val :=
  (if cx then M.add_ru (m (A.hi + 2 * p)).abs (m (A.hi + (2 * p + 1))).abs else (m (A.hi + p)).abs,
    readOr0 m A.rad p)

/-- The radius is the stored one. `m` is never below 0; if it is finite, so are both high words, and it is at least
the sum of their sizes; if it is 0, both are 0. -/
theorem load_size.result (M : ArithModel) (cx : Bool) (m : Memory) (A : BallArray) (p : ℤ) :
    (load_size M cx m A p).2 = (load_as_complex cx m A p).rad ∧ NonNegOrInf (load_size M cx m A p).1 ∧
    ((load_size M cx m A p).1.IsFin → (load_as_complex cx m A p).hi.IsFin ∧ (load_as_complex cx m A p).ihi.IsFin ∧
      |(load_as_complex cx m A p).hi.val| + |(load_as_complex cx m A p).ihi.val| ≤ (load_size M cx m A p).1.val) ∧
    ((load_size M cx m A p).1 = float64Zero →
      (load_as_complex cx m A p).hi = float64Zero ∧ (load_as_complex cx m A p).ihi = float64Zero) := by
  have main : (load_size M cx m A p).2 = (load_as_complex cx m A p).rad ∧ NonNegOrInf (load_size M cx m A p).1 ∧
      ((load_size M cx m A p).1.IsFin → (load_as_complex cx m A p).hi.IsFin ∧ (load_as_complex cx m A p).ihi.IsFin ∧
        |(load_as_complex cx m A p).hi.val| + |(load_as_complex cx m A p).ihi.val| ≤ (load_size M cx m A p).1.val) := by
    cases cx with
    | true =>
      simp only [load_size, load_as_complex_def, load_cball_def, if_true]
      refine ⟨by trivial, nonNegOrInf_add_ru M (nonNegOrInf_abs _) (nonNegOrInf_abs _), fun h => ?_⟩
      obtain ⟨f1, f2⟩ := add_ru_isFin_args M h
      have le := le_add_ru_val M h
      rw [val_abs, val_abs] at le
      exact ⟨isFin_abs_iff.1 f1, isFin_abs_iff.1 f2, le⟩
    | false =>
      simp only [load_size, load_as_complex_def, load_rball_def, (ball_to_complex_R.contract _).1, Bool.false_eq_true,
        if_false]
      refine ⟨by trivial, nonNegOrInf_abs _, fun h => ⟨isFin_abs_iff.1 h, trivial, ?_⟩⟩
      rw [val_abs, val_float64Zero, abs_zero, add_zero]
  refine ⟨main.1, main.2.1, main.2.2, fun h => ?_⟩
  obtain ⟨f1, f2, le⟩ := main.2.2 (by rw [h]; trivial)
  rw [h, val_float64Zero] at le
  have n1 := abs_nonneg (load_as_complex cx m A p).hi.val
  have n2 := abs_nonneg (load_as_complex cx m A p).ihi.val
  exact ⟨eq_of_isFin_val f1 trivial (abs_nonpos_iff.1 (by linarith)),
    eq_of_isFin_val f2 trivial (abs_nonpos_iff.1 (by linarith))⟩

/-- The four words of one entry (type `EntryParts`, lines 18-20). -/
structure EntryParts where
  re_hi : Float64Val
  re_lo : Float64Val
  im_hi : Float64Val
  im_lo : Float64Val

/-- `load_parts`, lines 33-49. -/
noncomputable def load_parts (cx : Bool) (m : Memory) (A : BallArray) (p : ℤ) : EntryParts :=
  if cx then ⟨m (A.hi + 2 * p), readOr0 m A.lo (2 * p), m (A.hi + (2 * p + 1)), readOr0 m A.lo (2 * p + 1)⟩
  else ⟨m (A.hi + p), readOr0 m A.lo p, float64Zero, float64Zero⟩

/-- Exact: the words of the ball at place `p`, read as a complex ball. -/
theorem load_parts.result (cx : Bool) (m : Memory) (A : BallArray) (p : ℤ) :
    load_parts cx m A p = ⟨(load_as_complex cx m A p).hi, (load_as_complex cx m A p).lo,
      (load_as_complex cx m A p).ihi, (load_as_complex cx m A p).ilo⟩ := by
  cases cx with
  | true => simp only [load_parts, load_as_complex_def, load_cball_def, if_true]
  | false =>
    simp only [load_parts, load_as_complex_def, load_rball_def, (ball_to_complex_R.contract _).1, Bool.false_eq_true,
      if_false]

/-! ### The parts: one product on the grid -/

/-- `grid_fma`, lines 53-59: adds the product of the pairs `(ah, al)`, `(bh, bl)` to the pair `(S, G)`. -/
noncomputable def grid_fma (M : ArithModel) (sg : Float64Val × Float64Val) (ah al bh bl : Float64Val) :
    Float64Val × Float64Val :=
  let t := M.fma_rn ah bh sg.1
  let d := M.sub_rn t sg.1
  (t, M.add_rn sg.2 (M.fma_rn al bh (M.fma_rn ah bl (M.fma_rn ah bh d.neg))))

theorem grid_fma_eq_old (M : ArithModel) (sg : Float64Val × Float64Val) (ah al bh bl : Float64Val) :
    grid_fma M sg ah al bh bl = gridFma M sg.1 sg.2 ah al bh bl := rfl

lemma neg_float64Zero : float64Zero.neg = float64Zero :=
  eq_of_isFin_val trivial trivial (by simp [float64Zero, Float64Val.neg, Float64Val.val])

private lemma fma_rn_zero (M : ArithModel) {a c : Float64Val} (fa : a.IsFin) (fc : c.IsFin) :
    M.fma_rn a float64Zero c = c := by
  rw [fma_rn_finite M fa isFin_float64Zero fc, val_float64Zero, mul_zero, zero_add]
  obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin fc
  exact roundRNVal_eq_self M hv

/-- A product with a second factor `(0, 0)` changes nothing. So a term that is not skipped does no harm. -/
theorem grid_fma.result (M : ArithModel) {s g ah al : Float64Val} (fs : s.IsFin) (fg : g.IsFin) (fa : ah.IsFin)
    (fa' : al.IsFin) : grid_fma M (s, g) ah al float64Zero float64Zero = (s, g) := by
  have d : M.sub_rn s s = float64Zero := by
    rw [sub_rn_finite M fs fs, sub_self]
    exact roundRNVal_eq_self M isFloat64_zero
  simp only [grid_fma, fma_rn_zero M fa fs, d, neg_float64Zero]
  have z : (float64Zero).IsFin := trivial
  rw [fma_rn_zero M fa z, fma_rn_zero M fa z, fma_rn_zero M fa' z]
  refine Prod.ext rfl ?_
  dsimp only
  rw [add_rn_finite M fg z, val_float64Zero, add_zero]
  obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin fg
  exact roundRNVal_eq_self M hv

/-! ### The parts: grid and radius -/

/-- `grid_exponent_uncapped`, lines 62-66. The exponent field of a number: 0 below `2^-1022`, 2047 if it is not
finite. -/
noncomputable def grid_exponent_uncapped (m : Float64Val) : ℤ :=
  max ((match m with
    | .finite v _ => float64ExpField |v|
    | _ => 2047) + 2) 173

/-- At least 173. If it is at most 2040, `m` is finite and `2 m < 2^(e - 1023)`. -/
theorem grid_exponent_uncapped.result {m : Float64Val} (m_nonneg : NonNegOrInf m) :
    173 ≤ grid_exponent_uncapped m ∧
    (grid_exponent_uncapped m ≤ 2040 → m.IsFin ∧ 2 * m.val < 2 ^ (grid_exponent_uncapped m - 1023)) := by
  refine ⟨le_max_right _ _, fun h => ?_⟩
  rcases m with ⟨v, hv⟩ | _ | _ | _
  swap
  · simp [grid_exponent_uncapped] at h
  swap
  · simp [grid_exponent_uncapped] at h
  swap
  · simp [grid_exponent_uncapped] at h
  have v0 : 0 ≤ v := m_nonneg.2 trivial
  refine ⟨trivial, ?_⟩
  simp only [grid_exponent_uncapped, Float64Val.val, abs_of_nonneg v0] at h ⊢
  by_cases small : v < (2 : ℝ) ^ (-1022 : ℤ)
  · have e : float64ExpField v = 0 := by rw [float64ExpField, if_pos small]
    rw [e, show max ((0 : ℤ) + 2) 173 = 173 by norm_num]
    have h2 : (2 : ℝ) * 2 ^ (-1022 : ℤ) ≤ 2 ^ ((173 : ℤ) - 1023) := by
      rw [← zpow_one_add₀ (two_ne_zero' ℝ)]
      exact zpow_le_zpow_right₀ one_le_two (by norm_num)
    linarith
  · have e : float64ExpField v = Int.log 2 v + 1023 := by rw [float64ExpField, if_neg small]
    rw [e]
    have up : v < (2 : ℝ) ^ (Int.log 2 v + 1) := by
      exact_mod_cast Int.lt_zpow_succ_log_self (b := 2) (by norm_num) v
    have h2 : (2 : ℝ) * 2 ^ (Int.log 2 v + 1) ≤ 2 ^ (max (Int.log 2 v + 1023 + 2) 173 - 1023) := by
      rw [← zpow_one_add₀ (two_ne_zero' ℝ)]
      refine zpow_le_zpow_right₀ one_le_two ?_
      have := le_max_left (Int.log 2 v + 1023 + 2) 173
      omega
    linarith

/-- `grid_sigma`, lines 69-72: the number with the exponent field `min(e, 2040)` and no other bits. -/
noncomputable def grid_sigma (e : ℤ) : Float64Val :=
  if h : 1 ≤ min e 2040 then .finite ((2 : ℝ) ^ (min e 2040 - 1023)) (isFloat64_zpow (by omega) (by omega))
  else float64Zero

/-- Exact: `2^(min(e, 2040) - 1023)`. -/
theorem grid_sigma.result {e : ℤ} (he : 1 ≤ e) :
    (grid_sigma e).IsFin ∧ (grid_sigma e).val = 2 ^ (min e 2040 - 1023) := by
  have h : 1 ≤ min e 2040 := le_min he (by norm_num)
  rw [grid_sigma, dif_pos h]
  exact ⟨trivial, rfl⟩

/-- `grid_error_factor`, lines 77-82. -/
noncomputable def grid_error_factor (M : ArithModel) (ca cb : Bool) (n : ℕ) : Float64Val :=
  let f : ℕ := if ca && cb then 2 else 1
  let w : ℕ := if ca || cb then 72 else 36
  M.mul_ru (lit M ((n * f * w + 1 : ℕ) : ℝ)) float64Pow2Neg106

theorem grid_error_factor_eq_old (M : ArithModel) (ca cb : Bool) {n : ℕ} (hn : n < 2 ^ 20) :
    grid_error_factor M ca cb n = gridErrorFactor M ca cb n hn := by
  unfold grid_error_factor gridErrorFactor lit
  dsimp only
  rw [roundRNVal_eq_self M (RoundingProductsAux.isFloat64_of_nat_lt_2_53 _
    (RoundingProductsAux.gridFactorNat_lt ca cb n hn))]

/-- A whole number up to `2^28` times `2^-106` is exact. -/
private lemma mul_ru_pow2_neg106 (M : ArithModel) {N : ℕ} (fN : IsFloat64 (N : ℝ)) (N28 : N ≤ 2 ^ 28) :
    (M.mul_ru (.finite (N : ℝ) fN) float64Pow2Neg106).IsFin ∧
      (M.mul_ru (.finite (N : ℝ) fN) float64Pow2Neg106).val = (N : ℝ) * 2 ^ (-106 : ℤ) := by
  have fl : IsFloat64 ((N : ℝ) * 2 ^ (-106 : ℤ)) := by
    refine ⟨?_, ?_⟩
    · have := isFloat64Unbounded_dyadic (m := (N : ℤ)) (e := -106)
        (by rw [abs_of_nonneg (Int.natCast_nonneg N)]; omega) (by norm_num)
      simpa using this
    · rw [abs_of_nonneg (by positivity)]
      refine RoundingProductsAux.le_omegaMax_of_le_pow53 ?_
      have h1 : (N : ℝ) ≤ 2 ^ 28 := by exact_mod_cast N28
      have h2 : (2 : ℝ) ^ (-106 : ℤ) ≤ 1 := by
        have := zpow_le_zpow_right₀ (one_le_two (α := ℝ)) (show (-106 : ℤ) ≤ 0 by norm_num)
        simpa using this
      have h3 : (N : ℝ) * 2 ^ (-106 : ℤ) ≤ 2 ^ 28 * 1 := mul_le_mul h1 h2 (by positivity) (by positivity)
      exact h3.trans (by norm_num)
  have e : M.mul_ru (.finite (N : ℝ) fN) float64Pow2Neg106 = .finite _ fl := by
    rw [mul_ru_finite M (a := .finite (N : ℝ) fN) (b := float64Pow2Neg106) trivial trivial]
    exact roundRUVal_eq_self M fl
  rw [e]
  exact ⟨trivial, rfl⟩

/-- Exact for `n < 2^20`: `(n f w + 1) 2^-106`. -/
theorem grid_error_factor.result (M : ArithModel) (ca cb : Bool) {n : ℕ} (hn : n < 2 ^ 20) :
    (grid_error_factor M ca cb n).IsFin ∧ (grid_error_factor M ca cb n).val =
      ((n * (if ca && cb then 2 else 1) * (if ca || cb then 72 else 36) + 1 : ℕ) : ℝ) * 2 ^ (-106 : ℤ) := by
  rw [grid_error_factor_eq_old M ca cb hn]
  refine mul_ru_pow2_neg106 M _ ?_
  cases ca <;> cases cb <;> simp <;> omega

/-- `entry_radius`, lines 85-92. `m`, `r` are the sums of the first pass. -/
noncomputable def entry_radius (M : ArithModel) (m r : Float64Val) (uncapped : ℤ) (sigma c_n : Float64Val) :
    Float64Val :=
  if m = float64Zero ∧ r = float64Zero then float64Zero
  else if 2040 < uncapped then .posInf
  else M.add_ru (M.fma_ru (if m = float64Zero then float64Zero else sigma) c_n r) float64Pow2Neg1000

/-- The radius is never below 0. It is 0 exactly if `m = r = 0`. If it is finite and not 0, the exponent is at most
2040, `r` is finite, and the radius is at least `2^-1000` and at least `σ' c_n + r` (with `σ' = 0` if `m = 0`). -/
theorem entry_radius.result (M : ArithModel) {m r sigma c_n : Float64Val} {uncapped : ℤ} (r0 : NonNegOrInf r)
    (s0 : NonNegOrInf sigma) (c0 : NonNegOrInf c_n) :
    NonNegOrInf (entry_radius M m r uncapped sigma c_n) ∧
    (entry_radius M m r uncapped sigma c_n = float64Zero ↔ m = float64Zero ∧ r = float64Zero) ∧
    ((entry_radius M m r uncapped sigma c_n).IsFin → ¬ (m = float64Zero ∧ r = float64Zero) →
      uncapped ≤ 2040 ∧ r.IsFin ∧ c_n.IsFin ∧
      (2 : ℝ) ^ (-1000 : ℤ) ≤ (entry_radius M m r uncapped sigma c_n).val ∧
      (if m = float64Zero then 0 else sigma.val) * c_n.val + r.val ≤ (entry_radius M m r uncapped sigma c_n).val) := by
  unfold entry_radius
  by_cases z : m = float64Zero ∧ r = float64Zero
  · rw [if_pos z]
    exact ⟨nonNegOrInf_zero, ⟨fun _ => z, fun _ => rfl⟩, fun _ h => absurd z h⟩
  rw [if_neg z]
  by_cases e : 2040 < uncapped
  · rw [if_pos e]
    exact ⟨⟨by simp, fun h => h.elim⟩, ⟨fun h => by simp [float64Zero] at h, fun h => absurd h z⟩,
      fun h => h.elim⟩
  rw [if_neg e]
  have p : (0 : ℝ) < 2 ^ (-1000 : ℤ) := zpow_pos two_pos _
  have v : float64Pow2Neg1000.val = 2 ^ (-1000 : ℤ) := rfl
  have t0 : NonNegOrInf (if m = float64Zero then float64Zero else sigma) := by
    split_ifs
    exacts [nonNegOrInf_zero, s0]
  have f0 := nonNegOrInf_fma_ru M t0 c0 r0
  have all : NonNegOrInf (M.add_ru (M.fma_ru (if m = float64Zero then float64Zero else sigma) c_n r)
      float64Pow2Neg1000) := nonNegOrInf_add_ru M f0 (nonNegOrInf_of_fin trivial (by rw [v]; exact p.le))
  have low : ∀ h : (M.add_ru (M.fma_ru (if m = float64Zero then float64Zero else sigma) c_n r)
      float64Pow2Neg1000).IsFin, r.IsFin ∧ c_n.IsFin ∧
      (2 : ℝ) ^ (-1000 : ℤ) ≤ (M.add_ru (M.fma_ru (if m = float64Zero then float64Zero else sigma) c_n r)
        float64Pow2Neg1000).val ∧ (if m = float64Zero then 0 else sigma.val) * c_n.val + r.val ≤
        (M.add_ru (M.fma_ru (if m = float64Zero then float64Zero else sigma) c_n r) float64Pow2Neg1000).val := by
    intro h
    obtain ⟨h1, -⟩ := add_ru_isFin_args M h
    obtain ⟨-, fc, fr⟩ := fma_ru_isFin_args M h1
    have a1 := le_add_ru_val M h
    have a2 := le_fma_ru_val M h1
    have a3 := f0.2 h1
    have e1 : (if m = float64Zero then float64Zero else sigma).val = if m = float64Zero then 0 else sigma.val := by
      split_ifs <;> rfl
    rw [e1] at a2
    rw [v] at a1
    exact ⟨fr, fc, by linarith, by linarith⟩
  refine ⟨all, ⟨fun h => ?_, fun h => absurd h z⟩, fun h _ => ⟨by omega, low h⟩⟩
  have := (low (by rw [h]; trivial)).2.2.1
  rw [h, val_float64Zero] at this
  linarith

/-! ### The arguments of `tile_product` -/

/-- The arguments of `tile_product`: `ca`, `cb` say which factor is complex; `a` is `a_h, a_l, a_rd` with the steps
`a_zs, a_rs, a_ks`; `b` is `b_h, b_l, b_rd` with `b_zs, b_ks, b_cs`; `out` is `o_h, o_l, orad`. -/
structure TileCall where
  ca : Bool
  cb : Bool
  a : BallArray
  a_zs : ℤ
  a_rs : ℤ
  a_ks : ℤ
  conj_a : Bool
  b : BallArray
  b_zs : ℤ
  b_ks : ℤ
  b_cs : ℤ
  nrow : ℕ
  ncol : ℕ
  depth : ℕ
  out : OutArray

/-- The result is complex. -/
def TileCall.cx (T : TileCall) : Bool := T.ca || T.cb

/-- The template values `RT`, `CT`, `SPLIT_K`, `RADIUS_FIRST`. -/
structure Form where
  rt : ℕ
  ct : ℕ
  split_k : Bool
  radius_first : Bool

/-- The form started at line 336. -/
def whole_form : Form := ⟨4, 2, false, true⟩
/-- The form started at line 322. -/
def split_form : Form := ⟨2, 1, true, false⟩

/-- The rows of one block. -/
def Form.rows (f : Form) : ℕ := if f.split_k then f.rt else 4 * f.rt
/-- The columns of one block. -/
def Form.cols (f : Form) : ℕ := 32 * f.ct

/-- `RENORM`, line 108. -/
def renorm_every (ca cb : Bool) : ℕ := if ca && cb then 4 else 8

/-- The first row of the threads of group `w` of block `bx`, line 113. -/
def row0 (f : Form) (bx w : ℕ) : ℕ := if f.split_k then bx * f.rt else (bx * 4 + w) * f.rt
/-- The first column of thread `lane` of a group, line 114. -/
def col0 (f : Form) (bcol lane : ℕ) : ℕ := bcol * (32 * f.ct) + lane
/-- The first term of group `w`, lines 117-121. -/
def k_begin (f : Form) (depth w : ℕ) : ℕ := if f.split_k then min depth (w * ((depth + 31) / 32 * 8)) else 0
/-- The end of the terms of group `w`, lines 117-121. -/
def k_end (f : Form) (depth w : ℕ) : ℕ :=
  if f.split_k then min depth (k_begin f depth w + (depth + 31) / 32 * 8) else depth

/-- `a_at[ti]`, line 129: rows beyond the end are replaced by the last one. -/
def a_at (T : TileCall) (z row ti : ℕ) : ℤ :=
  z * T.a_zs + min ((row + ti : ℕ) : ℤ) ((T.nrow : ℤ) - 1) * T.a_rs
/-- `b_at[tj]`, line 132. -/
def b_at (T : TileCall) (z col tj : ℕ) : ℤ :=
  z * T.b_zs + min ((col + 32 * tj : ℕ) : ℤ) ((T.ncol : ℤ) - 1) * T.b_cs

/-! ### The first pass, lines 135-161 -/

/-- One term of the first pass for one entry: `(mu, rho)` are `(M, R)` of the program. -/
noncomputable def size_step (M : ArithModel) (T : TileCall) (mem : Memory) (a_p b_p : ℤ)
    (s : Float64Val × Float64Val) (k : ℕ) : Float64Val × Float64Val :=
  let b := load_size M T.cb mem T.b (b_p + k * T.b_ks)
  let b_bound := M.add_ru (mid_bound M b.1) b.2
  let a := load_size M T.ca mem T.a (a_p + k * T.a_ks)
  let a_bound := mid_bound M a.1
  (M.fma_ru a.1 b.1 s.1, M.fma_ru a_bound b.2 (M.fma_ru a.2 b_bound s.2))

noncomputable def size_pass (M : ArithModel) (T : TileCall) (mem : Memory) (a_p b_p : ℤ) (columns : List ℕ) :
    Float64Val × Float64Val :=
  columns.foldl (size_step M T mem a_p b_p) (float64Zero, float64Zero)

/-- The two sums are never below 0. A finite sum bounds the exact sum of its terms, and all that entered is finite. -/
theorem size_pass.result (M : ArithModel) (T : TileCall) (mem : Memory) (a_p b_p : ℤ) (columns : List ℕ)
    (radii : ∀ k ∈ columns, NonNegOrInf (load_size M T.ca mem T.a (a_p + k * T.a_ks)).2 ∧
      NonNegOrInf (load_size M T.cb mem T.b (b_p + k * T.b_ks)).2) :
    let a := fun k : ℕ => load_size M T.ca mem T.a (a_p + k * T.a_ks)
    let b := fun k : ℕ => load_size M T.cb mem T.b (b_p + k * T.b_ks)
    let out := size_pass M T mem a_p b_p columns
    NonNegOrInf out.1 ∧ NonNegOrInf out.2 ∧
    (out.1.IsFin → (∀ k ∈ columns, (a k).1.IsFin ∧ (b k).1.IsFin) ∧
      (columns.map fun k => (a k).1.val * (b k).1.val).sum ≤ out.1.val) ∧
    (out.2.IsFin → (∀ k ∈ columns, (a k).2.IsFin ∧ (b k).2.IsFin ∧ (mid_bound M (a k).1).IsFin ∧
        (mid_bound M (b k).1).IsFin) ∧
      (columns.map fun k => (mid_bound M (a k).1).val * (b k).2.val +
        (a k).2.val * ((mid_bound M (b k).1).val + (b k).2.val)).sum ≤ out.2.val) := by
  intro a b out
  have na : ∀ k, NonNegOrInf (a k).1 := fun k => (load_size.result M T.ca mem T.a _).2.1
  have nb : ∀ k, NonNegOrInf (b k).1 := fun k => (load_size.result M T.cb mem T.b _).2.1
  have two : ∀ (l : List ℕ) (s : Float64Val × Float64Val), l.foldl (size_step M T mem a_p b_p) s =
      (l.foldl (fun s k => M.fma_ru (a k).1 (b k).1 s) s.1,
        l.foldl (fun s k => M.fma_ru (mid_bound M (a k).1) (b k).2
          (M.fma_ru (a k).2 (M.add_ru (mid_bound M (b k).1) (b k).2) s)) s.2) := by
    intro l
    induction l with
    | nil => intro s; rfl
    | cons k l ih => intro s; rw [List.foldl_cons, ih]; rfl
  have e : out = _ := two columns (float64Zero, float64Zero)
  have s1 := fold_lower_zero (f := fun s k => M.fma_ru (a k).1 (b k).1 s) (g := fun k => (a k).1.val * (b k).1.val)
    (good := fun k => (a k).1.IsFin ∧ (b k).1.IsFin) (l := columns) fun k _ s hs => by
      refine ⟨nonNegOrInf_fma_ru M (na k) (nb k) hs, fun h => ?_⟩
      obtain ⟨f1, f2, f3⟩ := fma_ru_isFin_args M h
      have := le_fma_ru_val M h
      exact ⟨f3, ⟨f1, f2⟩, by linarith⟩
  have s2 := fold_lower_zero (f := fun s k => M.fma_ru (mid_bound M (a k).1) (b k).2
      (M.fma_ru (a k).2 (M.add_ru (mid_bound M (b k).1) (b k).2) s))
    (g := fun k => (mid_bound M (a k).1).val * (b k).2.val +
      (a k).2.val * ((mid_bound M (b k).1).val + (b k).2.val))
    (good := fun k => (a k).2.IsFin ∧ (b k).2.IsFin ∧ (mid_bound M (a k).1).IsFin ∧ (mid_bound M (b k).1).IsFin)
    (l := columns) fun k hk s hs => by
      obtain ⟨ra, rb⟩ := radii k hk
      have ma := (mid_bound.contract M (na k)).1
      have mb := (mid_bound.contract M (nb k)).1
      have bb := nonNegOrInf_add_ru M mb rb
      refine ⟨nonNegOrInf_fma_ru M ma rb (nonNegOrInf_fma_ru M ra bb hs), fun h => ?_⟩
      obtain ⟨f1, f2, f3⟩ := fma_ru_isFin_args M h
      obtain ⟨g1, g2, g3⟩ := fma_ru_isFin_args M f3
      have l1 := le_fma_ru_val M h
      have l2 := le_fma_ru_val M f3
      have l3 := mul_le_mul_of_nonneg_left (le_add_ru_val M g2) (ra.2 g1)
      exact ⟨g3, ⟨g1, f2, f1, (add_ru_isFin_args M g2).1⟩, by linarith⟩
  rw [e]
  exact ⟨s1.1, s2.1, s1.2, s2.2⟩

/-! ### The second pass, lines 191-234 -/

/-- The vote of line 201: one of the 32 threads of the group has a column whose high words are not 0. -/
def vote (T : TileCall) (f : Form) (mem : Memory) (z bcol k : ℕ) : Prop :=
  ∃ lane : Fin 32, ∃ tj : Fin f.ct,
    (load_parts T.cb mem T.b (b_at T z (col0 f bcol lane) tj + k * T.b_ks)).re_hi ≠ float64Zero ∨
    (load_parts T.cb mem T.b (b_at T z (col0 f bcol lane) tj + k * T.b_ks)).im_hi ≠ float64Zero

/-- `run[ti][tj]` and `low[ti][tj]`: the pair `(S, G)` of the real and of the imaginary part. -/
structure GridPairs where
  re : Float64Val × Float64Val
  im : Float64Val × Float64Val

/-- The products of one term, lines 212-223. -/
noncomputable def term_step (M : ArithModel) (ca cb : Bool) (s : GridPairs) (a c : EntryParts) : GridPairs :=
  let re₁ := grid_fma M s.re a.re_hi a.re_lo c.re_hi c.re_lo
  let im₁ := if cb then grid_fma M s.im a.re_hi a.re_lo c.im_hi c.im_lo else s.im
  let im₂ := if ca then grid_fma M im₁ a.im_hi a.im_lo c.re_hi c.re_lo else im₁
  let re₂ := if ca && cb then grid_fma M re₁ a.im_hi.neg a.im_lo.neg c.im_hi c.im_lo else re₁
  ⟨re₂, im₂⟩

/-- One term `k` for one entry, lines 193-225: skipped by the vote or if the high words of `a` are 0. -/
noncomputable def column_step (M : ArithModel) (T : TileCall) (mem : Memory) (voted : ℕ → Prop) (a_p b_p : ℤ)
    (s : GridPairs) (k : ℕ) : GridPairs :=
  let a := load_parts T.ca mem T.a (a_p + k * T.a_ks)
  if ¬ voted k ∨ (a.re_hi = float64Zero ∧ a.im_hi = float64Zero) then s
  else term_step M T.ca T.cb s
    (if T.ca && T.conj_a then { a with im_hi := a.im_hi.neg, im_lo := a.im_lo.neg } else a)
    (load_parts T.cb mem T.b (b_p + k * T.b_ks))

/-- The calls of `sum_exact_ordered`, lines 230-233. -/
noncomputable def renorm (M : ArithModel) (cx : Bool) (s : GridPairs) : GridPairs :=
  ⟨sum_exact_ordered M s.re.1 s.re.2, if cx then sum_exact_ordered M s.im.1 s.im.2 else s.im⟩

/-- The terms of the loop at line 191, group by group. -/
def renorm_groups (every first last : ℕ) : List (List ℕ) :=
  (List.range ((last - first + every - 1) / every)).map fun i =>
    List.range' (first + i * every) (min (first + i * every + every) last - (first + i * every))

/-- The groups are all terms in their order, and each group has 1 to `every` of them. -/
theorem renorm_groups.result {every : ℕ} (first last : ℕ) (pos : 0 < every) :
    (renorm_groups every first last).flatten = List.range' first (last - first) ∧
    ∀ g ∈ renorm_groups every first last, 1 ≤ g.length ∧ g.length ≤ every := by
  have dm := Nat.div_add_mod (last - first + every - 1) every
  have md := Nat.mod_lt (last - first + every - 1) pos
  have flat : ∀ j, ((List.range j).map fun i => List.range' (first + i * every)
      (min (first + i * every + every) last - (first + i * every))).flatten =
      List.range' first (min (j * every) (last - first)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [List.range_succ, List.map_append, List.flatten_append, ih, List.map_singleton, List.flatten_singleton,
        Nat.succ_mul]
      rcases le_or_gt (j * every) (last - first) with h | h
      · rw [min_eq_left h]
        have e : first + j * every = first + 1 * (j * every) := by omega
        conv_lhs => arg 2; arg 1; rw [e]
        rw [List.range'_append]
        congr 1
        omega
      · rw [min_eq_right h.le, show min (first + j * every + every) last - (first + j * every) = 0 by omega,
          List.range'_zero, List.append_nil, min_eq_right (by omega)]
  unfold renorm_groups
  generalize hc : (last - first + every - 1) / every = c at dm
  refine ⟨?_, fun g hg => ?_⟩
  · rw [flat, min_eq_right]
    rw [Nat.mul_comm]
    omega
  · rw [List.mem_map] at hg
    obtain ⟨i, hi, rfl⟩ := hg
    rw [List.mem_range] at hi
    have h1 : (i + 1) * every ≤ every * c := by
      rw [Nat.mul_comm every c]
      exact Nat.mul_le_mul_right every hi
    rw [Nat.succ_mul] at h1
    rw [List.length_range']
    omega

/-- One group of at most `RENORM` terms and the calls after it. -/
noncomputable def grid_group (M : ArithModel) (T : TileCall) (mem : Memory) (voted : ℕ → Prop) (a_p b_p : ℤ)
    (s : GridPairs) (group : List ℕ) : GridPairs :=
  renorm M T.cx (group.foldl (column_step M T mem voted a_p b_p) s)

/-- `run = shift`, `low = 0`, lines 173-174. -/
noncomputable def grid_start (shift : Float64Val) : GridPairs := ⟨(shift, float64Zero), (shift, float64Zero)⟩

/-- The loop of the second pass. -/
noncomputable def grid_pass (M : ArithModel) (T : TileCall) (mem : Memory) (voted : ℕ → Prop) (a_p b_p : ℤ)
    (shift : Float64Val) (groups : List (List ℕ)) : GridPairs :=
  groups.foldl (grid_group M T mem voted a_p b_p) (grid_start shift)

/-- The end of one sum, lines 237-251. -/
noncomputable def finish (M : ArithModel) (cx : Bool) (shift : Float64Val) (s : GridPairs) (rad : Float64Val) :
    ComplexBall :=
  let re := sum_exact M (M.sub_rn s.re.1 shift) s.re.2
  let im := if cx then sum_exact M (M.sub_rn s.im.1 shift) s.im.2 else (float64Zero, float64Zero)
  ⟨re.1, re.2, im.1, im.2, rad⟩

/-- Lines 135-251 for one thread and one entry: the ball of the sum over the terms `first ≤ k < last`. -/
noncomputable def part_ball (M : ArithModel) (T : TileCall) (mem : Memory) (voted : ℕ → Prop) (a_p b_p : ℤ)
    (first last : ℕ) : ComplexBall :=
  let sizes := size_pass M T mem a_p b_p (List.range' first (last - first))
  let c_n := grid_error_factor M T.ca T.cb (last - first)
  let uncapped := grid_exponent_uncapped sizes.1
  let sigma := grid_sigma uncapped
  let shift := M.mul_rn float64ThreeHalves sigma
  let rad := entry_radius M sizes.1 sizes.2 uncapped sigma c_n
  finish M T.cx shift
    (grid_pass M T mem voted a_p b_p shift (renorm_groups (renorm_every T.ca T.cb) first last)) rad

/-- The ball of thread `lane` of group `w` for its entry `(ti, tj)`, before the four parts are joined. -/
noncomputable def thread_ball (M : ArithModel) (T : TileCall) (f : Form) (bx bcol z : ℕ) (mem : Memory)
    (w lane ti tj : ℕ) : ComplexBall :=
  part_ball M T mem (vote T f mem z bcol) (a_at T z (row0 f bx w) ti) (b_at T z (col0 f bcol lane) tj)
    (k_begin f T.depth w) (k_end f T.depth w)

/-! ### The split form: shared memory and the joined ball, lines 253-282 -/

/-- The number of places of the shared array `partial`: three groups, `RT · CT` entries, five numbers, 32 threads. -/
def shared_size (f : Form) : ℕ := 3 * f.rt * f.ct * 5 * 32

/-- The place of number `fi` of entry `(ti, tj)` of thread `lane` of group `g + 1`. -/
def shared_place (f : Form) (g ti tj fi lane : ℕ) : ℕ := (((g * f.rt + ti) * f.ct + tj) * 5 + fi) * 32 + lane

/-- The five numbers of a ball in the order of lines 261-265. -/
def word_of (x : ComplexBall) : ℕ → Float64Val
  | 0 => x.hi
  | 1 => x.lo
  | 2 => x.ihi
  | 3 => x.ilo
  | _ => x.rad

/-- What thread `τ` writes: only groups 1 to 3 write. -/
def share_write (f : Form) (part : ℕ → ℕ → ℕ → ℕ → ComplexBall) (ti tj fi : ℕ) (τ : Fin 128) :
    Option (ℕ × Float64Val) :=
  if 0 < τ.val / 32 then some (shared_place f (τ.val / 32 - 1) ti tj fi (τ.val % 32),
    word_of (part (τ.val / 32) (τ.val % 32) ti tj) fi) else none

/-- The writes of one thread, one after the other. -/
def share_steps (f : Form) : List (ℕ × ℕ × ℕ) :=
  (List.range f.rt).flatMap fun ti => (List.range f.ct).flatMap fun tj => (List.range 5).map fun fi => (ti, tj, fi)

/-- The shared memory after the barrier. Before the writes it holds anything. `part w lane ti tj` is the ball of
thread `lane` of group `w`. -/
noncomputable def share (f : Form) (part : ℕ → ℕ → ℕ → ℕ → ComplexBall) :
    Prog (Fin (shared_size f) → Float64Val) := do
  let start ← Prog.any fun _ => True
  (share_steps f).foldlM (fun old s => write_shared old (share_write f part s.1 s.2.1 s.2.2)) start

/-- Lines 276-277: the ball of group `g + 1`. -/
noncomputable def read_partial (f : Form) (array : Fin (shared_size f) → Float64Val) (g ti tj lane : ℕ) :
    Prog ComplexBall := do
  let hi ← read_shared array (shared_place f g ti tj 0 lane)
  let lo ← read_shared array (shared_place f g ti tj 1 lane)
  let ihi ← read_shared array (shared_place f g ti tj 2 lane)
  let ilo ← read_shared array (shared_place f g ti tj 3 lane)
  let rad ← read_shared array (shared_place f g ti tj 4 lane)
  pure ⟨hi, lo, ihi, ilo, rad⟩

/-- Lines 278-280: a ball with `mag = 0` and radius 0 is left out. `ball_add` of two complex balls, also for a real
product. -/
noncomputable def merge_step (M : ArithModel) (v y : ComplexBall) : ComplexBall :=
  if mag_C M y = float64Zero ∧ y.rad = float64Zero then v else ball_add_CC M v y

/-- The loop of lines 271-281 for one entry. -/
noncomputable def merge (M : ArithModel) (f : Form) (array : Fin (shared_size f) → Float64Val) (ti tj lane : ℕ)
    (v : ComplexBall) : Prog ComplexBall :=
  (List.range 3).foldlM (fun v g => do
    let y ← read_partial f array g ti tj lane
    pure (merge_step M v y)) v

/-! ### Storing, lines 178-188 and 284-309 -/

/-- The words of one ball without its radius, lines 295-303. -/
noncomputable def store_words (cplx : Bool) (O : OutArray) (p : ℤ) (x : ComplexBall) : Writes :=
  if cplx then [(O.hi + 2 * p, x.hi), (O.hi + (2 * p + 1), x.ihi), (O.lo + 2 * p, x.lo), (O.lo + (2 * p + 1), x.ilo)]
  else [(O.hi + p, x.hi), (O.lo + p, x.lo)]

/-- The place `(z M + i) N + j` of an entry, line 292. -/
def TileCall.place (T : TileCall) (z i j : ℕ) : ℤ := (((z * T.nrow + i) * T.ncol + j : ℕ) : ℤ)

/-- The entries of the groups `groups` of one block that lie inside the matrix, with their places and balls. -/
noncomputable def block_items (T : TileCall) (f : Form) (bx bcol z : ℕ) (groups : List ℕ)
    (ball : ℕ → ℕ → ℕ → ℕ → ComplexBall) : List (ℤ × ComplexBall) :=
  groups.flatMap fun w => (List.range 32).flatMap fun lane => (List.range f.rt).flatMap fun ti =>
    (List.range f.ct).flatMap fun tj =>
      if row0 f bx w + ti < T.nrow ∧ col0 f bcol lane + 32 * tj < T.ncol then
        [(T.place z (row0 f bx w + ti) (col0 f bcol lane + 32 * tj), ball w lane ti tj)] else []

/-- With `RADIUS_FIRST` the radii of `early` (the balls of the first pass) are stored at lines 178-188 and the words
of `final` at the end; without it the balls `final` are stored whole at the end. -/
noncomputable def block_writes (cx radius_first : Bool) (O : OutArray) (early final : List (ℤ × ComplexBall)) :
    Writes :=
  if radius_first then
    early.map (fun e => (O.rad + e.1, e.2.rad)) ++ final.flatMap (fun e => store_words cx O e.1 e.2)
  else final.flatMap fun e => storeAs cx O e.1 e.2

/-- Without `RADIUS_FIRST` the balls are stored whole. -/
lemma block_writes_split (cx : Bool) (O : OutArray) (early final : List (ℤ × ComplexBall)) :
    block_writes cx split_form.radius_first O early final = final.flatMap fun e => storeAs cx O e.1 e.2 := rfl

/-- The balls of the block, seen as a function of the numbers of thread and entry. -/
noncomputable def joined {f : Form} (v : Fin 32 × Fin f.rt × Fin f.ct → ComplexBall) (lane ti tj : ℕ) :
    ComplexBall :=
  if h : lane < 32 ∧ ti < f.rt ∧ tj < f.ct then v (⟨lane, h.1⟩, ⟨ti, h.2.1⟩, ⟨tj, h.2.2⟩)
  else ⟨float64Zero, float64Zero, float64Zero, float64Zero, float64Zero⟩

/-- `tile_product`, lines 99-310: what the 128 threads of the block `(bx, bcol, z)` write. -/
noncomputable def tile_product (M : ArithModel) (T : TileCall) (f : Form) (bx bcol z : ℕ) (mem : Memory) :
    Prog Writes :=
  let x := thread_ball M T f bx bcol z mem
  if f.split_k then
    if T.nrow ≤ bx * f.rt then pure []
    else do
      let array ← share f x
      let v ← Prog.each fun t : Fin 32 × Fin f.rt × Fin f.ct =>
        merge M f array t.2.1 t.2.2 t.1 (x 0 t.1 t.2.1 t.2.2)
      pure (block_writes T.cx f.radius_first T.out (block_items T f bx bcol z (List.range 4) x)
        (block_items T f bx bcol z [0] fun _ lane ti tj => joined v lane ti tj))
  else
    pure (block_writes T.cx f.radius_first T.out (block_items T f bx bcol z (List.range 4) x)
      (block_items T f bx bcol z (List.range 4) x))

theorem exists_share (f : Form) (part : ℕ → ℕ → ℕ → ℕ → ComplexBall) : ∃ r, r ∈ share f part :=
  Prog.exists_bind ⟨fun _ => float64Zero, trivial⟩ fun _ _ =>
    exists_foldlM (fun _ _ => exists_write_shared _ _) _ _

theorem exists_read_partial (f : Form) (array : Fin (shared_size f) → Float64Val) (g ti tj lane : ℕ) :
    ∃ r, r ∈ read_partial f array g ti tj lane := by
  have : Nonempty Float64Val := ⟨float64Zero⟩
  exact Prog.exists_bind (exists_read_shared _ _) fun _ _ => Prog.exists_bind (exists_read_shared _ _) fun _ _ =>
    Prog.exists_bind (exists_read_shared _ _) fun _ _ => Prog.exists_bind (exists_read_shared _ _) fun _ _ =>
    Prog.exists_bind (exists_read_shared _ _) fun _ _ => Prog.exists_pure _

theorem exists_merge (M : ArithModel) (f : Form) (array : Fin (shared_size f) → Float64Val) (ti tj lane : ℕ)
    (v : ComplexBall) : ∃ r, r ∈ merge M f array ti tj lane v :=
  exists_foldlM (fun _ _ => Prog.exists_bind (exists_read_partial _ _ _ _ _ _) fun _ _ => Prog.exists_pure _) _ _

theorem exists_tile_product (M : ArithModel) (T : TileCall) (f : Form) (bx bcol z : ℕ) (mem : Memory) :
    ∃ writes, writes ∈ tile_product M T f bx bcol z mem := by
  unfold tile_product
  dsimp only
  split_ifs
  · exact Prog.exists_pure _
  · exact Prog.exists_bind (exists_share _ _) fun _ _ =>
      Prog.exists_bind (Prog.exists_each fun _ => exists_merge _ _ _ _ _ _ _) fun _ _ => Prog.exists_pure _
  · exact Prog.exists_pure _

/-! ### What a sum must satisfy -/

/-- The ball `(0, 0, 0)`. -/
def zero_ball : ComplexBall := ⟨float64Zero, float64Zero, float64Zero, float64Zero, float64Zero⟩

/-- All five numbers are finite. -/
def FinBall (a : ComplexBall) : Prop := a.hi.IsFin ∧ a.lo.IsFin ∧ a.ihi.IsFin ∧ a.ilo.IsFin ∧ a.rad.IsFin

/-- Conclusions 1 to 5 of the page for one ball `x` of the sum of `term k`, `first ≤ k < last`, whose factors are
stored as the balls `la k` and `lb k`. `bound` bounds the high words. -/
structure Result (cx : Bool) (la lb : ℕ → ComplexBall) (term : ℕ → ℂ) (first last : ℕ) (bound : ℝ)
    (x : ComplexBall) : Prop where
  /-- 1. The radius is in P. -/
  rad_sign : NonNegOrInf x.rad
  /-- 2. The ball encloses the sum. -/
  encloses : EnclosesC x (∑ k ∈ Finset.Ico first last, term k)
  /-- For a real result the imaginary words are 0. -/
  real_words : cx = false → x.ihi = float64Zero ∧ x.ilo = float64Zero
  /-- 3. A finite radius: finite words, small low words, bounded high words. -/
  words : x.rad.IsFin → x.hi.IsFin ∧ x.ihi.IsFin ∧ Normal x.hi x.lo ∧ Normal x.ihi x.ilo ∧
    |x.hi.val| < bound ∧ |x.ihi.val| < bound
  /-- 4. A finite radius: all factors are finite, also next to an exact 0. -/
  factors : x.rad.IsFin → ∀ k ∈ Finset.Ico first last, FinBall (la k) ∧ FinBall (lb k)
  /-- 5. A radius 0: each term has a factor that is exactly 0, and the result is `(0, 0, 0)`. -/
  zero : x.rad = float64Zero → x = zero_ball ∧ ∀ k ∈ Finset.Ico first last, la k = zero_ball ∨ lb k = zero_ball

/-- The bound of the high words of one of the four parts (step 6 of the page). -/
noncomputable def part_bound : ℝ := 51 / 100 * 2 ^ (1017 : ℤ)
/-- The bound of conclusion 3. -/
noncomputable def whole_bound : ℝ := 2 ^ (1019 : ℤ)

lemma part_bound_le : part_bound ≤ whole_bound := by
  unfold part_bound whole_bound
  rw [show (1019 : ℤ) = 1017 + 2 by norm_num, zpow_add₀ (two_ne_zero' ℝ),
    show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num]
  have pos : (0 : ℝ) < 2 ^ (1017 : ℤ) := zpow_pos two_pos _
  generalize (2 : ℝ) ^ (1017 : ℤ) = x at pos ⊢
  linarith

lemma Result.mono {cx la lb term first last x} {b b' : ℝ} (h : Result cx la lb term first last b x) (le : b ≤ b') :
    Result cx la lb term first last b' x :=
  { h with
    words := fun f => by
      obtain ⟨w1, w2, w3, w4, w5, w6⟩ := h.words f
      exact ⟨w1, w2, w3, w4, lt_of_lt_of_le w5 le, lt_of_lt_of_le w6 le⟩ }

/-- The stored matrix `A` holds at place `i` a ball that encloses `z` in the weaker sense (item 4 of the page), and `z`
is real for a real matrix. -/
def StoredLow (cplx : Bool) (m : Memory) (A : BallArray) (i : ℤ) (z : ℂ) : Prop :=
  EnclosesLow (load_as_complex cplx m A i) z ∧ (cplx = false → z.im = 0)

lemma StoredLow.of_stored {cplx : Bool} {m : Memory} {A : BallArray} {i : ℤ} {z : ℂ} (h : Stored cplx m A i z) :
    StoredLow cplx m A i z := by
  refine ⟨enclosesLow_of_encloses ((load_as_complex.contract cplx m A i).2 z h), fun c => ?_⟩
  subst c
  exact h.2

/-- The ball of the left factor of term `k`, the right one, and the exact term. -/
noncomputable def loadA (T : TileCall) (mem : Memory) (a_p : ℤ) (k : ℕ) : ComplexBall :=
  load_as_complex T.ca mem T.a (a_p + k * T.a_ks)
noncomputable def loadB (T : TileCall) (mem : Memory) (b_p : ℤ) (k : ℕ) : ComplexBall :=
  load_as_complex T.cb mem T.b (b_p + k * T.b_ks)
noncomputable def exact_term (T : TileCall) (X Y : ℕ → ℂ) (k : ℕ) : ℂ :=
  (if T.ca && T.conj_a then (starRingEnd ℂ) (X k) else X k) * Y k

/-- At every call of `sum_exact_ordered` (lines 230 and 232) that a thread makes for one sum, both numbers are finite
and the second one is not larger than the first. `group` runs through the groups of `RENORM` terms; `s` are the pairs
`(S, G)` just before the calls that follow this group. -/
def OrderedCalls (M : ArithModel) (T : TileCall) (mem : Memory) (voted : ℕ → Prop) (a_p b_p : ℤ) (first last : ℕ) :
    Prop :=
  ∀ (before : List (List ℕ)) (group : List ℕ) (after : List (List ℕ)),
    renorm_groups (renorm_every T.ca T.cb) first last = before ++ group :: after →
    let shift := M.mul_rn float64ThreeHalves (grid_sigma (grid_exponent_uncapped
      (size_pass M T mem a_p b_p (List.range' first (last - first))).1))
    let s := group.foldl (column_step M T mem voted a_p b_p) (grid_pass M T mem voted a_p b_p shift before)
    (s.re.1.IsFin ∧ s.re.2.IsFin ∧ |s.re.2.val| ≤ |s.re.1.val|) ∧
    (T.cx = true → s.im.1.IsFin ∧ s.im.2.IsFin ∧ |s.im.2.val| ≤ |s.im.1.val|)

namespace OneSum

/-! ### The second pass as a list of calls of `grid_fma` -/

private abbrev Quad := Float64Val × Float64Val × Float64Val × Float64Val

private def zeroQuad : Quad := (float64Zero, float64Zero, float64Zero, float64Zero)

private noncomputable def gridRun (M : ArithModel) (l : List Quad) (sg : Float64Val × Float64Val) :
    Float64Val × Float64Val :=
  l.foldl (fun sg q => gridFma M sg.1 sg.2 q.1 q.2.1 q.2.2.1 q.2.2.2) sg

private noncomputable def gridGroups (M : ArithModel) (gs : List (List Quad)) (sg : Float64Val × Float64Val) :
    Float64Val × Float64Val :=
  gs.foldl (fun sg grp => sumExactOrdered M (gridRun M grp sg).1 (gridRun M grp sg).2) sg

private def Fin2 (p : Float64Val × Float64Val) : Prop := p.1.IsFin ∧ p.2.IsFin

private lemma gridRun_append (M : ArithModel) (l l' : List Quad) (sg) :
    gridRun M (l ++ l') sg = gridRun M l' (gridRun M l sg) := List.foldl_append ..

private lemma gridGroups_append (M : ArithModel) (l l' : List (List Quad)) (sg) :
    gridGroups M (l ++ l') sg = gridGroups M l' (gridGroups M l sg) := List.foldl_append ..

private lemma fin2_gridRun (M : ArithModel) : ∀ (l : List Quad) (sg), Fin2 (gridRun M l sg) → Fin2 sg
  | [], _, h => h
  | q :: l, sg, h => by
    have h' := fin2_gridRun M l (gridFma M sg.1 sg.2 q.1 q.2.1 q.2.2.1 q.2.2.2) h
    exact ⟨(fma_rn_isFin_args M h'.1).2.2, (add_rn_isFin_args M h'.2).1⟩

private lemma fin2_ordered (M : ArithModel) {a b : Float64Val} (h : Fin2 (sumExactOrdered M a b)) : a.IsFin ∧ b.IsFin := by
  rw [← sum_exact_ordered_eq_old] at h
  have := (sum_exact_ordered.contract M (Prod.mk.eta (p := sum_exact_ordered M a b)).symm).2.1 h.2
  exact ⟨this.1, this.2.1⟩

private lemma fin2_gridGroups (M : ArithModel) : ∀ (l : List (List Quad)) (sg), Fin2 (gridGroups M l sg) → Fin2 sg
  | [], _, h => h
  | g :: l, sg, h => by
    have h' := fin2_gridGroups M l (sumExactOrdered M (gridRun M g sg).1 (gridRun M g sg).2) h
    exact fin2_gridRun M g sg (fin2_ordered M h')

private lemma gridRun_zeros (M : ArithModel) {sg : Float64Val × Float64Val} (h : Fin2 sg) :
    ∀ n, gridRun M (List.replicate n zeroQuad) sg = sg
  | 0 => rfl
  | n + 1 => by
    have z : (float64Zero).IsFin := trivial
    have e : gridFma M sg.1 sg.2 float64Zero float64Zero float64Zero float64Zero = sg :=
      grid_fma.result M h.1 h.2 z z
    have : gridRun M (List.replicate (n + 1) zeroQuad) sg = gridRun M (List.replicate n zeroQuad)
        (gridFma M sg.1 sg.2 float64Zero float64Zero float64Zero float64Zero) := rfl
    rw [this, e, gridRun_zeros M h n]

private lemma run_project (M : ArithModel) (π : GridPairs → Float64Val × Float64Val) (step : GridPairs → ℕ → GridPairs)
    (calls : ℕ → List Quad) : ∀ (g : List ℕ) (s : GridPairs),
    (∀ s, ∀ k ∈ g, Fin2 (π s) → π (step s k) = gridRun M (calls k) (π s)) →
    Fin2 (gridRun M (g.flatMap calls) (π s)) → π (g.foldl step s) = gridRun M (g.flatMap calls) (π s)
  | [], _, _, _ => rfl
  | k :: g, s, hstep, fin => by
    rw [List.flatMap_cons, gridRun_append] at fin ⊢
    have fs : Fin2 (π s) := fin2_gridRun M _ _ (fin2_gridRun M _ _ fin)
    have e := hstep s k (List.mem_cons_self ..) fs
    rw [← e] at fin ⊢
    rw [List.foldl_cons]
    exact run_project M π step calls g (step s k) (fun s k hk => hstep s k (List.mem_cons_of_mem _ hk)) fin

private lemma groups_project (M : ArithModel) (π : GridPairs → Float64Val × Float64Val)
    (step : GridPairs → ℕ → GridPairs) (ren : GridPairs → GridPairs) (calls : ℕ → List Quad)
    (hren : ∀ s, π (ren s) = sumExactOrdered M (π s).1 (π s).2) : ∀ (G : List (List ℕ)) (s : GridPairs),
    (∀ s, ∀ k ∈ G.flatten, Fin2 (π s) → π (step s k) = gridRun M (calls k) (π s)) →
    Fin2 (gridGroups M (G.map fun g => g.flatMap calls) (π s)) →
    π (G.foldl (fun s g => ren (g.foldl step s)) s) = gridGroups M (G.map fun g => g.flatMap calls) (π s)
  | [], _, _, _ => rfl
  | g :: G, s, hstep, fin => by
    have f1 := fin2_gridGroups M _ _
      (show Fin2 (gridGroups M (G.map fun g => g.flatMap calls) (sumExactOrdered M
        (gridRun M (g.flatMap calls) (π s)).1 (gridRun M (g.flatMap calls) (π s)).2)) from fin)
    have f2 : Fin2 (gridRun M (g.flatMap calls) (π s)) := fin2_ordered M f1
    have e := run_project M π step calls g s
      (fun s k hk => hstep s k (by rw [List.flatten_cons]; exact List.mem_append_left _ hk)) f2
    have e' : π (ren (g.foldl step s)) = sumExactOrdered M
        (gridRun M (g.flatMap calls) (π s)).1 (gridRun M (g.flatMap calls) (π s)).2 := by rw [hren, e]
    have fin' : Fin2 (gridGroups M (G.map fun g => g.flatMap calls) (π (ren (g.foldl step s)))) := by
      rw [e']; exact fin
    rw [List.foldl_cons, groups_project M π step ren calls hren G _
      (fun s k hk => hstep s k (by rw [List.flatten_cons]; exact List.mem_append_right _ hk)) fin', e']
    rfl

private lemma flatten_calls (calls : ℕ → List Quad) : ∀ G : List (List ℕ),
    (G.map fun g => g.flatMap calls).flatten = G.flatten.flatMap calls
  | [] => rfl
  | g :: G => by
    rw [List.map_cons, List.flatten_cons, List.flatten_cons, List.flatMap_append, flatten_calls calls G]

private lemma length_flatMap_const (calls : ℕ → List Quad) (f : ℕ) : ∀ (l : List ℕ), (∀ k ∈ l, (calls k).length = f) →
    (l.flatMap calls).length = l.length * f
  | [], _ => by simp
  | k :: l, h => by
    rw [List.flatMap_cons, List.length_append, h k (List.mem_cons_self ..),
      length_flatMap_const calls f l (fun k hk => h k (List.mem_cons_of_mem _ hk)), List.length_cons]
    ring

private lemma sum_flatMap (calls : ℕ → List Quad) (v : Quad → ℝ) : ∀ l : List ℕ,
    ((l.flatMap calls).map v).sum = (l.map fun k => ((calls k).map v).sum).sum
  | [] => rfl
  | k :: l => by
    rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, sum_flatMap calls v l]

private lemma sum_range'_Ico (h : ℕ → ℝ) (first last : ℕ) :
    ((List.range' first (last - first)).map h).sum = ∑ k ∈ Finset.Ico first last, h k := by
  rw [← List.sum_toFinset h (List.nodup_range' ..)]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext k
  rw [List.mem_toFinset, List.mem_range'_1, Finset.mem_Ico]
  omega

/-- The sum on the grid, for one part of the result: the words that come out, and the order of the two numbers at
every call of `sum_exact_ordered`. `π` is the part, `calls k` are the pairs of pairs that term `k` adds to it. -/
private lemma grid_part (M : ArithModel) (π : GridPairs → Float64Val × Float64Val) (step : GridPairs → ℕ → GridPairs)
    (ren : GridPairs → GridPairs) (calls : ℕ → List Quad) (G : List (List ℕ)) (start : GridPairs)
    (every f N : ℕ) (Mv : ℝ) (hMv : IsFloat64 Mv) (Mv0 : 0 ≤ Mv) (unc2040 : gridExpUncapped Mv ≤ 2040)
    (Msmall : 2 * Mv < 2 ^ (gridExpUncapped Mv - 1023))
    (shift : Float64Val) (hshift : shift = M.mul_rn float64ThreeHalves (grid_sigma (gridExpUncapped Mv)))
    (hstart : π start = (shift, float64Zero))
    (hren : ∀ s, π (ren s) = sumExactOrdered M (π s).1 (π s).2)
    (hstep : ∀ s, ∀ k ∈ G.flatten, Fin2 (π s) → π (step s k) = gridRun M (calls k) (π s))
    (hN : N < 2 ^ 20) (hf : f = 1 ∨ f = 2) (flat : G.flatten.length = N)
    (lens : ∀ g ∈ G, 1 ≤ g.length ∧ g.length ≤ every) (every8 : every * f ≤ 8)
    (clen : ∀ k ∈ G.flatten, (calls k).length = f)
    (words : ∀ q ∈ G.flatten.flatMap calls, ∃ ahv hah alv hal bhv hbh blv hbl,
      q = (.finite ahv hah, .finite alv hal, .finite bhv hbh, .finite blv hbl) ∧
      |alv| ≤ 2 * u * |ahv| ∧ |blv| ≤ 2 * u * |bhv|)
    (bound : ((G.flatten.flatMap calls).map fun q => |q.1.val * q.2.2.1.val|).sum ≤ Mv) :
    let s := π (G.foldl (fun s g => ren (g.foldl step s)) start)
    let w := sum_exact M (M.sub_rn s.1 shift) s.2
    (w.1.IsFin ∧ w.2.IsFin ∧ |w.2.val| ≤ u * |w.1.val| ∧
      |w.1.val + w.2.val - ((G.flatten.flatMap calls).map fun q =>
          (q.1.val + q.2.1.val) * (q.2.2.1.val + q.2.2.2.val)).sum| ≤
        32 * ((N * f : ℕ) : ℝ) * u ^ 2 * 2 ^ (gridExpUncapped Mv - 1023) + 2 * ((N * f : ℕ) : ℝ) * etaMin ∧
      (Mv = 0 → w.1.val = 0 ∧ w.2.val = 0)) ∧
    ∀ before group after, G = before ++ group :: after →
      let st := π (group.foldl step (before.foldl (fun s g => ren (g.foldl step s)) start))
      st.1.IsFin ∧ st.2.IsFin ∧ |st.2.val| ≤ |st.1.val| := by
  intro s w
  set unc := gridExpUncapped Mv with hunc
  have unc173 : 173 ≤ unc := le_max_right _ _
  set C : List ℕ → List Quad := fun g => g.flatMap calls with hC
  have clist : (G.map C).flatten = G.flatten.flatMap calls := flatten_calls calls G
  have total : (G.flatten.flatMap calls).length = N * f := by
    rw [length_flatMap_const calls f _ clen, flat]
  have glen : ∀ g ∈ G, (C g).length = g.length * f := fun g hg =>
    length_flatMap_const calls f g fun k hk => clen k (List.mem_flatten.2 ⟨g, hg, hk⟩)
  have grp : ∀ grp ∈ G.map C, 1 ≤ grp.length ∧ grp.length ≤ 8 := by
    intro c hc
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hc
    obtain ⟨l1, l2⟩ := lens g hg
    rw [glen g hg]
    have f1 : 1 ≤ f := by omega
    exact ⟨Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)),
      le_trans (Nat.mul_le_mul_right f l2) every8⟩
  have old := rnd_25 M N f Mv hMv (G.map C) hN hf Mv0 unc2040 (by rw [clist]; exact total) grp
    (by rw [clist]; exact words) (by rw [clist]; exact bound)
  dsimp only at old
  set sg : ℝ := (2 : ℝ) ^ (unc - 1023) with hsg
  have sg_pos : 0 < sg := zpow_pos two_pos _
  -- the shift
  have k1 : -850 ≤ unc - 1023 := by omega
  have k2 : unc - 1023 ≤ 1017 := by omega
  have fsh : IsFloat64 ((3 : ℝ) / 2 * sg) := by
    have h2 : (2 : ℝ) ^ (unc - 1023) = 2 * 2 ^ (unc - 1024) := by
      rw [← zpow_one_add₀ (two_ne_zero' ℝ)]; congr 1; ring
    have e : (3 : ℝ) / 2 * sg = ((3 : ℤ) : ℝ) * 2 ^ (unc - 1024) := by
      rw [hsg, h2]; push_cast; ring
    rw [e]
    refine ⟨isFloat64Unbounded_dyadic (m := 3) (e := unc - 1024) (by norm_num) (by omega), ?_⟩
    refine le_omegaMax_of_le_two_zpow ?_
    have h4 : (4 : ℝ) * 2 ^ (unc - 1024) = 2 ^ (unc - 1022) := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num, ← zpow_add₀ (two_ne_zero' ℝ)]; congr 1; ring
    have p : (0 : ℝ) < 2 ^ (unc - 1024) := zpow_pos two_pos _
    rw [abs_of_nonneg (by positivity)]
    have le : (2 : ℝ) ^ (unc - 1022) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ one_le_two (by omega)
    refine le_trans ?_ le
    push_cast
    linarith
  have shv : shift = .finite (3 / 2 * sg) fsh := by
    have gs : grid_sigma unc = .finite sg (isFloat64_zpow (by omega) (by omega)) := by
      have m : min unc 2040 = unc := min_eq_left unc2040
      rw [grid_sigma, dif_pos (by rw [m]; omega)]
      refine eq_of_isFin_val trivial trivial ?_
      show (2 : ℝ) ^ (min unc 2040 - 1023) = sg
      rw [m]
    have t : float64ThreeHalves.IsFin := trivial
    have w : (Float64Val.finite sg (isFloat64_zpow (by omega) (by omega))).IsFin := trivial
    rw [hshift, gs, mul_rn_finite M t w]
    exact roundRNVal_eq_self M fsh
  have shold : M.mul_rn float64ThreeHalves (.finite sg (RoundingProductsAux.isFloat64_gridSigma unc
      ⟨unc173, unc2040⟩)) = shift := by
    have t : float64ThreeHalves.IsFin := trivial
    have w : (Float64Val.finite sg (RoundingProductsAux.isFloat64_gridSigma unc ⟨unc173, unc2040⟩)).IsFin := trivial
    rw [shv, mul_rn_finite M t w]
    exact roundRNVal_eq_self M fsh
  rw [shold] at old
  have run_eq : twoPassRun M shift (G.map C) =
      sumExact M (M.sub_rn (gridGroups M (G.map C) (shift, float64Zero)).1 shift)
        (gridGroups M (G.map C) (shift, float64Zero)).2 := rfl
  obtain ⟨hv, hhv, lv, hlv, eh, el, low, err, zero⟩ := old
  rw [run_eq] at eh el
  -- everything on the way is finite
  have fin : Fin2 (gridGroups M (G.map C) (shift, float64Zero)) := by
    set p := gridGroups M (G.map C) (shift, float64Zero) with hp
    have out := (Prod.mk.eta (p := sum_exact M (M.sub_rn p.1 shift) p.2)).symm
    have c := sum_exact.contract M out
    rw [sum_exact_eq_old] at c
    have f1 : (sumExact M (M.sub_rn p.1 shift) p.2).1.IsFin := by rw [eh]; trivial
    obtain ⟨a, b, -⟩ := c.2.1 f1
    exact ⟨(sub_rn_isFin_args M a).1, b⟩
  have proj : π (G.foldl (fun s g => ren (g.foldl step s)) start) = gridGroups M (G.map C) (shift, float64Zero) := by
    have := groups_project M π step ren calls hren G start hstep (by rw [hstart]; exact fin)
    rw [hstart] at this
    exact this
  have w_eq : w = sumExact M (M.sub_rn (gridGroups M (G.map C) (shift, float64Zero)).1 shift)
      (gridGroups M (G.map C) (shift, float64Zero)).2 := by
    show sum_exact M (M.sub_rn s.1 shift) s.2 = _
    rw [sum_exact_eq_old]
    show sumExact M (M.sub_rn (π _).1 shift) (π _).2 = _
    rw [proj]
  refine ⟨?_, ?_⟩
  · rw [w_eq, eh, el]
    rw [clist, total] at err
    exact ⟨trivial, trivial, low, err, zero⟩
  intro before group after split st
  have gmem : group ∈ G := by rw [split]; simp
  have split' : G.map C = (before.map C ++ [C group]) ++ after.map C := by
    rw [split]; simp
  set start2 : Float64Val × Float64Val := (shift, float64Zero) with hstart2
  set p := gridGroups M (before.map C) start2 with hp
  have fin1 : Fin2 (gridGroups M (before.map C ++ [C group]) start2) := by
    rw [split', gridGroups_append] at fin
    exact fin2_gridGroups M _ _ fin
  rw [gridGroups_append] at fin1
  have fin2 : Fin2 (gridRun M (C group) p) := fin2_ordered M fin1
  have fin3 : Fin2 p := fin2_gridRun M _ _ fin2
  have flatG : G.flatten = before.flatten ++ group ++ after.flatten := by rw [split]; simp
  have pb : π (before.foldl (fun s g => ren (g.foldl step s)) start) = p := by
    have := groups_project M π step ren calls hren before start
      (fun s k hk => hstep s k (by rw [flatG]; simp [hk])) (by rw [hstart]; exact fin3)
    rw [hstart] at this
    exact this
  have ps : st = gridRun M (C group) p := by
    have := run_project M π step calls group (before.foldl (fun s g => ren (g.foldl step s)) start)
      (fun s k hk => hstep s k (by rw [flatG]; simp [hk])) (by rw [pb]; exact fin2)
    rw [pb] at this
    exact this
  refine ⟨ps ▸ fin2.1, ps ▸ fin2.2, ?_⟩
  -- the sizes of the two numbers: the supporting lemmas of the grid
  have qsum_nn : ∀ l : List Quad, 0 ≤ (l.map fun q => |q.1.val * q.2.2.1.val|).sum := fun l =>
    List.sum_nonneg fun r hr => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hr
      exact abs_nonneg _
  have psum_le : ∀ l : List Quad, |(l.map fun q => q.1.val * q.2.2.1.val).sum| ≤
      (l.map fun q => |q.1.val * q.2.2.1.val|).sum := by
    intro l
    induction l with
    | nil => simp
    | cons q l ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (abs_add_le _ _).trans (add_le_add le_rfl ih)
  have all : G.flatten.flatMap calls = (before.map C).flatten ++ C group ++ (after.map C).flatten := by
    rw [flatten_calls, flatten_calls, flatG, List.flatMap_append, List.flatMap_append]
  set Bq := (before.map C).flatten with hBq
  have boundB : (Bq.map fun q => |q.1.val * q.2.2.1.val|).sum + ((C group).map fun q => |q.1.val * q.2.2.1.val|).sum
      ≤ Mv := by
    have := bound
    rw [all, List.map_append, List.map_append, List.sum_append, List.sum_append] at this
    have := qsum_nn (after.map C).flatten
    linarith
  have countB : Bq.length + (C group).length ≤ N * f := by
    rw [← total, all, List.length_append, List.length_append]
    exact Nat.le_add_right _ _
  have N21 : N * f < 2 ^ 21 := by
    rcases hf with rfl | rfl <;> omega
  have wordsB : ∀ q ∈ Bq ++ C group, ∃ ahv hah alv hal bhv hbh blv hbl,
      q = (.finite ahv hah, .finite alv hal, .finite bhv hbh, .finite blv hbl) ∧
      |alv| ≤ 2 * u * |ahv| ∧ |blv| ≤ 2 * u * |bhv| := fun q hq =>
    words q (by rw [all]; exact List.mem_append_left _ hq)
  have Mlt : Mv < sg / 2 := by linarith
  have shm : ∃ m : ℤ, (3 : ℝ) / 2 * sg = (m : ℝ) * (u * sg) := by
    refine ⟨3 * 2 ^ 52, ?_⟩
    have : u * 2 ^ 52 = 1 / 2 := by unfold u; norm_num
    push_cast
    linear_combination (-3 * sg) * this
  have nnB := qsum_nn Bq
  have h0 := groups_ind M (unc - 1023) k1 k2 Mv Mlt (before.map C) 0
    (by rw [← hBq]; omega) (3 / 2 * sg) fsh 0 isFloat64_zero 0 0 0 le_rfl (by simp) shm
    (by rw [← hsg]; simp) (by rw [← hsg, abs_zero]; exact mul_nonneg (mul_nonneg two_pos.le u_nonneg) sg_pos.le)
    (by rw [← hsg]; simp) (fun g hg => grp g (by rw [split']; simp [hg]))
    (fun q hq => wordsB q (List.mem_append_left _ hq))
    (by rw [zero_add, ← hBq]; linarith [qsum_nn (C group)])
  rw [← hsg, ← hBq] at h0
  dsimp only at h0
  obtain ⟨sv, hsv, gv, hgv, e0, m0, s0, g0, r0⟩ := h0
  have e0' : p = (.finite sv hsv, .finite gv hgv) := by
    rw [hp, hstart2, shv]
    exact e0
  simp only [zero_add] at s0 r0
  have h1 := group_fold_ind M (unc - 1023) k1 k2 Bq.length Mv Mlt
    (2617 / 100 * (Bq.length : ℝ) * u ^ 2 * sg +
      1001 / 100 * u ^ 2 * (Bq.map fun q => |q.1.val * q.2.2.1.val|).sum + 2 * (Bq.length : ℝ) * etaMin)
    (Bq.map fun q => |q.1.val * q.2.2.1.val|).sum nnB (C group) 0 (by omega)
    (by rw [zero_add]; exact (grp (C group) (List.mem_map_of_mem gmem)).2) sv hsv gv hgv
    (Bq.map fun q => q.1.val * q.2.2.1.val).sum
    (Bq.map fun q => (q.1.val + q.2.1.val) * (q.2.2.1.val + q.2.2.2.val)).sum 0 le_rfl
    (by rw [add_zero]; exact psum_le Bq) (by rw [← hsg]; exact m0)
    (by rw [← hsg]; simpa using s0) (by rw [← hsg]; simpa using g0)
    (by rw [← hsg]; simpa using r0) (fun q hq => wordsB q (List.mem_append_right _ hq))
    (by rw [add_zero]; exact boundB)
  rw [← hsg] at h1
  dsimp only at h1
  obtain ⟨sv', hsv', gv', hgv', e1, -, s1, g1, -⟩ := h1
  have e1' : gridRun M (C group) p = (.finite sv' hsv', .finite gv' hgv') := by
    rw [e0']
    exact e1
  rw [ps, e1']
  show |gv'| ≤ |sv'|
  simp only [zero_add] at s1 g1
  have len8 : ((C group).length : ℝ) ≤ 8 := by exact_mod_cast (grp (C group) (List.mem_map_of_mem gmem)).2
  have cnt : (Bq.length : ℝ) ≤ 2 ^ 21 := by exact_mod_cast (show Bq.length ≤ 2 ^ 21 by omega)
  have usg : 0 ≤ u * sg := mul_nonneg u_nonneg sg_pos.le
  have tiny : u * (2 : ℝ) ^ 30 ≤ 1 := by unfold u; norm_num
  have usg30 : u * sg * 2 ^ 30 ≤ sg := by
    have := mul_le_mul_of_nonneg_right tiny sg_pos.le
    linarith
  have q1 := qsum_nn (C group)
  have small : ∀ l : ℝ, l ≤ sg / 2 → 402 / 100 * u * l ≤ 402 / 100 * (u * sg) := by
    intro l hl
    have := mul_le_mul_of_nonneg_left (show l ≤ sg by linarith) u_nonneg
    linarith
  have hg : |gv'| ≤ 30 * (u * sg) := by
    have a := mul_le_mul_of_nonneg_right len8 (show (0 : ℝ) ≤ 202 / 100 * u * sg by
      have : 202 / 100 * u * sg = 202 / 100 * (u * sg) := by ring
      rw [this]; positivity)
    have b := small ((C group).map fun q => |q.1.val * q.2.2.1.val|).sum (by linarith)
    linarith
  have hs : sg / 2 ≤ |sv'| := by
    have pall : |(Bq.map fun q => q.1.val * q.2.2.1.val).sum + ((C group).map fun q => q.1.val * q.2.2.1.val).sum|
        ≤ sg / 2 :=
      (abs_add_le _ _).trans (by linarith [psum_le Bq, psum_le (C group)])
    have a : (25 * (Bq.length : ℝ) + 2 * ((C group).length : ℝ)) * u * sg ≤ (25 * 2 ^ 21 + 16) * (u * sg) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) usg
    have t := s1.trans a
    have := (abs_le.1 t).1
    have := (abs_le.1 pall).1
    refine le_trans ?_ (le_abs_self _)
    linarith
  linarith

/-! ### One entry of the two stored factors -/

/-- What a stored factor gives if its size and its radius are finite. -/
private lemma stored_facts (M : ArithModel) {cx : Bool} {m : Memory} {A : BallArray} {p : ℤ} {z : ℂ}
    (h : StoredLow cx m A p z) (fm : (load_size M cx m A p).1.IsFin) (fr : (load_size M cx m A p).2.IsFin) :
    let x := load_as_complex cx m A p
    FinBall x ∧ |x.lo.val| ≤ 2 * u * |x.hi.val| ∧ |x.ilo.val| ≤ 2 * u * |x.ihi.val| ∧
      |x.hi.val| + |x.ihi.val| ≤ (load_size M cx m A p).1.val ∧ (load_size M cx m A p).2 = x.rad ∧ 0 ≤ x.rad.val ∧
      ‖z - mid x‖ ≤ x.rad.val ∧ (cx = false → x.ihi = float64Zero ∧ x.ilo = float64Zero) := by
  intro x
  have c := load_size.result M cx m A p
  obtain ⟨fh, fi, le⟩ := c.2.2.1 fm
  have er : (load_size M cx m A p).2 = x.rad := c.1
  have frx : x.rad.IsFin := er ▸ fr
  obtain ⟨flo, filo, l1, l2, d⟩ := h.1.2 frx fh fi
  refine ⟨⟨fh, flo, fi, filo, frx⟩, l1, l2, le, er, h.1.1.2 frx, d, fun c0 => ?_⟩
  subst c0
  show (load_as_complex false m A p).ihi = float64Zero ∧ (load_as_complex false m A p).ilo = float64Zero
  rw [load_as_complex_def, if_neg (by simp), (ball_to_complex_R.contract _).1]
  exact ⟨rfl, rfl⟩

private lemma norm_mid_le {x : ComplexBall} {m : ℝ} (l1 : |x.lo.val| ≤ 2 * u * |x.hi.val|)
    (l2 : |x.ilo.val| ≤ 2 * u * |x.ihi.val|) (hm : |x.hi.val| + |x.ihi.val| ≤ m) : ‖mid x‖ ≤ (1 + 2 * u) * m := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have a := (abs_add_le x.hi.val x.lo.val).trans (add_le_add le_rfl l1)
  have b := (abs_add_le x.ihi.val x.ilo.val).trans (add_le_add le_rfl l2)
  have c := mul_le_mul_of_nonneg_left hm (show (0 : ℝ) ≤ 1 + 2 * u by linarith [u_nonneg])
  show |x.hi.val + x.lo.val| + |x.ihi.val + x.ilo.val| ≤ _
  linarith

private lemma zero_ball_of_words {x : ComplexBall} (f : FinBall x) (l1 : |x.lo.val| ≤ 2 * u * |x.hi.val|)
    (l2 : |x.ilo.val| ≤ 2 * u * |x.ihi.val|) (h : |x.hi.val| + |x.ihi.val| ≤ 0) (r : x.rad.val = 0) :
    x = zero_ball := by
  have h1 : x.hi.val = 0 := abs_nonpos_iff.1 (by linarith [abs_nonneg x.ihi.val])
  have h2 : x.ihi.val = 0 := abs_nonpos_iff.1 (by linarith [abs_nonneg x.hi.val])
  rw [h1, abs_zero, mul_zero] at l1
  rw [h2, abs_zero, mul_zero] at l2
  have h3 := abs_nonpos_iff.1 l1
  have h4 := abs_nonpos_iff.1 l2
  have z : (float64Zero).IsFin := trivial
  obtain ⟨a, b, c, d, e⟩ := x
  obtain ⟨f1, f2, f3, f4, f5⟩ := f
  simp only [zero_ball, ComplexBall.mk.injEq]
  exact ⟨eq_of_isFin_val f1 z h1, eq_of_isFin_val f2 z h3, eq_of_isFin_val f3 z h2, eq_of_isFin_val f4 z h4,
    eq_of_isFin_val f5 z r⟩

private lemma mid_zero_of_words {x : ComplexBall} (l1 : |x.lo.val| ≤ 2 * u * |x.hi.val|)
    (l2 : |x.ilo.val| ≤ 2 * u * |x.ihi.val|) (h : |x.hi.val| + |x.ihi.val| ≤ 0) : mid x = 0 := by
  have := norm_mid_le l1 l2 h
  rw [mul_zero] at this
  exact norm_le_zero_iff.1 this

/-- What one stored factor of a term gives: finite numbers, small low words, high words of size at most `m`, and
the entry `z` within the radius. -/
private structure Factor (cplx : Bool) (x : ComplexBall) (m : ℝ) (z : ℂ) : Prop where
  fin : FinBall x
  l1 : |x.lo.val| ≤ 2 * u * |x.hi.val|
  l2 : |x.ilo.val| ≤ 2 * u * |x.ihi.val|
  size : |x.hi.val| + |x.ihi.val| ≤ m
  rad0 : 0 ≤ x.rad.val
  dist : ‖z - mid x‖ ≤ x.rad.val
  real : cplx = false → x.ihi = float64Zero ∧ x.ilo = float64Zero

private lemma Factor.nonneg {cplx x m z} (h : Factor cplx x m z) : 0 ≤ m :=
  (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans h.size

/-- The midpoint of the left factor as the second pass uses it. -/
private noncomputable def used_mid (T : TileCall) (mem : Memory) (a_p : ℤ) (k : ℕ) : ℂ :=
  if T.ca && T.conj_a then (starRingEnd ℂ) (mid (loadA T mem a_p k)) else mid (loadA T mem a_p k)

private lemma norm_used_mid (T : TileCall) (mem : Memory) (a_p : ℤ) (k : ℕ) :
    ‖used_mid T mem a_p k‖ = ‖mid (loadA T mem a_p k)‖ := by
  unfold used_mid
  split_ifs
  exacts [RCLike.norm_conj _, rfl]

/-- The second pass: the words of both parts, their distance from the sum of the midpoints, and the order of the two
numbers at every call of `sum_exact_ordered`. -/
private lemma calls_result (M : ArithModel) (T : TileCall) (mem : Memory) (voted : ℕ → Prop) (a_p b_p : ℤ)
    (first last : ℕ) (X Y : ℕ → ℂ) (ma mb : ℕ → ℝ) (n_small : last - first < 2 ^ 20)
    (fa : ∀ k ∈ List.range' first (last - first), Factor T.ca (loadA T mem a_p k) (ma k) (X k))
    (fb : ∀ k ∈ List.range' first (last - first), Factor T.cb (loadB T mem b_p k) (mb k) (Y k))
    (vote_ok : ∀ k ∈ List.range' first (last - first), ¬ voted k →
      (loadB T mem b_p k).hi = float64Zero ∧ (loadB T mem b_p k).ihi = float64Zero)
    (Mv : ℝ) (hMv : IsFloat64 Mv) (Mv0 : 0 ≤ Mv) (eold2040 : gridExpUncapped Mv ≤ 2040)
    (msm : 2 * Mv < 2 ^ (gridExpUncapped Mv - 1023))
    (mprod : ((List.range' first (last - first)).map fun k => ma k * mb k).sum ≤ Mv)
    (shift : Float64Val) (hsh : shift = M.mul_rn float64ThreeHalves (grid_sigma (gridExpUncapped Mv))) :
    let G := renorm_groups (renorm_every T.ca T.cb) first last
    let s := grid_pass M T mem voted a_p b_p shift G
    let wr := sum_exact M (M.sub_rn s.re.1 shift) s.re.2
    let wi := if T.cx then sum_exact M (M.sub_rn s.im.1 shift) s.im.2 else (float64Zero, float64Zero)
    let S := ∑ k ∈ Finset.Ico first last, used_mid T mem a_p k * mid (loadB T mem b_p k)
    let E := 32 * (((last - first) * (if T.ca && T.cb then 2 else 1) : ℕ) : ℝ) * u ^ 2 *
        2 ^ (gridExpUncapped Mv - 1023) +
      2 * (((last - first) * (if T.ca && T.cb then 2 else 1) : ℕ) : ℝ) * etaMin
    (wr.1.IsFin ∧ wr.2.IsFin ∧ |wr.2.val| ≤ u * |wr.1.val|) ∧
    (wi.1.IsFin ∧ wi.2.IsFin ∧ |wi.2.val| ≤ u * |wi.1.val|) ∧
    |wr.1.val + wr.2.val - S.re| ≤ E ∧
    (T.cx = true → |wi.1.val + wi.2.val - S.im| ≤ E) ∧
    (Mv = 0 → (wr.1.val = 0 ∧ wr.2.val = 0) ∧ wi.1.val = 0 ∧ wi.2.val = 0) ∧
    ∀ before group after, G = before ++ group :: after →
      let st := group.foldl (column_step M T mem voted a_p b_p) (grid_pass M T mem voted a_p b_p shift before)
      (st.re.1.IsFin ∧ st.re.2.IsFin ∧ |st.re.2.val| ≤ |st.re.1.val|) ∧
      (T.cx = true → st.im.1.IsFin ∧ st.im.2.IsFin ∧ |st.im.2.val| ≤ |st.im.1.val|) := by
  intro G s wr wi S E
  set n := last - first with hn
  set L := List.range' first n with hL
  have memL : ∀ k, k ∈ L ↔ k ∈ Finset.Ico first last := fun k => by
    rw [hL, List.mem_range'_1, Finset.mem_Ico]; omega
  set la := loadA T mem a_p with hla
  set lb := loadB T mem b_p with hlb
  have ma0 : ∀ k ∈ L, 0 ≤ ma k := fun k hk => (fa k hk).nonneg
  have mb0 : ∀ k ∈ L, 0 ≤ mb k := fun k hk => (fb k hk).nonneg
  -- the calls of `grid_fma`
  set cj : Bool := T.ca && T.conj_a with hcj
  set sn : Float64Val → Float64Val := fun v => if cj then v.neg else v with hsn
  set skip : ℕ → Prop := fun k => ¬ voted k ∨ ((la k).hi = float64Zero ∧ (la k).ihi = float64Zero) with hskip
  set f : ℕ := if T.ca && T.cb then 2 else 1 with hfdef
  set reCalls : ℕ → List Quad := fun k =>
    if skip k then List.replicate f zeroQuad
    else ((la k).hi, (la k).lo, (lb k).hi, (lb k).lo) ::
      (if T.ca && T.cb then [((sn (la k).ihi).neg, (sn (la k).ilo).neg, (lb k).ihi, (lb k).ilo)] else []) with hre
  set imCalls : ℕ → List Quad := fun k =>
    if skip k then List.replicate f zeroQuad
    else (if T.cb then [((la k).hi, (la k).lo, (lb k).ihi, (lb k).ilo)] else []) ++
      (if T.ca then [(sn (la k).ihi, sn (la k).ilo, (lb k).hi, (lb k).lo)] else []) with him
  -- the steps of the program
  have lpa : ∀ k : ℕ, load_parts T.ca mem T.a (a_p + k * T.a_ks) = ⟨(la k).hi, (la k).lo, (la k).ihi, (la k).ilo⟩ :=
    fun k => load_parts.result ..
  have lpb : ∀ k : ℕ, load_parts T.cb mem T.b (b_p + k * T.b_ks) = ⟨(lb k).hi, (lb k).lo, (lb k).ihi, (lb k).ilo⟩ :=
    fun k => load_parts.result ..
  have col : ∀ (st : GridPairs) (k : ℕ), column_step M T mem voted a_p b_p st k =
      if skip k then st else term_step M T.ca T.cb st ⟨(la k).hi, (la k).lo, sn (la k).ihi, sn (la k).ilo⟩
        ⟨(lb k).hi, (lb k).lo, (lb k).ihi, (lb k).ilo⟩ := by
    intro st k
    unfold column_step
    simp only [lpa, lpb]
    refine if_congr Iff.rfl rfl ?_
    congr 1
    simp only [hsn, ← hcj]
    cases cj <;> rfl
  have stepRe : ∀ (st : GridPairs), ∀ k ∈ G.flatten, Fin2 st.re →
      (column_step M T mem voted a_p b_p st k).re = gridRun M (reCalls k) st.re := by
    intro st k _ h
    rw [col, hre]
    dsimp only
    split_ifs with h1 h2
    · rw [gridRun_zeros M h]
    all_goals
      unfold term_step
      simp only [h2, if_true, if_false, Bool.false_eq_true]
      rfl
  have stepIm : T.cx = true → ∀ (st : GridPairs), ∀ k ∈ G.flatten, Fin2 st.im →
      (column_step M T mem voted a_p b_p st k).im = gridRun M (imCalls k) st.im := by
    intro _ st k _ h
    rw [col, him]
    dsimp only
    split_ifs with h1 h2 h3 h3
    · rw [gridRun_zeros M h]
    all_goals
      unfold term_step
      simp only [h2, h3, if_true, if_false, Bool.false_eq_true]
      rfl
  -- the groups
  have every_pos : 0 < renorm_every T.ca T.cb := by unfold renorm_every; split_ifs <;> norm_num
  have rg := renorm_groups.result first last every_pos
  rw [← hn, ← hL] at rg
  obtain ⟨flat, lens⟩ := rg
  have flatlen : G.flatten.length = n := by rw [flat, hL, List.length_range']
  have every8 : renorm_every T.ca T.cb * f ≤ 8 := by
    rw [hfdef]; unfold renorm_every; split_ifs <;> norm_num
  have f12 : f = 1 ∨ f = 2 := by rw [hfdef]; split_ifs <;> simp
  have relen : ∀ k ∈ G.flatten, (reCalls k).length = f := by
    intro k _
    rw [hre]
    dsimp only
    split_ifs with h1 h2
    · exact List.length_replicate
    · rw [hfdef, if_pos h2]; rfl
    · rw [hfdef, if_neg h2]; rfl
  have imlen : T.cx = true → ∀ k ∈ G.flatten, (imCalls k).length = f := by
    intro cxt k _
    rw [him]
    dsimp only
    split_ifs with h1 h2 h3 h3
    · exact List.length_replicate
    · rw [hfdef, h2, h3]; rfl
    · rw [hfdef, h2, Bool.eq_false_iff.2 h3]; rfl
    · rw [hfdef, h3, Bool.eq_false_iff.2 h2]; rfl
    · unfold TileCall.cx at cxt
      rw [Bool.eq_false_iff.2 h2, Bool.eq_false_iff.2 h3] at cxt
      exact absurd cxt (by simp)
  -- the words of the calls
  have zw : ∃ ahv hah alv hal bhv hbh blv hbl,
      zeroQuad = (.finite ahv hah, .finite alv hal, .finite bhv hbh, .finite blv hbl) ∧
      |alv| ≤ 2 * u * |ahv| ∧ |blv| ≤ 2 * u * |bhv| :=
    ⟨0, isFloat64_zero, 0, isFloat64_zero, 0, isFloat64_zero, 0, isFloat64_zero, rfl, by simp, by simp⟩
  have quad : ∀ ah al bh bl : Float64Val, ah.IsFin → al.IsFin → bh.IsFin → bl.IsFin →
      |al.val| ≤ 2 * u * |ah.val| → |bl.val| ≤ 2 * u * |bh.val| → ∃ ahv hah alv hal bhv hbh blv hbl,
      (ah, al, bh, bl) = (Float64Val.finite ahv hah, Float64Val.finite alv hal, Float64Val.finite bhv hbh,
        Float64Val.finite blv hbl) ∧ |alv| ≤ 2 * u * |ahv| ∧ |blv| ≤ 2 * u * |bhv| := by
    intro ah al bh bl f1 f2 f3 f4 l1 l2
    obtain ⟨a, ha, rfl⟩ := exists_finite_of_isFin f1
    obtain ⟨b, hb, rfl⟩ := exists_finite_of_isFin f2
    obtain ⟨c', hc', rfl⟩ := exists_finite_of_isFin f3
    obtain ⟨d, hd, rfl⟩ := exists_finite_of_isFin f4
    exact ⟨a, ha, b, hb, c', hc', d, hd, rfl, l1, l2⟩
  have snfin : ∀ v : Float64Val, v.IsFin → (sn v).IsFin := fun v h => by
    rw [hsn]; dsimp only; split_ifs
    exacts [isFin_neg_iff.2 h, h]
  have snabs : ∀ v : Float64Val, |(sn v).val| = |v.val| := fun v => by
    rw [hsn]; dsimp only; split_ifs
    exacts [by rw [val_neg, abs_neg], rfl]
  have memG : ∀ calls : ℕ → List Quad, ∀ q ∈ G.flatten.flatMap calls, ∃ k ∈ L, q ∈ calls k := by
    intro calls q hq
    rw [flat] at hq
    exact List.mem_flatMap.1 hq
  have rewords : ∀ q ∈ G.flatten.flatMap reCalls, ∃ ahv hah alv hal bhv hbh blv hbl,
      q = (.finite ahv hah, .finite alv hal, .finite bhv hbh, .finite blv hbl) ∧
      |alv| ≤ 2 * u * |ahv| ∧ |blv| ≤ 2 * u * |bhv| := by
    intro q hq
    obtain ⟨k, hk, hq⟩ := memG _ q hq
    obtain ⟨⟨a1, a2, a3, a4, -⟩, al1, al2, -, -, -, -⟩ := fa k hk
    obtain ⟨⟨b1, b2, b3, b4, -⟩, bl1, bl2, -, -, -, -⟩ := fb k hk
    rw [hre] at hq
    dsimp only at hq
    split_ifs at hq with h1 h2
    · rw [List.eq_of_mem_replicate hq]; exact zw
    · rcases List.mem_cons.1 hq with rfl | hq
      · exact quad _ _ _ _ a1 a2 b1 b2 al1 bl1
      · rw [List.mem_singleton.1 hq]
        refine quad _ _ _ _ (isFin_neg_iff.2 (snfin _ a3)) (isFin_neg_iff.2 (snfin _ a4)) b3 b4 ?_ bl2
        rw [val_neg, val_neg, abs_neg, abs_neg, snabs, snabs]
        exact al2
    · rw [List.mem_singleton.1 hq]
      exact quad _ _ _ _ a1 a2 b1 b2 al1 bl1
  have imwords : ∀ q ∈ G.flatten.flatMap imCalls, ∃ ahv hah alv hal bhv hbh blv hbl,
      q = (.finite ahv hah, .finite alv hal, .finite bhv hbh, .finite blv hbl) ∧
      |alv| ≤ 2 * u * |ahv| ∧ |blv| ≤ 2 * u * |bhv| := by
    intro q hq
    obtain ⟨k, hk, hq⟩ := memG _ q hq
    obtain ⟨⟨a1, a2, a3, a4, -⟩, al1, al2, -, -, -, -⟩ := fa k hk
    obtain ⟨⟨b1, b2, b3, b4, -⟩, bl1, bl2, -, -, -, -⟩ := fb k hk
    rw [him] at hq
    dsimp only at hq
    split_ifs at hq with h1 h2 h3 h3
    · rw [List.eq_of_mem_replicate hq]; exact zw
    all_goals
      simp only [List.mem_append, List.mem_singleton, List.not_mem_nil, or_false, false_or] at hq
    · rcases hq with rfl | rfl
      · exact quad _ _ _ _ a1 a2 b3 b4 al1 bl2
      · exact quad _ _ _ _ (snfin _ a3) (snfin _ a4) b1 b2 (by rw [snabs, snabs]; exact al2) bl1
    · rw [hq]; exact quad _ _ _ _ a1 a2 b3 b4 al1 bl2
    · rw [hq]; exact quad _ _ _ _ (snfin _ a3) (snfin _ a4) b1 b2 (by rw [snabs, snabs]; exact al2) bl1
  -- the sizes of the calls
  have zq0 : ∀ v : Quad → ℝ, v zeroQuad = 0 → ((List.replicate f zeroQuad).map v).sum = 0 := fun v h => by
    rw [List.map_replicate, h, List.sum_replicate, smul_zero]
  have rebound : ((G.flatten.flatMap reCalls).map fun q => |q.1.val * q.2.2.1.val|).sum ≤ Mv := by
    rw [flat, sum_flatMap]
    refine (List.sum_le_sum fun k hk => ?_).trans mprod
    have am := (fa k hk).size
    have bm := (fb k hk).size
    have p0 := mul_nonneg (ma0 k hk) (mb0 k hk)
    have h := mul_le_mul am bm (add_nonneg (abs_nonneg _) (abs_nonneg _)) (ma0 k hk)
    have n1 := mul_nonneg (abs_nonneg (la k).hi.val) (abs_nonneg (lb k).ihi.val)
    have n2 := mul_nonneg (abs_nonneg (la k).ihi.val) (abs_nonneg (lb k).hi.val)
    have n3 := mul_nonneg (abs_nonneg (la k).ihi.val) (abs_nonneg (lb k).ihi.val)
    rw [hre]
    dsimp only
    split_ifs with h1 h2
    · rw [zq0 _ (by simp [zeroQuad, val_float64Zero])]; exact p0
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, val_neg, neg_mul, abs_neg]
      rw [abs_mul, abs_mul, snabs]
      linarith
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [abs_mul]
      linarith
  have imbound : ((G.flatten.flatMap imCalls).map fun q => |q.1.val * q.2.2.1.val|).sum ≤ Mv := by
    rw [flat, sum_flatMap]
    refine (List.sum_le_sum fun k hk => ?_).trans mprod
    have am := (fa k hk).size
    have bm := (fb k hk).size
    have p0 := mul_nonneg (ma0 k hk) (mb0 k hk)
    have h := mul_le_mul am bm (add_nonneg (abs_nonneg _) (abs_nonneg _)) (ma0 k hk)
    have n0 := mul_nonneg (abs_nonneg (la k).hi.val) (abs_nonneg (lb k).hi.val)
    have n1 := mul_nonneg (abs_nonneg (la k).hi.val) (abs_nonneg (lb k).ihi.val)
    have n2 := mul_nonneg (abs_nonneg (la k).ihi.val) (abs_nonneg (lb k).hi.val)
    have n3 := mul_nonneg (abs_nonneg (la k).ihi.val) (abs_nonneg (lb k).ihi.val)
    rw [him]
    dsimp only
    split_ifs with h1 h2 h3 h3
    · rw [zq0 _ (by simp [zeroQuad, val_float64Zero])]; exact p0
    all_goals
      simp only [List.nil_append, List.append_nil, List.cons_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero]
      try simp only [abs_mul, snabs]
      linarith
  -- the exact sum of the calls is the sum of the midpoints
  set A : ℕ → ℂ := used_mid T mem a_p with hA'
  have hA : A = fun k => if cj then (starRingEnd ℂ) (mid (la k)) else mid (la k) := rfl
  have hS : S = ∑ k ∈ Finset.Ico first last, A k * mid (lb k) := rfl
  have snval : ∀ v w : Float64Val, (sn v).val + (sn w).val = (if cj then -(v.val + w.val) else v.val + w.val) := by
    intro v w
    rw [hsn]; dsimp only; split_ifs
    · rw [val_neg, val_neg]; ring
    · rfl
  have Are : ∀ k, (A k).re = (la k).hi.val + (la k).lo.val := fun k => by
    rw [hA]; dsimp only; split_ifs <;> simp [mid]
  have Aim : ∀ k, (A k).im = (sn (la k).ihi).val + (sn (la k).ilo).val := fun k => by
    rw [snval, hA]; dsimp only; split_ifs <;> simp [mid]
  have skip0 : ∀ k ∈ L, skip k → A k * mid (lb k) = 0 := by
    intro k hk h
    rcases h with h | h
    · have v := vote_ok k hk h
      have z : mid (lb k) = 0 := mid_zero_of_words (fb k hk).l1 (fb k hk).l2
        (by rw [v.1, v.2, val_float64Zero, abs_zero, add_zero])
      rw [z, mul_zero]
    · have z : mid (la k) = 0 := mid_zero_of_words (fa k hk).l1 (fa k hk).l2
        (by rw [h.1, h.2, val_float64Zero, abs_zero, add_zero])
      have : A k = 0 := by rw [hA]; dsimp only; rw [z]; split_ifs <;> simp
      rw [this, zero_mul]
  have zqe : ((List.replicate f zeroQuad).map fun q : Quad =>
      (q.1.val + q.2.1.val) * (q.2.2.1.val + q.2.2.2.val)).sum = 0 := zq0 _ (by simp [zeroQuad, val_float64Zero])
  have mbre : ∀ k, (mid (lb k)).re = (lb k).hi.val + (lb k).lo.val := fun _ => rfl
  have mbim : ∀ k, (mid (lb k)).im = (lb k).ihi.val + (lb k).ilo.val := fun _ => rfl
  have ima0 : ∀ k ∈ L, T.ca = false → (A k).im = 0 := fun k hk h => by
    obtain ⟨z1, z2⟩ := (fa k hk).real h
    rw [Aim, snval, z1, z2, val_float64Zero]
    simp
  have imb0 : ∀ k ∈ L, T.cb = false → (mid (lb k)).im = 0 := fun k hk h => by
    obtain ⟨z1, z2⟩ := (fb k hk).real h
    rw [mbim, z1, z2, val_float64Zero, add_zero]
  have reexact : ((G.flatten.flatMap reCalls).map fun q =>
      (q.1.val + q.2.1.val) * (q.2.2.1.val + q.2.2.2.val)).sum = S.re := by
    rw [flat, sum_flatMap, hS, Complex.re_sum, ← sum_range'_Ico, ← hn, ← hL]
    refine congrArg List.sum (List.map_congr_left fun k hk => ?_)
    rw [hre]
    dsimp only
    split_ifs with h1 h2
    · rw [zqe, skip0 k hk h1]; rfl
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, val_neg]
      rw [Complex.mul_re, Are, Aim, mbre, mbim]
      ring
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have z : (A k).im * (mid (lb k)).im = 0 := by
        rcases Bool.and_eq_false_iff.1 (Bool.eq_false_iff.2 h2) with h | h
        · rw [ima0 k hk h, zero_mul]
        · rw [imb0 k hk h, mul_zero]
      rw [Complex.mul_re, z, Are, mbre, sub_zero]
  have imexact : ((G.flatten.flatMap imCalls).map fun q =>
      (q.1.val + q.2.1.val) * (q.2.2.1.val + q.2.2.2.val)).sum = S.im := by
    rw [flat, sum_flatMap, hS, Complex.im_sum, ← sum_range'_Ico, ← hn, ← hL]
    refine congrArg List.sum (List.map_congr_left fun k hk => ?_)
    rw [Complex.mul_im, Are, Aim, mbre, mbim]
    have za : T.ca = false → (sn (la k).ihi).val + (sn (la k).ilo).val = 0 := fun h => by
      rw [← Aim]; exact ima0 k hk h
    have zb : T.cb = false → (lb k).ihi.val + (lb k).ilo.val = 0 := fun h => by
      rw [← mbim]; exact imb0 k hk h
    rw [him]
    dsimp only
    split_ifs with h1 h2 h3 h3
    · have := congrArg Complex.im (skip0 k hk h1)
      rw [Complex.mul_im, Are, Aim, mbre, mbim, Complex.zero_im] at this
      rw [zqe, this]
    · simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero]
    · simp only [List.append_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [za (Bool.eq_false_iff.2 h3), zero_mul, add_zero]
    · simp only [List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [zb (Bool.eq_false_iff.2 h2), mul_zero, zero_add]
    · simp only [List.append_nil, List.map_nil, List.sum_nil]
      rw [za (Bool.eq_false_iff.2 h3), zb (Bool.eq_false_iff.2 h2), mul_zero, zero_mul, add_zero]
  -- the grid
  have gre := grid_part M GridPairs.re (column_step M T mem voted a_p b_p) (renorm M T.cx) reCalls G
    (grid_start shift) (renorm_every T.ca T.cb) f n Mv hMv Mv0 eold2040 msm shift hsh rfl
    (fun st => by
      show sum_exact_ordered M st.re.1 st.re.2 = _
      exact sum_exact_ordered_eq_old ..)
    stepRe n_small f12 flatlen lens every8 relen rewords rebound
  have gim : T.cx = true → _ := fun cxt => grid_part M GridPairs.im (column_step M T mem voted a_p b_p)
    (renorm M T.cx) imCalls G (grid_start shift) (renorm_every T.ca T.cb) f n Mv hMv Mv0 eold2040 msm shift hsh rfl
    (fun st => by
      show (if T.cx then sum_exact_ordered M st.im.1 st.im.2 else st.im) = _
      rw [if_pos cxt]
      exact sum_exact_ordered_eq_old ..)
    (stepIm cxt) n_small f12 flatlen lens every8 (imlen cxt) imwords imbound
  have E_eq : E = 32 * ((n * f : ℕ) : ℝ) * u ^ 2 * 2 ^ (gridExpUncapped Mv - 1023) +
      2 * ((n * f : ℕ) : ℝ) * etaMin := rfl
  have sfold : G.foldl (fun s g => renorm M T.cx (g.foldl (column_step M T mem voted a_p b_p) s)) (grid_start shift)
      = s := rfl
  rw [reexact, sfold] at gre
  dsimp only at gre
  obtain ⟨⟨re1, re2, relow, reerr, rezero⟩, reord⟩ := gre
  have imf : (wi.1.IsFin ∧ wi.2.IsFin ∧ |wi.2.val| ≤ u * |wi.1.val|) ∧
      (T.cx = true → |wi.1.val + wi.2.val - S.im| ≤ E) ∧ (Mv = 0 → wi.1.val = 0 ∧ wi.2.val = 0) := by
    by_cases h : T.cx = true
    · have g := gim h
      rw [imexact, sfold] at g
      dsimp only at g
      have e : wi = sum_exact M (M.sub_rn s.im.1 shift) s.im.2 := if_pos h
      rw [e]
      obtain ⟨⟨a, b, c', d, e'⟩, -⟩ := g
      exact ⟨⟨a, b, c'⟩, fun _ => d, e'⟩
    · have e : wi = (float64Zero, float64Zero) := if_neg h
      rw [e]
      exact ⟨⟨trivial, trivial, by simp [val_float64Zero]⟩, fun c => absurd c h, fun _ => ⟨rfl, rfl⟩⟩
  obtain ⟨imw, imerr, imzero⟩ := imf
  refine ⟨⟨re1, re2, relow⟩, imw, reerr, imerr, fun h => ⟨rezero h, imzero h⟩, ?_⟩
  intro before group after split st
  refine ⟨reord before group after split, fun cxt => ?_⟩
  exact (gim cxt).2 before group after split

/-- The high word of a pair whose sum is about half the grid number. -/
private lemma high_word_lt {h l : Float64Val} {sg : ℝ} (sgle : sg ≤ 2 ^ (1017 : ℤ)) (sgpos : 0 < sg)
    (low : |l.val| ≤ u * |h.val|) (hw : |h.val + l.val| ≤ (1 + 2 * u) ^ 2 * (sg / 2) + sg / 1000) :
    |h.val| < part_bound := by
  have tri : |h.val| ≤ |h.val + l.val| + |l.val| := by
    have := abs_sub (h.val + l.val) l.val
    rwa [add_sub_cancel_right] at this
  have us : u ≤ 1 / 10 ^ 15 := u_le
  have sq : (1 + 2 * u) ^ 2 ≤ 1001 / 1000 := by nlinarith [u_nonneg]
  have sq' := mul_le_mul_of_nonneg_right sq (show (0 : ℝ) ≤ sg / 2 by positivity)
  have ul := mul_le_mul_of_nonneg_right us (abs_nonneg h.val)
  have hh : |h.val| < 51 / 100 * sg := by
    have := abs_nonneg h.val
    linarith
  refine lt_of_lt_of_le hh ?_
  unfold part_bound
  exact mul_le_mul_of_nonneg_left sgle (by norm_num)

/-- A term whose products of sizes and radii vanish has a factor that is exactly 0. -/
private lemma zero_factor {ca cb : Bool} {a b : ComplexBall} {m₁ m₂ P₁ P₂ : ℝ} {x y : ℂ} (fa : Factor ca a m₁ x)
    (fb : Factor cb b m₂ y) (g1 : m₁ ≤ P₁) (g2 : m₂ ≤ P₂) (prod : m₁ * m₂ = 0) (z1 : P₁ * b.rad.val ≤ 0)
    (z2 : a.rad.val * (P₂ + b.rad.val) ≤ 0) : a = zero_ball ∨ b = zero_ball := by
  have m10 := fa.nonneg
  have m20 := fb.nonneg
  have B0 := m20.trans g2
  have br0 := fb.rad0
  have ar0 := fa.rad0
  rcases eq_or_lt_of_le m10 with a0 | apos
  · have t : a.rad.val * (P₂ + b.rad.val) = 0 := le_antisymm z2 (mul_nonneg ar0 (add_nonneg B0 br0))
    rcases mul_eq_zero.1 t with r | r
    · exact Or.inl (zero_ball_of_words fa.fin fa.l1 fa.l2 (a0 ▸ fa.size) r)
    · have r1 : b.rad.val = 0 := by linarith
      have r2 : m₂ = 0 := le_antisymm (by linarith) m20
      exact Or.inr (zero_ball_of_words fb.fin fb.l1 fb.l2 (r2 ▸ fb.size) r1)
  · have r2 : m₂ = 0 := by
      rcases mul_eq_zero.1 prod with h | h
      · exact absurd h apos.ne'
      · exact h
    have r1 : b.rad.val = 0 := by
      have t : P₁ * b.rad.val = 0 := le_antisymm z1 (mul_nonneg (m10.trans g1) br0)
      rcases mul_eq_zero.1 t with h | h
      · exact absurd (lt_of_lt_of_le apos g1) (by rw [h]; exact lt_irrefl 0)
      · exact h
    exact Or.inr (zero_ball_of_words fb.fin fb.l1 fb.l2 (r2 ▸ fb.size) r1)

/-- The error of the grid is paid by `sigma * c_n`. -/
private lemma grid_error_paid {cx : Bool} {n f : ℕ} {sg c : ℝ} (e2 : (2 : ℝ) ^ (-850 : ℤ) ≤ sg) (sg0 : 0 ≤ sg)
    (n20 : n ≤ 2 ^ 20) (f2 : f ≤ 2) (cval : c = ((n : ℝ) * (f : ℝ) * (if cx then 72 else 36) + 1) * u ^ 2) :
    (if cx then 3 / 2 * (32 * ((n * f : ℕ) : ℝ) * u ^ 2 * sg + 2 * ((n * f : ℕ) : ℝ) * etaMin)
      else 32 * ((n * f : ℕ) : ℝ) * u ^ 2 * sg + 2 * ((n * f : ℕ) : ℝ) * etaMin) ≤ sg * c := by
  have nR : (n : ℝ) ≤ 2 ^ 20 := by exact_mod_cast n20
  have fR : (f : ℝ) ≤ 2 := by exact_mod_cast f2
  have u2sg : 0 ≤ u ^ 2 * sg := mul_nonneg (sq_nonneg _) sg0
  have u2 : u ^ 2 = (2 : ℝ) ^ (-106 : ℤ) := by unfold u; norm_num
  have etaS : (2 : ℝ) ^ 30 * etaMin ≤ u ^ 2 * sg := by
    have b := mul_le_mul_of_nonneg_left e2 (sq_nonneg u)
    refine le_trans ?_ b
    rw [u2, etaMin_eq, ← zpow_natCast (2 : ℝ) 30, ← zpow_add₀ (two_ne_zero' ℝ), ← zpow_add₀ (two_ne_zero' ℝ)]
    exact zpow_le_zpow_right₀ one_le_two (by norm_num)
  have nf : (0 : ℝ) ≤ (n : ℝ) * f := by positivity
  have nfR : (n : ℝ) * f ≤ 2 ^ 21 := by
    calc (n : ℝ) * f ≤ 2 ^ 20 * 2 := mul_le_mul nR fR (by positivity) (by positivity)
      _ = 2 ^ 21 := by norm_num
  have t : (n : ℝ) * f * etaMin ≤ 2 ^ 21 * etaMin := mul_le_mul_of_nonneg_right nfR etaMin_nonneg
  have p := mul_nonneg nf u2sg
  rw [cval]
  push_cast
  split_ifs <;> linarith [etaMin_nonneg]

/-- One sum with a finite radius: the conclusions of the page and the order at every call of `sum_exact_ordered`. -/
private lemma part_core (M : ArithModel) (T : TileCall) (mem : Memory) (voted : ℕ → Prop) (a_p b_p : ℤ)
    (first last : ℕ) (X Y : ℕ → ℂ) (n_small : last - first < 2 ^ 20)
    (a_ok : ∀ k ∈ Finset.Ico first last, StoredLow T.ca mem T.a (a_p + k * T.a_ks) (X k))
    (b_ok : ∀ k ∈ Finset.Ico first last, StoredLow T.cb mem T.b (b_p + k * T.b_ks) (Y k))
    (vote_ok : ∀ k ∈ Finset.Ico first last, ¬ voted k →
      (loadB T mem b_p k).hi = float64Zero ∧ (loadB T mem b_p k).ihi = float64Zero)
    (fin : (part_ball M T mem voted a_p b_p first last).rad.IsFin) :
    Result T.cx (loadA T mem a_p) (loadB T mem b_p) (exact_term T X Y) first last part_bound
      (part_ball M T mem voted a_p b_p first last) ∧
    OrderedCalls M T mem voted a_p b_p first last := by
  set n := last - first with hn
  set L := List.range' first n with hL
  have memL : ∀ k, k ∈ L ↔ k ∈ Finset.Ico first last := fun k => by
    rw [hL, List.mem_range'_1, Finset.mem_Ico]; omega
  set la := loadA T mem a_p with hla
  set lb := loadB T mem b_p with hlb
  set sz := size_pass M T mem a_p b_p L with hsz
  set e := grid_exponent_uncapped sz.1 with he
  set sig := grid_sigma e with hsig
  set c := grid_error_factor M T.ca T.cb n with hcdef
  set rad := entry_radius M sz.1 sz.2 e sig c with hrad
  set shift := M.mul_rn float64ThreeHalves sig with hshift
  set G := renorm_groups (renorm_every T.ca T.cb) first last with hG
  set s := grid_pass M T mem voted a_p b_p shift G with hs
  have pb : part_ball M T mem voted a_p b_p first last = finish M T.cx shift s rad := rfl
  rw [pb] at fin ⊢
  have fin : rad.IsFin := fin
  -- the sizes and the radius
  have radii : ∀ k ∈ L, NonNegOrInf (load_size M T.ca mem T.a (a_p + k * T.a_ks)).2 ∧
      NonNegOrInf (load_size M T.cb mem T.b (b_p + k * T.b_ks)).2 := fun k hk => by
    rw [(load_size.result M T.ca mem T.a _).1, (load_size.result M T.cb mem T.b _).1]
    exact ⟨(a_ok k ((memL k).1 hk)).1.1, (b_ok k ((memL k).1 hk)).1.1⟩
  have spc := size_pass.result M T mem a_p b_p L radii
  dsimp only at spc
  rw [← hsz] at spc
  obtain ⟨m0, r0, msum, rsum⟩ := spc
  have cc := grid_error_factor.result M T.ca T.cb n_small
  rw [← hcdef] at cc
  have s0 : NonNegOrInf sig := by
    rw [hsig]; unfold grid_sigma
    split_ifs with h
    · exact nonNegOrInf_of_fin trivial (zpow_nonneg two_pos.le _)
    · exact nonNegOrInf_zero
  have c0 : NonNegOrInf c := nonNegOrInf_of_fin cc.1 (by
    rw [cc.2]; exact mul_nonneg (Nat.cast_nonneg _) (zpow_nonneg two_pos.le _))
  have erc := entry_radius.result M (m := sz.1) (uncapped := e) r0 s0 c0
  rw [← hrad] at erc
  obtain ⟨rad0, radz, radf⟩ := erc
  have data : sz.1.IsFin ∧ sz.2.IsFin ∧ e ≤ 2040 := by
    by_cases z : sz.1 = float64Zero ∧ sz.2 = float64Zero
    · refine ⟨z.1 ▸ trivial, z.2 ▸ trivial, ?_⟩
      rw [he, z.1]
      show max (float64ExpField |(0 : ℝ)| + 2) 173 ≤ 2040
      rw [abs_zero, float64ExpField, if_pos (zpow_pos two_pos _)]
      norm_num
    · obtain ⟨a, b, -⟩ := radf fin z
      exact ⟨((grid_exponent_uncapped.result m0).2 a).1, b, a⟩
  obtain ⟨fm, fr, e2040⟩ := data
  have msmall := ((grid_exponent_uncapped.result m0).2 e2040).2
  rw [← he] at msmall
  obtain ⟨famag, masum⟩ := msum fm
  obtain ⟨farad, rhosum⟩ := rsum fr
  obtain ⟨Mv, hMv, hm⟩ := exists_finite_of_isFin fm
  have Mval : sz.1.val = Mv := by rw [hm]; rfl
  have Mv0 : 0 ≤ Mv := Mval ▸ m0.2 fm
  have eold : e = gridExpUncapped Mv := by
    rw [he, hm]
    show max (float64ExpField |Mv| + 2) 173 = max (float64ExpField Mv + 2) 173
    rw [abs_of_nonneg Mv0]
  -- the two factors of each term
  set ma : ℕ → ℝ := fun k => (load_size M T.ca mem T.a (a_p + k * T.a_ks)).1.val with hma
  set mb : ℕ → ℝ := fun k => (load_size M T.cb mem T.b (b_p + k * T.b_ks)).1.val with hmb
  have fa : ∀ k ∈ L, Factor T.ca (la k) (ma k) (X k) ∧
      (load_size M T.ca mem T.a (a_p + k * T.a_ks)).2 = (la k).rad := fun k hk => by
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := stored_facts M (a_ok k ((memL k).1 hk)) (famag k hk).1 (farad k hk).1
    exact ⟨⟨g1, g2, g3, g4, g6, g7, g8⟩, g5⟩
  have fb : ∀ k ∈ L, Factor T.cb (lb k) (mb k) (Y k) ∧
      (load_size M T.cb mem T.b (b_p + k * T.b_ks)).2 = (lb k).rad := fun k hk => by
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := stored_facts M (b_ok k ((memL k).1 hk)) (famag k hk).2 (farad k hk).2.1
    exact ⟨⟨g1, g2, g3, g4, g6, g7, g8⟩, g5⟩
  have ma0 : ∀ k ∈ L, 0 ≤ ma k := fun k hk => (fa k hk).1.nonneg
  have mb0 : ∀ k ∈ L, 0 ≤ mb k := fun k hk => (fb k hk).1.nonneg
  have mprod : (L.map fun k => ma k * mb k).sum ≤ Mv := Mval ▸ masum
  have msm : 2 * Mv < 2 ^ (gridExpUncapped Mv - 1023) := by rw [← eold, ← Mval]; exact msmall
  have eold2040 : gridExpUncapped Mv ≤ 2040 := eold ▸ e2040
  have hsh : shift = M.mul_rn float64ThreeHalves (grid_sigma (gridExpUncapped Mv)) := by
    rw [hshift, hsig, eold]
  have res := calls_result M T mem voted a_p b_p first last X Y ma mb n_small (fun k hk => (fa k hk).1)
    (fun k hk => (fb k hk).1) (fun k hk => vote_ok k ((memL k).1 hk)) Mv hMv Mv0 eold2040 msm mprod shift hsh
  dsimp only at res
  rw [← eold] at res
  set f : ℕ := if T.ca && T.cb then 2 else 1 with hfdef
  set S : ℂ := ∑ k ∈ Finset.Ico first last, used_mid T mem a_p k * mid (lb k) with hS
  set wr := sum_exact M (M.sub_rn s.re.1 shift) s.re.2 with hwr
  set wi := if T.cx then sum_exact M (M.sub_rn s.im.1 shift) s.im.2 else (float64Zero, float64Zero) with hwi
  have out : finish M T.cx shift s rad = ⟨wr.1, wr.2, wi.1, wi.2, rad⟩ := rfl
  set sg : ℝ := (2 : ℝ) ^ (e - 1023) with hsg
  have sg_pos : 0 < sg := zpow_pos two_pos _
  have e173 : 173 ≤ e := (grid_exponent_uncapped.result m0).1
  set E : ℝ := 32 * (((last - first) * f : ℕ) : ℝ) * u ^ 2 * sg + 2 * (((last - first) * f : ℕ) : ℝ) * etaMin with hE
  obtain ⟨⟨re1, re2, relow⟩, ⟨im1, im2, imlow⟩, reerr, imerr, wzero, reord⟩ := res
  have every_pos : 0 < renorm_every T.ca T.cb := by unfold renorm_every; split_ifs <;> norm_num
  have f12 : f = 1 ∨ f = 2 := by rw [hfdef]; split_ifs <;> simp
  have A0 : T.ca = false → ∀ k ∈ L, (used_mid T mem a_p k).im = 0 := fun h k hk => by
    obtain ⟨z1, z2⟩ := (fa k hk).1.real h
    unfold used_mid
    rw [← hla, h]
    simp [mid, z1, z2, val_float64Zero]
  have B0 : T.cb = false → ∀ k ∈ L, (mid (lb k)).im = 0 := fun h k hk => by
    obtain ⟨z1, z2⟩ := (fb k hk).1.real h
    show (lb k).ihi.val + (lb k).ilo.val = 0
    rw [z1, z2, val_float64Zero, add_zero]
  set mx : ℂ := mid ⟨wr.1, wr.2, wi.1, wi.2, rad⟩ with hmx
  have mxre : mx.re = wr.1.val + wr.2.val := rfl
  have mxim : mx.im = wi.1.val + wi.2.val := rfl
  have E0 : 0 ≤ E := by
    have := etaMin_nonneg
    positivity
  have gerr : ‖S - mx‖ ≤ (if T.cx then 3 / 2 * E else E) := by
    have r1 : |S.re - mx.re| ≤ E := by rw [abs_sub_comm, mxre]; exact reerr
    split_ifs with h
    · have r2 : |S.im - mx.im| ≤ E := by rw [abs_sub_comm, mxim]; exact imerr h
      have a := mul_self_le_mul_self (abs_nonneg _) r1
      have b := mul_self_le_mul_self (abs_nonneg _) r2
      rw [abs_mul_abs_self] at a b
      rw [Complex.norm_def, Real.sqrt_le_left (by positivity), Complex.normSq_apply, Complex.sub_re,
        Complex.sub_im]
      nlinarith [mul_self_nonneg E]
    · have z : (S - mx).im = 0 := by
        have cf : T.ca = false ∧ T.cb = false := Bool.or_eq_false_iff.1 (Bool.eq_false_iff.2 h)
        have zs : S.im = 0 := by
          rw [hS, Complex.im_sum]
          refine Finset.sum_eq_zero fun k hk => ?_
          rw [Complex.mul_im, A0 cf.1 k ((memL k).2 hk), B0 cf.2 k ((memL k).2 hk), mul_zero, zero_mul, add_zero]
        have zw : wi = (float64Zero, float64Zero) := by rw [hwi, if_neg h]
        rw [Complex.sub_im, zs, mxim, zw]
        simp [val_float64Zero]
      have : S - mx = ((S.re - mx.re : ℝ) : ℂ) := by
        apply Complex.ext
        · simp
        · rw [z]; simp
      rw [this, Complex.norm_real]
      exact r1
  -- the error against the exact entries of the balls
  set Z : ℂ := ∑ k ∈ Finset.Ico first last, exact_term T X Y k with hZ
  have rhosum' : (L.map fun k : ℕ => (mid_bound M (load_size M T.ca mem T.a (a_p + k * T.a_ks)).1).val * (lb k).rad.val +
      (la k).rad.val * ((mid_bound M (load_size M T.cb mem T.b (b_p + k * T.b_ks)).1).val + (lb k).rad.val)).sum
      ≤ sz.2.val := by
    refine le_of_eq_of_le (congrArg List.sum (List.map_congr_left fun k hk => ?_)) rhosum
    rw [(fa k hk).2, (fb k hk).2]
  have midb : ∀ k ∈ L, (1 + 2 * u) * ma k ≤ (mid_bound M (load_size M T.ca mem T.a (a_p + k * T.a_ks)).1).val ∧
      (1 + 2 * u) * mb k ≤ (mid_bound M (load_size M T.cb mem T.b (b_p + k * T.b_ks)).1).val := fun k hk =>
    ⟨((mid_bound.contract M (load_size.result M T.ca mem T.a _).2.1).2.1 (farad k hk).2.2.1).2,
      ((mid_bound.contract M (load_size.result M T.cb mem T.b _).2.1).2.1 (farad k hk).2.2.2).2⟩
  have normA : ∀ k, ‖used_mid T mem a_p k‖ = ‖mid (la k)‖ := fun k => norm_used_mid T mem a_p k
  have step2 : ‖Z - S‖ ≤ sz.2.val := by
    refine le_trans ?_ rhosum'
    rw [hZ, hS, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    rw [← sum_range'_Ico, ← hn, ← hL]
    refine List.sum_le_sum fun k hk => ?_
    obtain ⟨-, al1, al2, am, ar0, ad, -⟩ := (fa k hk).1
    obtain ⟨-, bl1, bl2, bm, br0, bd, -⟩ := (fb k hk).1
    set x : ℂ := if T.ca && T.conj_a then (starRingEnd ℂ) (X k) else X k with hx
    have ex : exact_term T X Y k = x * Y k := rfl
    have d1 : ‖x - used_mid T mem a_p k‖ ≤ (la k).rad.val := by
      rw [hx]; unfold used_mid; rw [← hla]; split_ifs
      · rw [← map_sub, RCLike.norm_conj]; exact ad
      · exact ad
    have na : ‖used_mid T mem a_p k‖ ≤ (mid_bound M (load_size M T.ca mem T.a (a_p + k * T.a_ks)).1).val := by
      rw [normA]; exact (norm_mid_le al1 al2 am).trans (midb k hk).1
    have nb : ‖mid (lb k)‖ ≤ (mid_bound M (load_size M T.cb mem T.b (b_p + k * T.b_ks)).1).val :=
      (norm_mid_le bl1 bl2 bm).trans (midb k hk).2
    have id : x * Y k - used_mid T mem a_p k * mid (lb k) =
        used_mid T mem a_p k * (Y k - mid (lb k)) +
          (x - used_mid T mem a_p k) * (mid (lb k) + (Y k - mid (lb k))) := by ring
    rw [ex, id]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_mul na bd (norm_nonneg _) ((norm_nonneg _).trans na)
    · rw [norm_mul]
      exact mul_le_mul d1 ((norm_add_le _ _).trans (add_le_add nb bd)) (norm_nonneg _) ar0
  -- the radius
  have zero_case : sz.1 = float64Zero → S = 0 ∧ mx = 0 ∧ ∀ k ∈ L, ma k * mb k = 0 := by
    intro h
    have M0 : Mv = 0 := by rw [← Mval, h, val_float64Zero]
    have each : ∀ k ∈ L, ma k * mb k = 0 := by
      intro k hk
      have nn : ∀ x ∈ L.map (fun k => ma k * mb k), 0 ≤ x := fun x hx => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
        exact mul_nonneg (ma0 j hj) (mb0 j hj)
      have := List.single_le_sum nn _ (List.mem_map_of_mem (f := fun k => ma k * mb k) hk)
      exact le_antisymm (this.trans (M0 ▸ mprod)) (mul_nonneg (ma0 k hk) (mb0 k hk))
    obtain ⟨⟨z1, z2⟩, z3, z4⟩ := wzero M0
    refine ⟨?_, ?_, each⟩
    · rw [hS]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk' := (memL k).2 hk
      have a := (fa k hk').1
      have b := (fb k hk').1
      rcases mul_eq_zero.1 (each k hk') with z | z
      · have : used_mid T mem a_p k = 0 :=
          norm_eq_zero.1 (by rw [normA, mid_zero_of_words a.l1 a.l2 (z ▸ a.size), norm_zero])
        rw [this, zero_mul]
      · rw [mid_zero_of_words b.l1 b.l2 (z ▸ b.size), mul_zero]
    · apply Complex.ext
      · rw [mxre, z1, z2, add_zero]; rfl
      · rw [mxim, z3, z4, add_zero]; rfl
  have nfu : ((n * (if T.ca && T.cb then 2 else 1) * (if T.ca || T.cb then 72 else 36) + 1 : ℕ) : ℝ)
      = (n : ℝ) * (f : ℝ) * (if T.cx then 72 else 36) + 1 := by
    rw [hfdef]
    unfold TileCall.cx
    push_cast
    ring
  have u2 : u ^ 2 = (2 : ℝ) ^ (-106 : ℤ) := by unfold u; norm_num
  have cval : c.val = ((n : ℝ) * (f : ℝ) * (if T.cx then 72 else 36) + 1) * u ^ 2 := by
    rw [cc.2, nfu, u2]
  have sigval : sig.val = sg := by
    rw [hsig, (grid_sigma.result (by omega)).2, min_eq_left e2040]
  have grid_le : (if T.cx then 3 / 2 * E else E) ≤ sg * c.val :=
    grid_error_paid (zpow_le_zpow_right₀ one_le_two (by omega)) sg_pos.le (show n ≤ 2 ^ 20 by omega)
      (show f ≤ 2 by omega) cval
  have radv : ¬ (sz.1 = float64Zero ∧ sz.2 = float64Zero) →
      (if sz.1 = float64Zero then 0 else sg) * c.val + sz.2.val ≤ rad.val := fun z => by
    have := (radf fin z).2.2.2.2
    rwa [sigval] at this
  have encl : ‖Z - mx‖ ≤ rad.val := by
    by_cases z : sz.1 = float64Zero ∧ sz.2 = float64Zero
    · obtain ⟨S0, x0, -⟩ := zero_case z.1
      have : rad = float64Zero := radz.2 z
      have h := step2
      rw [z.2, S0, val_float64Zero] at h
      rw [x0, this, val_float64Zero]
      exact h
    · have rv := radv z
      have tri : ‖Z - mx‖ ≤ ‖Z - S‖ + ‖S - mx‖ := norm_sub_le_norm_sub_add_norm_sub ..
      by_cases h : sz.1 = float64Zero
      · obtain ⟨S0, x0, -⟩ := zero_case h
        rw [if_pos h, zero_mul, zero_add] at rv
        rw [x0, sub_zero]
        rw [S0, sub_zero] at step2
        exact step2.trans rv
      · rw [if_neg h] at rv
        linarith [gerr.trans grid_le]
  -- the size of the high words
  have Sb : ‖S‖ ≤ (1 + 2 * u) ^ 2 * (sg / 2) := by
    have a : ‖S‖ ≤ (1 + 2 * u) ^ 2 * Mv := by
      rw [hS]
      refine (norm_sum_le _ _).trans ?_
      rw [← sum_range'_Ico, ← hn, ← hL]
      refine le_trans (List.sum_le_sum (g := fun k => (1 + 2 * u) ^ 2 * (ma k * mb k)) fun k hk => ?_) ?_
      · have a := (fa k hk).1
        have b := (fb k hk).1
        rw [norm_mul, normA]
        have := mul_le_mul (norm_mid_le a.l1 a.l2 a.size) (norm_mid_le b.l1 b.l2 b.size) (norm_nonneg _)
          (mul_nonneg (by linarith [u_nonneg]) (ma0 k hk))
        linarith
      · rw [List.sum_map_mul_left]
        exact mul_le_mul_of_nonneg_left mprod (sq_nonneg _)
    have msm' : Mv ≤ sg / 2 := by
      have : 2 * Mv < sg := by rw [hsg, eold]; exact msm
      linarith
    exact a.trans (mul_le_mul_of_nonneg_left msm' (sq_nonneg _))
  have El : E ≤ sg / 1000 := by
    have a : (((last - first) * f : ℕ) : ℝ) ≤ 2 ^ 21 := by
      have : (last - first) * f ≤ 2 ^ 21 := by rcases f12 with h | h <;> rw [h] <;> omega
      exact_mod_cast this
    have u2sg : 0 ≤ u ^ 2 * sg := mul_nonneg (sq_nonneg _) sg_pos.le
    have b := mul_le_mul_of_nonneg_right a u2sg
    have c' := mul_le_mul_of_nonneg_right a etaMin_nonneg
    have d : u ^ 2 * sg ≤ sg / 2 ^ 40 := by
      have : u ^ 2 ≤ 1 / 2 ^ 40 := by unfold u; norm_num
      have := mul_le_mul_of_nonneg_right this sg_pos.le
      linarith
    have et : etaMin ≤ u ^ 2 * sg := by
      have h850 : (2 : ℝ) ^ (-850 : ℤ) ≤ sg := zpow_le_zpow_right₀ one_le_two (by omega)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h850 (sq_nonneg u))
      rw [u2, etaMin_eq, ← zpow_add₀ (two_ne_zero' ℝ)]
      exact zpow_le_zpow_right₀ one_le_two (by norm_num)
    have c'' := mul_le_mul_of_nonneg_left (et.trans d) (show (0 : ℝ) ≤ 2 ^ 21 by positivity)
    rw [hE]
    linarith
  have sgle : sg ≤ 2 ^ (1017 : ℤ) := zpow_le_zpow_right₀ one_le_two (by omega)
  have rb : |wr.1.val| < part_bound := by
    refine high_word_lt sgle sg_pos relow ?_
    have r1 : |mx.re - S.re| ≤ E := by rw [mxre]; exact reerr
    have := abs_sub_abs_le_abs_sub mx.re S.re
    rw [mxre] at this r1
    have := (Complex.abs_re_le_norm S).trans Sb
    linarith
  have ib : |wi.1.val| < part_bound := by
    by_cases h : T.cx = true
    · refine high_word_lt sgle sg_pos imlow ?_
      have r1 := imerr h
      have := abs_sub_abs_le_abs_sub (wi.1.val + wi.2.val) S.im
      have := (Complex.abs_im_le_norm S).trans Sb
      linarith
    · have zw : wi = (float64Zero, float64Zero) := by rw [hwi, if_neg h]
      rw [zw]
      show |float64Zero.val| < part_bound
      rw [val_float64Zero, abs_zero]
      unfold part_bound
      exact mul_pos (by norm_num) (zpow_pos two_pos _)
  refine ⟨?_, ?_⟩
  · rw [out]
    refine ⟨rad0, ?_, fun cf => ?_, fun _ => ?_, fun _ k hk => ?_, fun h => ?_⟩
    · show EnclosesC _ Z
      have n1 : Normal wr.1 wr.2 := ⟨fun _ => ⟨re2, relow⟩, fun _ => re1⟩
      have n2 : Normal wi.1 wi.2 := ⟨fun _ => ⟨im2, imlow⟩, fun _ => im1⟩
      refine enclosesC_of_parts (δ := Z - mx) (e₁ := 0) (e₂ := 0) fin n1 n2 (fun _ => ?_) (fun _ => ?_) le_rfl le_rfl ?_
      · rw [Complex.sub_re, mxre]
        simp
      · rw [Complex.sub_im, mxim]
        simp
      · rw [add_zero, add_zero]; exact encl
    · have zw : wi = (float64Zero, float64Zero) := by rw [hwi, cf]; rfl
      show wi.1 = float64Zero ∧ wi.2 = float64Zero
      rw [zw]
      exact ⟨rfl, rfl⟩
    · exact ⟨re1, im1, ⟨fun _ => ⟨re2, relow⟩, fun _ => re1⟩, ⟨fun _ => ⟨im2, imlow⟩, fun _ => im1⟩, rb, ib⟩
    · exact ⟨(fa k ((memL k).2 hk)).1.fin, (fb k ((memL k).2 hk)).1.fin⟩
    · have h : rad = float64Zero := h
      obtain ⟨z1, z2⟩ := radz.1 h
      have M0 : Mv = 0 := by rw [← Mval, z1, val_float64Zero]
      obtain ⟨-, -, each⟩ := zero_case z1
      obtain ⟨⟨w1, w2⟩, w3, w4⟩ := wzero M0
      have z : (float64Zero).IsFin := trivial
      refine ⟨?_, fun k hk => ?_⟩
      · simp only [zero_ball, ComplexBall.mk.injEq]
        exact ⟨eq_of_isFin_val re1 z w1, eq_of_isFin_val re2 z w2, eq_of_isFin_val im1 z w3,
          eq_of_isFin_val im2 z w4, h⟩
      have hk' := (memL k).2 hk
      have a := (fa k hk').1
      have b := (fb k hk').1
      have u1 : (1 : ℝ) ≤ 1 + 2 * u := by linarith [u_nonneg]
      have nn : ∀ x ∈ L.map (fun k : ℕ => (mid_bound M (load_size M T.ca mem T.a (a_p + k * T.a_ks)).1).val * (lb k).rad.val +
          (la k).rad.val * ((mid_bound M (load_size M T.cb mem T.b (b_p + k * T.b_ks)).1).val + (lb k).rad.val)), 0 ≤ x := by
        intro x hx
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
        have p1 := (mul_nonneg (show (0 : ℝ) ≤ 1 + 2 * u by linarith [u_nonneg]) (ma0 j hj)).trans (midb j hj).1
        have p2 := (mul_nonneg (show (0 : ℝ) ≤ 1 + 2 * u by linarith [u_nonneg]) (mb0 j hj)).trans (midb j hj).2
        have q1 := (fa j hj).1.rad0
        have q2 := (fb j hj).1.rad0
        positivity
      have le0 := (List.single_le_sum nn _ (List.mem_map_of_mem (f := fun k : ℕ =>
        (mid_bound M (load_size M T.ca mem T.a (a_p + k * T.a_ks)).1).val * (lb k).rad.val +
        (la k).rad.val * ((mid_bound M (load_size M T.cb mem T.b (b_p + k * T.b_ks)).1).val + (lb k).rad.val)) hk')).trans
        rhosum'
      rw [z2, val_float64Zero] at le0
      have ga := le_trans (le_mul_of_one_le_left (ma0 k hk') u1) (midb k hk').1
      have gb := le_trans (le_mul_of_one_le_left (mb0 k hk') u1) (midb k hk').2
      have t1 := mul_nonneg ((ma0 k hk').trans ga) b.rad0
      have t2 := mul_nonneg a.rad0 (add_nonneg ((mb0 k hk').trans gb) b.rad0)
      exact zero_factor a b ga gb (each k hk') (by linarith) (by linarith)
  · intro before group after split
    exact reord before group after split

end OneSum

/-- One sum over the terms `first ≤ k < last` for one entry: steps 1 to 6 of the page. `a_p`, `b_p` are the places of
the term 0. The vote may skip a term only if the high words of the right factor of this thread are 0.

Proof: the second pass is written as a list of calls of `grid_fma`, where a skipped term stands as a term of words 0
(`OneSum.run_project`, `OneSum.groups_project`). RND-25 (`rnd_25`) gives the words of each part of the result and their
distance from the sum of the midpoints (`OneSum.grid_part`), `size_pass.result` and step 2 the rest of the radius
(`OneSum.part_core`). RND-26 is not used. -/
theorem part_ball.result (M : ArithModel) (T : TileCall) (mem : Memory) (voted : ℕ → Prop) (a_p b_p : ℤ)
    (first last : ℕ) (X Y : ℕ → ℂ) (n_small : last - first < 2 ^ 20)
    (a_ok : ∀ k ∈ Finset.Ico first last, StoredLow T.ca mem T.a (a_p + k * T.a_ks) (X k))
    (b_ok : ∀ k ∈ Finset.Ico first last, StoredLow T.cb mem T.b (b_p + k * T.b_ks) (Y k))
    (vote_ok : ∀ k ∈ Finset.Ico first last, ¬ voted k →
      (loadB T mem b_p k).hi = float64Zero ∧ (loadB T mem b_p k).ihi = float64Zero) :
    Result T.cx (loadA T mem a_p) (loadB T mem b_p) (exact_term T X Y) first last part_bound
      (part_ball M T mem voted a_p b_p first last) := by
  by_cases fin : (part_ball M T mem voted a_p b_p first last).rad.IsFin
  · exact (OneSum.part_core M T mem voted a_p b_p first last X Y n_small a_ok b_ok vote_ok fin).1
  have radii : ∀ k ∈ List.range' first (last - first),
      NonNegOrInf (load_size M T.ca mem T.a (a_p + k * T.a_ks)).2 ∧
      NonNegOrInf (load_size M T.cb mem T.b (b_p + k * T.b_ks)).2 := fun k hk => by
    have hk' : k ∈ Finset.Ico first last := by
      rw [List.mem_range'_1] at hk; rw [Finset.mem_Ico]; omega
    rw [(load_size.result M T.ca mem T.a _).1, (load_size.result M T.cb mem T.b _).1]
    exact ⟨(a_ok k hk').1.1, (b_ok k hk').1.1⟩
  have spc := (size_pass.result M T mem a_p b_p _ radii).2.1
  have cc := grid_error_factor.result M T.ca T.cb n_small
  have s0 : ∀ e, NonNegOrInf (grid_sigma e) := fun e => by
    unfold grid_sigma
    split_ifs with h
    · exact nonNegOrInf_of_fin trivial (zpow_nonneg two_pos.le _)
    · exact nonNegOrInf_zero
  have c0 : NonNegOrInf (grid_error_factor M T.ca T.cb (last - first)) := nonNegOrInf_of_fin cc.1 (by
    rw [cc.2]; exact mul_nonneg (Nat.cast_nonneg _) (zpow_nonneg two_pos.le _))
  have rad0 : NonNegOrInf (part_ball M T mem voted a_p b_p first last).rad :=
    (entry_radius.result M spc (s0 _) c0).1
  refine ⟨rad0, EnclosesC.of_not_isFin _ rad0 fin, fun cf => ?_, fun h => absurd h fin, fun h => absurd h fin,
    fun h => absurd (by rw [h]; trivial) fin⟩
  unfold part_ball finish
  dsimp only
  rw [cf]
  exact ⟨rfl, rfl⟩

/-- Conclusion 6 of the page: if the radius of the sum is finite, then every call of `sum_exact_ordered` for this sum
gets two finite numbers, the second one not larger than the first. Step 5 of the page. -/
theorem part_ball.ordered (M : ArithModel) (T : TileCall) (mem : Memory) (voted : ℕ → Prop) (a_p b_p : ℤ)
    (first last : ℕ) (X Y : ℕ → ℂ) (n_small : last - first < 2 ^ 20)
    (a_ok : ∀ k ∈ Finset.Ico first last, StoredLow T.ca mem T.a (a_p + k * T.a_ks) (X k))
    (b_ok : ∀ k ∈ Finset.Ico first last, StoredLow T.cb mem T.b (b_p + k * T.b_ks) (Y k))
    (vote_ok : ∀ k ∈ Finset.Ico first last, ¬ voted k →
      (loadB T mem b_p k).hi = float64Zero ∧ (loadB T mem b_p k).ihi = float64Zero)
    (fin : (part_ball M T mem voted a_p b_p first last).rad.IsFin) :
    OrderedCalls M T mem voted a_p b_p first last :=
  (OneSum.part_core M T mem voted a_p b_p first last X Y n_small a_ok b_ok vote_ok fin).2

private lemma sum_exact_zero (M : ArithModel) : sum_exact M float64Zero float64Zero = (float64Zero, float64Zero) := by
  rcases out : sum_exact M float64Zero float64Zero with ⟨s, e⟩
  obtain ⟨hs, -, he, -, hf⟩ := sum_exact.contract M out
  have z : float64Zero.IsFin := trivial
  have s0 : s = float64Zero := by
    rw [hs, add_rn_finite M z z, val_float64Zero, add_zero]
    exact roundRNVal_eq_self M isFloat64_zero
  have sf : s.IsFin := by rw [s0]; exact z
  have ef : e.IsFin := hf sf (by rw [val_float64Zero, abs_zero]; exact lt_of_lt_of_le one_pos one_le_omegaMax)
  have v := (he ef).2.1
  rw [s0, val_float64Zero, zero_add, add_zero] at v
  rw [s0, eq_of_isFin_val ef z (by rw [v, val_float64Zero])]

private lemma pair_sum_zero (M : ArithModel) :
    pair_sum M float64Zero float64Zero float64Zero float64Zero = (float64Zero, float64Zero) := by
  have z : float64Zero.IsFin := trivial
  have a : M.add_rn float64Zero float64Zero = float64Zero := by
    rw [add_rn_finite M z z, val_float64Zero, add_zero]
    exact roundRNVal_eq_self M isFloat64_zero
  rw [pair_sum_def, sum_exact_zero]
  simp only [a, sum_exact_zero]

/-- With no term the sum is `(0, 0, 0)`: the radius is 0 and so are all words (conclusion 5 of the page for `K = 0`,
and for the parts of the split form that get no term). -/
theorem part_ball.empty (M : ArithModel) (T : TileCall) (mem : Memory) (voted : ℕ → Prop) (a_p b_p : ℤ) (first : ℕ) :
    part_ball M T mem voted a_p b_p first first = zero_ball := by
  have z : float64Zero.IsFin := trivial
  have sizes : size_pass M T mem a_p b_p (List.range' first (first - first)) = (float64Zero, float64Zero) := by
    rw [Nat.sub_self]; rfl
  have groups : renorm_groups (renorm_every T.ca T.cb) first first = [] := by
    have pos : 0 < renorm_every T.ca T.cb := by unfold renorm_every; split_ifs <;> norm_num
    unfold renorm_groups
    rw [Nat.sub_self, Nat.zero_add, Nat.div_eq_of_lt (by omega), List.range_zero, List.map_nil]
  have exponent : 1 ≤ grid_exponent_uncapped float64Zero :=
    le_trans (by norm_num) (grid_exponent_uncapped.result nonNegOrInf_zero).1
  obtain ⟨sigma_fin, sigma_val⟩ := grid_sigma.result exponent
  have three_halves : float64ThreeHalves.IsFin := trivial
  have shift_fin : (M.mul_rn float64ThreeHalves (grid_sigma (grid_exponent_uncapped float64Zero))).IsFin := by
    rw [mul_rn_finite M three_halves sigma_fin]
    refine (roundRNVal_isFin_iff M).2 (abs_rn_le_omegaMax M (le_trans ?_ one_le_omegaMax))
    have le : min (grid_exponent_uncapped float64Zero) 2040 - 1023 ≤ -1 := by
      have e : grid_exponent_uncapped float64Zero = 173 := by
        have tiny : |(0 : ℝ)| < 2 ^ (-1022 : ℤ) := by rw [abs_zero]; exact zpow_pos two_pos _
        simp only [grid_exponent_uncapped, float64Zero, float64ExpField, if_pos tiny]
        norm_num
      rw [e]; norm_num
    have small : (2 : ℝ) ^ (min (grid_exponent_uncapped float64Zero) 2040 - 1023) ≤ 2 ^ (-1 : ℤ) :=
      zpow_le_zpow_right₀ one_le_two le
    rw [show float64ThreeHalves.val = (3 : ℝ) / 2 from rfl, sigma_val, abs_of_nonneg (by positivity)]
    rw [show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num] at small
    linarith
  have cancel : ∀ s : Float64Val, s.IsFin → M.sub_rn s s = float64Zero := fun s fs => by
    rw [sub_rn_finite M fs fs, sub_self]
    exact roundRNVal_eq_self M isFloat64_zero
  unfold part_ball finish
  dsimp only
  rw [sizes, groups]
  simp only [grid_pass, List.foldl_nil, grid_start, cancel _ shift_fin, sum_exact_zero, ite_self, entry_radius,
    and_self, if_true, zero_ball]

/-- With `K = 0` every thread has the ball `(0, 0, 0)`, in both forms. -/
lemma thread_ball.empty (M : ArithModel) (T : TileCall) (f : Form) (bx bcol z : ℕ) (mem : Memory) (w lane ti tj : ℕ)
    (depth : T.depth = 0) : thread_ball M T f bx bcol z mem w lane ti tj = zero_ball := by
  have first : k_begin f T.depth w = 0 := by unfold k_begin; rw [depth]; simp
  have last : k_end f T.depth w = 0 := by unfold k_end; rw [depth]; simp
  unfold thread_ball
  rw [first, last]
  exact part_ball.empty M T mem _ _ _ 0

/-- A ball `(0, 0, 0)` of another group is left out (line 278). -/
private lemma merge_step_zero (M : ArithModel) (v : ComplexBall) : merge_step M v zero_ball = v := by
  have z : float64Zero.IsFin := trivial
  have m : mag_C M zero_ball = float64Zero := (mag_C.contract M zero_ball).2.2 z z val_float64Zero val_float64Zero
  unfold merge_step
  rw [if_pos ⟨m, rfl⟩]

/-- A rounded sum of two finite numbers is finite and not larger than a power of two that bounds the exact sum. -/
private lemma add_rn_le_zpow (M : ArithModel) {a b : Float64Val} (fa : a.IsFin) (fb : b.IsFin) {e : ℤ}
    (lo : -1074 ≤ e) (hi : e ≤ 1023) (le : |a.val| + |b.val| ≤ 2 ^ e) :
    (M.add_rn a b).IsFin ∧ |(M.add_rn a b).val| ≤ 2 ^ e := by
  have h : |M.rn (a.val + b.val)| ≤ 2 ^ e :=
    abs_rn_le_of_abs_le M (isFloat64_zpow lo hi).1 (le_trans (abs_add_le _ _) le)
  have f : (M.add_rn a b).IsFin := (add_rn_isFin_iff M).2 ⟨fa, fb, le_trans h (two_zpow_le_omegaMax hi)⟩
  exact ⟨f, by rw [add_rn_val M f]; exact h⟩

/-- The high word of a sum of two pairs that are not too large is finite, and at most `1.1` times their sizes. -/
private lemma pair_sum_bounded (M : ArithModel) {ah al bh bl h l : Float64Val} (out : pair_sum M ah al bh bl = (h, l))
    (fa : ah.IsFin) (fa' : al.IsFin) (fb : bh.IsFin) (fb' : bl.IsFin) (sa : |al.val| ≤ u * |ah.val|)
    (sb : |bl.val| ≤ u * |bh.val|) (room : |ah.val| + |bh.val| ≤ 2 ^ (1019 : ℤ)) :
    h.IsFin ∧ Normal h l ∧ |h.val| ≤ 11 / 10 * (|ah.val| + |bh.val|) := by
  have pow : ∀ k : ℤ, (0 : ℝ) < 2 ^ k := fun k => zpow_pos two_pos k
  have u0 := u_nonneg
  have um : u * (2 : ℝ) ^ (1019 : ℤ) = 2 ^ (966 : ℤ) := by
    rw [u_eq, ← zpow_add₀ (two_ne_zero' ℝ)]; norm_num
  have d : ∀ k : ℤ, (2 : ℝ) ^ (k + 1) = 2 ^ k + 2 ^ k := fun k => by
    rw [zpow_add_one₀ (two_ne_zero' ℝ)]; ring
  have mono : ∀ {i j : ℤ}, i ≤ j → (2 : ℝ) ^ i ≤ 2 ^ j := fun h => zpow_le_zpow_right₀ one_le_two h
  have low : |al.val| + |bl.val| ≤ 2 ^ (966 : ℤ) := by
    rw [← um]
    refine le_trans (add_le_add sa sb) ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left room u0
  -- the steps of `pair_sum`
  have steps := out
  rw [pair_sum_def] at steps
  rcases h1 : sum_exact M ah bh with ⟨s, e⟩
  rw [h1] at steps
  have p1 := sum_exact.contract M h1
  obtain ⟨sf, sle⟩ := add_rn_le_zpow M fa fb (e := 1019) (by norm_num) (by norm_num) room
  rw [← p1.1] at sf sle
  have bh_lt : |bh.val| < omegaMax :=
    lt_of_le_of_lt (le_trans (le_add_of_nonneg_left (abs_nonneg _)) room)
      (lt_of_lt_of_le (zpow_lt_zpow_right₀ one_lt_two (show (1019 : ℤ) < 1020 by norm_num))
        (two_zpow_le_omegaMax (by norm_num)))
  have ef := p1.2.2.2.2 sf bh_lt
  have ele : |e.val| ≤ 2 ^ (966 : ℤ) := by
    rw [← um]
    exact le_trans (p1.2.2.1 ef).2.2 (mul_le_mul_of_nonneg_left sle u0)
  obtain ⟨wf, wle⟩ := add_rn_le_zpow M fa' fb' (e := 966) (by norm_num) (by norm_num) low
  obtain ⟨tf, tle⟩ := add_rn_le_zpow M ef wf (e := 967) (by norm_num) (by norm_num)
    (by rw [show (967 : ℤ) = 966 + 1 by norm_num, d]; exact add_le_add ele wle)
  obtain ⟨hf, -⟩ := add_rn_le_zpow M sf tf (e := 1020) (by norm_num) (by norm_num)
    (by rw [show (1020 : ℤ) = 1019 + 1 by norm_num, d]; exact add_le_add sle (le_trans tle (mono (by norm_num))))
  rw [← (sum_exact.contract M steps).1] at hf
  -- the bounds
  have c := pair_sum.contract M out
  have lows : ∀ {x y : Float64Val}, |y.val| ≤ u * |x.val| → |x.val| ≤ 2 ^ (1019 : ℤ) → |y.val| ≤ 2 ^ (1000 : ℤ) :=
    fun s b => le_trans s (le_trans (mul_le_mul_of_nonneg_left b u0) (um.le.trans (mono (by norm_num))))
  have ab : |ah.val| ≤ 2 ^ (1019 : ℤ) := le_trans (le_add_of_nonneg_right (abs_nonneg _)) room
  have bb : |bh.val| ≤ 2 ^ (1019 : ℤ) := le_trans (le_add_of_nonneg_left (abs_nonneg _)) room
  obtain ⟨lf, lle, -, err⟩ := c.2.2 hf (lows sa ab) (lows sb bb)
  have two : ∀ {x y : Float64Val}, |y.val| ≤ u * |x.val| → |y.val| ≤ 2 * u * |x.val| := fun {x _} s =>
    le_trans s (by have := mul_nonneg u0 (abs_nonneg x.val); linarith)
  have err' := err (two sa) (two sb)
  refine ⟨hf, ⟨fun _ => ⟨lf, lle⟩, c.1⟩, ?_⟩
  have t1 : |ah.val + al.val + bh.val + bl.val| ≤ (1 + u) * (|ah.val| + |bh.val|) := by
    have t := abs_add_le (ah.val + al.val + bh.val) bl.val
    have t' := abs_add_le (ah.val + al.val) bh.val
    have t'' := abs_add_le ah.val al.val
    linarith
  have t2 := abs_sub_abs_le_abs_sub (h.val + l.val) (ah.val + al.val + bh.val + bl.val)
  have t3 := abs_sub_abs_le_abs_add h.val l.val
  have us : u ≤ 1 / 100 := le_trans u_le (by norm_num)
  have S0 : 0 ≤ |ah.val| + |bh.val| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have key : (1 - u) * |h.val| ≤ (1 + u + 4 * u ^ 2) * (|ah.val| + |bh.val|) := by linarith
  have coef : 1 + u + 4 * u ^ 2 ≤ (1 - u) * (11 / 10) := by
    have : u ^ 2 ≤ (1 / 100) ^ 2 := pow_le_pow_left₀ u0 us 2
    norm_num at this
    linarith only [this, us]
  have := le_trans key (mul_le_mul_of_nonneg_right coef S0)
  rw [mul_assoc] at this
  exact le_of_mul_le_mul_left this (sub_pos.2 (lt_of_le_of_lt us (by norm_num)))

/-- The radius of `ball_add_CC` is at least the sum of the two radii. -/
private lemma ball_add_CC_rad (M : ArithModel) (a b : ComplexBall) (fr : (ball_add_CC M a b).rad.IsFin) :
    a.rad.val + b.rad.val ≤ (ball_add_CC M a b).rad.val := by
  have hrad : (ball_add_CC M a b).rad =
      M.fma_ru (M.add_ru (mag_C M a) (mag_C M b)) float64Pow2Neg104 (M.add_ru a.rad b.rad) := by rw [ball_add_CC_def]
  rw [hrad] at fr ⊢
  obtain ⟨h1, -, h2⟩ := fma_ru_isFin_args M fr
  have m0 : ∀ x : ComplexBall, (mag_C M x).IsFin → 0 ≤ (mag_C M x).val := fun x f =>
    le_trans (add_nonneg (abs_nonneg _) (abs_nonneg _)) ((mag_C.contract M x).2.1 f).2.2.1
  have s0 : 0 ≤ (M.add_ru (mag_C M a) (mag_C M b)).val :=
    le_trans (add_nonneg (m0 a (add_ru_isFin_args M h1).1) (m0 b (add_ru_isFin_args M h1).2)) (le_add_ru_val M h1)
  have c0 : 0 ≤ float64Pow2Neg104.val := zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _
  have l2 := le_add_ru_val M h2
  have l3 := le_fma_ru_val M fr
  have := mul_nonneg s0 c0
  linarith

/-- One part is added to the sum of the parts before it. -/
private lemma merge_step_result (M : ArithModel) {cx : Bool} {la lb : ℕ → ComplexBall} {term : ℕ → ℂ}
    {first md last : ℕ} {b B : ℝ} {v y : ComplexBall} (h1 : first ≤ md) (h2 : md ≤ last)
    (hv : Result cx la lb term first md b v) (hy : Result cx la lb term md last B y)
    (room : b + B ≤ 2 ^ (1019 : ℤ)) :
    Result cx la lb term first last (11 / 10 * (b + B)) (merge_step M v y) := by
  have split : ∀ k ∈ Finset.Ico first last, k ∈ Finset.Ico first md ∨ k ∈ Finset.Ico md last := fun k hk => by
    rw [Finset.mem_Ico] at hk
    rw [Finset.mem_Ico, Finset.mem_Ico]
    omega
  have sum : ∑ k ∈ Finset.Ico first last, term k =
      ∑ k ∈ Finset.Ico first md, term k + ∑ k ∈ Finset.Ico md last, term k :=
    (Finset.sum_Ico_consecutive term h1 h2).symm
  unfold merge_step
  split_ifs with skip
  · -- the part is left out: it is `(0, 0, 0)` and its sum is 0
    obtain ⟨y0, -⟩ := hy.zero skip.2
    have none_ : ∑ k ∈ Finset.Ico md last, term k = 0 := by
      have e := hy.encloses
      rw [y0] at e
      have f := (e.finite (a := zero_ball) trivial trivial trivial).2.2.2.2
      have m : mid zero_ball = 0 := by
        apply Complex.ext <;> simp [mid, zero_ball, val_float64Zero]
      change ‖_ - mid zero_ball‖ ≤ zero_ball.rad.val at f
      rw [m, sub_zero, show zero_ball.rad.val = 0 from val_float64Zero] at f
      exact norm_le_zero_iff.1 f
    have yfin : y.rad.IsFin := by rw [skip.2]; trivial
    refine ⟨hv.rad_sign, ?_, hv.real_words, fun fr => ?_, fun fr k hk => ?_, fun z0 => ?_⟩
    · rw [sum, none_, add_zero]; exact hv.encloses
    · obtain ⟨w1, w2, w3, w4, w5, w6⟩ := hv.words fr
      obtain ⟨-, -, -, -, y5, -⟩ := hy.words yfin
      have B0 : 0 ≤ B := le_trans (abs_nonneg _) y5.le
      have le : b ≤ 11 / 10 * (b + B) := by
        have := le_trans (abs_nonneg _) w5.le
        linarith
      exact ⟨w1, w2, w3, w4, lt_of_lt_of_le w5 le, lt_of_lt_of_le w6 le⟩
    · rcases split k hk with hk | hk
      · exact hv.factors fr k hk
      · exact hy.factors yfin k hk
    · obtain ⟨v0, z1⟩ := hv.zero z0
      refine ⟨v0, fun k hk => ?_⟩
      rcases split k hk with hk | hk
      · exact z1 k hk
      · exact (hy.zero skip.2).2 k hk
  · -- the part is added by `ball_add_CC`
    have c := ball_add_CC.contract M v y
    have enc := c.1 _ _ (enclosesLow_of_encloses hv.encloses) (enclosesLow_of_encloses hy.encloses)
    rw [← sum] at enc
    have nn := c.2.1 hv.rad_sign hy.rad_sign
    refine ⟨nn, enc, fun real => ?_, fun fr => ?_, fun fr k hk => ?_, fun z0 => ?_⟩
    · obtain ⟨a1, a2⟩ := hv.real_words real
      obtain ⟨b1, b2⟩ := hy.real_words real
      have e : ((ball_add_CC M v y).ihi, (ball_add_CC M v y).ilo) = (float64Zero, float64Zero) := by
        rw [ball_add_CC_def]
        dsimp only
        rw [a1, a2, b1, b2, pair_sum_zero]
      exact Prod.mk.inj e
    · obtain ⟨vr, yr, -⟩ := c.2.2.1 fr
      obtain ⟨v1, v2, v3, v4, v5, v6⟩ := hv.words vr
      obtain ⟨y1, y2, y3, y4, y5, y6⟩ := hy.words yr
      have out : pair_sum M v.hi v.lo y.hi y.lo = ((ball_add_CC M v y).hi, (ball_add_CC M v y).lo) := by
        rw [ball_add_CC_def]
      have out' : pair_sum M v.ihi v.ilo y.ihi y.ilo = ((ball_add_CC M v y).ihi, (ball_add_CC M v y).ilo) := by
        rw [ball_add_CC_def]
      obtain ⟨f, n, le⟩ := pair_sum_bounded M out v1 (v3.1 v1).1 y1 (y3.1 y1).1 (v3.1 v1).2 (y3.1 y1).2
        (le_trans (add_le_add v5.le y5.le) room)
      obtain ⟨f', n', le'⟩ := pair_sum_bounded M out' v2 (v4.1 v2).1 y2 (y4.1 y2).1 (v4.1 v2).2 (y4.1 y2).2
        (le_trans (add_le_add v6.le y6.le) room)
      refine ⟨f, f', n, n', lt_of_le_of_lt le ?_, lt_of_le_of_lt le' ?_⟩
      · exact mul_lt_mul_of_pos_left (add_lt_add v5 y5) (by norm_num)
      · exact mul_lt_mul_of_pos_left (add_lt_add v6 y6) (by norm_num)
    · obtain ⟨vr, yr, -⟩ := c.2.2.1 fr
      rcases split k hk with hk | hk
      · exact hv.factors vr k hk
      · exact hy.factors yr k hk
    · -- a radius 0 is not possible here: the added part would be `(0, 0, 0)` and left out
      have fr : (ball_add_CC M v y).rad.IsFin := by rw [z0]; trivial
      obtain ⟨vr, yr, -⟩ := c.2.2.1 fr
      have le := ball_add_CC_rad M v y fr
      rw [z0, val_float64Zero] at le
      have p : ∀ {a : Float64Val}, NonNegOrInf a → a.IsFin → 0 ≤ a.val := fun h f => h.2 f
      have r0 : y.rad = float64Zero := eq_of_isFin_val yr trivial (by
        rw [val_float64Zero]
        have := p hv.rad_sign vr
        have := p hy.rad_sign yr
        linarith)
      obtain ⟨y0, -⟩ := hy.zero r0
      refine absurd ⟨?_, r0⟩ skip
      rw [y0]
      exact (mag_C.contract M zero_ball).2.2 trivial trivial val_float64Zero val_float64Zero

/-- Step 7 of the page: the four parts, joined by group 0, satisfy the conclusions for the whole sum. The four ranges are
`0 ≤ k < depth` cut in four. A part that is left out has radius 0, so it is `(0, 0, 0)` and its sum is 0. The others are
added by `ball_add_CC` (`ball_add_CC.contract`, `pair_sum.contract`). -/
theorem merge.result (M : ArithModel) (cx : Bool) (la lb : ℕ → ComplexBall) (term : ℕ → ℂ) (depth : ℕ)
    (part : ℕ → ComplexBall)
    (parts : ∀ w < 4,
      Result cx la lb term (k_begin split_form depth w) (k_end split_form depth w) part_bound (part w)) :
    Result cx la lb term 0 depth whole_bound ([part 1, part 2, part 3].foldl (merge_step M) (part 0)) := by
  -- the four ranges are `c 0 ≤ k < c 1`, ..., `c 3 ≤ k < c 4` with `c 0 = 0` and `c 4 = depth`
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℕ, c = fun w => min depth (w * ((depth + 31) / 32 * 8)) := ⟨_, rfl⟩
  have begin_ : ∀ w, k_begin split_form depth w = c w := fun w => by rw [hc]; rfl
  have end_ : ∀ w, k_end split_form depth w = c (w + 1) := fun w => by
    have e : k_end split_form depth w = min depth (k_begin split_form depth w + (depth + 31) / 32 * 8) := rfl
    rw [e, begin_, hc]
    dsimp only
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have mono : ∀ w, c w ≤ c (w + 1) := fun w => by
    rw [hc]; exact min_le_min le_rfl (Nat.mul_le_mul_right _ (Nat.le_succ w))
  have c0 : c 0 = 0 := by rw [hc]; simp
  have c4 : c 4 = depth := by rw [hc]; dsimp only; omega
  have p : ∀ w < 4, Result cx la lb term (c w) (c (w + 1)) part_bound (part w) := fun w hw => by
    rw [← begin_, ← end_]; exact parts w hw
  have B : part_bound = 51 / 100 * 2 ^ (1017 : ℤ) := rfl
  have W : (2 : ℝ) ^ (1019 : ℤ) = 4 * 2 ^ (1017 : ℤ) := by
    rw [show (1019 : ℤ) = 2 + 1017 by norm_num, zpow_add₀ (two_ne_zero' ℝ)]; norm_num
  have pos : (0 : ℝ) < 2 ^ (1017 : ℤ) := zpow_pos two_pos _
  have r1 := merge_step_result M (mono 0) (mono 1) (p 0 (by norm_num)) (p 1 (by norm_num))
    (by rw [B, W]; generalize (2 : ℝ) ^ (1017 : ℤ) = x at pos ⊢; linarith only [pos])
  have r2 := merge_step_result M (le_trans (mono 0) (mono 1)) (mono 2) r1 (p 2 (by norm_num))
    (by rw [B, W]; generalize (2 : ℝ) ^ (1017 : ℤ) = x at pos ⊢; linarith only [pos])
  have r3 := merge_step_result M (le_trans (mono 0) (le_trans (mono 1) (mono 2))) (mono 3) r2 (p 3 (by norm_num))
    (by rw [B, W]; generalize (2 : ℝ) ^ (1017 : ℤ) = x at pos ⊢; linarith only [pos])
  rw [c0, c4] at r3
  refine r3.mono ?_
  have wb : whole_bound = 2 ^ (1019 : ℤ) := rfl
  rw [B, wb, W]
  generalize (2 : ℝ) ^ (1017 : ℤ) = x at pos ⊢
  linarith only [pos]

/-! ### The shared memory gives back what was written -/

lemma shared_place_lt {f : Form} {g ti tj fi lane : ℕ} (hg : g < 3) (hti : ti < f.rt) (htj : tj < f.ct)
    (hfi : fi < 5) (hl : lane < 32) : shared_place f g ti tj fi lane < shared_size f :=
  place_lt hl (place_lt hfi (place_lt htj (place_lt hti hg)))

private lemma mem_share_steps {f : Form} {s : ℕ × ℕ × ℕ} :
    s ∈ share_steps f ↔ s.1 < f.rt ∧ s.2.1 < f.ct ∧ s.2.2 < 5 := by
  obtain ⟨a, b, c⟩ := s
  simp only [share_steps, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨x, hx, y, hy, z, hz, rfl, rfl, rfl⟩
    exact ⟨hx, hy, hz⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨a, h1, b, h2, c, h3, rfl, rfl, rfl⟩

/-- Every number that groups 1 to 3 write stands at its place after the barrier. -/
theorem share.result (f : Form) (part : ℕ → ℕ → ℕ → ℕ → ComplexBall) {array} (h : array ∈ share f part)
    {g ti tj fi lane : ℕ} (hg : g < 3) (hti : ti < f.rt) (htj : tj < f.ct) (hfi : fi < 5) (hl : lane < 32) :
    array ⟨shared_place f g ti tj fi lane, shared_place_lt hg hti htj hfi hl⟩ =
      word_of (part (g + 1) lane ti tj) fi := by
  obtain ⟨start, -, h⟩ := Prog.mem_bind.1 h
  have inv := Prog.foldlM_inv
    (f := fun old (s : ℕ × ℕ × ℕ) => write_shared old (share_write f part s.1 s.2.1 s.2.2))
    (fun done new => (∀ s ∈ done, s ∈ share_steps f) → ∀ s ∈ done, ∀ g lane, g < 3 → lane < 32 →
      ∀ j : Fin (shared_size f), j.val = shared_place f g s.1 s.2.1 s.2.2 lane →
        new j = word_of (part (g + 1) lane s.1 s.2.1) s.2.2) (share_steps f) start array ?_ (by simp) h
  · exact inv (fun _ m => m) (ti, tj, fi) (mem_share_steps.2 ⟨hti, htj, hfi⟩) g lane hg hl _ rfl
  intro done x rest old new split ih wr all s hs g lane hg hl j hj
  have hx : x ∈ share_steps f := all x (by simp)
  obtain ⟨x1, x2, x3⟩ := mem_share_steps.1 hx
  obtain ⟨s1, s2, s3⟩ := mem_share_steps.1 (all s hs)
  have bounds : ∀ τ j v, share_write f part x.1 x.2.1 x.2.2 τ = some (j, v) → j < shared_size f := by
    intro τ j v e
    unfold share_write at e
    split_ifs at e with hτ
    cases e
    exact shared_place_lt (by have := τ.isLt; omega) x1 x2 x3 (Nat.mod_lt _ (by norm_num))
  rcases wr bounds j with ⟨τ, e⟩ | ⟨none_writes, keep⟩
  · unfold share_write at e
    split_ifs at e with hτ
    rw [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨e1, e2⟩ := e
    rw [hj] at e1
    unfold shared_place at e1
    obtain ⟨e3, e4⟩ := unique_div (Nat.mod_lt _ (by norm_num)) hl e1
    obtain ⟨e5, e6⟩ := unique_div x3 s3 e3
    obtain ⟨e7, e8⟩ := unique_div x2 s2 e5
    obtain ⟨e9, e10⟩ := unique_div x1 s1 e7
    rw [← e2, ← e4, ← e6, ← e8, ← e10, show g + 1 = τ.val / 32 by omega]
  · rcases List.mem_append.1 hs with hs' | hs'
    · rw [keep]
      exact ih (fun t ht => all t (List.mem_append_left _ ht)) s hs' g lane hg hl j hj
    · rw [List.mem_singleton] at hs'
      subst hs'
      have τlt : 32 * (g + 1) + lane < 128 := by omega
      refine absurd ?_ (none_writes ⟨32 * (g + 1) + lane, τlt⟩ (word_of (part (g + 1) lane s.1 s.2.1) s.2.2))
      have d : (32 * (g + 1) + lane) / 32 = g + 1 := by omega
      have m : (32 * (g + 1) + lane) % 32 = lane := by omega
      simp only [share_write, d, m, Nat.add_sub_cancel, if_pos (Nat.succ_pos g), hj]

/-- A thread of group 0 reads the ball of its own number. -/
theorem read_partial.result (f : Form) (part : ℕ → ℕ → ℕ → ℕ → ComplexBall) {array} (h : array ∈ share f part)
    {g ti tj lane : ℕ} (hg : g < 3) (hti : ti < f.rt) (htj : tj < f.ct) (hl : lane < 32) {y : ComplexBall}
    (hy : y ∈ read_partial f array g ti tj lane) : y = part (g + 1) lane ti tj := by
  have word : ∀ fi, fi < 5 → ∀ v, v ∈ read_shared array (shared_place f g ti tj fi lane) →
      v = word_of (part (g + 1) lane ti tj) fi := fun fi hfi v hv => by
    rw [hv (shared_place_lt hg hti htj hfi hl), share.result f part h hg hti htj hfi hl]
  obtain ⟨hi, h0, hy⟩ := Prog.mem_bind.1 hy
  obtain ⟨lo, h1, hy⟩ := Prog.mem_bind.1 hy
  obtain ⟨ihi, h2, hy⟩ := Prog.mem_bind.1 hy
  obtain ⟨ilo, h3, hy⟩ := Prog.mem_bind.1 hy
  obtain ⟨rad, h4, hy⟩ := Prog.mem_bind.1 hy
  rw [Prog.mem_pure.1 hy, word 0 (by norm_num) _ h0, word 1 (by norm_num) _ h1, word 2 (by norm_num) _ h2,
    word 3 (by norm_num) _ h3, word 4 (by norm_num) _ h4]
  rfl

/-- The loop over the three other groups. -/
theorem merge.eq (M : ArithModel) (f : Form) (part : ℕ → ℕ → ℕ → ℕ → ComplexBall) {array} (h : array ∈ share f part)
    {ti tj lane : ℕ} (hti : ti < f.rt) (htj : tj < f.ct) (hl : lane < 32) (v : ComplexBall) {y : ComplexBall}
    (hy : y ∈ merge M f array ti tj lane v) :
    y = [part 1 lane ti tj, part 2 lane ti tj, part 3 lane ti tj].foldl (merge_step M) v := by
  have step : ∀ g, g < 3 → ∀ v r : ComplexBall, r ∈ (read_partial f array g ti tj lane >>= fun y =>
      pure (merge_step M v y)) → r = merge_step M v (part (g + 1) lane ti tj) := by
    intro g hg v r hr
    obtain ⟨y, hy, hr⟩ := Prog.mem_bind.1 hr
    rw [Prog.mem_pure.1 hr, read_partial.result f part h hg hti htj hl hy]
  unfold merge at hy
  rw [show List.range 3 = [0, 1, 2] from rfl] at hy
  simp only [List.foldlM_cons, List.foldlM_nil] at hy
  obtain ⟨r1, h1, hy⟩ := Prog.mem_bind.1 hy
  obtain ⟨r2, h2, hy⟩ := Prog.mem_bind.1 hy
  obtain ⟨r3, h3, hy⟩ := Prog.mem_bind.1 hy
  rw [Prog.mem_pure.1 hy, step 2 (by norm_num) _ _ h3, step 1 (by norm_num) _ _ h2,
    step 0 (by norm_num) _ _ h1]
  rfl

/-! ### `tile_product` -/

/-- Entry `(i, j)` lies in the matrix and belongs to the block `(bx, bcol, ·)`. -/
def TileCall.Owns (T : TileCall) (f : Form) (bx bcol i j : ℕ) : Prop :=
  i < T.nrow ∧ j < T.ncol ∧ i / f.rows = bx ∧ j / f.cols = bcol

/-- The places of `a_{i0}` and `b_{0j}` of product `z`. -/
def TileCall.a_row (T : TileCall) (z i : ℕ) : ℤ := z * T.a_zs + i * T.a_rs
def TileCall.b_col (T : TileCall) (z j : ℕ) : ℤ := z * T.b_zs + j * T.b_cs

/-- Item 4 of the page: `X z i k` and `Y z k j` are the entries that the stored balls belong to (before the
conjugation). -/
structure TileCall.Factors (T : TileCall) (count : ℕ) (mem : Memory) (X Y : ℕ → ℕ → ℕ → ℂ) : Prop where
  a : ∀ z < count, ∀ i < T.nrow, ∀ k < T.depth, StoredLow T.ca mem T.a (T.a_row z i + k * T.a_ks) (X z i k)
  b : ∀ z < count, ∀ j < T.ncol, ∀ k < T.depth, StoredLow T.cb mem T.b (T.b_col z j + k * T.b_ks) (Y z k j)

/-- The wanted number `Z_ij` of product `z`. -/
noncomputable def TileCall.exact (T : TileCall) (X Y : ℕ → ℕ → ℕ → ℂ) (z i j : ℕ) : ℂ :=
  ∑ k ∈ Finset.Ico 0 T.depth, exact_term T (fun k => X z i k) (fun k => Y z k j) k

/-- Conclusions 1 to 5 of the page for the entry `(i, j)` of product `z`, whose factors are read from `mem`. -/
def TileCall.EntryResult (T : TileCall) (mem : Memory) (X Y : ℕ → ℕ → ℕ → ℂ) (z i j : ℕ) (x : ComplexBall) : Prop :=
  Result T.cx (loadA T mem (T.a_row z i)) (loadB T mem (T.b_col z j))
    (exact_term T (fun k => X z i k) (fun k => Y z k j)) 0 T.depth whole_bound x

lemma mem_block_items (T : TileCall) (f : Form) (bx bcol z : ℕ) (groups : List ℕ)
    (ball : ℕ → ℕ → ℕ → ℕ → ComplexBall) (e : ℤ × ComplexBall) :
    e ∈ block_items T f bx bcol z groups ball ↔ ∃ w ∈ groups, ∃ lane < 32, ∃ ti < f.rt, ∃ tj < f.ct,
      row0 f bx w + ti < T.nrow ∧ col0 f bcol lane + 32 * tj < T.ncol ∧
      e = (T.place z (row0 f bx w + ti) (col0 f bcol lane + 32 * tj), ball w lane ti tj) := by
  simp only [block_items, List.mem_flatMap, List.mem_range]
  refine exists_congr fun w => and_congr_right fun _ => exists_congr fun lane => and_congr_right fun _ =>
    exists_congr fun ti => and_congr_right fun _ => exists_congr fun tj => and_congr_right fun _ => ?_
  split_ifs with h
  · rw [List.mem_singleton]
    exact ⟨fun q => ⟨h.1, h.2, q⟩, fun q => q.2.2⟩
  · simp only [List.not_mem_nil, false_iff]
    exact fun q => h ⟨q.1, q.2.1⟩

/-- Every item of a block stands at the place of an entry of the block. -/
lemma mem_store_words (cplx : Bool) (O : OutArray) (p : ℤ) (x : ComplexBall) (w : ℤ × Float64Val) :
    w ∈ storeAs cplx O p x ↔ w = (O.rad + p, x.rad) ∨ w ∈ store_words cplx O p x := by
  cases cplx with
  | true =>
    simp only [storeAs, store_words, if_true, (store_ball_C.contract O p x).1, List.mem_cons, List.not_mem_nil,
      or_false]
    tauto
  | false =>
    simp only [storeAs, store_words, Bool.false_eq_true, if_false, (store_ball_R.contract O p _).1, List.mem_cons,
      List.not_mem_nil, or_false]
    tauto

/-- In the membership of the writes the radius stored first is the radius of the ball. -/
lemma mem_block_writes (cx : Bool) (O : OutArray) (l : List (ℤ × ComplexBall)) (w : ℤ × Float64Val) :
    w ∈ block_writes cx true O l l ↔ ∃ e ∈ l, w ∈ storeAs cx O e.1 e.2 := by
  simp only [block_writes, if_true, List.mem_append, List.mem_map, List.mem_flatMap, mem_store_words]
  constructor
  · rintro (⟨e, he, rfl⟩ | ⟨e, he, hw⟩)
    · exact ⟨e, he, Or.inl rfl⟩
    · exact ⟨e, he, Or.inr hw⟩
  · rintro ⟨e, he, rfl | hw⟩
    · exact Or.inl ⟨e, he, rfl⟩
    · exact Or.inr ⟨e, he, hw⟩

/-- A store writes only at the addresses of its place. -/
private lemma vote_skips (T : TileCall) (f : Form) (mem : Memory) (z bcol lane tj k j : ℕ) (hl : lane < 32)
    (htj : tj < f.ct) (hj : col0 f bcol lane + 32 * tj = j) (jn : j < T.ncol) (h : ¬ vote T f mem z bcol k) :
    (loadB T mem (T.b_col z j) k).hi = float64Zero ∧ (loadB T mem (T.b_col z j) k).ihi = float64Zero := by
  have at_j : b_at T z (col0 f bcol lane) tj = T.b_col z j := by
    unfold b_at TileCall.b_col
    rw [hj, min_eq_left (by omega)]
  unfold vote at h
  push Not at h
  have := h ⟨lane, hl⟩ ⟨tj, htj⟩
  rw [at_j, load_parts.result] at this
  exact this

/-- The ball of one thread, before joining, satisfies the conclusions for the sum of its group. -/
private lemma thread_result (M : ArithModel) (T : TileCall) (f : Form) {bx bcol z count w lane ti tj i j : ℕ}
    {mem : Memory} {X Y : ℕ → ℕ → ℕ → ℂ} (zc : z < count) (depth_small : T.depth < 2 ^ 20)
    (factors : T.Factors count mem X Y) (hl : lane < 32) (htj : tj < f.ct) (hi : row0 f bx w + ti = i)
    (hj : col0 f bcol lane + 32 * tj = j) (im : i < T.nrow) (jn : j < T.ncol) :
    Result T.cx (loadA T mem (T.a_row z i)) (loadB T mem (T.b_col z j))
      (exact_term T (fun k => X z i k) (fun k => Y z k j)) (k_begin f T.depth w) (k_end f T.depth w) part_bound
      (thread_ball M T f bx bcol z mem w lane ti tj) := by
  have le : k_end f T.depth w ≤ T.depth := by unfold k_end; split_ifs <;> omega
  have a_eq : a_at T z (row0 f bx w) ti = T.a_row z i := by
    unfold a_at TileCall.a_row
    rw [hi, min_eq_left (by omega)]
  have b_eq : b_at T z (col0 f bcol lane) tj = T.b_col z j := by
    unfold b_at TileCall.b_col
    rw [hj, min_eq_left (by omega)]
  unfold thread_ball
  rw [a_eq, b_eq]
  refine part_ball.result M T mem _ _ _ _ _ _ _ (by omega) (fun k hk => ?_) (fun k hk => ?_) (fun k _ h => ?_)
  · exact factors.a z zc i im k (lt_of_lt_of_le (Finset.mem_Ico.1 hk).2 le)
  · exact factors.b z zc j jn k (lt_of_lt_of_le (Finset.mem_Ico.1 hk).2 le)
  · exact vote_skips T f mem z bcol lane tj k j hl htj hj jn h

/-- Conclusions 6 and 7 of the page for the sum that thread `lane` of group `w` forms for its entry `(ti, tj)` (in the
split form one of the four partial results, in the whole form the whole sum): conclusions 1 to 5 for its terms, and if
its radius is finite, the order of the two numbers at every call of `sum_exact_ordered`. -/
def TileCall.GroupSum (T : TileCall) (M : ArithModel) (f : Form) (bx bcol z : ℕ) (mem : Memory)
    (X Y : ℕ → ℕ → ℕ → ℂ) (w lane ti tj : ℕ) : Prop :=
  Result T.cx (loadA T mem (T.a_row z (row0 f bx w + ti))) (loadB T mem (T.b_col z (col0 f bcol lane + 32 * tj)))
    (exact_term T (fun k => X z (row0 f bx w + ti) k) (fun k => Y z k (col0 f bcol lane + 32 * tj)))
    (k_begin f T.depth w) (k_end f T.depth w) part_bound (thread_ball M T f bx bcol z mem w lane ti tj) ∧
  ((thread_ball M T f bx bcol z mem w lane ti tj).rad.IsFin →
    OrderedCalls M T mem (vote T f mem z bcol) (a_at T z (row0 f bx w) ti) (b_at T z (col0 f bcol lane) tj)
      (k_begin f T.depth w) (k_end f T.depth w))

private lemma group_sum (M : ArithModel) (T : TileCall) (f : Form) {bx bcol z count w lane ti tj : ℕ} {mem : Memory}
    {X Y : ℕ → ℕ → ℕ → ℂ} (zc : z < count) (depth_small : T.depth < 2 ^ 20) (factors : T.Factors count mem X Y)
    (hl : lane < 32) (htj : tj < f.ct) (im : row0 f bx w + ti < T.nrow) (jn : col0 f bcol lane + 32 * tj < T.ncol) :
    T.GroupSum M f bx bcol z mem X Y w lane ti tj := by
  refine ⟨thread_result M T f zc depth_small factors hl htj rfl rfl im jn, fun fin => ?_⟩
  have le : k_end f T.depth w ≤ T.depth := by unfold k_end; split_ifs <;> omega
  have a_eq : a_at T z (row0 f bx w) ti = T.a_row z (row0 f bx w + ti) := by
    unfold a_at TileCall.a_row
    rw [min_eq_left (by omega)]
  have b_eq : b_at T z (col0 f bcol lane) tj = T.b_col z (col0 f bcol lane + 32 * tj) := by
    unfold b_at TileCall.b_col
    rw [min_eq_left (by omega)]
  unfold thread_ball at fin
  rw [a_eq, b_eq] at fin ⊢
  exact part_ball.ordered M T mem _ _ _ _ _
    (fun k => X z (row0 f bx w + ti) k) (fun k => Y z k (col0 f bcol lane + 32 * tj)) (by omega)
    (fun k hk => factors.a z zc _ im k (lt_of_lt_of_le (Finset.mem_Ico.1 hk).2 le))
    (fun k hk => factors.b z zc _ jn k (lt_of_lt_of_le (Finset.mem_Ico.1 hk).2 le))
    (fun k _ h => vote_skips T f mem z bcol lane tj k _ hl htj rfl jn h) fin

/-- **Contract of `tile_product`.** A block of one of the two compiled forms writes, for every entry of the matrix that
belongs to it, one ball (three or five numbers at the place `(z M + i) N + j`) and nothing else. Each ball satisfies
conclusions 1 to 5 of the page; with `K = 0` it is `(0, 0, 0)` (the last sentence of conclusion 5). The second part is conclusions 6 and 7: for every group `w`, thread `lane` and entry
`(ti, tj)` inside the matrix, the sum that this thread forms satisfies `TileCall.GroupSum`. The assumptions:
`z < count`, `K < 2^20`, and item 4 of the page for the numbers in `mem`. -/
theorem tile_product.contract (M : ArithModel) (T : TileCall) {f : Form} (form : f = whole_form ∨ f = split_form)
    {bx bcol z count : ℕ} {mem : Memory} {X Y : ℕ → ℕ → ℕ → ℂ} (zc : z < count) (depth_small : T.depth < 2 ^ 20)
    (factors : T.Factors count mem X Y) {writes : Writes} (result : writes ∈ tile_product M T f bx bcol z mem) :
    (∃ ball : ℕ → ℕ → ComplexBall,
      (∀ w, w ∈ writes ↔ ∃ i j, T.Owns f bx bcol i j ∧ w ∈ storeAs T.cx T.out (T.place z i j) (ball i j)) ∧
      (∀ i j, T.Owns f bx bcol i j → T.EntryResult mem X Y z i j (ball i j)) ∧
      (T.depth = 0 → ∀ i j, T.Owns f bx bcol i j → ball i j = zero_ball)) ∧
    (∀ w < 4, ∀ lane < 32, ∀ ti < f.rt, ∀ tj < f.ct, row0 f bx w + ti < T.nrow → col0 f bcol lane + 32 * tj < T.ncol →
      T.GroupSum M f bx bcol z mem X Y w lane ti tj) := by
  refine ⟨?_, fun w _ lane hl ti _ tj htj im jn => group_sum M T f zc depth_small factors hl htj im jn⟩
  rcases form with rfl | rfl
  · -- the whole form: thread `(w, lane)` has the rows `16 bx + 4 w + ti` and the columns `64 bcol + 32 tj + lane`
    unfold tile_product at result
    simp only [whole_form, Bool.false_eq_true, if_false, Prog.mem_pure] at result
    have rows : whole_form.rows = 16 := rfl
    have cols : whole_form.cols = 64 := rfl
    refine ⟨fun i j => thread_ball M T whole_form bx bcol z mem (i % 16 / 4) (j % 32) (i % 16 % 4) (j % 64 / 32),
      fun w => ?_, fun i j o => ?_, fun depth i j _ => thread_ball.empty M T _ _ _ _ _ _ _ _ _ depth⟩
    · rw [result, mem_block_writes]
      constructor
      · rintro ⟨e, he, hw⟩
        obtain ⟨g, hg, lane, hl, ti, hti, tj, htj, h1, h2, rfl⟩ := (mem_block_items _ _ _ _ _ _ _ _).1 he
        rw [List.mem_range] at hg
        change ti < 4 at hti
        change tj < 2 at htj
        have r : row0 ⟨4, 2, false, true⟩ bx g = (bx * 4 + g) * 4 := rfl
        have c : col0 ⟨4, 2, false, true⟩ bcol lane = bcol * 64 + lane := rfl
        refine ⟨_, _, ⟨h1, h2, by rw [rows, r]; omega, by rw [cols, c]; omega⟩, ?_⟩
        have e1 : (row0 ⟨4, 2, false, true⟩ bx g + ti) % 16 / 4 = g := by rw [r]; omega
        have e2 : (col0 ⟨4, 2, false, true⟩ bcol lane + 32 * tj) % 32 = lane := by rw [c]; omega
        have e3 : (row0 ⟨4, 2, false, true⟩ bx g + ti) % 16 % 4 = ti := by rw [r]; omega
        have e4 : (col0 ⟨4, 2, false, true⟩ bcol lane + 32 * tj) % 64 / 32 = tj := by rw [c]; omega
        dsimp only [whole_form]
        rw [e1, e2, e3, e4]
        exact hw
      · rintro ⟨i, j, ⟨h1, h2, h3, h4⟩, hw⟩
        rw [rows] at h3
        rw [cols] at h4
        have r : row0 whole_form bx (i % 16 / 4) + i % 16 % 4 = i := by
          change (bx * 4 + i % 16 / 4) * 4 + i % 16 % 4 = i
          omega
        have c : col0 whole_form bcol (j % 32) + 32 * (j % 64 / 32) = j := by
          change bcol * 64 + j % 32 + 32 * (j % 64 / 32) = j
          omega
        refine ⟨(T.place z i j, _), (mem_block_items _ _ _ _ _ _ _ _).2 ⟨i % 16 / 4, List.mem_range.2 (by omega),
          j % 32, by omega, i % 16 % 4, ?_, j % 64 / 32, ?_, ?_, ?_, ?_⟩, hw⟩
        · change i % 16 % 4 < 4
          omega
        · change j % 64 / 32 < 2
          omega
        · change row0 whole_form bx (i % 16 / 4) + i % 16 % 4 < T.nrow
          omega
        · change col0 whole_form bcol (j % 32) + 32 * (j % 64 / 32) < T.ncol
          omega
        · change (T.place z i j, thread_ball M T whole_form bx bcol z mem (i % 16 / 4) (j % 32) (i % 16 % 4)
            (j % 64 / 32)) = (T.place z (row0 whole_form bx (i % 16 / 4) + i % 16 % 4)
            (col0 whole_form bcol (j % 32) + 32 * (j % 64 / 32)), _)
          rw [r, c]
          rfl
    · obtain ⟨h1, h2, h3, h4⟩ := o
      rw [rows] at h3
      rw [cols] at h4
      have r : row0 whole_form bx (i % 16 / 4) + i % 16 % 4 = i := by
        change (bx * 4 + i % 16 / 4) * 4 + i % 16 % 4 = i
        omega
      have c : col0 whole_form bcol (j % 32) + 32 * (j % 64 / 32) = j := by
        change bcol * 64 + j % 32 + 32 * (j % 64 / 32) = j
        omega
      have res := thread_result M T whole_form (bx := bx) (bcol := bcol) (w := i % 16 / 4) (lane := j % 32)
        (ti := i % 16 % 4) (tj := j % 64 / 32) (i := i) (j := j) zc depth_small factors (by omega)
        (by change j % 64 / 32 < 2; omega) r c h1 h2
      have k0 : k_begin whole_form T.depth (i % 16 / 4) = 0 := rfl
      have k1 : k_end whole_form T.depth (i % 16 / 4) = T.depth := rfl
      rw [k0, k1] at res
      exact res.mono part_bound_le
  · -- the split form: group 0 joins the four parts
    have rows : split_form.rows = 2 := rfl
    have cols : split_form.cols = 32 := rfl
    unfold tile_product at result
    dsimp only at result
    rw [if_pos (show split_form.split_k = true from rfl)] at result
    by_cases h : T.nrow ≤ bx * split_form.rt
    · -- the block lies beyond the last row
      rw [if_pos h] at result
      have no : ∀ i j, ¬ T.Owns split_form bx bcol i j := fun i j ⟨h1, _, h3, _⟩ => by
        rw [rows] at h3
        change T.nrow ≤ bx * 2 at h
        omega
      refine ⟨fun _ _ => zero_ball, fun w => ?_, fun i j o => absurd o (no i j), fun _ _ _ _ => rfl⟩
      rw [Prog.mem_pure.1 result]
      exact ⟨fun hw => absurd hw List.not_mem_nil, fun ⟨i, j, o, _⟩ => absurd o (no i j)⟩
    rw [if_neg h] at result
    obtain ⟨array, ha, result⟩ := Prog.mem_bind.1 result
    obtain ⟨v, hv, result⟩ := Prog.mem_bind.1 result
    rw [Prog.mem_pure] at result
    have joins : ∀ j i, ∀ hl : j % 32 < 32, ∀ hti : i % 2 < split_form.rt, ∀ htj : 0 < split_form.ct,
        joined (f := split_form) v (j % 32) (i % 2) 0 =
          [1, 2, 3].foldl (fun b w => merge_step M b
              (thread_ball M T split_form bx bcol z mem w (j % 32) (i % 2) 0))
            (thread_ball M T split_form bx bcol z mem 0 (j % 32) (i % 2) 0) := fun j i hl hti htj => by
      have e : joined (f := split_form) v (j % 32) (i % 2) 0 = v (⟨j % 32, hl⟩, ⟨i % 2, hti⟩, ⟨0, htj⟩) := by
        unfold joined
        rw [dif_pos ⟨hl, hti, htj⟩]
      exact e.trans (merge.eq M split_form (thread_ball M T split_form bx bcol z mem) ha hti htj hl _
        (hv (⟨j % 32, hl⟩, ⟨i % 2, hti⟩, ⟨0, htj⟩)))
    refine ⟨fun i j => joined (f := split_form) v (j % 32) (i % 2) 0, fun w => ?_, fun i j o => ?_,
      fun depth i j _ => ?_⟩
    · rw [result, block_writes_split, List.mem_flatMap]
      constructor
      · rintro ⟨e, he, hw⟩
        obtain ⟨g, hg, lane, hl, ti, hti, tj, htj, h1, h2, rfl⟩ := (mem_block_items _ _ _ _ _ _ _ _).1 he
        rw [List.mem_singleton] at hg
        change ti < 2 at hti
        change tj < 1 at htj
        have r : row0 split_form bx g = bx * 2 := rfl
        have c : col0 split_form bcol lane = bcol * 32 + lane := rfl
        have e1 : (col0 split_form bcol lane + 32 * tj) % 32 = lane := by rw [c]; omega
        have e2 : (row0 split_form bx g + ti) % 2 = ti := by rw [r]; omega
        have e3 : tj = 0 := by omega
        refine ⟨_, _, ⟨h1, h2, by rw [rows, r]; omega, by rw [cols, c]; omega⟩, ?_⟩
        dsimp only
        rw [e1, e2]
        subst e3
        exact hw
      · rintro ⟨i, j, ⟨h1, h2, h3, h4⟩, hw⟩
        rw [rows] at h3
        rw [cols] at h4
        have r : row0 split_form bx 0 + i % 2 = i := by
          change bx * 2 + i % 2 = i
          omega
        have c : col0 split_form bcol (j % 32) + 32 * 0 = j := by
          change bcol * 32 + j % 32 + 32 * 0 = j
          omega
        refine ⟨(T.place z i j, _), (mem_block_items _ _ _ _ _ _ _ _).2 ⟨0, List.mem_singleton_self _, j % 32,
          by omega, i % 2, ?_, 0, ?_, ?_, ?_, ?_⟩, hw⟩
        · change i % 2 < 2
          omega
        · change 0 < 1
          omega
        · omega
        · omega
        · change (T.place z i j, joined (f := split_form) v (j % 32) (i % 2) 0) =
            (T.place z (row0 split_form bx 0 + i % 2) (col0 split_form bcol (j % 32) + 32 * 0), _)
          rw [r, c]
    · obtain ⟨h1, h2, h3, h4⟩ := o
      rw [rows] at h3
      rw [cols] at h4
      have hl : j % 32 < 32 := by omega
      have hti : i % 2 < split_form.rt := by change i % 2 < 2; omega
      have htj : 0 < split_form.ct := by change 0 < 1; omega
      have r : ∀ w, row0 split_form bx w + i % 2 = i := fun w => by
        change bx * 2 + i % 2 = i
        omega
      have c : col0 split_form bcol (j % 32) + 32 * 0 = j := by
        change bcol * 32 + j % 32 + 32 * 0 = j
        omega
      change T.EntryResult mem X Y z i j (joined (f := split_form) v (j % 32) (i % 2) 0)
      rw [joins j i hl hti htj]
      exact merge.result M T.cx _ _ _ T.depth
        (fun w => thread_ball M T split_form bx bcol z mem w (j % 32) (i % 2) 0) fun w _ =>
          thread_result M T split_form zc depth_small factors hl htj (r w) c h1 h2
    · have hl : j % 32 < 32 := by omega
      have hti : i % 2 < split_form.rt := by change i % 2 < 2; omega
      have htj : 0 < split_form.ct := by change 0 < 1; omega
      dsimp only
      rw [joins j i hl hti htj]
      simp only [thread_ball.empty M T _ _ _ _ _ _ _ _ _ depth, List.foldl_cons, List.foldl_nil, merge_step_zero]

lemma TileCall.place_range (T : TileCall) {count z i j : ℕ} (zc : z < count) (im : i < T.nrow) (jn : j < T.ncol) :
    0 ≤ T.place z i j ∧ T.place z i j < (count * T.nrow * T.ncol : ℕ) := by
  refine ⟨Int.natCast_nonneg _, ?_⟩
  unfold TileCall.place
  exact_mod_cast place_lt jn (place_lt im zc)

/-- The place of an entry determines it. -/
lemma TileCall.place_inj (T : TileCall) {z i j z' i' j' : ℕ} (im : i < T.nrow) (jn : j < T.ncol) (im' : i' < T.nrow)
    (jn' : j' < T.ncol) (h : T.place z i j = T.place z' i' j') : z = z' ∧ i = i' ∧ j = j' := by
  have h' : (z * T.nrow + i) * T.ncol + j = (z' * T.nrow + i') * T.ncol + j' := by
    unfold TileCall.place at h
    exact_mod_cast h
  obtain ⟨h1, h2⟩ := unique_div jn jn' h'
  obtain ⟨h3, h4⟩ := unique_div im im' h1
  exact ⟨h3, h4, h2⟩

/-- A list made of blocks without repetition, one for each entry of a list without repetition, such that an element of a
block tells the entry it comes from. -/
private lemma nodup_flatMap_of {α β : Type} {l : List α} {f : α → List β} (hl : l.Nodup) (h : ∀ a ∈ l, (f a).Nodup)
    (apart : ∀ a ∈ l, ∀ a' ∈ l, ∀ x ∈ f a, x ∈ f a' → a = a') : (l.flatMap f).Nodup := by
  rw [List.nodup_flatMap]
  exact ⟨h, List.Pairwise.imp_of_mem (fun ha ha' ne x hx hx' => ne (apart _ ha _ ha' x hx hx')) hl⟩

/-- The places of the entries of one block are different. -/
private lemma block_places_nodup (T : TileCall) {f : Form} (form : f = whole_form ∨ f = split_form)
    (bx bcol z : ℕ) (groups : List ℕ) (gn : groups.Nodup) (g4 : f.split_k = true → groups = [0])
    (ball : ℕ → ℕ → ℕ → ℕ → ComplexBall) : ((block_items T f bx bcol z groups ball).map Prod.fst).Nodup := by
  have e : (block_items T f bx bcol z groups ball).map Prod.fst =
      groups.flatMap fun w => (List.range 32).flatMap fun lane => (List.range f.rt).flatMap fun ti =>
        (List.range f.ct).flatMap fun tj =>
          if row0 f bx w + ti < T.nrow ∧ col0 f bcol lane + 32 * tj < T.ncol then
            [T.place z (row0 f bx w + ti) (col0 f bcol lane + 32 * tj)] else [] := by
    simp only [block_items, List.map_flatMap, apply_ite (List.map Prod.fst), List.map_cons, List.map_nil]
  rw [e]
  -- two threads and entries with the same place are the same
  have inj : ∀ w ∈ groups, ∀ w' ∈ groups, ∀ lane < 32, ∀ lane' < 32, ∀ ti < f.rt, ∀ ti' < f.rt, ∀ tj < f.ct,
      ∀ tj' < f.ct, ∀ x : ℤ,
      x ∈ (if row0 f bx w + ti < T.nrow ∧ col0 f bcol lane + 32 * tj < T.ncol then
        [T.place z (row0 f bx w + ti) (col0 f bcol lane + 32 * tj)] else []) →
      x ∈ (if row0 f bx w' + ti' < T.nrow ∧ col0 f bcol lane' + 32 * tj' < T.ncol then
        [T.place z (row0 f bx w' + ti') (col0 f bcol lane' + 32 * tj')] else []) →
      w = w' ∧ lane = lane' ∧ ti = ti' ∧ tj = tj' := by
    intro w hw w' hw' lane hl lane' hl' ti hti ti' hti' tj htj tj' htj' x hx hx'
    split_ifs at hx with c
    swap
    · exact absurd hx List.not_mem_nil
    split_ifs at hx' with c'
    swap
    · exact absurd hx' List.not_mem_nil
    rw [List.mem_singleton] at hx hx'
    obtain ⟨-, er, ec⟩ := T.place_inj c.1 c.2 c'.1 c'.2 (hx.symm.trans hx')
    rcases form with rfl | rfl
    · change ti < 4 at hti
      change ti' < 4 at hti'
      change tj < 2 at htj
      change tj' < 2 at htj'
      change (bx * 4 + w) * 4 + ti = (bx * 4 + w') * 4 + ti' at er
      change bcol * 64 + lane + 32 * tj = bcol * 64 + lane' + 32 * tj' at ec
      omega
    · have a := g4 rfl
      rw [a, List.mem_singleton] at hw hw'
      change ti < 2 at hti
      change ti' < 2 at hti'
      change tj < 1 at htj
      change tj' < 1 at htj'
      change bx * 2 + ti = bx * 2 + ti' at er
      change bcol * 32 + lane + 32 * tj = bcol * 32 + lane' + 32 * tj' at ec
      omega
  refine nodup_flatMap_of gn (fun w hw => ?_) (fun w hw w' hw' x hx hx' => ?_)
  · refine nodup_flatMap_of List.nodup_range (fun lane hl => ?_) (fun lane hl lane' hl' x hx hx' => ?_)
    · rw [List.mem_range] at hl
      refine nodup_flatMap_of List.nodup_range (fun ti hti => ?_) (fun ti hti ti' hti' x hx hx' => ?_)
      · rw [List.mem_range] at hti
        refine nodup_flatMap_of List.nodup_range (fun tj _ => ?_) (fun tj htj tj' htj' x hx hx' => ?_)
        · split_ifs
          · exact List.nodup_singleton _
          · exact List.nodup_nil
        · rw [List.mem_range] at htj htj'
          exact (inj w hw w hw lane hl lane hl ti hti ti hti tj htj tj' htj' x hx hx').2.2.2
      · rw [List.mem_range] at hti hti'
        obtain ⟨tj, htj, hx⟩ := List.mem_flatMap.1 hx
        obtain ⟨tj', htj', hx'⟩ := List.mem_flatMap.1 hx'
        rw [List.mem_range] at htj htj'
        exact (inj w hw w hw lane hl lane hl ti hti ti' hti' tj htj tj' htj' x hx hx').2.2.1
    · rw [List.mem_range] at hl hl'
      obtain ⟨ti, hti, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨tj, htj, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨ti', hti', hx'⟩ := List.mem_flatMap.1 hx'
      obtain ⟨tj', htj', hx'⟩ := List.mem_flatMap.1 hx'
      rw [List.mem_range] at hti hti' htj htj'
      exact (inj w hw w hw lane hl lane' hl' ti hti ti' hti' tj htj tj' htj' x hx hx').2.1
  · obtain ⟨lane, hl, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨ti, hti, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨tj, htj, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨lane', hl', hx'⟩ := List.mem_flatMap.1 hx'
    obtain ⟨ti', hti', hx'⟩ := List.mem_flatMap.1 hx'
    obtain ⟨tj', htj', hx'⟩ := List.mem_flatMap.1 hx'
    rw [List.mem_range] at hl hl' hti hti' htj htj'
    exact (inj w hw w' hw' lane hl lane' hl' ti hti ti' hti' tj htj tj' htj' x hx hx').1

/-- Addresses that are formed place by place, without repetition at one place, are all different. -/
private lemma addresses_nodup {cx : Bool} {O : OutArray} {N : ℤ} (apart : O.Apart cx N) {ps : List ℤ} (hps : ps.Nodup)
    (range : ∀ p ∈ ps, 0 ≤ p ∧ p < N) (g : ℤ → List ℤ) (one : ∀ p ∈ ps, (g p).Nodup)
    (at_ : ∀ p ∈ ps, ∀ a ∈ g p, a ∈ O.toRead.addresses cx p) : (ps.flatMap g).Nodup :=
  nodup_flatMap_of hps one fun p hp q hq a ha ha' =>
    address_place apart (range p hp).1 (range p hp).2 (range q hq).1 (range q hq).2 (at_ p hp a ha) (at_ q hq a ha')

/-- Within one block no address is written twice. With `TileCall.Owns` (each entry belongs to one block) this is
"each place has been written exactly once": the items of a block have different places, and the three arrays are apart,
so the numbers of different places and arrays stand at different addresses (`address_place`). -/
theorem tile_product.once (M : ArithModel) (T : TileCall) {f : Form} (form : f = whole_form ∨ f = split_form)
    {bx bcol z count : ℕ} {mem : Memory} (zc : z < count)
    (apart : T.out.Apart T.cx (count * T.nrow * T.ncol : ℕ)) {writes : Writes}
    (result : writes ∈ tile_product M T f bx bcol z mem) : (writes.map Prod.fst).Nodup := by
  have range : ∀ (groups : List ℕ) ball, ∀ p ∈ (block_items T f bx bcol z groups ball).map Prod.fst,
      0 ≤ p ∧ p < (count * T.nrow * T.ncol : ℕ) := by
    intro groups ball p hp
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
    obtain ⟨w, -, lane, -, ti, -, tj, -, h1, h2, rfl⟩ := (mem_block_items _ _ _ _ _ _ _ _).1 he
    exact T.place_range zc h1 h2
  -- the addresses of the words and of all five numbers at one place
  obtain ⟨words, hwords⟩ : ∃ g : ℤ → List ℤ, g = fun p => if T.cx then
      [T.out.hi + 2 * p, T.out.hi + (2 * p + 1), T.out.lo + 2 * p, T.out.lo + (2 * p + 1)]
      else [T.out.hi + p, T.out.lo + p] := ⟨_, rfl⟩
  obtain ⟨all_, hall⟩ : ∃ g : ℤ → List ℤ, g = fun p => words p ++ [T.out.rad + p] := ⟨_, rfl⟩
  have words_map : ∀ p x, (store_words T.cx T.out p x).map Prod.fst = words p := fun p x => by
    rw [hwords]; unfold store_words; cases T.cx <;> rfl
  have all_map : ∀ p x, (storeAs T.cx T.out p x).map Prod.fst = all_ p := fun p x => by
    rw [hall, hwords]
    unfold storeAs
    cases T.cx
    · simp only [Bool.false_eq_true, if_false, (store_ball_R.contract _ _ _).1]; rfl
    · simp only [if_true, (store_ball_C.contract _ _ _).1]; rfl
  have apart' := apart
  unfold OutArray.Apart ApartRange at apart'
  have all_one : ∀ p : ℤ, 0 ≤ p → p < (count * T.nrow * T.ncol : ℕ) → (all_ p).Nodup ∧
      ∀ a ∈ all_ p, a ∈ T.out.toRead.addresses T.cx p := by
    intro p p0 p1
    rw [hall, hwords]
    unfold BallArray.addresses OutArray.toRead
    cases c : T.cx
    · rw [c] at apart'
      simp only [Bool.false_eq_true, if_false] at apart' ⊢
      refine ⟨?_, fun a ha => ?_⟩
      · simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          not_false_eq_true, List.nodup_nil, and_true]
        omega
      · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ha
        simp only [Set.mem_ofPred_eq, Option.some.injEq, exists_eq_left']
        exact ha
    · rw [c] at apart'
      simp only [if_true] at apart' ⊢
      refine ⟨?_, fun a ha => ?_⟩
      · simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          not_false_eq_true, List.nodup_nil, and_true]
        omega
      · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ha
        simp only [Set.mem_ofPred_eq, Option.some.injEq, exists_eq_left']
        tauto
  rcases form with rfl | rfl
  · unfold tile_product at result
    simp only [whole_form, Bool.false_eq_true, if_false, Prog.mem_pure] at result
    have nd := block_places_nodup T (f := whole_form) (Or.inl rfl) bx bcol z (List.range 4) List.nodup_range
      (fun h => by cases h) (thread_ball M T whole_form bx bcol z mem)
    have rg := range (List.range 4) (thread_ball M T whole_form bx bcol z mem)
    change writes = block_writes T.cx true T.out
      (block_items T whole_form bx bcol z (List.range 4) (thread_ball M T whole_form bx bcol z mem))
      (block_items T whole_form bx bcol z (List.range 4) (thread_ball M T whole_form bx bcol z mem)) at result
    generalize block_items T whole_form bx bcol z (List.range 4) (thread_ball M T whole_form bx bcol z mem) = items
      at result nd rg
    have e : writes.map Prod.fst =
        (items.map Prod.fst).map (fun p => T.out.rad + p) ++ (items.map Prod.fst).flatMap words := by
      rw [result]
      simp only [block_writes, if_true, List.map_append, List.map_map, List.map_flatMap, List.flatMap_map, words_map]
      rfl
    rw [e, List.nodup_append]
    refine ⟨nd.map (add_right_injective _), ?_, fun a ha b hb ab => ?_⟩
    · refine addresses_nodup apart nd rg words (fun p hp => ?_) (fun p hp a ha => ?_)
      · exact (all_one p (rg p hp).1 (rg p hp).2).1.sublist (by rw [hall]; exact List.sublist_append_left _ _)
      · exact (all_one p (rg p hp).1 (rg p hp).2).2 a (by rw [hall]; exact List.mem_append_left _ ha)
    · subst ab
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
      obtain ⟨q, hq, hb⟩ := List.mem_flatMap.1 hb
      have r1 := rg p hp
      have r2 := rg q hq
      rw [hwords] at hb
      cases c : T.cx
      · rw [c] at apart' hb
        simp only [Bool.false_eq_true, if_false, List.mem_cons, List.not_mem_nil, or_false] at apart' hb
        omega
      · rw [c] at apart' hb
        simp only [if_true, List.mem_cons, List.not_mem_nil, or_false] at apart' hb
        omega
  · unfold tile_product at result
    dsimp only at result
    rw [if_pos (show split_form.split_k = true from rfl)] at result
    by_cases h : T.nrow ≤ bx * split_form.rt
    · rw [if_pos h] at result
      rw [Prog.mem_pure.1 result]
      exact List.nodup_nil
    rw [if_neg h] at result
    obtain ⟨array, -, result⟩ := Prog.mem_bind.1 result
    obtain ⟨v, -, result⟩ := Prog.mem_bind.1 result
    rw [Prog.mem_pure, block_writes_split] at result
    have nd := block_places_nodup T (f := split_form) (Or.inr rfl) bx bcol z [0] (List.nodup_singleton 0)
      (fun _ => rfl) (fun _ lane ti tj => joined (f := split_form) v lane ti tj)
    have rg := range [0] (fun _ lane ti tj => joined (f := split_form) v lane ti tj)
    generalize block_items T split_form bx bcol z [0] (fun _ lane ti tj => joined (f := split_form) v lane ti tj) = items
      at result nd rg
    have e : writes.map Prod.fst = (items.map Prod.fst).flatMap all_ := by
      rw [result]
      simp only [List.map_flatMap, List.flatMap_map, all_map]
    rw [e]
    exact addresses_nodup apart nd rg all_ (fun p hp => (all_one p (rg p hp).1 (rg p hp).2).1)
      (fun p hp => (all_one p (rg p hp).1 (rg p hp).2).2)

/-! ### The assumptions on a call, together -/

/-- Items 1, 4 and 6 of the page, for all `count` products: `K < 2^20`; the stored balls belong to the entries `X z i k`,
`Y z k j`; the three output arrays of `count · M · N` places do not overlap. -/
structure TileCall.Assumes (T : TileCall) (count : ℕ) (before : Memory) (X Y : ℕ → ℕ → ℕ → ℂ) : Prop where
  depth_small : T.depth < 2 ^ 20
  factors : T.Factors count before X Y
  output_apart : T.out.Apart T.cx (count * T.nrow * T.ncol : ℕ)

/-! ### An example that satisfies all assumptions -/

/-- One real product `1 · 1` of the page: the numbers at the places 0 and 1, the output from place 10 on. -/
noncomputable def oneProduct : TileCall where
  ca := false
  cb := false
  a := ⟨0, none, none⟩
  a_zs := 1
  a_rs := 1
  a_ks := 1
  conj_a := false
  b := ⟨1, none, none⟩
  b_zs := 1
  b_ks := 1
  b_cs := 1
  nrow := 1
  ncol := 1
  depth := 1
  out := ⟨10, 11, 12⟩

lemma oneProduct_assumes : oneProduct.Assumes 1 (onesBelow 2) (fun _ _ _ => 1) (fun _ _ _ => 1) := by
  have one : ∀ p : ℤ, 0 ≤ p → p < 2 → StoredLow false (onesBelow 2) ⟨p, none, none⟩ 0 1 := fun p h0 h1 => by
    refine .of_stored ?_
    unfold Stored
    rw [if_neg (by simp), load_rball_def]
    simp only [onesBelow, readOr0, Option.elim, add_zero, if_pos (And.intro h0 h1)]
    exact ⟨by simpa [val_float64One] using encloses_point (h := float64One) trivial, rfl⟩
  have shift : ∀ p : ℤ, StoredLow false (onesBelow 2) ⟨p, none, none⟩ 0 1 →
      StoredLow false (onesBelow 2) ⟨0, none, none⟩ p 1 := fun p h => by
    unfold StoredLow at h ⊢
    simp only [load_as_complex_def, load_rball_def, readOr0, Option.elim, zero_add, add_zero] at h ⊢
    exact h
  refine ⟨by norm_num [oneProduct], ⟨?_, ?_⟩, ?_⟩
  · intro z hz i hi k hk
    simp only [oneProduct, Nat.lt_one_iff] at hi hk
    subst hi hk
    obtain rfl : z = 0 := by omega
    exact shift 0 (one 0 le_rfl (by norm_num))
  · intro z hz j hj k hk
    simp only [oneProduct, Nat.lt_one_iff] at hj hk
    subst hj hk
    obtain rfl : z = 0 := by omega
    have := one 1 (by norm_num) (by norm_num)
    have e : oneProduct.b_col 0 0 + ((0 : ℕ) : ℤ) * oneProduct.b_ks = 0 := rfl
    rw [e]
    unfold StoredLow at this ⊢
    simp only [oneProduct, load_as_complex_def, load_rball_def, readOr0, Option.elim, add_zero] at this ⊢
    exact this
  · simp [oneProduct, OutArray.Apart, ApartRange, TileCall.cx]

/-! The assumptions of `tile_product.contract` can hold together. -/

example (M : ArithModel) {writes : Writes} (h : writes ∈ tile_product M oneProduct whole_form 0 0 0 (onesBelow 2)) :=
  tile_product.contract M oneProduct (Or.inl rfl) Nat.one_pos oneProduct_assumes.depth_small
    oneProduct_assumes.factors h

/-! The assumptions of the other statements can hold together. -/

/-- `tile_product.once`, with the one block of the example. -/
example (M : ArithModel) {writes : Writes} (h : writes ∈ tile_product M oneProduct split_form 0 0 0 (onesBelow 2)) :=
  tile_product.once M oneProduct (Or.inr rfl) Nat.one_pos oneProduct_assumes.output_apart h

/-- `part_ball.result`, with one term `1 · 1`. -/
example (M : ArithModel) := part_ball.result M oneProduct (onesBelow 2) (fun _ => True)
  (oneProduct.a_row 0 0) (oneProduct.b_col 0 0) 0 1 (fun _ => 1) (fun _ => 1) (by norm_num)
  (fun k hk => oneProduct_assumes.factors.a 0 Nat.one_pos 0 Nat.one_pos k (Finset.mem_Ico.1 hk).2)
  (fun k hk => oneProduct_assumes.factors.b 0 Nat.one_pos 0 Nat.one_pos k (Finset.mem_Ico.1 hk).2)
  (fun _ _ h => absurd trivial h)

private lemma zero_stored (A : BallArray) (i : ℤ) (lo : A.lo = none) (rad : A.rad = none) :
    load_as_complex false (fun _ => float64Zero) A i = zero_ball ∧
    StoredLow false (fun _ => float64Zero) A i 0 := by
  have e : load_rball (fun _ => float64Zero) A i = ⟨float64Zero, float64Zero, float64Zero⟩ := by
    rw [load_rball_def]
    simp [readOr0, lo, rad]
  refine ⟨?_, .of_stored ?_⟩
  · rw [load_as_complex_def, if_neg (by simp), e, (ball_to_complex_R.contract _).1]
    rfl
  · unfold Stored
    rw [if_neg (by simp), e]
    exact ⟨by simpa [val_float64Zero] using encloses_point (h := float64Zero) trivial, rfl⟩

/-- `part_ball.ordered`, with one term `0 · 0`: the radius of the sum is 0, so it is finite, and there is one group. -/
example (M : ArithModel) := by
  have a0 := zero_stored oneProduct.a 0 rfl rfl
  have b0 := zero_stored oneProduct.b 0 rfl rfl
  have zero : ∀ x : ℝ, IsFloat64 x → x = 0 → roundRUVal M.ru M.ru_mem x = float64Zero := fun x fx h => by
    rw [roundRUVal_eq_self M fx]
    exact eq_of_isFin_val trivial trivial h
  have z : (float64Zero).IsFin := trivial
  have add : M.add_ru float64Zero float64Zero = float64Zero := by
    rw [add_ru_finite M z z, val_float64Zero, add_zero]
    exact zero 0 isFloat64_zero rfl
  have fma : M.fma_ru float64Zero float64Zero float64Zero = float64Zero := by
    rw [fma_ru_finite M z z z, val_float64Zero, mul_zero, add_zero]
    exact zero 0 isFloat64_zero rfl
  have mid : mid_bound M float64Zero = float64Zero :=
    (mid_bound.contract M nonNegOrInf_zero).2.2.2 z rfl
  have size : load_size M false (fun _ => float64Zero) oneProduct.a 0 = (float64Zero, float64Zero) ∧
      load_size M false (fun _ => float64Zero) oneProduct.b 0 = (float64Zero, float64Zero) := by
    have ab : float64Zero.abs = float64Zero :=
      eq_of_isFin_val (isFin_abs_iff.2 z) z (by rw [val_abs, val_float64Zero, abs_zero])
    simp [load_size, oneProduct, readOr0, ab]
  have sizes : size_pass M oneProduct (fun _ => float64Zero) 0 0 (List.range' 0 (1 - 0)) =
      (float64Zero, float64Zero) := by
    change size_step M oneProduct (fun _ => float64Zero) 0 0 (float64Zero, float64Zero) 0 = _
    unfold size_step
    simp only [Nat.cast_zero, zero_mul, add_zero]
    rw [show oneProduct.ca = false from rfl, show oneProduct.cb = false from rfl, size.1, size.2]
    simp only [mid, add, fma]
  have fin : (part_ball M oneProduct (fun _ => float64Zero) (fun _ => True) 0 0 0 1).rad.IsFin := by
    unfold part_ball finish
    dsimp only
    rw [sizes]
    simp [entry_radius, z]
  exact part_ball.ordered M oneProduct (fun _ => float64Zero) (fun _ => True) 0 0 0 1 (fun _ => 0) (fun _ => 0)
    (by norm_num)
    (fun k hk => by
      obtain rfl : k = 0 := by have := (Finset.mem_Ico.1 hk).2; omega
      simpa [oneProduct] using a0.2)
    (fun k hk => by
      obtain rfl : k = 0 := by have := (Finset.mem_Ico.1 hk).2; omega
      simpa [oneProduct] using b0.2)
    (fun _ _ h => absurd trivial h) fin [] [0] [] rfl

/-- `merge.result`, with no term: four balls `(0, 0, 0)`. -/
example (M : ArithModel) := by
  have empty : Result false (fun _ => zero_ball) (fun _ => zero_ball) (fun _ => 0) 0 0 part_bound zero_ball := by
    have enc : EnclosesC zero_ball 0 := by
      have h := (ball_to_complex_R.contract ⟨float64Zero, float64Zero, float64Zero⟩).2 0
        (by simpa [val_float64Zero] using encloses_point (h := float64Zero) trivial)
      rw [(ball_to_complex_R.contract _).1] at h
      simpa [zero_ball] using h
    have pos : (0 : ℝ) < part_bound := by
      unfold part_bound
      exact mul_pos (by norm_num) (zpow_pos two_pos _)
    exact ⟨nonNegOrInf_zero, by simpa using enc, fun _ => ⟨rfl, rfl⟩,
      fun _ => ⟨trivial, trivial, normal_zero, normal_zero, by simpa [zero_ball, val_float64Zero] using pos,
        by simpa [zero_ball, val_float64Zero] using pos⟩,
      fun _ k hk => by simp at hk, fun _ => ⟨rfl, fun k hk => by simp at hk⟩⟩
  exact merge.result M false (fun _ => zero_ball) (fun _ => zero_ball) (fun _ => 0) 0 (fun _ => zero_ball)
    fun w _ => by
      have k0 : k_begin split_form 0 w = 0 := by simp [k_begin, split_form]
      have k1 : k_end split_form 0 w = 0 := by simp [k_end, split_form]
      rw [k0, k1]
      exact empty

end arith.kernels.short_products

#print axioms arith.kernels.short_products.load_size.result
#print axioms arith.kernels.short_products.grid_fma.result
#print axioms arith.kernels.short_products.grid_exponent_uncapped.result
#print axioms arith.kernels.short_products.grid_error_factor.result
#print axioms arith.kernels.short_products.entry_radius.result
#print axioms arith.kernels.short_products.size_pass.result
#print axioms arith.kernels.short_products.renorm_groups.result
#print axioms arith.kernels.short_products.share.result
#print axioms arith.kernels.short_products.tile_product.contract
#print axioms arith.kernels.short_products.part_ball.result
#print axioms arith.kernels.short_products.part_ball.ordered
#print axioms arith.kernels.short_products.merge.result
#print axioms arith.kernels.short_products.tile_product.once
#print axioms arith.kernels.short_products.part_ball.empty
#print axioms arith.kernels.short_products.exists_tile_product
