import Audit.arith.kernels.exact_arith
import Audit.arith.kernels.residue_product
import Audit.Common.Tensor
import NSOrbit.Proofs.LapRnd170Main
import NSOrbit.Proofs.Rnd132Main
import Mathlib.Tactic.IrreducibleDef

/-!
# `elimination/kernels/factor.cu`: whole numbers of 96 bits and pairs of doubles

Page: `factor.md`. `M` is the rounded arithmetic of the card. For each function a definition that follows its steps,
and one theorem `name.contract`.

Of `pack_rows`, `unpack_rows`, `packed_residues`, `reconstruct`, `add_lower` and `pack_piece` only the step for
**one entry** (for `packed_residues`: four neighbouring entries) is written (`LEAN_SCOPE.md`): places, check sums, block and
thread numbers are not in Lean. A complex entry has two parts (part 0 real, part 1 imaginary), a real one has one.
A kernel that sets a bit of the fault word goes on; here the bit is the proposition `bad` of the result, and a
contract claims something about the values only if it does not hold.

A whole number of 96 bits is `word_int 3 w` (`residue_product.lean`): `w 0, w 1, w 2` are the three words.

The proofs use the supporting files for the sum of two pairs, the words of a number and the scaling (`LapRnd170Main`,
`Rnd132Main`), and the contracts of `residue_product.lean` for `nearest_int128`, `emit_residues`, `accumulate_digits`
and `crt_finish`.
-/

open NSOrbit NSOrbit.KitFloat Common
open NSOrbit.Rnd2aDefs (pow2i_eq)
open arith.kernels.exact_arith
open arith.kernels.residue_product (nearest_int128 emit_residues accumulate_digits crt_finish ModPlan EmitTables
  CrtTables BytesGood BytesSmall DigitsOf CrtOut plan_product parts n_channels ResidueByte residue_target word_int byte
  digit38 exactly rintZ pow2i pow2i_val weight_unit entry_byte)

namespace elimination.kernels.factor

/-- `pow2i` of the supporting statements is the same function. -/
lemma pow2i_old : NSOrbit.Rnd2aDefs.pow2i = pow2i := by funext e; rfl

/-! ## Numbers on a grid, and sums with their errors -/

/-- `v` is a whole multiple of `2 ^ k`. -/
def OnGrid (k : ℤ) (v : ℝ) : Prop := ∃ n : ℤ, v = (n : ℝ) * (2 : ℝ) ^ k

lemma onGrid_add {k : ℤ} {a b : ℝ} : OnGrid k a → OnGrid k b → OnGrid k (a + b) := by
  rintro ⟨m, rfl⟩ ⟨n, rfl⟩; exact ⟨m + n, by push_cast; ring⟩

lemma onGrid_sub {k : ℤ} {a b : ℝ} : OnGrid k a → OnGrid k b → OnGrid k (a - b) := by
  rintro ⟨m, rfl⟩ ⟨n, rfl⟩; exact ⟨m - n, by push_cast; ring⟩

lemma onGrid_rn (M : ArithModel) {k : ℤ} (hk : -1074 ≤ k) {v : ℝ} : OnGrid k v → OnGrid k (M.rn v) := by
  rintro ⟨n, rfl⟩; exact (NSOrbit.LapRnd170Main.rn_grid M k hk n).1

/-- Every stored number is a multiple of `2 ^ -1074`. -/
lemma onGrid_etaMin {x : Float64Val} (h : x.IsFin) : OnGrid (-1074) x.val :=
  exists_int_mul_etaMin (isFloat64Unbounded_val h)

/-- A number that is not 0 and lies on a grid is at least as large as the grid. -/
lemma le_abs_of_onGrid {k : ℤ} {v : ℝ} (h : OnGrid k v) (h0 : v ≠ 0) : (2 : ℝ) ^ k ≤ |v| := by
  obtain ⟨n, rfl⟩ := h
  have hn : n ≠ 0 := by rintro rfl; simp at h0
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have hp : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [abs_mul, abs_of_pos hp]
  exact le_mul_of_one_le_left hp.le h1

/-- If the second output of `sum_exact` is finite, all six operations are, and so are both arguments. -/
private lemma sum_noOv (M : ArithModel) {a b : Float64Val} (h : (sumExact M a b).2.IsFin) :
    NSOrbit.Rnd2bC.SumExactNoOv M a b ∧ a.IsFin ∧ b.IsFin := by
  have h' : (M.add_rn (M.sub_rn a (M.sub_rn (M.add_rn a b) (M.sub_rn (M.add_rn a b) a)))
      (M.sub_rn b (M.sub_rn (M.add_rn a b) a))).IsFin := h
  have h1 := add_rn_isFin_args M h'
  have h2 := sub_rn_isFin_args M h1.1
  have h3 := sub_rn_isFin_args M h1.2
  have h4 := sub_rn_isFin_args M h3.2
  exact ⟨⟨h4.1, h3.2, h2.2, h1.1, h1.2, h'⟩, h2.1, h3.1⟩

/-- A sum whose value is bounded by a stored number is finite and exact with its error. -/
private lemma sum_bounded (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) {F : ℝ}
    (hF : IsFloat64 F) (h : |a.val + b.val| ≤ F) (hbΩ : |b.val| < omegaMax) :
    (sumExact M a b).1.IsFin ∧ (sumExact M a b).2.IsFin ∧ (sumExact M a b).1.val = M.rn (a.val + b.val) ∧
      (sumExact M a b).1.val + (sumExact M a b).2.val = a.val + b.val ∧
      |(sumExact M a b).2.val| ≤ u * |a.val + b.val| ∧ |(sumExact M a b).1.val| ≤ F := by
  have hrn : |M.rn (a.val + b.val)| ≤ F := abs_rn_le_of_abs_le M hF.1 h
  have hs : (M.add_rn a b).IsFin :=
    (add_rn_isFin_iff M).2 ⟨ha, hb, hrn.trans ((le_abs_self F).trans hF.2)⟩
  have out : sum_exact M a b = ((sumExact M a b).1, (sumExact M a b).2) := sum_exact_eq_old M a b
  have he : (sumExact M a b).2.IsFin := (sum_exact.contract M out).2.2.2.2 hs hbΩ
  have noOv := (sum_noOv M he).1
  obtain ⟨h1, h2, -, h4, -⟩ := NSOrbit.LapRnd170Main.sum_facts M noOv
  exact ⟨hs, he, h1, h2, h4, h1 ▸ hrn⟩

/-- Two numbers of at most `2 ^ n`: the sum and its error are finite and at most `2 ^ (n + 1)`. -/
private lemma sum_pow (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) {n : ℤ}
    (hn : -1074 ≤ n) (hn' : n ≤ 1021) (h1 : |a.val| ≤ (2 : ℝ) ^ n) (h2 : |b.val| ≤ (2 : ℝ) ^ n) :
    (sumExact M a b).1.IsFin ∧ (sumExact M a b).2.IsFin ∧
      |(sumExact M a b).1.val| ≤ (2 : ℝ) ^ (n + 1) ∧ |(sumExact M a b).2.val| ≤ (2 : ℝ) ^ (n + 1) := by
  have hdouble : (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ n + (2 : ℝ) ^ n := by
    rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
  have hab : |a.val + b.val| ≤ (2 : ℝ) ^ (n + 1) :=
    hdouble ▸ (abs_add_le _ _).trans (add_le_add h1 h2)
  have hbΩ : |b.val| < omegaMax :=
    lt_of_le_of_lt (h2.trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn'))
      (lt_of_lt_of_le (zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by norm_num : (1021 : ℤ) < 1022))
        (two_zpow_le_omegaMax (by norm_num)))
  obtain ⟨c1, c2, -, -, c5, c6⟩ :=
    sum_bounded M ha hb (isFloat64_zpow (e := n + 1) (by omega) (by omega)) hab hbΩ
  refine ⟨c1, c2, c6, c5.trans ?_⟩
  have hu1 : u ≤ 1 := u_lt_one.le
  calc u * |a.val + b.val| ≤ 1 * (2 : ℝ) ^ (n + 1) := mul_le_mul hu1 hab (abs_nonneg _) (by norm_num)
    _ = (2 : ℝ) ^ (n + 1) := one_mul _

private lemma add_pow (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) {n : ℤ}
    (hn : -1074 ≤ n) (hn' : n ≤ 1021) (h1 : |a.val| ≤ (2 : ℝ) ^ n) (h2 : |b.val| ≤ (2 : ℝ) ^ n) :
    (M.add_rn a b).IsFin ∧ |(M.add_rn a b).val| ≤ (2 : ℝ) ^ (n + 1) := by
  have hdouble : (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ n + (2 : ℝ) ^ n := by
    rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
  have hab : |a.val + b.val| ≤ (2 : ℝ) ^ (n + 1) :=
    hdouble ▸ (abs_add_le _ _).trans (add_le_add h1 h2)
  have hF : IsFloat64 ((2 : ℝ) ^ (n + 1)) := isFloat64_zpow (by omega) (by omega)
  have hrn : |M.rn (a.val + b.val)| ≤ (2 : ℝ) ^ (n + 1) := abs_rn_le_of_abs_le M hF.1 hab
  have hs : (M.add_rn a b).IsFin :=
    (add_rn_isFin_iff M).2 ⟨ha, hb, hrn.trans ((le_abs_self _).trans hF.2)⟩
  exact ⟨hs, by rw [add_rn_val M hs]; exact hrn⟩

/-! ## `extend_add` -/

/-- `extend_add`, lines 71-79: the sum of the pairs `(h, l)` and `(x, y)`. -/
noncomputable irreducible_def extend_add (M : ArithModel) (h l x y : Float64Val) : Float64Val × Float64Val :=
  let se := sum_exact M h x
  let tr := sum_exact M l y
  let e₁ := M.add_rn se.2 tr.1
  let se' := sum_exact M se.1 e₁
  let e₃ := M.add_rn se'.2 tr.2
  sum_exact M se'.1 e₃

/-- The steps are those of the supporting definition. -/
theorem extend_add_eq_old (M : ArithModel) (h l x y : Float64Val) :
    extend_add M h l x y = NSOrbit.Rnd2aDefs.extendAdd M h l x y := by
  rw [extend_add_def]; simp only [sum_exact_eq_old]; rfl

/-- A finite low word of the result shows that no operation overflowed. -/
private lemma extend_add_noOv (M : ArithModel) {h l x y : Float64Val} (H : (extend_add M h l x y).2.IsFin) :
    NSOrbit.Rnd2bC.ExtendAddNoOv M h l x y ∧ h.IsFin ∧ l.IsFin ∧ x.IsFin ∧ y.IsFin ∧
      (extend_add M h l x y).1.IsFin := by
  rw [extend_add_def] at H ⊢
  simp only [sum_exact_eq_old] at H ⊢
  obtain ⟨n4, hs2, he3⟩ := sum_noOv M H
  obtain ⟨h2a, h2b⟩ := add_rn_isFin_args M he3
  obtain ⟨n3, hs1, he1⟩ := sum_noOv M h2a
  obtain ⟨h1a, h1b⟩ := add_rn_isFin_args M he1
  obtain ⟨n1, fh, fx⟩ := sum_noOv M h1a
  have h2b' : (sumExact M l y).2.IsFin := h2b
  obtain ⟨n2, fl, fy⟩ := sum_noOv M h2b'
  exact ⟨⟨n1, n2, he1, n3, he3, n4⟩, fh, fl, fx, fy, n4.1⟩

/-- With a target `(0, 0)` nothing is lost. This needs no supporting theorem. -/
private lemma extend_add_of_zero (M : ArithModel) {x y : Float64Val} (fx : x.IsFin) (fy : y.IsFin) {k : ℤ}
    (hk : -1074 ≤ k) (gx : OnGrid k x.val) (gy : OnGrid k y.val) (hx : |x.val| ≤ (2 : ℝ) ^ (1000 : ℤ))
    (low : |y.val| ≤ u * |x.val| + (2 : ℝ) ^ k) :
    (extend_add M float64Zero float64Zero x y).1.IsFin ∧ (extend_add M float64Zero float64Zero x y).2.IsFin ∧
      (extend_add M float64Zero float64Zero x y).1.val + (extend_add M float64Zero float64Zero x y).2.val
        = x.val + y.val := by
  have two1 : (1 : ℝ) ≤ 2 := by norm_num
  have hu1 : u ≤ 1 := u_lt_one.le
  have hΩ1 : (2 : ℝ) ^ (1023 : ℤ) ≤ omegaMax := two_zpow_le_omegaMax (by norm_num)
  have z0 : float64Zero.IsFin := trivial
  have v0 : float64Zero.val = 0 := rfl
  have two0 : (2 : ℝ) ≠ 0 := by norm_num
  -- all large powers in terms of `T = 2 ^ 1000`
  obtain ⟨T, hT⟩ : ∃ T : ℝ, (2 : ℝ) ^ (1000 : ℤ) = T := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, (2 : ℝ) ^ (971 : ℤ) = C := ⟨_, rfl⟩
  have T0 : 0 < T := by rw [← hT]; positivity
  have C0 : 0 < C := by rw [← hC]; positivity
  have e23 : (2 : ℝ) ^ (1023 : ℤ) = 8388608 * T := by
    rw [← hT, show (1023 : ℤ) = 23 + 1000 by norm_num, zpow_add₀ two0]; congr 1; norm_num
  have e71 : C * 536870912 = T := by
    rw [← hT, ← hC, show (1000 : ℤ) = 971 + 29 by norm_num, zpow_add₀ two0]; congr 1; norm_num
  have eΩ : omegaMax = 16777216 * T - C := by
    unfold omegaMax
    rw [hC, ← hT, show (1024 : ℤ) = 24 + 1000 by norm_num, zpow_add₀ two0]; congr 2; norm_num
  rw [hT] at hx
  -- the size of `y`
  have hy : |y.val| ≤ 8388608 * T + T := by
    by_cases hy0 : y.val = 0
    · rw [hy0, abs_zero]; positivity
    have hgy : (2 : ℝ) ^ k ≤ |y.val| := le_abs_of_onGrid gy hy0
    have hyΩ : |y.val| < (2 : ℝ) ^ (1024 : ℤ) :=
      lt_of_le_of_lt (abs_val_le_omegaMax fy) omegaMax_lt_two_zpow
    have hk' : k < 1024 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (lt_of_le_of_lt hgy hyΩ)
    have h1 : (2 : ℝ) ^ k ≤ 8388608 * T := e23 ▸ zpow_le_zpow_right₀ two1 (by omega)
    have h2 : u * |x.val| ≤ T := (mul_le_mul hu1 hx (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
    linarith
  -- a stored number above every sum that occurs
  obtain ⟨F, hFdef⟩ : ∃ F : ℝ, ((((2 : ℤ) ^ 22 + 1) * 2 ^ 30 : ℤ) : ℝ) * (2 : ℝ) ^ (971 : ℤ) = F := ⟨_, rfl⟩
  have hF : IsFloat64 F := hFdef ▸ isFloat64_dyadic (by norm_num) (by norm_num) (by norm_num)
  have Fv : F = 8388610 * T := by rw [← hFdef, hC, ← e71]; push_cast; ring
  have hyF : |y.val| ≤ F := by linarith only [hy, Fv, T0]
  have hxyF : |x.val + y.val| ≤ F := (abs_add_le _ _).trans (by linarith)
  have hyΩ : |y.val| < omegaMax := by rw [eΩ]; linarith only [hy, e71, T0, C0]
  have hxΩ : |x.val| < omegaMax := by rw [eΩ]; linarith only [hx, e71, T0, C0]
  have hxF : |x.val| ≤ F := by linarith only [hx, Fv, T0]
  -- the six steps
  obtain ⟨a1, a2, a3, a4, -, -⟩ := sum_bounded M z0 fx hF (by rw [v0, zero_add]; exact hxF) hxΩ
  have s1 : (sumExact M float64Zero x).1.val = x.val := by
    rw [a3, v0, zero_add, rn_of_unbounded M (isFloat64Unbounded_val fx)]
  have e1 : (sumExact M float64Zero x).2.val = 0 := by rw [s1, v0] at a4; linarith
  obtain ⟨b1, b2, b3, b4, -, -⟩ := sum_bounded M z0 fy hF (by rw [v0, zero_add]; exact hyF) hyΩ
  have s2 : (sumExact M float64Zero y).1.val = y.val := by
    rw [b3, v0, zero_add, rn_of_unbounded M (isFloat64Unbounded_val fy)]
  have e2 : (sumExact M float64Zero y).2.val = 0 := by rw [s2, v0] at b4; linarith
  have E1r : (sumExact M float64Zero x).2.val + (sumExact M float64Zero y).1.val = y.val := by
    rw [e1, s2, zero_add]
  have E1f : (M.add_rn (sumExact M float64Zero x).2 (sumExact M float64Zero y).1).IsFin := by
    refine (add_rn_isFin_iff M).2 ⟨a2, b1, ?_⟩
    rw [E1r, rn_of_unbounded M (isFloat64Unbounded_val fy)]
    exact abs_val_le_omegaMax fy
  have E1v : (M.add_rn (sumExact M float64Zero x).2 (sumExact M float64Zero y).1).val = y.val := by
    rw [add_rn_val M E1f, E1r, rn_of_unbounded M (isFloat64Unbounded_val fy)]
  set E1 := M.add_rn (sumExact M float64Zero x).2 (sumExact M float64Zero y).1 with hE1
  obtain ⟨c1, c2, -, c4, c5, -⟩ := sum_bounded M a1 E1f hF (by rw [s1, E1v]; exact hxyF) (by rw [E1v]; exact hyΩ)
  rw [s1, E1v] at c4 c5
  set s3 := (sumExact M (sumExact M float64Zero x).1 E1).1 with hs3
  set e3 := (sumExact M (sumExact M float64Zero x).1 E1).2 with he3
  have e3Ω : |e3.val| < omegaMax := by
    have h1 : |e3.val| ≤ 1 / 2 * F := by
      refine c5.trans (mul_le_mul ?_ hxyF (abs_nonneg _) (by norm_num))
      unfold u; norm_num
    have hF0 : 0 < F := by linarith only [Fv, T0]
    exact lt_of_lt_of_le (by linarith only [h1, hF0] : |e3.val| < F) ((le_abs_self _).trans hF.2)
  have E3r : e3.val + (sumExact M float64Zero y).2.val = e3.val := by rw [e2, add_zero]
  have E3f : (M.add_rn e3 (sumExact M float64Zero y).2).IsFin := by
    refine (add_rn_isFin_iff M).2 ⟨c2, b2, ?_⟩
    rw [E3r, rn_of_unbounded M (isFloat64Unbounded_val c2)]
    exact abs_val_le_omegaMax c2
  have E3v : (M.add_rn e3 (sumExact M float64Zero y).2).val = e3.val := by
    rw [add_rn_val M E3f, E3r, rn_of_unbounded M (isFloat64Unbounded_val c2)]
  set E3 := M.add_rn e3 (sumExact M float64Zero y).2 with hE3
  obtain ⟨d1, d2, -, d4, -, -⟩ := sum_bounded M c1 E3f hF (by rw [E3v, c4]; exact hxyF) (by rw [E3v]; exact e3Ω)
  rw [E3v, c4] at d4
  have out : extend_add M float64Zero float64Zero x y = sumExact M s3 E3 := by
    rw [extend_add_def]; simp only [sum_exact_eq_old]; rfl
  rw [out]
  exact ⟨d1, d2, d4⟩

/-- **`extend_add`.** Let `g = 2 ^ k ≥ 2 ^ -1074`, let the finite ones of `h, l, x, y` be multiples of `g`, and let
`|l| ≤ u |h|`, `|y| ≤ u |x| + g`. In the order of the page:
1. a finite `l'` shows that `h, l, x, y, h'` are finite; finite inputs with `|h|, |x| ≤ 2 ^ 1000` give a finite `l'`;
2. the error of the sum; 3. `|l'| ≤ u |h'|`, and the results stay multiples of `g`;
4. with `h = l = 0` nothing is lost; 5. four zeros give two zeros. -/
theorem extend_add.contract (M : ArithModel) {h l x y h' l' : Float64Val} {k : ℤ}
    (out : extend_add M h l x y = (h', l')) (hk : -1074 ≤ k)
    (grid_h : h.IsFin → OnGrid k h.val) (grid_l : l.IsFin → OnGrid k l.val)
    (grid_x : x.IsFin → OnGrid k x.val) (grid_y : y.IsFin → OnGrid k y.val)
    (low_h : h.IsFin → l.IsFin → |l.val| ≤ u * |h.val|)
    (low_x : x.IsFin → y.IsFin → |y.val| ≤ u * |x.val| + (2 : ℝ) ^ k) :
    (l'.IsFin → h.IsFin ∧ l.IsFin ∧ x.IsFin ∧ y.IsFin ∧ h'.IsFin) ∧
    (h.IsFin → l.IsFin → x.IsFin → y.IsFin → |h.val| ≤ (2 : ℝ) ^ (1000 : ℤ) →
      |x.val| ≤ (2 : ℝ) ^ (1000 : ℤ) → l'.IsFin) ∧
    (l'.IsFin → |h'.val + l'.val - (h.val + l.val + x.val + y.val)| ≤
      3 * u ^ 2 * (1 + 4 * u) * (|h.val| + |x.val|)) ∧
    (l'.IsFin → |l'.val| ≤ u * |h'.val| ∧ OnGrid k h'.val ∧ OnGrid k l'.val) ∧
    (h = float64Zero → l = float64Zero → x.IsFin → y.IsFin → |x.val| ≤ (2 : ℝ) ^ (1000 : ℤ) →
      h'.IsFin ∧ l'.IsFin ∧ h'.val + l'.val = x.val + y.val) ∧
    (h = float64Zero → l = float64Zero → x = float64Zero → y = float64Zero →
      h' = float64Zero ∧ l' = float64Zero) := by
  have eh : h' = (extend_add M h l x y).1 := by rw [out]
  have el : l' = (extend_add M h l x y).2 := by rw [out]
  -- from the supporting theorem: the error and the size of the low word
  have old : l'.IsFin → |h'.val + l'.val - (h.val + l.val + x.val + y.val)| ≤
        3 * u ^ 2 * (1 + 4 * u) * (|h.val| + |x.val|) ∧
      |l'.val| ≤ u * |h'.val| ∧ OnGrid k h'.val ∧ OnGrid k l'.val := by
    intro fin
    obtain ⟨noOv, fh, fl, fx, fy, -⟩ := extend_add_noOv M (h := h) (l := l) (x := x) (y := y) (el ▸ fin)
    have hyp : NSOrbit.Rnd2bDefs.ExtendAddHyp k h l x y := by
      obtain ⟨mh, e1⟩ := grid_h fh
      obtain ⟨ml, e2⟩ := grid_l fl
      obtain ⟨mx, e3⟩ := grid_x fx
      obtain ⟨my, e4⟩ := grid_y fy
      exact ⟨hk, fh, fl, fx, fy, ⟨mh, ml, mx, my, e1, e2, e3, e4⟩, low_h fh fl, low_x fx fy⟩
    have res := NSOrbit.rnd_170 M k h l x y hyp noOv
    have eq : NSOrbit.Rnd2bDefs.extendAddFCU M h l x y = (h', l') := by
      rw [← out, extend_add_eq_old]
    rw [eq] at res
    refine ⟨res.1, res.2, ?_⟩
    -- the grid: every step rounds a multiple of `2 ^ k`
    obtain ⟨n1, n2, he1f, n3, he3f, n4⟩ := noOv
    obtain ⟨s1, p1, -⟩ := NSOrbit.LapRnd170Main.sum_facts M n1
    obtain ⟨s2, p2, -⟩ := NSOrbit.LapRnd170Main.sum_facts M n2
    obtain ⟨s3, p3, -⟩ := NSOrbit.LapRnd170Main.sum_facts M n3
    obtain ⟨s4, p4, -⟩ := NSOrbit.LapRnd170Main.sum_facts M n4
    have gs1 : OnGrid k (sumExact M h x).1.val := by
      rw [s1]; exact onGrid_rn M hk (onGrid_add (grid_h fh) (grid_x fx))
    have ge1 : OnGrid k (sumExact M h x).2.val := by
      rw [show (sumExact M h x).2.val = h.val + x.val - (sumExact M h x).1.val by linarith]
      exact onGrid_sub (onGrid_add (grid_h fh) (grid_x fx)) gs1
    have gs2 : OnGrid k (sumExact M l y).1.val := by
      rw [s2]; exact onGrid_rn M hk (onGrid_add (grid_l fl) (grid_y fy))
    have ge2 : OnGrid k (sumExact M l y).2.val := by
      rw [show (sumExact M l y).2.val = l.val + y.val - (sumExact M l y).1.val by linarith]
      exact onGrid_sub (onGrid_add (grid_l fl) (grid_y fy)) gs2
    set E1 := M.add_rn (sumExact M h x).2 (sumExact M l y).1 with hE1
    have gE1 : OnGrid k E1.val := by
      rw [add_rn_val M he1f]; exact onGrid_rn M hk (onGrid_add ge1 gs2)
    have gs3 : OnGrid k (sumExact M (sumExact M h x).1 E1).1.val := by
      rw [s3]; exact onGrid_rn M hk (onGrid_add gs1 gE1)
    have ge3 : OnGrid k (sumExact M (sumExact M h x).1 E1).2.val := by
      rw [show (sumExact M (sumExact M h x).1 E1).2.val =
        (sumExact M h x).1.val + E1.val - (sumExact M (sumExact M h x).1 E1).1.val by linarith]
      exact onGrid_sub (onGrid_add gs1 gE1) gs3
    set E3 := M.add_rn (sumExact M (sumExact M h x).1 E1).2 (sumExact M l y).2 with hE3
    have gE3 : OnGrid k E3.val := by
      rw [add_rn_val M he3f]; exact onGrid_rn M hk (onGrid_add ge3 ge2)
    have gs4 : OnGrid k (sumExact M (sumExact M (sumExact M h x).1 E1).1 E3).1.val := by
      rw [s4]; exact onGrid_rn M hk (onGrid_add gs3 gE3)
    have ge4 : OnGrid k (sumExact M (sumExact M (sumExact M h x).1 E1).1 E3).2.val := by
      rw [show (sumExact M (sumExact M (sumExact M h x).1 E1).1 E3).2.val =
        (sumExact M (sumExact M h x).1 E1).1.val + E3.val -
          (sumExact M (sumExact M (sumExact M h x).1 E1).1 E3).1.val by linarith]
      exact onGrid_sub (onGrid_add gs3 gE3) gs4
    have res' : (sumExact M (sumExact M (sumExact M h x).1 E1).1 E3) = (h', l') := by
      rw [← out, extend_add_eq_old]; rfl
    rw [res'] at gs4 ge4
    exact ⟨gs4, ge4⟩
  -- with a target (0, 0) nothing is lost
  have zero : h = float64Zero → l = float64Zero → x.IsFin → y.IsFin → |x.val| ≤ (2 : ℝ) ^ (1000 : ℤ) →
      h'.IsFin ∧ l'.IsFin ∧ h'.val + l'.val = x.val + y.val := by
    intro h0 l0 fx fy hx
    have := extend_add_of_zero M fx fy hk (grid_x fx) (grid_y fy) hx (low_x fx fy)
    rw [h0, l0] at out
    rw [out] at this
    exact this
  refine ⟨fun fin => ?_, fun fh fl fx fy bh bx => ?_, fun fin => (old fin).1, fun fin => (old fin).2, zero,
    fun h0 l0 x0 y0 => ?_⟩
  · obtain ⟨-, fh, fl, fx, fy, f1⟩ := extend_add_noOv M (h := h) (l := l) (x := x) (y := y) (el ▸ fin)
    exact ⟨fh, fl, fx, fy, eh ▸ f1⟩
  · by_cases hk' : k ≤ 1000
    · have two1 : (1 : ℝ) ≤ 2 := by norm_num
      have hu1 : u ≤ 1 := u_lt_one.le
      have p : ∀ a b : ℤ, a ≤ b → (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b := fun a b h => zpow_le_zpow_right₀ two1 h
      have mulu : ∀ v : ℝ, u * |v| ≤ |v| := fun v => (mul_le_mul_of_nonneg_right hu1 (abs_nonneg v)).trans_eq (one_mul _)
      have bl : |l.val| ≤ (2 : ℝ) ^ (1000 : ℤ) := (low_h fh fl).trans ((mulu _).trans bh)
      have by' : |y.val| ≤ (2 : ℝ) ^ (1001 : ℤ) := by
        have h1 := (low_x fx fy).trans (add_le_add ((mulu _).trans bx) (p k 1000 hk'))
        rw [show (1001 : ℤ) = 1000 + 1 by norm_num, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
        linarith
      obtain ⟨a1, a2, a3, a4⟩ := sum_pow M fh fx (n := 1001) (by norm_num) (by norm_num)
        (bh.trans (p _ _ (by norm_num))) (bx.trans (p _ _ (by norm_num)))
      obtain ⟨b1, b2, b3, b4⟩ := sum_pow M fl fy (n := 1001) (by norm_num) (by norm_num)
        (bl.trans (p _ _ (by norm_num))) by'
      norm_num only at a3 a4 b3 b4
      obtain ⟨c1, c2⟩ := add_pow M a2 b1 (n := 1002) (by norm_num) (by norm_num) a4 b3
      norm_num only at c2
      obtain ⟨d1, d2, d3, d4⟩ := sum_pow M a1 c1 (n := 1003) (by norm_num) (by norm_num)
        (a3.trans (p _ _ (by norm_num))) c2
      norm_num only at d3 d4
      obtain ⟨e1, e2⟩ := add_pow M d2 b2 (n := 1004) (by norm_num) (by norm_num) d4
        (b4.trans (p _ _ (by norm_num)))
      norm_num only at e2
      obtain ⟨-, f2, -⟩ := sum_pow M d1 e1 (n := 1005) (by norm_num) (by norm_num)
        (d3.trans (p _ _ (by norm_num))) e2
      have res : extend_add M h l x y = sumExact M (sumExact M (sumExact M h x).1
          (M.add_rn (sumExact M h x).2 (sumExact M l y).1)).1
          (M.add_rn (sumExact M (sumExact M h x).1 (M.add_rn (sumExact M h x).2 (sumExact M l y).1)).2
            (sumExact M l y).2) := by
        rw [extend_add_eq_old]; rfl
      rw [el, res]; exact f2
    · have big : (2 : ℝ) ^ (1000 : ℤ) < (2 : ℝ) ^ k :=
        zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)
      have small : ∀ v : Float64Val, v.IsFin → OnGrid k v.val → |v.val| ≤ (2 : ℝ) ^ (1000 : ℤ) →
          v = float64Zero := by
        intro v fv gv bv
        have : v.val = 0 := by
          by_contra h0
          exact absurd (le_abs_of_onGrid gv h0) (not_le.2 (lt_of_le_of_lt bv big))
        exact eq_of_isFin_val fv trivial this
      have h0 := small h fh (grid_h fh) bh
      have x0 := small x fx (grid_x fx) bx
      have l0 : l = float64Zero := by
        have h1 := low_h fh fl
        rw [h0, show float64Zero.val = 0 from rfl, abs_zero, mul_zero] at h1
        exact eq_of_isFin_val fl trivial (abs_nonpos_iff.1 h1)
      exact (zero h0 l0 fx fy bx).2.1
  · have fx : x.IsFin := by rw [x0]; trivial
    have fy : y.IsFin := by rw [y0]; trivial
    have vx : x.val = 0 := by rw [x0]; rfl
    have vy : y.val = 0 := by rw [y0]; rfl
    obtain ⟨f1, f2, sum⟩ := zero h0 l0 fx fy (by rw [vx, abs_zero]; positivity)
    rw [vx, vy, add_zero] at sum
    have low := (old f2).2.1
    have hl : l'.val = -h'.val := by linarith
    rw [hl, abs_neg] at low
    have hv : h'.val = 0 := by
      by_contra hne
      have : u * |h'.val| < 1 * |h'.val| := mul_lt_mul_of_pos_right u_lt_one (abs_pos.2 hne)
      linarith
    exact ⟨eq_of_isFin_val f1 trivial hv, eq_of_isFin_val f2 trivial (by rw [hl, hv, neg_zero]; rfl)⟩

/-- The assumptions of `extend_add.contract` can all hold. -/
example : ∃ (h l x y : Float64Val) (k : ℤ), -1074 ≤ k ∧ (h.IsFin → OnGrid k h.val) ∧ (l.IsFin → OnGrid k l.val) ∧
    (x.IsFin → OnGrid k x.val) ∧ (y.IsFin → OnGrid k y.val) ∧ (h.IsFin → l.IsFin → |l.val| ≤ u * |h.val|) ∧
    (x.IsFin → y.IsFin → |y.val| ≤ u * |x.val| + (2 : ℝ) ^ k) := by
  have g1 : OnGrid 0 float64One.val := ⟨1, by simp [val_float64One]⟩
  have g0 : OnGrid 0 float64Zero.val := ⟨0, by simp [val_float64Zero]⟩
  refine ⟨float64One, float64Zero, float64One, float64Zero, 0, by norm_num, fun _ => g1, fun _ => g0,
    fun _ => g1, fun _ => g0, fun _ _ => ?_, fun _ _ => ?_⟩
  · simp [val_float64Zero, val_float64One, u_nonneg]
  · simp [val_float64Zero, val_float64One]
    linarith [u_nonneg]

/-- Two numbers that add to 0, the second at most `u` times the first: both are 0. -/
private lemma pair_zero {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) (s : a.val + b.val = 0)
    (low : |b.val| ≤ u * |a.val|) : a = float64Zero ∧ b = float64Zero := by
  have hl : b.val = -a.val := by linarith
  rw [hl, abs_neg] at low
  have hv : a.val = 0 := by
    by_contra hne
    have : u * |a.val| < 1 * |a.val| := mul_lt_mul_of_pos_right u_lt_one (abs_pos.2 hne)
    linarith
  exact ⟨eq_of_isFin_val ha trivial hv, eq_of_isFin_val hb trivial (by rw [hl, hv, neg_zero]; rfl)⟩

/-! ## `words_to_pair` -/

/-- The three words of `word_int 3`, written out. -/
lemma word_int_three (w : ℕ → BitVec 32) :
    word_int 3 w = ((w 0).toNat : ℤ) + (w 1).toNat * 2 ^ 32 + (w 2).toNat * 2 ^ 64 - 2 ^ 95 := by
  simp [word_int, Finset.sum_range_succ]

/-- `words_to_pair`, lines 63-68. A shift of a signed number to the right by 11 bits is the division by `2 ^ 11`
rounded down, and the lowest 11 bits are the remainder. The change of a whole number to a double rounds to nearest
(`lit`). -/
noncomputable irreducible_def words_to_pair (M : ArithModel) (w : ℕ → BitVec 32) : Float64Val × Float64Val :=
  let q : ℤ := ((w 2 ^^^ 0x80000000#32) ++ w 1 : BitVec 64).toInt
  let H : ℤ := q / 2 ^ 11
  let R : ℤ := q % 2 ^ 11 * 2 ^ 32 + (w 0).toNat
  sum_exact M (M.mul_rn (lit M H) (pow2i 43)) (lit M R)

/-- The three words as the supporting statements name them. -/
def word3 (w : ℕ → BitVec 32) : NSOrbit.Rnd2bDefs.Word3 := ⟨(w 0).toNat, (w 1).toNat, (w 2).toNat⟩

lemma word_int_eq (w : ℕ → BitVec 32) : word_int 3 w = NSOrbit.Rnd2bDefs.wordsToInt (word3 w) := by
  have h0 := (w 0).isLt
  have h1 := (w 1).isLt
  have h2 := (w 2).isLt
  rw [word_int_three]
  unfold NSOrbit.Rnd2bDefs.wordsToInt word3
  simp only [Nat.mod_eq_of_lt h0, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]

private lemma f64_int_eq_lit (M : ArithModel) {n : ℤ} (hn : |n| ≤ 2 ^ 53 - 1) :
    NSOrbit.Rnd2aDefs.f64 (n : ℝ) = lit M (n : ℝ) := by
  have h : IsFloat64 (n : ℝ) := isFloat64_int hn
  unfold NSOrbit.Rnd2aDefs.f64 lit
  rw [dif_pos h, roundRNVal_eq_self M h]

/-- The steps are those of the supporting definition. -/
theorem words_to_pair_eq_old (M : ArithModel) (w : ℕ → BitVec 32) :
    words_to_pair M w = NSOrbit.Rnd2bDefs.wordsToPair M (word3 w) := by
  have h0 := (w 0).isLt
  have h1 := (w 1).isLt
  have h2 := (w 2).isLt
  have hx : (w 2 ^^^ 0x80000000#32).toNat = (w 2).toNat ^^^ 2 ^ 31 := by
    rw [BitVec.toNat_xor]; rfl
  have hxlt : (w 2).toNat ^^^ 2 ^ 31 < 2 ^ 32 := Nat.xor_lt_two_pow h2 (by norm_num)
  have happ : ((w 2 ^^^ 0x80000000#32) ++ w 1 : BitVec 64).toNat =
      ((w 2).toNat ^^^ 2 ^ 31) * 2 ^ 32 + (w 1).toNat := by
    rw [BitVec.toNat_append, hx, ← Nat.shiftLeft_add_eq_or_of_lt h1, Nat.shiftLeft_eq]
  set qU : ℕ := ((w 2).toNat ^^^ 2 ^ 31) * 2 ^ 32 + (w 1).toNat with hqU
  have hqlt : qU < 2 ^ 64 := by omega
  have hq : ((w 2 ^^^ 0x80000000#32) ++ w 1 : BitVec 64).toInt = NSOrbit.Rnd2bDefs.i64OfU64 qU := by
    rw [BitVec.toInt_eq_toNat_cond, happ]
    unfold NSOrbit.Rnd2bDefs.i64OfU64
    simp only [Nat.mod_eq_of_lt hqlt]
    split_ifs <;> omega
  set q : ℤ := NSOrbit.Rnd2bDefs.i64OfU64 qU with hqdef
  have hqb : -(2 : ℤ) ^ 63 ≤ q ∧ q < 2 ^ 63 := by
    rw [hqdef]; unfold NSOrbit.Rnd2bDefs.i64OfU64
    simp only [Nat.mod_eq_of_lt hqlt]
    split_ifs <;> omega
  have hR : q % 2 ^ 11 * 2 ^ 32 + ((w 0).toNat : ℤ) =
      (((q % (2 : ℤ) ^ 11).toNat * 2 ^ 32 + (w 0).toNat : ℕ) : ℤ) := by
    have : 0 ≤ q % (2 : ℤ) ^ 11 := Int.emod_nonneg _ (by norm_num)
    rw [Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg this]; push_cast; ring
  have hHb : |q / (2 : ℤ) ^ 11| ≤ 2 ^ 53 - 1 := by rw [abs_le]; omega
  have hRb : |q % (2 : ℤ) ^ 11 * 2 ^ 32 + ((w 0).toNat : ℤ)| ≤ 2 ^ 53 - 1 := by rw [abs_le]; omega
  have old : NSOrbit.Rnd2bDefs.wordsToPair M (word3 w) =
      sumExact M (M.mul_rn (NSOrbit.Rnd2aDefs.f64 ((q / (2 : ℤ) ^ 11 : ℤ) : ℝ)) (pow2i 43))
        (NSOrbit.Rnd2aDefs.f64 (((((q % (2 : ℤ) ^ 11).toNat * 2 ^ 32 + (w 0).toNat : ℕ) : ℤ)) : ℝ)) := by
    rw [← pow2i_old]
    unfold NSOrbit.Rnd2bDefs.wordsToPair word3
    simp only [Nat.mod_eq_of_lt h0, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
    rfl
  rw [old, words_to_pair_def, sum_exact_eq_old]
  simp only [hq]
  rw [← hR, f64_int_eq_lit M hHb, f64_int_eq_lit M hRb]

private lemma mul_rn_one (M : ArithModel) {x : Float64Val} (h : (M.mul_rn x (pow2i 0)).IsFin) :
    x.IsFin ∧ (M.mul_rn x (pow2i 0)).val = x.val := by
  have fx := (mul_rn_isFin_args M h).1
  refine ⟨fx, ?_⟩
  have e : (pow2i 0).val = 1 := by
    rw [(pow2i_val (e := 0) (by norm_num) (by norm_num)).2, zpow_zero]
  rw [mul_rn_val M h, e, mul_one, rn_of_unbounded M (isFloat64Unbounded_val fx)]

/-- A rounded whole number is a whole number. -/
private lemma rn_int (M : ArithModel) (N : ℤ) : ∃ a : ℤ, M.rn (N : ℝ) = (a : ℝ) := by
  by_cases h : |N| ≤ 2 ^ 53 - 1
  · exact ⟨N, rn_of_unbounded M (isFloat64Unbounded_int h)⟩
  have hp : (2 : ℝ) ^ 52 ≤ |(N : ℝ)| := by
    have : (2 : ℤ) ^ 52 ≤ |N| := by omega
    exact_mod_cast this
  have hu52 : IsFloat64Unbounded ((2 : ℝ) ^ (52 : ℤ)) := isFloat64Unbounded_zpow (by norm_num)
  have big : (2 : ℝ) ^ (52 : ℤ) ≤ |M.rn (N : ℝ)| := by
    rw [← rn_abs]
    exact le_rn_of_le M hu52 (by exact_mod_cast hp)
  obtain ⟨n, hn⟩ := exists_int_of_two_pow_52_le (M.rn_mem (N : ℝ)) (by exact_mod_cast big)
  exact ⟨n, hn⟩

private lemma word_int_abs (w : ℕ → BitVec 32) : |word_int 3 w| ≤ 2 ^ 95 := by
  have h0 := (w 0).isLt
  have h1 := (w 1).isLt
  have h2 := (w 2).isLt
  rw [word_int_three, abs_le]; omega

/-- **`words_to_pair`.** The pair stands for the number `N` of the words without error; the high word is `N` rounded to
nearest; both are whole numbers. -/
theorem words_to_pair.contract (M : ArithModel) {w : ℕ → BitVec 32} {x y : Float64Val}
    (out : words_to_pair M w = (x, y)) :
    x.IsFin ∧ y.IsFin ∧ x.val + y.val = (word_int 3 w : ℝ) ∧ x.val = M.rn (word_int 3 w) ∧
    |y.val| ≤ u * |x.val| ∧ (∃ a : ℤ, x.val = a) ∧ (∃ b : ℤ, y.val = b) ∧ |x.val| ≤ (2 : ℝ) ^ (95 : ℤ) := by
  have old := NSOrbit.rnd_132 M (word3 w) 0 (by norm_num) (by norm_num)
  have read : NSOrbit.Rnd2bDefs.unpackReadPair M 0 (word3 w) =
      (M.mul_rn x (pow2i 0), M.mul_rn y (pow2i 0)) := by
    rw [← pow2i_old]
    unfold NSOrbit.Rnd2bDefs.unpackReadPair
    rw [← words_to_pair_eq_old, out]; rfl
  rw [read, ← word_int_eq] at old
  obtain ⟨f1, f2, sum, low⟩ := old
  obtain ⟨fx, vx⟩ := mul_rn_one M f1
  obtain ⟨fy, vy⟩ := mul_rn_one M f2
  simp only [vx, vy, zpow_zero, mul_one] at sum low
  have vx' : x.val = M.rn (word_int 3 w) := by
    have o := out
    rw [words_to_pair_def] at o
    obtain ⟨-, c1, c2, -⟩ := sum_exact.contract M o
    have s := (c1 fx).2.2
    have e := (c2 fy).2.1
    rw [s, ← e, sum]
  obtain ⟨a, ha⟩ := rn_int M (word_int 3 w)
  refine ⟨fx, fy, sum, vx', low, ⟨a, by rw [vx', ha]⟩, ⟨word_int 3 w - a, ?_⟩, ?_⟩
  · have : y.val = (word_int 3 w : ℝ) - x.val := by linarith
    rw [this, vx', ha]; push_cast; ring
  · rw [vx']
    exact abs_rn_le_of_abs_le M (isFloat64Unbounded_zpow (by norm_num)) (by exact_mod_cast word_int_abs w)

/-! ## The row sum, rounded upwards, and the row maximum -/

/-- A number `≥ 0` or `+∞`, as the row maxima and their terms are. -/
def RowNumber (m : Float64Val) : Prop := NonNegOrInf m ∧ m ≠ .nan

private lemma rowNumber_zero : RowNumber float64Zero := ⟨nonNegOrInf_zero, by simp [float64Zero]⟩

private lemma rowNumber_abs {a : Float64Val} (h : a.IsFin) : RowNumber a.abs := by
  refine ⟨nonNegOrInf_abs a, fun e => ?_⟩
  have := isFin_abs_iff.2 h
  rw [e] at this
  exact this

private lemma rowNumber_add_ru (M : ArithModel) {a b : Float64Val} (ha : RowNumber a) (hb : RowNumber b) :
    RowNumber (M.add_ru a b) := by
  refine ⟨nonNegOrInf_add_ru M ha.1 hb.1, ?_⟩
  obtain ⟨⟨na, -⟩, ma⟩ := ha
  obtain ⟨⟨nb, -⟩, mb⟩ := hb
  rw [M.add_ru_eq]
  cases a with
  | nan => exact absurd rfl ma
  | negInf => exact absurd rfl na
  | posInf =>
    cases b with
    | nan => exact absurd rfl mb
    | negInf => exact absurd rfl nb
    | posInf => simp [ieeeAdd]
    | finite y hy => simp [ieeeAdd]
  | finite x hx =>
    cases b with
    | nan => exact absurd rfl mb
    | negInf => exact absurd rfl nb
    | posInf => simp [ieeeAdd]
    | finite y hy =>
      simp only [ieeeAdd]
      unfold roundRUVal
      split_ifs <;> simp

/-- Lines 222 and 362: the sum over the parts of `|h| + |x|`, every addition rounded upwards. -/
noncomputable def row_sum (M : ArithModel) {κ : ℕ} (h x : Fin κ → Float64Val) : Float64Val :=
  (List.finRange κ).foldl (fun n c => M.add_ru n (M.add_ru (h c).abs (x c).abs)) float64Zero

private lemma add_ru_ge (M : ArithModel) {a b : Float64Val} (ha : NonNegOrInf a) (hb : NonNegOrInf b)
    (h : (M.add_ru a b).IsFin) : a.IsFin ∧ b.IsFin ∧ a.val + b.val ≤ (M.add_ru a b).val := by
  obtain ⟨fa, fb⟩ := add_ru_isFin_args M h
  refine ⟨fa, fb, ?_⟩
  rw [add_ru_finite M fa fb] at h ⊢
  exact le_roundRUVal_val M h

private lemma row_sum_list (M : ArithModel) {κ : ℕ} (h x : Fin κ → Float64Val) (L : List (Fin κ)) :
    ∀ n : Float64Val, NonNegOrInf n →
      let r := L.foldl (fun n c => M.add_ru n (M.add_ru (h c).abs (x c).abs)) n
      NonNegOrInf r ∧ (r.IsFin → n.IsFin ∧ n.val + (L.map fun c => |(h c).val| + |(x c).val|).sum ≤ r.val) := by
  induction L with
  | nil => intro n hn; exact ⟨hn, fun f => ⟨f, by simp⟩⟩
  | cons c L ih =>
    intro n hn
    have hp : NonNegOrInf (M.add_ru (h c).abs (x c).abs) :=
      nonNegOrInf_add_ru M (nonNegOrInf_abs _) (nonNegOrInf_abs _)
    obtain ⟨r1, r2⟩ := ih _ (nonNegOrInf_add_ru M hn hp)
    refine ⟨r1, fun f => ?_⟩
    obtain ⟨f1, le1⟩ := r2 f
    obtain ⟨fn, fp, le2⟩ := add_ru_ge M hn hp f1
    obtain ⟨-, -, le3⟩ := add_ru_ge M (nonNegOrInf_abs (h c)) (nonNegOrInf_abs (x c)) fp
    rw [val_abs, val_abs] at le3
    refine ⟨fn, ?_⟩
    simp only [List.map_cons, List.sum_cons, List.foldl_cons]
    linarith

private lemma row_sum_number (M : ArithModel) {κ : ℕ} {h x : Fin κ → Float64Val} (fh : ∀ c, (h c).IsFin)
    (fx : ∀ c, (x c).IsFin) : RowNumber (row_sum M h x) := by
  have : ∀ (L : List (Fin κ)) (n : Float64Val), RowNumber n →
      RowNumber (L.foldl (fun n c => M.add_ru n (M.add_ru (h c).abs (x c).abs)) n) := by
    intro L
    induction L with
    | nil => exact fun n hn => hn
    | cons c L ih =>
      intro n hn
      exact ih _ (rowNumber_add_ru M hn (rowNumber_add_ru M (rowNumber_abs (fh c)) (rowNumber_abs (fx c))))
  exact this _ _ rowNumber_zero

/-- The rounded row sum is never below 0, and if it is finite it is at least the exact sum. -/
theorem row_sum_spec (M : ArithModel) {κ : ℕ} (h x : Fin κ → Float64Val) :
    NonNegOrInf (row_sum M h x) ∧
      ((row_sum M h x).IsFin → ∑ c, (|(h c).val| + |(x c).val|) ≤ (row_sum M h x).val) := by
  obtain ⟨r1, r2⟩ := row_sum_list M h x (List.finRange κ) float64Zero nonNegOrInf_zero
  refine ⟨r1, fun f => ?_⟩
  have := (r2 f).2
  rw [val_float64Zero, zero_add, ← List.ofFn_eq_map, List.sum_ofFn] at this
  exact this

/-- `fmax` and `atomicMax` of a maximum `m` and a new number `v`, both `≥ 0` (a `v` that is not a number is dropped,
as `fmax` drops it). -/
noncomputable def raised (m v : Float64Val) : Float64Val := by
  classical exact if Float64Val.lt m v then v else m

private lemma raised_ge {m v : Float64Val} (hm : RowNumber m) (f : (raised m v).IsFin) :
    m.IsFin ∧ m.val ≤ (raised m v).val := by
  unfold raised at f ⊢
  split_ifs at f ⊢ with c
  · cases m <;> cases v <;> simp [Float64Val.lt, Float64Val.IsFin, Float64Val.val] at c f ⊢
    · exact c.le
    · exact hm.1.1 rfl
  · exact ⟨f, le_rfl⟩

private lemma raised_spec {m v : Float64Val} (hm : RowNumber m) (hv : RowNumber v) :
    RowNumber (raised m v) ∧ ((raised m v).IsFin → v.IsFin ∧ v.val ≤ (raised m v).val) := by
  unfold raised
  split_ifs with c
  · exact ⟨hv, fun f => ⟨f, le_rfl⟩⟩
  refine ⟨hm, fun f => ?_⟩
  cases m with
  | nan => exact (show False from f).elim
  | posInf => exact (show False from f).elim
  | negInf => exact (show False from f).elim
  | finite a ha =>
    cases v with
    | nan => exact absurd rfl hv.2
    | negInf => exact absurd rfl hv.1.1
    | posInf => exact absurd trivial c
    | finite b hb => exact ⟨trivial, not_lt.1 c⟩

/-! ## `unpack_rows`, one entry -/

/-- The report bit and the new pairs of the parts of one entry. -/
structure Words (κ : ℕ) where
  bad : Prop
  hi : Fin κ → Float64Val
  lo : Fin κ → Float64Val

/-- The same with the maximum of the target row after the call. -/
structure Entry (κ : ℕ) extends Words κ where
  top : Float64Val

/-- Lines 200-219 of one part: the pair of the words, scaled. `stored` says `j < n`; otherwise the words are not
read and the pair is `(0, 0)`. -/
noncomputable def unpack_read (M : ArithModel) (e : ℤ) (stored : Bool) (w : ℕ → BitVec 32) :
    Float64Val × Float64Val :=
  let f := pow2i (if e < -700 ∨ 600 < e then 0 else e)
  if stored then (M.mul_rn (words_to_pair M w).1 f, M.mul_rn (words_to_pair M w).2 f)
  else (float64Zero, float64Zero)

/-- `unpack_rows`, lines 200-228, for one entry. `e = a_i + b_j - s` as on the page; `add` is the switch; `(h, l)` is the target
before the call, `m` the maximum of the target row before it. With `add` the columns `j ≥ n` are not visited. -/
noncomputable def unpack_rows (M : ArithModel) {κ : ℕ} (e : ℤ) (stored add : Bool) (w : Fin κ → ℕ → BitVec 32)
    (h l : Fin κ → Float64Val) (m : Float64Val) : Entry κ :=
  let x := fun c => (unpack_read M e stored (w c)).1
  let y := fun c => (unpack_read M e stored (w c)).2
  { bad := (add = false ∨ stored = true) ∧ (e < -700 ∨ 600 < e)
    hi := fun c => if add then (if stored then (extend_add M (h c) (l c) (x c) (y c)).1 else h c) else x c
    lo := fun c => if add then (if stored then (extend_add M (h c) (l c) (x c) (y c)).2 else l c) else y c
    top := if add && stored then raised m (row_sum M h x) else m }

/-- The scaled pair of a stored entry is exact. -/
private lemma unpack_read_exact (M : ArithModel) {e : ℤ} (lo : -700 ≤ e) (hi : e ≤ 600) (w : ℕ → BitVec 32) :
    let p := unpack_read M e true w
    p.1.IsFin ∧ p.2.IsFin ∧ p.1.val = M.rn (word_int 3 w) * (2 : ℝ) ^ e ∧
      p.1.val + p.2.val = (word_int 3 w : ℝ) * (2 : ℝ) ^ e ∧ |p.2.val| ≤ u * |p.1.val| ∧
      |p.1.val| ≤ (2 : ℝ) ^ (695 : ℤ) := by
  intro p
  have old := NSOrbit.rnd_132 M (word3 w) e lo hi
  have read : NSOrbit.Rnd2bDefs.unpackReadPair M e (word3 w) = p := by
    have cond : -700 ≤ e ∧ e ≤ 600 := ⟨lo, hi⟩
    have cond' : ¬ (e < -700 ∨ 600 < e) := by omega
    unfold NSOrbit.Rnd2bDefs.unpackReadPair
    simp only [p, unpack_read, ← words_to_pair_eq_old, if_pos cond, if_neg cond', if_true, pow2i_old]
  rw [read, ← word_int_eq] at old
  obtain ⟨f1, f2, sum, low⟩ := old
  have pre : words_to_pair M w = ((words_to_pair M w).1, (words_to_pair M w).2) := rfl
  obtain ⟨fx, -, -, vx, -, -, -, bx⟩ := words_to_pair.contract M pre
  have p1 : p.1 = M.mul_rn (words_to_pair M w).1 (pow2i e) := by
    have cond' : ¬ (e < -700 ∨ 600 < e) := by omega
    simp only [p, unpack_read, if_neg cond', if_true]
  have pe : (pow2i e).val = (2 : ℝ) ^ e := (pow2i_val (by omega) (by omega)).2
  have exact : IsFloat64Unbounded ((words_to_pair M w).1.val * (2 : ℝ) ^ e) := by
    obtain ⟨a, ha⟩ := rn_int M (word_int 3 w)
    have hx : IsFloat64Unbounded (words_to_pair M w).1.val := isFloat64_val fx |>.1
    obtain ⟨m, f, hm, hf, hv⟩ := hx
    by_cases hf0 : 0 ≤ f
    · exact ⟨m, f + e, hm, by omega, by rw [hv, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring⟩
    · have hint : (m : ℝ) * (2 : ℝ) ^ f = (a : ℝ) := by rw [← hv, vx, ha]
      have hle : |a| ≤ |m| := by
        have h1 : |(a : ℝ)| ≤ |(m : ℝ)| := by
          rw [← hint, abs_mul]
          refine mul_le_of_le_one_right (abs_nonneg _) ?_
          rw [abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ f)]
          exact zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
        exact_mod_cast h1
      exact ⟨a, e, hle.trans hm, by omega, by rw [vx, ha]⟩
  have v1 : p.1.val = M.rn (word_int 3 w) * (2 : ℝ) ^ e := by
    have f1' := f1
    rw [p1] at f1' ⊢
    rw [mul_rn_val M f1', pe, rn_of_unbounded M exact, vx]
  refine ⟨f1, f2, v1, sum, low, ?_⟩
  rw [v1, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ e), ← vx]
  have h2 : (2 : ℝ) ^ e ≤ (2 : ℝ) ^ (600 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hi
  calc |(words_to_pair M w).1.val| * (2 : ℝ) ^ e ≤ (2 : ℝ) ^ (95 : ℤ) * (2 : ℝ) ^ (600 : ℤ) :=
        mul_le_mul bx h2 (by positivity) (by positivity)
    _ = (2 : ℝ) ^ (695 : ℤ) := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num

/-- **`unpack_rows`, one entry.** `N c` is the whole number stored for part `c`.
1. The bit is set exactly if `e < -700` or `e > 600` and the entry is visited. Without it:
2. `add = false`: a stored entry becomes the pair of `N 2^e` without error, its high word being `RN(N) 2^e`; an entry
   that is not stored becomes `(0, 0)`.
3. `add = true`, stored: the target gets `N 2^e` added, with the error of `extend_add`.
4. The maximum of the target row is afterwards at least `|h| + |x|`, summed over the parts, with `x = RN(N) 2^e`; it
   never gets smaller. An entry that is not stored, and a call with `add = false`, change nothing there.
`low_target` is the property of the target that the page assumes: the start is 0, and this kernel and `add_lower`
keep it. `RowNumber m` (the maxima are numbers `≥ 0`) is supplied by the caller: they start at 0. -/
theorem unpack_rows.contract (M : ArithModel) {κ : ℕ} (e : ℤ) (stored add : Bool) (w : Fin κ → ℕ → BitVec 32)
    (h l : Fin κ → Float64Val) (m : Float64Val) (low_target : add = true → ∀ c, LowWord u (h c) (l c)) :
    let out := unpack_rows M e stored add w h l m
    let N := fun c => (word_int 3 (w c) : ℝ)
    (out.bad ↔ (add = false ∨ stored = true) ∧ (e < -700 ∨ 600 < e)) ∧
    (¬ out.bad →
      (add = false → ∀ c,
        (stored = true → (out.hi c).IsFin ∧ (out.lo c).IsFin ∧ (out.hi c).val = M.rn (N c) * (2 : ℝ) ^ e ∧
          (out.hi c).val + (out.lo c).val = N c * (2 : ℝ) ^ e ∧ |(out.lo c).val| ≤ u * |(out.hi c).val| ∧
          |(out.hi c).val| ≤ (2 : ℝ) ^ (695 : ℤ)) ∧
        (stored = false → out.hi c = float64Zero ∧ out.lo c = float64Zero)) ∧
      (add = true → stored = true → ∀ c,
        ((out.lo c).IsFin → (out.hi c).IsFin ∧
          |(out.hi c).val + (out.lo c).val - ((h c).val + (l c).val + N c * (2 : ℝ) ^ e)| ≤
            3 * u ^ 2 * (1 + 4 * u) * (|(h c).val| + |M.rn (N c) * (2 : ℝ) ^ e|) ∧
          |(out.lo c).val| ≤ u * |(out.hi c).val|) ∧
        ((h c).IsFin → |(h c).val| ≤ (2 : ℝ) ^ (1000 : ℤ) → (out.lo c).IsFin) ∧
        (h c = float64Zero → l c = float64Zero → (out.hi c).IsFin ∧ (out.lo c).IsFin ∧
          (out.hi c).val + (out.lo c).val = N c * (2 : ℝ) ^ e) ∧
        (h c = float64Zero → l c = float64Zero → word_int 3 (w c) = 0 →
          out.hi c = float64Zero ∧ out.lo c = float64Zero)) ∧
      (add = true → stored = true → RowNumber m → (∀ c, (h c).IsFin) →
        RowNumber out.top ∧
        (out.top.IsFin → ∑ c, (|(h c).val| + |M.rn (N c) * (2 : ℝ) ^ e|) ≤ out.top.val))) ∧
    (add = true → stored = false → ∀ c, out.hi c = h c ∧ out.lo c = l c) ∧
    (RowNumber m → out.top.IsFin → m.IsFin ∧ m.val ≤ out.top.val) ∧
    (add = false ∨ stored = false → out.top = m) := by
  intro out N
  have keep : add = false ∨ stored = false → out.top = m := by
    intro h'
    have : (add && stored) = false := by rcases h' with h' | h' <;> simp [h']
    simp only [out, unpack_rows, this, Bool.false_eq_true, if_false]
  refine ⟨Iff.rfl, fun good => ?_, fun a s c => ?_, fun hm f => ?_, keep⟩
  · have range : add = false ∨ stored = true → -700 ≤ e ∧ e ≤ 600 := by
      intro visited
      have : ¬ (e < -700 ∨ 600 < e) := fun r => good ⟨visited, r⟩
      omega
    refine ⟨fun a c => ⟨fun s => ?_, fun s => ?_⟩, fun a s c => ?_, fun a s hm fh => ?_⟩
    · have r := range (Or.inl a)
      subst a s
      exact unpack_read_exact M r.1 r.2 (w c)
    · subst a s; exact ⟨rfl, rfl⟩
    · have r := range (Or.inr s)
      subst a s
      obtain ⟨fx, fy, vx, sum, low, bx⟩ := unpack_read_exact M r.1 r.2 (w c)
      set x := (unpack_read M e true (w c)).1 with hxdef
      set y := (unpack_read M e true (w c)).2 with hydef
      have pair : extend_add M (h c) (l c) x y = ((out.hi c), (out.lo c)) := rfl
      have gr : ∀ v : Float64Val, v.IsFin → OnGrid (-1074) v.val := fun v fv => onGrid_etaMin fv
      obtain ⟨c1, c2, c3, c4, c5, c6⟩ := extend_add.contract M pair (k := -1074) le_rfl (gr _) (gr _) (gr _) (gr _)
        (fun fh _ => (low_target rfl c fh).2) (fun _ _ => low.trans (le_add_of_nonneg_right (by positivity)))
      have bx' : |x.val| ≤ (2 : ℝ) ^ (1000 : ℤ) := bx.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
      refine ⟨fun f => ?_, fun fh bh => c2 fh (low_target rfl c fh).1 fx fy bh bx', fun h0 l0 => ?_,
        fun h0 l0 n0 => ?_⟩
      · have err := c3 f
        have e3 : (h c).val + (l c).val + x.val + y.val = (h c).val + (l c).val + N c * (2 : ℝ) ^ e := by
          rw [add_assoc, sum]
        rw [e3, vx] at err
        exact ⟨(c1 f).2.2.2.2, err, (c4 f).1⟩
      · obtain ⟨f1, f2, s⟩ := c5 h0 l0 fx fy bx'
        exact ⟨f1, f2, s.trans sum⟩
      · have z : x = float64Zero ∧ y = float64Zero := by
          have vx0 : x.val = 0 := by rw [vx, n0]; simp [rn_zero]
          have vy0 : y.val = 0 := by
            have := sum; rw [vx0, n0] at this; simpa using this
          exact ⟨eq_of_isFin_val fx trivial vx0, eq_of_isFin_val fy trivial vy0⟩
        exact c6 h0 l0 z.1 z.2
    · have r := range (Or.inr s)
      have top : out.top = raised m (row_sum M h (fun c => (unpack_read M e true (w c)).1)) := by
        subst a s; rfl
      have fx : ∀ c, ((unpack_read M e true (w c)).1).IsFin := fun c => (unpack_read_exact M r.1 r.2 (w c)).1
      have vx : ∀ c, (unpack_read M e true (w c)).1.val = M.rn (N c) * (2 : ℝ) ^ e :=
        fun c => (unpack_read_exact M r.1 r.2 (w c)).2.2.1
      obtain ⟨s1, s2⟩ := raised_spec hm (row_sum_number M fh fx)
      rw [top]
      refine ⟨s1, fun f => ?_⟩
      obtain ⟨f1, le1⟩ := s2 f
      have le2 := (row_sum_spec M h (fun c => (unpack_read M e true (w c)).1)).2 f1
      simp only [vx] at le2
      exact le2.trans le1
  · subst a s; exact ⟨rfl, rfl⟩
  · by_cases hc : add = false ∨ stored = false
    · rw [keep hc] at f ⊢; exact ⟨f, le_rfl⟩
    · have a : add = true := by cases add <;> simp at hc ⊢
      have s : stored = true := by cases stored <;> simp at hc ⊢
      have top : out.top = raised m (row_sum M h (fun c => (unpack_read M e stored (w c)).1)) := by
        subst a s; rfl
      rw [top] at f ⊢
      exact raised_ge hm f

/-! ## `add_lower`, one entry -/

/-- The tests of line 359 for one part: `(x0, y0)` the leaf, `(x, y)` the scaled pair; `diagim` says that this is the
imaginary part of a diagonal entry. -/
def lower_ok (M : ArithModel) (x0 y0 x y : Float64Val) (diagim : Prop) : Prop :=
  Float64Val.lt x.abs (lit M (10 ^ 200)) ∧
  ¬ (x0 ≠ float64Zero ∧ Float64Val.lt x.abs (lit M (1 / 10 ^ 280))) ∧
  ¬ (y0 ≠ float64Zero ∧ Float64Val.lt y.abs (lit M (1 / 10 ^ 280))) ∧
  Float64Val.le y0.abs (M.mul_ru x0.abs (pow2i (-53))) ∧
  ¬ (diagim ∧ x0 ≠ float64Zero)

/-- Line 356: the factor of part `c`, negated for the imaginary part of a mirrored entry. -/
noncomputable def lower_factor (e : ℤ) (mirrored : Bool) (c : ℕ) : Float64Val :=
  let f := pow2i (if e < -600 ∨ 600 < e then 0 else e)
  if c = 1 ∧ mirrored = true then f.neg else f

/-- Lines 364-371: the maximum of the target row after the entry. An entry on or below the diagonal of the target goes
into a block maximum that is raised once; a mirrored one is compared with the number `seen`, read from the row. -/
noncomputable def lower_top (mirrored : Bool) (m seen v : Float64Val) : Float64Val := by
  classical exact if mirrored then (if Float64Val.lt seen v then raised m v else m) else raised m v

/-- `add_lower`, lines 345-371, for one entry `(i, j)` of the leaf. `e = a_i + a_j`;
`mirrored` says `p_i < p_j`; `diag` says `i = j`; `(x0, y0)` is the leaf entry (`y0 = 0` without low words), `(h, l)` the
target entry before the call, `m` the maximum of the target row and `seen` the number that line 366 reads. -/
noncomputable def add_lower (M : ArithModel) {κ : ℕ} (e : ℤ) (mirrored diag : Bool) (x0 y0 h l : Fin κ → Float64Val)
    (m seen : Float64Val) : Entry κ :=
  let x := fun c : Fin κ => M.mul_rn (x0 c) (lower_factor e mirrored c)
  let y := fun c : Fin κ => M.mul_rn (y0 c) (lower_factor e mirrored c)
  { bad := (e < -600 ∨ 600 < e) ∨ ∃ c : Fin κ, ¬ lower_ok M (x0 c) (y0 c) (x c) (y c) ((c : ℕ) = 1 ∧ diag = true)
    hi := fun c => (extend_add M (h c) (l c) (x c) (y c)).1
    lo := fun c => (extend_add M (h c) (l c) (x c) (y c)).2
    top := lower_top mirrored m seen (row_sum M h x) }

/-- The sign of part `c`: `-1` for the imaginary part of a mirrored entry. -/
def lower_sign (mirrored : Bool) (c : ℕ) : ℝ := if c = 1 ∧ mirrored = true then -1 else 1

/-- A float below the rounded value of `v` is below `v`. -/
private lemma lt_of_lt_rn (M : ArithModel) {a v : ℝ} (ha : IsFloat64Unbounded a) (h : a < M.rn v) : a < v := by
  by_contra hc
  have h1 := rn_le_of_le M ha (not_lt.1 hc)
  exact absurd h (not_lt.2 h1)

/-- A float times a power of two is a float if the result is not below `2 ^ -1022`. -/
private lemma float_scale {a : ℝ} (ha : IsFloat64Unbounded a) {e : ℤ} (h : (2 : ℝ) ^ (-1022 : ℤ) ≤ |a * (2 : ℝ) ^ e|) :
    IsFloat64Unbounded (a * (2 : ℝ) ^ e) := by
  obtain ⟨m, f, hm, hf, rfl⟩ := ha
  have eq : (m : ℝ) * (2 : ℝ) ^ f * (2 : ℝ) ^ e = (m : ℝ) * (2 : ℝ) ^ (f + e) := by
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
  refine ⟨m, f + e, hm, ?_, eq⟩
  by_contra hc
  rw [eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (f + e))] at h
  have hm' : |(m : ℝ)| < (2 : ℝ) ^ (53 : ℤ) := by
    have : |m| < 2 ^ 53 := by omega
    exact_mod_cast this
  have h2 : (2 : ℝ) ^ (f + e) ≤ (2 : ℝ) ^ (-1075 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have h3 : |(m : ℝ)| * (2 : ℝ) ^ (f + e) < (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (-1075 : ℤ) :=
    mul_lt_mul hm' h2 (by positivity) (by positivity)
  rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)] at h3
  norm_num only at h h3
  linarith

/-- One scaled word of the leaf: if it is finite and, for a word that is not 0, not below `1e-280`, it is exact. -/
private lemma scaled_exact (M : ArithModel) {a : Float64Val} {e : ℤ} (lo : -600 ≤ e) (hi : e ≤ 600) (s : Bool)
    (fin : (M.mul_rn a (if s then (pow2i e).neg else pow2i e)).IsFin)
    (big : a ≠ float64Zero →
      ¬ Float64Val.lt (M.mul_rn a (if s then (pow2i e).neg else pow2i e)).abs (lit M (1 / 10 ^ 280))) :
    a.IsFin ∧ (M.mul_rn a (if s then (pow2i e).neg else pow2i e)).val =
      (if s then -1 else 1) * a.val * (2 : ℝ) ^ e := by
  have fa := (mul_rn_isFin_args M fin).1
  refine ⟨fa, ?_⟩
  set f := (if s then (pow2i e).neg else pow2i e) with hf
  have vf : f.val = (if s then -1 else 1) * (2 : ℝ) ^ e := by
    have pe : (pow2i e).val = (2 : ℝ) ^ e := (pow2i_val (by omega) (by omega)).2
    cases s <;> simp [hf, val_neg, pe]
  have prod : a.val * f.val = (if s then -1 else 1) * a.val * (2 : ℝ) ^ e := by rw [vf]; ring
  rw [mul_rn_val M fin, prod]
  refine rn_of_unbounded M ?_
  by_cases a0 : a = float64Zero
  · rw [a0, val_float64Zero, mul_zero, zero_mul]; exact isFloat64Unbounded_zero
  have h1 : (2 : ℝ) ^ (-1000 : ℤ) ≤ (lit M (1 / 10 ^ 280)).val := by
    have b : |(1 : ℝ) / 10 ^ 280| ≤ omegaMax := by
      rw [abs_of_nonneg (by positivity)]
      exact le_trans (by
        rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)) one_le_omegaMax
    rw [(Common.lit_val M b).2]
    refine le_rn_of_le M (isFloat64Unbounded_zpow (by norm_num)) ?_
    rw [show (-1000 : ℤ) = -(1000 : ℕ) by norm_num, zpow_neg, zpow_natCast, one_div]
    exact inv_anti₀ (by positivity) (by
      calc (10 : ℝ) ^ 280 = (10 ^ 28) ^ 10 := by rw [← pow_mul]
        _ ≤ (2 ^ 100) ^ 10 := pow_le_pow_left₀ (by positivity) (by norm_num) _
        _ = 2 ^ 1000 := by rw [← pow_mul])
  have h2 : (lit M (1 / 10 ^ 280)).val ≤ |(M.mul_rn a f).val| := by
    have b : |(1 : ℝ) / 10 ^ 280| ≤ omegaMax := by
      rw [abs_of_nonneg (by positivity)]
      exact le_trans (by
        rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)) one_le_omegaMax
    have fl := (Common.lit_val M b).1
    have nlt := big a0
    obtain ⟨v, hv, ev⟩ := exists_finite_of_isFin fin
    obtain ⟨t, ht, et⟩ := exists_finite_of_isFin fl
    rw [ev, et] at nlt
    rw [ev, et]
    exact not_lt.1 nlt
  have h3 : (2 : ℝ) ^ (-1000 : ℤ) ≤ |M.rn (a.val * f.val)| := by
    rw [← mul_rn_val M fin]; exact h1.trans h2
  have h4 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |a.val * f.val| := by
    by_contra hc
    have h5 := abs_rn_le_of_abs_le M (isFloat64Unbounded_zpow (e := -1022) (by norm_num)) (le_of_lt (not_le.1 hc))
    have h6 : (2 : ℝ) ^ (-1022 : ℤ) < (2 : ℝ) ^ (-1000 : ℤ) :=
      zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by norm_num)
    linarith
  have e2 : (if s then -1 else 1) * a.val * (2 : ℝ) ^ e =
      (if s then -a.val else a.val) * (2 : ℝ) ^ e := by cases s <;> simp
  rw [e2]
  refine float_scale ?_ ?_
  · cases s
    · exact isFloat64Unbounded_val fa
    · exact isFloat64Unbounded_neg (isFloat64Unbounded_val fa)
  · rw [prod, e2] at h4; exact h4

/-- `ru(u |a|)` is at most `u |a| + 2^-1074`. -/
private lemma ru_u_abs (M : ArithModel) {a : ℝ} (ha : IsFloat64Unbounded a) :
    M.ru (|a| * (2 : ℝ) ^ (-53 : ℤ)) ≤ u * |a| + (2 : ℝ) ^ (-1074 : ℤ) := by
  have e : |a| * (2 : ℝ) ^ (-53 : ℤ) = u * |a| := by rw [u_eq]; ring
  rw [e]
  have hu0 : (0 : ℝ) ≤ u * |a| := mul_nonneg u_nonneg (abs_nonneg _)
  by_cases h : (2 : ℝ) ^ (-1022 : ℤ) ≤ u * |a|
  · have f : IsFloat64Unbounded (u * |a|) := by
      rw [← e]
      exact float_scale (isFloat64Unbounded_abs ha) (by rw [e, abs_of_nonneg hu0]; exact h)
    rw [ru_of_unbounded M f]
    exact le_add_of_nonneg_right (by positivity)
  set g : ℝ := (2 : ℝ) ^ (-1074 : ℤ) with hg
  have g0 : 0 < g := by positivity
  set n : ℤ := ⌈u * |a| / g⌉ with hn
  have le1 : u * |a| ≤ (n : ℝ) * g := by
    have := Int.le_ceil (u * |a| / g)
    rw [← hn, div_le_iff₀ g0] at this; exact this
  have le2 : (n : ℝ) * g ≤ u * |a| + g := by
    have := Int.ceil_lt_add_one (u * |a| / g)
    rw [← hn] at this
    have h2 := mul_le_mul_of_nonneg_right this.le g0.le
    rwa [add_mul, one_mul, div_mul_cancel₀ _ g0.ne'] at h2
  have n0 : 0 ≤ n := Int.ceil_nonneg (div_nonneg hu0 g0.le)
  have nb : n ≤ 2 ^ 52 := by
    rw [hn, Int.ceil_le, div_le_iff₀ g0]
    have : ((2 ^ 52 : ℤ) : ℝ) * g = (2 : ℝ) ^ (-1022 : ℤ) := by
      rw [hg, show (-1022 : ℤ) = 52 + -1074 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    rw [this]; exact (not_le.1 h).le
  have f : IsFloat64Unbounded ((n : ℝ) * g) :=
    ⟨n, -1074, by rw [abs_of_nonneg n0]; omega, le_rfl, rfl⟩
  exact (ru_le_of_le M f le1).trans le2

/-- **`add_lower`, one entry.** With `g = 2 ^ (max e 0 - 1074)`, a target pair on the grid `g` with `|l| ≤ u |h|`.
If the bit is not set:
1. `|e| ≤ 600`, the words of the leaf are finite, and the imaginary part of a diagonal entry is 0 in both words.
2. The target gets `C 2^e`, or for a mirrored entry its conjugate, added with the error of `extend_add` (in the
   statement, part by part, `z` is the high word times `2^e` and `zlo` the low word times `2^e`, both with the sign; the
   entry of the page is `z + zlo`, its `x` is `z`); the pair
   stays on the grid with a small low word, and it is finite if `|h| ≤ 2^1000`; the added high word is below `1e200`.
3. A target `(0, 0)` gets the entry without error; if the entry is 0, the pair stays `(0, 0)`.
4. `(1 + 2^-20)` times the maximum of the target row is afterwards at least `|h| + |x|`, summed over the parts.
5. The added words: `z` and `zlo` are multiples of `g`, and `|zlo| ≤ u |z| + g` (from the test `lower_ok`; this is what
   `eliminate_fronts.assemble` takes of a plain leaf, `LowWords`).
In every case the maximum never gets smaller.
`grid_target` and `low_target` are supplied by the caller: the target starts at 0, only this kernel adds before, and
the exponent `e` of one place is the same for all leaves. `RowNumber m` (the maxima are numbers `≥ 0`): they start
at 0. The hypothesis `torn` inside claim 4 concerns a mirrored entry: line 366 reads the maximum of another row
without an atomic operation. **Supplier:** the card (page, `add_lower`, Assumes, the read of line 366, and Why); it is
not in `Assumptions.md`, and no document was looked up (page, Open). -/
theorem add_lower.contract (M : ArithModel) {κ : ℕ} (e : ℤ) (mirrored diag : Bool) (x0 y0 h l : Fin κ → Float64Val)
    (m seen : Float64Val)
    (grid_h : ∀ c, (h c).IsFin → OnGrid (max e 0 - 1074) (h c).val)
    (grid_l : ∀ c, (l c).IsFin → OnGrid (max e 0 - 1074) (l c).val)
    (low_target : ∀ c, LowWord u (h c) (l c)) :
    let out := add_lower M e mirrored diag x0 y0 h l m seen
    let z := fun c : Fin κ => lower_sign mirrored c * (x0 c).val * (2 : ℝ) ^ e
    let zlo := fun c : Fin κ => lower_sign mirrored c * (y0 c).val * (2 : ℝ) ^ e
    (¬ out.bad →
    (-600 ≤ e ∧ e ≤ 600 ∧ (∀ c, (x0 c).IsFin ∧ (y0 c).IsFin) ∧
      (diag = true → ∀ c : Fin κ, (c : ℕ) = 1 → x0 c = float64Zero ∧ y0 c = float64Zero)) ∧
    (∀ c, |zlo c| ≤ u * |z c| + 2 ^ (max e 0 - 1074) ∧ OnGrid (max e 0 - 1074) (z c) ∧
      OnGrid (max e 0 - 1074) (zlo c)) ∧
    (∀ c, |z c| < 10 ^ 200 ∧
      ((out.lo c).IsFin → (out.hi c).IsFin ∧
        |(out.hi c).val + (out.lo c).val - ((h c).val + (l c).val + (z c + zlo c))| ≤
          3 * u ^ 2 * (1 + 4 * u) * (|(h c).val| + |z c|) ∧
        |(out.lo c).val| ≤ u * |(out.hi c).val| ∧
        OnGrid (max e 0 - 1074) (out.hi c).val ∧ OnGrid (max e 0 - 1074) (out.lo c).val) ∧
      ((h c).IsFin → |(h c).val| ≤ (2 : ℝ) ^ (1000 : ℤ) → (out.lo c).IsFin)) ∧
    (∀ c, h c = float64Zero → l c = float64Zero →
      ((out.hi c).IsFin ∧ (out.lo c).IsFin ∧ (out.hi c).val + (out.lo c).val = z c + zlo c) ∧
      (z c + zlo c = 0 → out.hi c = float64Zero ∧ out.lo c = float64Zero)) ∧
    (RowNumber m →
      (mirrored = true → m.IsFin → seen.IsFin ∧ seen.val ≤ (1 + (2 : ℝ) ^ (-20 : ℤ)) * m.val) →
      (∀ c, (h c).IsFin) →
      RowNumber out.top ∧
      (out.top.IsFin → ∑ c, (|(h c).val| + |z c|) ≤ (1 + (2 : ℝ) ^ (-20 : ℤ)) * out.top.val))) ∧
    (RowNumber m → out.top.IsFin → m.IsFin ∧ m.val ≤ out.top.val) := by
  intro out z zlo
  have never : RowNumber m → out.top.IsFin → m.IsFin ∧ m.val ≤ out.top.val := by
    intro hm f
    have top : out.top = lower_top mirrored m seen
        (row_sum M h (fun c => M.mul_rn (x0 c) (lower_factor e mirrored c))) := rfl
    rw [top] at f ⊢
    unfold lower_top at f ⊢
    split_ifs at f ⊢
    exacts [raised_ge hm f, ⟨f, le_rfl⟩, raised_ge hm f]
  refine ⟨fun good => ?_, never⟩
  have range : -600 ≤ e ∧ e ≤ 600 := by
    by_contra hc
    exact good (Or.inl (by omega))
  have ok : ∀ c : Fin κ, lower_ok M (x0 c) (y0 c) (M.mul_rn (x0 c) (lower_factor e mirrored c))
      (M.mul_rn (y0 c) (lower_factor e mirrored c)) ((c : ℕ) = 1 ∧ diag = true) := by
    intro c
    by_contra hc
    exact good (Or.inr ⟨c, hc⟩)
  -- what the tests give for one part
  have part : ∀ c : Fin κ, ∃ (x y : Float64Val), x = M.mul_rn (x0 c) (lower_factor e mirrored c) ∧
      y = M.mul_rn (y0 c) (lower_factor e mirrored c) ∧ x.IsFin ∧ y.IsFin ∧ (x0 c).IsFin ∧ (y0 c).IsFin ∧
      x.val = z c ∧ y.val = zlo c ∧ |z c| < 10 ^ 200 ∧
      |y.val| ≤ u * |x.val| + (2 : ℝ) ^ (max e 0 - 1074) ∧
      OnGrid (max e 0 - 1074) x.val ∧ OnGrid (max e 0 - 1074) y.val := by
    intro c
    obtain ⟨t1, t2, t3, t4, -⟩ := ok c
    have ff : lower_factor e mirrored c =
        (if decide ((c : ℕ) = 1 ∧ mirrored = true) then (pow2i e).neg else pow2i e) := by
      have : ¬ (e < -600 ∨ 600 < e) := by omega
      simp only [lower_factor, if_neg this, decide_eq_true_eq]
    have sg : (if decide ((c : ℕ) = 1 ∧ mirrored = true) then (-1 : ℝ) else 1) = lower_sign mirrored c := by
      simp only [lower_sign, decide_eq_true_eq]
    set x := M.mul_rn (x0 c) (lower_factor e mirrored c) with hx
    set y := M.mul_rn (y0 c) (lower_factor e mirrored c) with hy
    have b200 : |(10 : ℝ) ^ 200| ≤ omegaMax := by
      rw [abs_of_nonneg (by positivity)]
      refine le_trans ?_ (two_zpow_le_omegaMax (e := 1000) (by norm_num))
      calc (10 : ℝ) ^ 200 = (10 ^ 20) ^ 10 := by rw [← pow_mul]
        _ ≤ (2 ^ 100) ^ 10 := pow_le_pow_left₀ (by positivity) (by norm_num) _
        _ = (2 : ℝ) ^ (1000 : ℤ) := by rw [← pow_mul]; norm_num
    obtain ⟨fl, vl⟩ := Common.lit_val M b200
    have fx : x.IsFin ∧ |x.val| < 10 ^ 200 := by
      obtain ⟨t, ht, et⟩ := exists_finite_of_isFin fl
      have tv : t = M.rn (10 ^ 200) := by rw [← vl, et]; rfl
      rw [et] at t1
      cases hxc : x with
      | finite v hv =>
        rw [hxc] at t1
        have lt : |v| < t := t1
        rw [tv] at lt
        exact ⟨trivial, lt_of_lt_rn M (isFloat64Unbounded_abs hv.1) lt⟩
      | posInf => rw [hxc] at t1; exact (show False from t1).elim
      | negInf => rw [hxc] at t1; exact (show False from t1).elim
      | nan => rw [hxc] at t1; exact (show False from t1).elim
    have fx0 : (x0 c).IsFin := (mul_rn_isFin_args M fx.1).1
    -- the low word of the leaf
    have fm : (M.mul_ru (x0 c).abs (pow2i (-53))).IsFin := by
      have a : (x0 c).abs.IsFin := isFin_abs_iff.2 fx0
      have p : (pow2i (-53)).IsFin ∧ (pow2i (-53)).val = (2 : ℝ) ^ (-53 : ℤ) :=
        pow2i_val (by norm_num) (by norm_num)
      rw [mul_ru_finite M a p.1, val_abs, p.2]
      have v0 : 0 ≤ |(x0 c).val| * (2 : ℝ) ^ (-53 : ℤ) := by positivity
      have le : M.ru (|(x0 c).val| * (2 : ℝ) ^ (-53 : ℤ)) ≤ omegaMax := by
        refine ru_le_of_le M isFloat64Unbounded_omegaMax ?_
        refine le_trans (mul_le_of_le_one_right (abs_nonneg _) ?_) (abs_val_le_omegaMax fx0)
        exact zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)
      unfold roundRUVal
      rw [dif_pos (by rw [abs_of_nonneg (ru_nonneg M v0)]; exact le)]
      trivial
    have vm : (M.mul_ru (x0 c).abs (pow2i (-53))).val = M.ru (|(x0 c).val| * (2 : ℝ) ^ (-53 : ℤ)) := by
      have a : (x0 c).abs.IsFin := isFin_abs_iff.2 fx0
      have p : (pow2i (-53)).IsFin ∧ (pow2i (-53)).val = (2 : ℝ) ^ (-53 : ℤ) :=
        pow2i_val (by norm_num) (by norm_num)
      have f' := fm
      rw [mul_ru_finite M a p.1, val_abs, p.2] at f' ⊢
      have v0 : 0 ≤ |(x0 c).val| * (2 : ℝ) ^ (-53 : ℤ) := by positivity
      exact roundRUVal_val M (le_trans (neg_nonpos.2 omegaMax_nonneg) v0) f'
    have low0 : (y0 c).IsFin ∧ |(y0 c).val| ≤ u * |(x0 c).val| + (2 : ℝ) ^ (-1074 : ℤ) := by
      obtain ⟨t, ht, et⟩ := exists_finite_of_isFin fm
      have tv : t = M.ru (|(x0 c).val| * (2 : ℝ) ^ (-53 : ℤ)) := by rw [← vm, et]; rfl
      rw [et] at t4
      cases hyc : y0 c with
      | finite v hv =>
        rw [hyc] at t4
        have le : |v| ≤ t := t4
        rw [tv] at le
        exact ⟨trivial, le.trans (ru_u_abs M (isFloat64Unbounded_val fx0))⟩
      | posInf => rw [hyc] at t4; exact (show False from t4).elim
      | negInf => rw [hyc] at t4; exact (show False from t4).elim
      | nan => rw [hyc] at t4; exact (show False from t4).elim
    have fy : y.IsFin := by
      have pe : (pow2i e).IsFin ∧ (pow2i e).val = (2 : ℝ) ^ e := pow2i_val (by omega) (by omega)
      have ffin : (lower_factor e mirrored c).IsFin ∧ |(lower_factor e mirrored c).val| = (2 : ℝ) ^ e := by
        have p0 : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
        rw [ff]
        split_ifs
        · exact ⟨isFin_neg_iff.2 pe.1, by rw [val_neg, abs_neg, pe.2, abs_of_pos p0]⟩
        · exact ⟨pe.1, by rw [pe.2, abs_of_pos p0]⟩
      refine (mul_rn_isFin_iff M).2 ⟨low0.1, ffin.1, ?_⟩
      -- `|y0| <= |x0|`, so `|y0 2^e|` is not above `|x0 2^e|` rounded up
      have yle : |(y0 c).val * (lower_factor e mirrored c).val| ≤ (2 : ℝ) ^ (1000 : ℤ) := by
        rw [abs_mul, ffin.2]
        have h1 : |(y0 c).val| ≤ (2 : ℝ) ^ (400 : ℤ) ∨ |(y0 c).val| ≤ |(x0 c).val| := by
          have h2 : u * |(x0 c).val| ≤ 1 / 2 * |(x0 c).val| :=
            mul_le_mul_of_nonneg_right (by unfold u; norm_num) (abs_nonneg _)
          have h3 : (2 : ℝ) ^ (-1074 : ℤ) ≤ (2 : ℝ) ^ (399 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
          have b : (2 : ℝ) ^ (400 : ℤ) = 2 * (2 : ℝ) ^ (399 : ℤ) := by
            rw [show (400 : ℤ) = 399 + 1 by norm_num, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
          have h4 := low0.2
          rw [b]
          generalize (2 : ℝ) ^ (399 : ℤ) = P at h3 ⊢
          generalize (2 : ℝ) ^ (-1074 : ℤ) = E at h3 h4
          by_cases hs : |(x0 c).val| ≤ 2 * P
          · left; linarith
          · right; linarith [not_le.1 hs]
        have pe' : (2 : ℝ) ^ e ≤ (2 : ℝ) ^ (600 : ℤ) := zpow_le_zpow_right₀ (by norm_num) range.2
        have add : (2 : ℝ) ^ (400 : ℤ) * (2 : ℝ) ^ (600 : ℤ) = (2 : ℝ) ^ (1000 : ℤ) := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
        rcases h1 with h1 | h1
        · exact (mul_le_mul h1 pe' (by positivity) (by positivity)).trans add.le
        · -- then `|x0| 2^e` is the size of the finite `x`
          have h2 : |(x0 c).val| * (2 : ℝ) ^ e ≤ (2 : ℝ) ^ (1000 : ℤ) := by
            by_contra hc
            have h3 : (2 : ℝ) ^ (1000 : ℤ) ≤ |M.rn ((x0 c).val * (lower_factor e mirrored c).val)| := by
              rw [← rn_abs]
              refine le_rn_of_le M (isFloat64Unbounded_zpow (by norm_num)) ?_
              rw [abs_mul, ffin.2]; exact (not_le.1 hc).le
            rw [← mul_rn_val M fx.1] at h3
            have h4 : (10 : ℝ) ^ 200 < (2 : ℝ) ^ (1000 : ℤ) := by
              calc (10 : ℝ) ^ 200 = (10 ^ 20) ^ 10 := by rw [← pow_mul]
                _ < (2 ^ 100) ^ 10 := pow_lt_pow_left₀ (by norm_num) (by positivity) (by norm_num)
                _ = (2 : ℝ) ^ (1000 : ℤ) := by rw [← pow_mul]; norm_num
            exact absurd (h3.trans_lt (fx.2.trans h4)) (lt_irrefl _)
          exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans h2
      have F : IsFloat64 ((2 : ℝ) ^ (1000 : ℤ)) := isFloat64_zpow (by norm_num) (by norm_num)
      exact (abs_rn_le_of_abs_le M F.1 yle).trans ((le_abs_self _).trans F.2)
    -- exactness
    have big : ∀ (a v : Float64Val), v.IsFin → ¬ (a ≠ float64Zero ∧ Float64Val.lt v.abs (lit M (1 / 10 ^ 280))) →
        a ≠ float64Zero → ¬ Float64Val.lt v.abs (lit M (1 / 10 ^ 280)) :=
      fun a v _ t a0 lt => t ⟨a0, lt⟩
    have X := scaled_exact M (a := x0 c) range.1 range.2 (decide ((c : ℕ) = 1 ∧ mirrored = true))
      (by rw [← ff, ← hx]; exact fx.1) (by rw [← ff, ← hx]; exact big _ _ fx.1 t2)
    have Y := scaled_exact M (a := y0 c) range.1 range.2 (decide ((c : ℕ) = 1 ∧ mirrored = true))
      (by rw [← ff, ← hy]; exact fy) (by rw [← ff, ← hy]; exact big _ _ fy t3)
    rw [← ff, ← hx, sg] at X
    rw [← ff, ← hy, sg] at Y
    have vx : x.val = z c := X.2
    have vy : y.val = zlo c := Y.2
    have sabs : |lower_sign mirrored c| = 1 := by unfold lower_sign; split_ifs <;> norm_num
    have p0 : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
    have gg : ∀ (a v : Float64Val), a.IsFin → v.IsFin → v.val = lower_sign mirrored c * a.val * (2 : ℝ) ^ e →
        OnGrid (max e 0 - 1074) v.val := by
      intro a v fa fv hv
      by_cases he : 0 ≤ e
      · obtain ⟨n, hn⟩ := onGrid_etaMin fa
        have sint : ∃ s : ℤ, lower_sign mirrored c = s := by
          unfold lower_sign; split_ifs
          · exact ⟨-1, by norm_num⟩
          · exact ⟨1, by norm_num⟩
        obtain ⟨s, hs⟩ := sint
        refine ⟨s * n, ?_⟩
        rw [hv, hs, hn, max_eq_left he, show e - 1074 = -1074 + e by ring,
          zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        push_cast; ring
      · rw [max_eq_right (by omega), zero_sub]; exact onGrid_etaMin fv
    have ylow : |y.val| ≤ u * |x.val| + (2 : ℝ) ^ (max e 0 - 1074) := by
      rw [vy, vx]
      simp only [z, zlo, abs_mul, sabs, one_mul, abs_of_pos p0]
      have h1 := mul_le_mul_of_nonneg_right low0.2 p0.le
      have h2 : (2 : ℝ) ^ (-1074 : ℤ) * (2 : ℝ) ^ e ≤ (2 : ℝ) ^ (max e 0 - 1074) := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        exact zpow_le_zpow_right₀ (by norm_num) (by have := le_max_left e 0; omega)
      nlinarith
    exact ⟨x, y, hx, hy, fx.1, fy, fx0, low0.1, vx, vy, vx ▸ fx.2, ylow, gg _ _ fx0 fx.1 vx, gg _ _ low0.1 fy vy⟩
  have hk : (-1074 : ℤ) ≤ max e 0 - 1074 := by have := le_max_right e 0; omega
  have bound : ∀ v : ℝ, |v| < 10 ^ 200 → |v| ≤ (2 : ℝ) ^ (1000 : ℤ) := by
    intro v hv
    refine hv.le.trans ?_
    calc (10 : ℝ) ^ 200 = (10 ^ 20) ^ 10 := by rw [← pow_mul]
      _ ≤ (2 ^ 100) ^ 10 := pow_le_pow_left₀ (by positivity) (by norm_num) _
      _ = (2 : ℝ) ^ (1000 : ℤ) := by rw [← pow_mul]; norm_num
  have added : ∀ c, |zlo c| ≤ u * |z c| + 2 ^ (max e 0 - 1074) ∧ OnGrid (max e 0 - 1074) (z c) ∧
      OnGrid (max e 0 - 1074) (zlo c) := by
    intro c
    obtain ⟨x, y, -, -, -, -, -, -, vx, vy, -, ylow, gx, gy⟩ := part c
    rw [← vx, ← vy]
    exact ⟨ylow, gx, gy⟩
  refine ⟨⟨range.1, range.2, fun c => ?_, fun hd c hc => ?_⟩, added, fun c => ?_, fun c h0 l0 => ?_,
    fun hm torn fh => ?_⟩
  · obtain ⟨x, y, -, -, -, -, f1, f2, -⟩ := part c
    exact ⟨f1, f2⟩
  · have t5 := (ok c).2.2.2.2
    have x00 : x0 c = float64Zero := by
      by_contra hne; exact t5 ⟨⟨hc, hd⟩, hne⟩
    obtain ⟨x, y, -, -, -, -, -, f2, vx, vy, -, ylow, -, -⟩ := part c
    refine ⟨x00, ?_⟩
    have t4 := (ok c).2.2.2.1
    rw [x00] at t4
    have m0 : M.mul_ru float64Zero.abs (pow2i (-53)) = float64Zero := by
      have a : float64Zero.abs.IsFin := isFin_abs_iff.2 trivial
      have p : (pow2i (-53)).IsFin := (pow2i_val (by norm_num) (by norm_num)).1
      have z0 : float64Zero.abs.val = 0 := by rw [val_abs, val_float64Zero, abs_zero]
      rw [mul_ru_finite M a p, z0, zero_mul, roundRUVal, dif_pos]
      · exact eq_of_isFin_val trivial trivial (by simp [Float64Val.val, ru_zero, float64Zero])
      · rw [ru_zero, abs_zero]; exact omegaMax_nonneg
    rw [m0] at t4
    obtain ⟨v, hv, ev⟩ := exists_finite_of_isFin f2
    rw [ev] at t4
    have le : |v| ≤ 0 := t4
    exact ev.trans (eq_of_isFin_val trivial trivial (by
      change v = 0
      exact abs_nonpos_iff.1 le))
  · obtain ⟨x, y, ex, ey, fx, fy, -, -, vx, vy, zb, ylow, gx, gy⟩ := part c
    have pair : extend_add M (h c) (l c) x y = ((out.hi c), (out.lo c)) := by rw [ex, ey]; rfl
    obtain ⟨c1, c2, c3, c4, -, -⟩ := extend_add.contract M pair hk (grid_h c) (grid_l c) (fun _ => gx)
      (fun _ => gy) (fun fh _ => (low_target c fh).2) (fun _ _ => ylow)
    refine ⟨zb, fun f => ?_, fun fh bh => c2 fh (low_target c fh).1 fx fy bh (vx ▸ bound _ zb)⟩
    have err := c3 f
    rw [vx, vy, add_assoc _ (z c)] at err
    exact ⟨(c1 f).2.2.2.2, err, c4 f⟩
  · obtain ⟨x, y, ex, ey, fx, fy, fx0, fy0, vx, vy, zb, ylow, gx, gy⟩ := part c
    have pair : extend_add M (h c) (l c) x y = ((out.hi c), (out.lo c)) := by rw [ex, ey]; rfl
    obtain ⟨-, -, -, c4, c5, -⟩ := extend_add.contract M pair hk (grid_h c) (grid_l c) (fun _ => gx)
      (fun _ => gy) (fun fh _ => (low_target c fh).2) (fun _ _ => ylow)
    obtain ⟨f1, f2, s⟩ := c5 h0 l0 fx fy (vx ▸ bound _ zb)
    have sum : (out.hi c).val + (out.lo c).val = z c + zlo c := by rw [s, vx, vy]
    refine ⟨⟨f1, f2, sum⟩, fun z0 => ?_⟩
    exact pair_zero f1 f2 (sum.trans z0) (c4 f2).1
  · have parts_x : ∀ c : Fin κ, (M.mul_rn (x0 c) (lower_factor e mirrored c)).IsFin ∧
        (M.mul_rn (x0 c) (lower_factor e mirrored c)).val = z c := by
      intro c
      obtain ⟨x, y, ex, -, fx, -, -, -, vx, -⟩ := part c
      rw [← ex]
      exact ⟨fx, vx⟩
    set S := row_sum M h (fun c => M.mul_rn (x0 c) (lower_factor e mirrored c)) with hS
    have rs : RowNumber S := row_sum_number M fh (fun c => (parts_x c).1)
    have le : S.IsFin → ∑ c, (|(h c).val| + |z c|) ≤ S.val := by
      intro f
      have := (row_sum_spec M h (fun c => M.mul_rn (x0 c) (lower_factor e mirrored c))).2 f
      simp only [(fun c => (parts_x c).2 : ∀ c, _)] at this
      exact this
    have top : out.top = lower_top mirrored m seen S := rfl
    have k0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-20 : ℤ) := by positivity
    have by_raise : RowNumber (raised m S) ∧ ((raised m S).IsFin →
        ∑ c, (|(h c).val| + |z c|) ≤ (1 + (2 : ℝ) ^ (-20 : ℤ)) * (raised m S).val) := by
      obtain ⟨r1, r2⟩ := raised_spec hm rs
      refine ⟨r1, fun f => ?_⟩
      obtain ⟨f1, le1⟩ := r2 f
      have n0 : 0 ≤ (raised m S).val := r1.1.2 f
      exact ((le f1).trans le1).trans (le_mul_of_one_le_left n0 (le_add_of_nonneg_right k0))
    rw [top]
    unfold lower_top
    split_ifs with a b
    · exact by_raise
    · refine ⟨hm, fun f => ?_⟩
      obtain ⟨sf, sle⟩ := torn a f
      have S_le : S.IsFin ∧ S.val ≤ seen.val := by
        cases seen with
        | nan => exact (show False from sf).elim
        | posInf => exact (show False from sf).elim
        | negInf => exact (show False from sf).elim
        | finite s hs =>
          cases hSv : S with
          | nan => exact absurd hSv rs.2
          | negInf => exact absurd hSv rs.1.1
          | posInf => rw [hSv] at b; exact absurd trivial b
          | finite v hv => rw [hSv] at b; exact ⟨trivial, not_lt.1 b⟩
      exact ((le S_le.1).trans S_le.2).trans sle
    · exact by_raise

/-- The assumptions of `add_lower.contract` can all hold. -/
example : ∃ (h l : Fin 1 → Float64Val) (e : ℤ), (∀ c, (h c).IsFin → OnGrid (max e 0 - 1074) (h c).val) ∧
    (∀ c, (l c).IsFin → OnGrid (max e 0 - 1074) (l c).val) ∧ (∀ c, LowWord u (h c) (l c)) := by
  have g0 : OnGrid (max 0 0 - 1074) float64Zero.val := ⟨0, by simp [val_float64Zero]⟩
  exact ⟨fun _ => float64Zero, fun _ => float64Zero, 0, fun _ _ => g0, fun _ _ => g0,
    fun _ _ => ⟨trivial, by simp [val_float64Zero]⟩⟩

/-! ## Whole numbers as words -/

/-- `to_words`, lines 22-27 (a part of `pack_rows` and `pack_piece`): the three digits of `a + 2^95` modulo `2^128`. -/
def to_words (a : BitVec 128) : ℕ → BitVec 32 := fun t => (a + 1#128 <<< 95).extractLsb' (32 * t) 32

/-- The words of a number that fits give the number back. -/
lemma word_int_to_words {N : ℤ} (lo : -(2 : ℤ) ^ 95 ≤ N) (hi : N < 2 ^ 95) :
    word_int 3 (to_words (BitVec.ofInt 128 N)) = N := by
  have o : (1#128 <<< 95 : BitVec 128) = BitVec.ofInt 128 (2 ^ 95) := by decide
  have v : (BitVec.ofInt 128 N + 1#128 <<< 95).toNat = (N + 2 ^ 95).toNat := by
    rw [o, ← BitVec.ofInt_add, BitVec.toNat_ofInt]
    congr 1
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have lt : (N + 2 ^ 95).toNat < 2 ^ 96 := by omega
  have digit : ∀ t : ℕ, (to_words (BitVec.ofInt 128 N) t).toNat = (N + 2 ^ 95).toNat / 2 ^ (32 * t) % 2 ^ 32 := by
    intro t
    unfold to_words
    rw [BitVec.extractLsb'_toNat, v, Nat.shiftRight_eq_div_pow]
  rw [word_int_three, digit 0, digit 1, digit 2]
  simp only [Nat.mul_zero, Nat.mul_one, pow_zero, Nat.div_one, show 32 * 2 = 64 by norm_num]
  omega

/-! ## One part of one entry, rounded to a whole number -/

/-- The report bit and the three words of one part of one entry. -/
structure Packed where
  bad : Prop
  words : ℕ → BitVec 32

/-- `pack_rows`, lines 118-134, for one part of one entry. `s` is the scale, `bits` the range, `need_exact` the
option; `stored` says `j < n` (otherwise the words of 0 are written and nothing is tested). -/
noncomputable def pack_rows (M : ArithModel) (s bits : ℤ) (need_exact stored : Bool) (h l : Float64Val) : Packed :=
  let scale := pow2i s
  let bound := pow2i bits
  let bound_lo := M.mul_rn bound (lit M (1 / 2))
  let p := nearest_int128 M h scale
  let q := nearest_int128 M l scale
  { bad := stored = true ∧
      (¬ (Float64Val.le p.2.2.abs bound ∧ Float64Val.le q.2.2.abs bound_lo) ∨
        (need_exact = true ∧ (p.2.1 ≠ float64Zero ∨ q.2.1 ≠ float64Zero)))
    words := to_words (if stored then p.1 + q.1 else 0) }

/-- `pack_piece`, lines 441-461, for one part of one entry. `e = s - e_a - e_b` as on the page; `negate` says `c = 1` and
`a < b`; `diagim` says `c = 1` and `a = b`; `l = 0` without low words. -/
noncomputable def pack_piece (M : ArithModel) (e bits : ℤ) (negate diagim : Bool) (h l : Float64Val) : Packed :=
  let f := pow2i (if e < -900 ∨ 900 < e then 0 else e)
  let bound := pow2i bits
  let g := if negate then f.neg else f
  let p := nearest_int128 M h g
  let q := nearest_int128 M l g
  let v := p.1 + q.1
  { bad := (e < -900 ∨ 900 < e) ∨
      ¬ (Float64Val.le p.2.2.abs bound ∧ Float64Val.le q.2.2.abs (M.mul_rn bound (lit M (1 / 2)))) ∨
      (diagim = true ∧ v ≠ 0)
    words := to_words v }

private lemma le_abs_finite {a : Float64Val} {B : ℝ} {hB : IsFloat64 B} (h : Float64Val.le a.abs (.finite B hB)) :
    a.IsFin ∧ |a.val| ≤ B := by
  cases a with
  | finite v hv => exact ⟨trivial, h⟩
  | posInf => exact (show False from h).elim
  | negInf => exact (show False from h).elim
  | nan => exact (show False from h).elim

/-- The two bounds of the range test. -/
private lemma bounds (M : ArithModel) {bits : ℤ} (lo : -1022 ≤ bits) (hi : bits ≤ 94) :
    (∃ h : IsFloat64 ((2 : ℝ) ^ bits), pow2i bits = .finite ((2 : ℝ) ^ bits) h) ∧
    (∃ h : IsFloat64 ((2 : ℝ) ^ (bits - 1)),
      M.mul_rn (pow2i bits) (lit M (1 / 2)) = .finite ((2 : ℝ) ^ (bits - 1)) h) := by
  have h1 : pow2i bits = .finite ((2 : ℝ) ^ bits) (isFloat64_zpow (by omega) (by omega)) := by
    rw [← pow2i_old]; exact pow2i_eq bits lo (by omega)
  refine ⟨⟨_, h1⟩, ?_⟩
  have half : lit M (1 / 2) = .finite (1 / 2) isFloat64_half := roundRNVal_eq_self M isFloat64_half
  have fl : IsFloat64 ((2 : ℝ) ^ (bits - 1)) := isFloat64_zpow (by omega) (by omega)
  have prod : (2 : ℝ) ^ bits * (1 / 2) = (2 : ℝ) ^ (bits - 1) := by
    rw [zpow_sub_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
  refine ⟨fl, ?_⟩
  rw [h1, half, mul_rn_finite M (show (Float64Val.finite _ _).IsFin from trivial)
    (show (Float64Val.finite _ _).IsFin from trivial)]
  change roundRNVal M.rn M.rn_mem ((2 : ℝ) ^ bits * (1 / 2)) = _
  rw [prod, roundRNVal_eq_self M fl]

/-- One rounding to a whole number whose `y` passed the range test. -/
private lemma one_rounding (M : ArithModel) {x f : Float64Val} {t : ℤ} (t_lo : -1022 ≤ t) (t_hi : t ≤ 1023)
    (ff : f.IsFin) (fv : |f.val| = (2 : ℝ) ^ t) {B : ℤ} (hB : B ≤ 94) {hf : IsFloat64 ((2 : ℝ) ^ B)}
    (test : Float64Val.le (nearest_int128 M x f).2.2.abs (.finite ((2 : ℝ) ^ B) hf)) :
    x.IsFin ∧ (nearest_int128 M x f).1 = BitVec.ofInt 128 (rintZ (x.val * f.val)) ∧
      |(rintZ (x.val * f.val) : ℝ)| ≤ (2 : ℝ) ^ B ∧ |x.val * f.val - rintZ (x.val * f.val)| ≤ 1 / 2 ∧
      ((nearest_int128 M x f).2.1 = float64Zero → x.val * f.val = rintZ (x.val * f.val)) := by
  obtain ⟨fy, ay⟩ := le_abs_finite test
  have big : |(nearest_int128 M x f).2.2.val| ≤ 2 ^ 124 := by
    refine ay.trans ?_
    calc (2 : ℝ) ^ B ≤ (2 : ℝ) ^ (124 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = 2 ^ 124 := by norm_num
  have out : nearest_int128 M x f =
      ((nearest_int128 M x f).1, (nearest_int128 M x f).2.1, (nearest_int128 M x f).2.2) := rfl
  obtain ⟨c, -, -⟩ := arith.kernels.residue_product.nearest_int128.contract M t_lo t_hi ff fv out
  obtain ⟨c1, c2, c3, -, c5, c6, c7⟩ := c fy big
  refine ⟨c1, c3, by rw [← c2]; exact ay, c5.trans c6, fun z => c7 (by rw [z]; rfl)⟩

/-- **`pack_rows`, one part of one entry.** `N` is the number of the words written. An entry that is not stored gives 0
and no report. For a stored entry without report: `h` and `l` are finite, `N = y(h 2^s) + y(l 2^s)` with `y` the
nearest whole number (ties to even), `|N| ≤ 2^bits + 2^(bits-1)`, `|(h+l) 2^s - N| ≤ 1`, and `(h+l) 2^s = N` if the
option "exact" is set; a pair `(0, 0)` gives `N = 0` (the page says this for the imaginary part of a diagonal entry,
which is not tested). `|s| ≤ 1022` and `-1022 ≤ bits ≤ 94` as on the page. -/
theorem pack_rows.contract (M : ArithModel) {s bits : ℤ} (s_lo : -1022 ≤ s) (s_hi : s ≤ 1022)
    (bits_lo : -1022 ≤ bits) (bits_hi : bits ≤ 94) (need_exact stored : Bool) (h l : Float64Val) :
    let out := pack_rows M s bits need_exact stored h l
    (stored = false → ¬ out.bad ∧ word_int 3 out.words = 0) ∧
    (stored = true → ¬ out.bad →
      h.IsFin ∧ l.IsFin ∧
      word_int 3 out.words = rintZ (h.val * (2 : ℝ) ^ s) + rintZ (l.val * (2 : ℝ) ^ s) ∧
      |(word_int 3 out.words : ℝ)| ≤ (2 : ℝ) ^ bits + (2 : ℝ) ^ (bits - 1) ∧
      |(h.val + l.val) * (2 : ℝ) ^ s - word_int 3 out.words| ≤ 1 ∧
      (need_exact = true → (h.val + l.val) * (2 : ℝ) ^ s = word_int 3 out.words) ∧
      (h = float64Zero → l = float64Zero → word_int 3 out.words = 0)) := by
  intro out
  refine ⟨fun st => ⟨fun b => ?_, ?_⟩, fun st good => ?_⟩
  · exact Bool.false_ne_true (st ▸ b.1)
  · have : out.words = to_words (BitVec.ofInt 128 0) := by
      simp only [out, pack_rows, st, Bool.false_eq_true, if_false]; rfl
    rw [this, word_int_to_words (by norm_num) (by norm_num)]
  have test : Float64Val.le (nearest_int128 M h (pow2i s)).2.2.abs (pow2i bits) ∧
      Float64Val.le (nearest_int128 M l (pow2i s)).2.2.abs (M.mul_rn (pow2i bits) (lit M (1 / 2))) := by
    by_contra hc
    exact good ⟨st, Or.inl hc⟩
  have rests : need_exact = true →
      (nearest_int128 M h (pow2i s)).2.1 = float64Zero ∧ (nearest_int128 M l (pow2i s)).2.1 = float64Zero := by
    intro ex
    constructor <;> by_contra hc
    · exact good ⟨st, Or.inr ⟨ex, Or.inl hc⟩⟩
    · exact good ⟨st, Or.inr ⟨ex, Or.inr hc⟩⟩
  obtain ⟨⟨b1, e1⟩, ⟨b2, e2⟩⟩ := bounds M bits_lo bits_hi
  rw [e2, e1] at test
  have sc : (pow2i s).IsFin ∧ (pow2i s).val = (2 : ℝ) ^ s := pow2i_val s_lo (by omega)
  have sa : |(pow2i s).val| = (2 : ℝ) ^ s := by rw [sc.2, abs_of_pos (by positivity)]
  obtain ⟨fh, vh, ah, dh, zh⟩ := one_rounding M s_lo (by omega) sc.1 sa bits_hi test.1
  obtain ⟨fl, vl, al, dl, zl⟩ := one_rounding M s_lo (by omega) sc.1 sa (B := bits - 1) (by omega) test.2
  rw [sc.2] at vh ah dh zh vl al dl zl
  set yh := rintZ (h.val * (2 : ℝ) ^ s) with hyh
  set yl := rintZ (l.val * (2 : ℝ) ^ s) with hyl
  have absN : |((yh + yl : ℤ) : ℝ)| ≤ (2 : ℝ) ^ bits + (2 : ℝ) ^ (bits - 1) := by
    push_cast; exact (abs_add_le _ _).trans (add_le_add ah al)
  have small : |yh + yl| < 2 ^ 95 := by
    have h1 : (2 : ℝ) ^ bits ≤ (2 : ℝ) ^ (94 : ℤ) := zpow_le_zpow_right₀ (by norm_num) bits_hi
    have h2 : (2 : ℝ) ^ (bits - 1) ≤ (2 : ℝ) ^ (93 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h3 : (2 : ℝ) ^ (94 : ℤ) + (2 : ℝ) ^ (93 : ℤ) < (2 : ℝ) ^ (95 : ℕ) := by norm_num
    have : |((yh + yl : ℤ) : ℝ)| < (2 : ℝ) ^ (95 : ℕ) := by linarith
    exact_mod_cast this
  have wn : word_int 3 out.words = yh + yl := by
    have : out.words = to_words (BitVec.ofInt 128 (yh + yl)) := by
      simp only [out, pack_rows, st, if_true, vh, vl, BitVec.ofInt_add]
    rw [this, word_int_to_words (abs_lt.1 small).1.le (abs_lt.1 small).2]
  refine ⟨fh, fl, wn, ?_, ?_, fun ex => ?_, fun h0 l0 => ?_⟩
  · rw [wn]; exact absN
  · rw [wn]
    have e : (h.val + l.val) * (2 : ℝ) ^ s - ((yh + yl : ℤ) : ℝ)
        = (h.val * (2 : ℝ) ^ s - yh) + (l.val * (2 : ℝ) ^ s - yl) := by push_cast; ring
    rw [e]; exact (abs_add_le _ _).trans (by linarith)
  · rw [wn, add_mul, zh (rests ex).1, zl (rests ex).2]; push_cast; ring
  · rw [wn, hyh, hyl, h0, l0, val_float64Zero, zero_mul]
    simp [rintZ]

/-- `pack_rows.contract`: the values of the program. -/
example : ∃ s bits : ℤ, -1022 ≤ s ∧ s ≤ 1022 ∧ -1022 ≤ bits ∧ bits ≤ 94 :=
  ⟨92, 94, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Rounding to a whole number, ties to even, is odd. -/
private lemma rintZ_minus (x : ℝ) : rintZ (-x) = -rintZ x := by
  unfold rintZ
  rcases eq_or_ne (Int.fract x) 0 with h0 | h0
  · have h1 : Int.fract (-x) = 0 := Int.fract_neg_eq_zero.2 h0
    have e : (⌊x⌋ : ℝ) = x := by
      have := Int.floor_add_fract x; rw [h0, add_zero] at this; exact this
    have e' : ⌊-x⌋ = -⌊x⌋ := by
      conv_lhs => rw [← e]
      rw [← Int.cast_neg, Int.floor_intCast]
    rw [h0, h1, e']; norm_num
  have h1 : Int.fract (-x) = 1 - Int.fract x := Int.fract_neg h0
  have f1 : ⌊-x⌋ = -⌊x⌋ - 1 := by
    have c : ⌈x⌉ = ⌊x⌋ + 1 := by
      rw [Int.ceil_eq_iff]
      have h2 := Int.floor_add_fract x
      have h3 := Int.fract_nonneg x
      have h4 := Int.fract_lt_one x
      have h5 : 0 < Int.fract x := lt_of_le_of_ne h3 (Ne.symm h0)
      push_cast; constructor <;> linarith
    rw [Int.floor_neg, c]; ring
  have parity : Even (-⌊x⌋ - 1) ↔ ¬ Even ⌊x⌋ := by
    rw [Int.even_sub_one, even_neg]
  rw [h1, f1]
  rcases lt_trichotomy (Int.fract x) (1 / 2) with h | h | h
  · have a : ¬ (1 - Int.fract x < 1 / 2) := by linarith
    have b : 1 / 2 < 1 - Int.fract x := by linarith
    rw [if_neg a, if_pos b, if_pos h]; ring
  · have a : ¬ (Int.fract x < 1 / 2) := by linarith
    have a' : ¬ (1 / 2 < Int.fract x) := by linarith
    have b : ¬ (1 - Int.fract x < 1 / 2) := by linarith
    have b' : ¬ (1 / 2 < 1 - Int.fract x) := by linarith
    rw [if_neg b, if_neg b', if_neg a, if_neg a']
    by_cases ev : Even ⌊x⌋
    · rw [if_neg (by rw [parity]; exact not_not.2 ev), if_pos ev]; ring
    · rw [if_pos (parity.2 ev), if_neg ev]; ring
  · have a : 1 - Int.fract x < 1 / 2 := by linarith
    have b : ¬ (Int.fract x < 1 / 2) := by linarith
    rw [if_pos a, if_neg b, if_pos h]; ring

/-- **`pack_piece`, one part of one entry.** Without report: `|e| ≤ 900`, `h` and `l` are finite, and with
`N = y(h 2^e) + y(l 2^e)` the words hold `N`, or `-N` for the imaginary part of a mirrored entry;
`|N| ≤ 2^bits + 2^(bits-1)` (the page: `bits = 94`), `|(h+l) 2^e - N| ≤ 1`, and `N = 0` for the imaginary part of a
diagonal entry. -/
theorem pack_piece.contract (M : ArithModel) (e : ℤ) {bits : ℤ} (bits_lo : -1022 ≤ bits) (bits_hi : bits ≤ 94)
    (negate diagim : Bool) (h l : Float64Val) :
    let out := pack_piece M e bits negate diagim h l
    let N := rintZ (h.val * (2 : ℝ) ^ e) + rintZ (l.val * (2 : ℝ) ^ e)
    ¬ out.bad →
      -900 ≤ e ∧ e ≤ 900 ∧ h.IsFin ∧ l.IsFin ∧
      word_int 3 out.words = (if negate then -N else N) ∧
      |(N : ℝ)| ≤ (2 : ℝ) ^ bits + (2 : ℝ) ^ (bits - 1) ∧
      |(h.val + l.val) * (2 : ℝ) ^ e - N| ≤ 1 ∧
      (diagim = true → N = 0) := by
  intro out N good
  have range : -900 ≤ e ∧ e ≤ 900 := by
    by_contra hc
    exact good (Or.inl (by omega))
  have nr : ¬ (e < -900 ∨ 900 < e) := by omega
  set g : Float64Val := if negate then (pow2i e).neg else pow2i e with hg
  have gg : (if negate then (pow2i (if e < -900 ∨ 900 < e then 0 else e)).neg
      else pow2i (if e < -900 ∨ 900 < e then 0 else e)) = g := by simp only [if_neg nr, hg]
  set sg : ℝ := if negate then -1 else 1 with hsg
  have sc : g.IsFin ∧ g.val = sg * (2 : ℝ) ^ e := by
    have p : (pow2i e).IsFin ∧ (pow2i e).val = (2 : ℝ) ^ e := pow2i_val (by omega) (by omega)
    cases negate
    · exact ⟨p.1, by simp [hg, hsg, p.2]⟩
    · exact ⟨by simpa [hg] using isFin_neg_iff.2 p.1, by simp [hg, hsg, val_neg, p.2]⟩
  have sabs : |sg| = 1 := by rw [hsg]; cases negate <;> norm_num
  have sa : |g.val| = (2 : ℝ) ^ e := by
    rw [sc.2, abs_mul, sabs, one_mul, abs_of_pos (by positivity)]
  have words : out.words = to_words ((nearest_int128 M h g).1 + (nearest_int128 M l g).1) := by
    rw [← gg]; rfl
  have test : Float64Val.le (nearest_int128 M h g).2.2.abs (pow2i bits) ∧
      Float64Val.le (nearest_int128 M l g).2.2.abs (M.mul_rn (pow2i bits) (lit M (1 / 2))) := by
    by_contra hc
    rw [← gg] at hc
    exact good (Or.inr (Or.inl hc))
  obtain ⟨⟨b1, e1⟩, ⟨b2, e2⟩⟩ := bounds M bits_lo bits_hi
  rw [e2, e1] at test
  obtain ⟨fh, vh, ah, dh, -⟩ := one_rounding M (by omega) (by omega) sc.1 sa bits_hi test.1
  obtain ⟨fl, vl, al, dl, -⟩ :=
    one_rounding M (by omega) (by omega) sc.1 sa (B := bits - 1) (by omega) test.2
  -- the sign passes through the rounding
  have sign : ∀ x : ℝ, rintZ (x * g.val) = (if negate then -1 else 1) * rintZ (x * (2 : ℝ) ^ e) := by
    intro x
    rw [sc.2, hsg]
    cases negate
    · simp
    · simp only [if_true, neg_one_mul, mul_neg, rintZ_minus]
  have back : ∀ x : ℝ, |x * g.val - rintZ (x * g.val)| = |x * (2 : ℝ) ^ e - rintZ (x * (2 : ℝ) ^ e)| ∧
      |(rintZ (x * g.val) : ℝ)| = |(rintZ (x * (2 : ℝ) ^ e) : ℝ)| := by
    intro x
    rw [sign x, sc.2, hsg]
    cases negate
    · simp
    · simp only [if_true, neg_one_mul, mul_neg, Int.cast_neg, abs_neg, sub_neg_eq_add, and_true]
      rw [← abs_neg]; ring_nf
  rw [(back _).2] at ah al
  rw [(back _).1] at dh dl
  rw [sign] at vh vl
  set yh := rintZ (h.val * (2 : ℝ) ^ e) with hyh
  set yl := rintZ (l.val * (2 : ℝ) ^ e) with hyl
  have absN : |((yh + yl : ℤ) : ℝ)| ≤ (2 : ℝ) ^ bits + (2 : ℝ) ^ (bits - 1) := by
    push_cast; exact (abs_add_le _ _).trans (add_le_add ah al)
  have small : |yh + yl| < 2 ^ 95 := by
    have h1 : (2 : ℝ) ^ bits ≤ (2 : ℝ) ^ (94 : ℤ) := zpow_le_zpow_right₀ (by norm_num) bits_hi
    have h2 : (2 : ℝ) ^ (bits - 1) ≤ (2 : ℝ) ^ (93 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h3 : (2 : ℝ) ^ (94 : ℤ) + (2 : ℝ) ^ (93 : ℤ) < (2 : ℝ) ^ (95 : ℕ) := by norm_num
    have : |((yh + yl : ℤ) : ℝ)| < (2 : ℝ) ^ (95 : ℕ) := by linarith
    exact_mod_cast this
  have sum : (nearest_int128 M h g).1 + (nearest_int128 M l g).1 =
      BitVec.ofInt 128 (if negate then -(yh + yl) else yh + yl) := by
    rw [vh, vl, ← BitVec.ofInt_add]
    congr 1
    cases negate <;> simp; ring
  have small' : |(if negate then -(yh + yl) else yh + yl)| < 2 ^ 95 := by
    cases negate
    · simpa using small
    · simpa only [if_true, abs_neg] using small
  have wn : word_int 3 out.words = (if negate then -N else N) := by
    rw [words, sum, word_int_to_words (abs_lt.1 small').1.le (abs_lt.1 small').2]
  refine ⟨range.1, range.2, fh, fl, wn, absN, ?_, fun d => ?_⟩
  · have e' : (h.val + l.val) * (2 : ℝ) ^ e - ((yh + yl : ℤ) : ℝ)
        = (h.val * (2 : ℝ) ^ e - yh) + (l.val * (2 : ℝ) ^ e - yl) := by push_cast; ring
    change |(h.val + l.val) * (2 : ℝ) ^ e - ((yh + yl : ℤ) : ℝ)| ≤ 1
    rw [e']; exact (abs_add_le _ _).trans (by linarith)
  · have v0 : (nearest_int128 M h g).1 + (nearest_int128 M l g).1 = 0 := by
      by_contra hc
      rw [← gg] at hc
      exact good (Or.inr (Or.inr ⟨d, hc⟩))
    have w0 : word_int 3 (to_words (BitVec.ofInt 128 0)) = 0 :=
      word_int_to_words (by norm_num) (by norm_num)
    have : (if negate then -N else N) = 0 := by
      rw [← wn, words, v0]; exact w0
    cases negate
    · simpa using this
    · simpa using this

/-! ## `packed_residues` -/

/-- `zero_words`, lines 29-33. -/
def zero_words : ℕ → BitVec 32 := fun t => if t = 2 then 0x80000000#32 else 0#32

/-- `negate_words`, lines 38-44. -/
def negate_words (w : ℕ → BitVec 32) : ℕ → BitVec 32 := fun t =>
  let low : BitVec 64 := w 1 ++ w 0
  let minus_low : BitVec 64 := 0#64 - low
  if t = 0 then minus_low.extractLsb' 0 32
  else if t = 1 then minus_low.extractLsb' 32 32
  else ~~~(w 2) + (if low = 0#64 then 1#32 else 0#32)

lemma word_int_zero_words : word_int 3 zero_words = 0 := by
  rw [word_int_three]
  simp [zero_words]

/-- The words of `-N`, for every `N` that the words can hold except `-2^95`. -/
lemma word_int_negate_words {w : ℕ → BitVec 32} (h : word_int 3 w ≠ -(2 : ℤ) ^ 95) :
    word_int 3 (negate_words w) = -word_int 3 w := by
  have h0 := (w 0).isLt
  have h1 := (w 1).isLt
  have h2 := (w 2).isLt
  set low : BitVec 64 := w 1 ++ w 0 with hlow
  have lv : low.toNat = (w 1).toNat * 2 ^ 32 + (w 0).toNat := by
    rw [hlow, BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt h0, Nat.shiftLeft_eq]
  have mv : (0#64 - low).toNat = (2 ^ 64 - low.toNat) % 2 ^ 64 := by
    rw [BitVec.toNat_sub]; simp
  have d0 : (negate_words w 0).toNat = (0#64 - low).toNat % 2 ^ 32 := by
    change ((0#64 - low).extractLsb' 0 32).toNat = _
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  have d1 : (negate_words w 1).toNat = (0#64 - low).toNat / 2 ^ 32 % 2 ^ 32 := by
    change ((0#64 - low).extractLsb' 32 32).toNat = _
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have d2 : (negate_words w 2).toNat = (2 ^ 32 - 1 - (w 2).toNat + (if low.toNat = 0 then 1 else 0)) % 2 ^ 32 := by
    change (~~~(w 2) + (if low = 0#64 then 1#32 else 0#32)).toNat = _
    have c : (low = 0#64) ↔ low.toNat = 0 := by
      rw [BitVec.toNat_eq]; rfl
    rw [BitVec.toNat_add, BitVec.toNat_not]
    by_cases z : low.toNat = 0
    · rw [if_pos (c.2 z), if_pos z]; rfl
    · rw [if_neg (fun h => z (c.1 h)), if_neg z]; rfl
  rw [word_int_three] at h ⊢
  rw [word_int_three, d0, d1, d2, mv]
  by_cases z : low.toNat = 0
  · rw [if_pos z, z]; omega
  · rw [if_neg z]; omega

/-- `packed_residues`, lines 253-272: the words of the four neighbouring entries `a0 + e`, as they are given to
`emit_residues`. `row c a` are the three words of part `c` of entry `a` of the packed row. -/
def packed_words (K : ℕ) (conjugate : Bool) (row : ℕ → ℕ → ℕ → BitVec 32) (a0 : ℕ) : ℕ → ℕ → ℕ → BitVec 32 :=
  fun e c =>
    if K ≤ a0 + e then zero_words
    else if c = 1 ∧ conjugate = true then negate_words (row c (a0 + e)) else row c (a0 + e)

/-- `packed_residues`, lines 253-273, for four neighbouring entries of one row. `chan_stride` is the distance of the
channels in bytes; line 273 hands `chan_stride / 4`, the distance in words of 4 bytes, to `emit_residues`. -/
def packed_residues (cx conjugate : Bool) (K : ℕ) (row : ℕ → ℕ → ℕ → BitVec 32) (a0 : ℕ) (basis : ModPlan)
    (chan_stride : ℤ) : List (ℤ × BitVec 32) :=
  emit_residues cx 3 (packed_words K conjugate row a0) basis (chan_stride / 4)

/-- **`packed_residues`, four entries of one row.** With `Z c a` the number of part `c` of entry `a`, taken as 0 beyond
`K`, and with the sign of the imaginary part changed if the conjugate is asked for: one word is written in each channel
of each modulus and nothing else, and byte `e` of it is the centred remainder for the numbers `Z c (a0+e)`.
`not_lowest`: no imaginary part is `-2^95` if the conjugate is asked for (page: the range test of `pack_rows`).
`tables`: the tables of the plan are right (caller). -/
theorem packed_residues.contract {cx conjugate : Bool} {K a0 : ℕ} {row : ℕ → ℕ → ℕ → BitVec 32} {basis : ModPlan}
    {chan_stride : ℤ} {root : ℕ → ℕ} (tables : EmitTables cx 3 basis root)
    (not_lowest : conjugate = true → ∀ a < K, word_int 3 (row 1 a) ≠ -(2 : ℤ) ^ 95) :
    let Z := fun (c a : ℕ) =>
      if K ≤ a then 0 else if c = 1 ∧ conjugate = true then -word_int 3 (row c a) else word_int 3 (row c a)
    ∃ word : ℕ → ℕ → BitVec 32,
      packed_residues cx conjugate K row a0 basis chan_stride =
        (List.range basis.n_mod).flatMap (fun m => (List.range (n_channels cx (basis.kind m))).map fun c =>
          (((basis.chan0 m + c : ℕ) : ℤ) * (chan_stride / 4), word m c)) ∧
      ∀ m < basis.n_mod, ∀ c < n_channels cx (basis.kind m), ∀ e < 4,
        ResidueByte (basis.modulus m)
          (residue_target cx (basis.kind m) (root m) c (Z 0 (a0 + e)) (Z 1 (a0 + e))) (byte (word m c) e) := by
  intro Z
  obtain ⟨word, h1, h2⟩ := arith.kernels.residue_product.emit_residues.contract (chan_stride := chan_stride / 4)
    (words := packed_words K conjugate row a0) tables
  refine ⟨word, h1, fun m hm c hc e he => ?_⟩
  have value : ∀ c', c' = 0 ∨ c' = 1 → word_int 3 (packed_words K conjugate row a0 e c') = Z c' (a0 + e) := by
    intro c' hc'
    unfold packed_words
    simp only [Z]
    by_cases hK : K ≤ a0 + e
    · rw [if_pos hK, if_pos hK, word_int_zero_words]
    rw [if_neg hK, if_neg hK]
    by_cases hj : c' = 1 ∧ conjugate = true
    · rw [if_pos hj, if_pos hj]
      obtain ⟨rfl, hc''⟩ := hj
      exact word_int_negate_words (not_lowest hc'' _ (by omega))
    · rw [if_neg hj, if_neg hj]
  have h := h2 m hm c hc e he
  rwa [value 0 (Or.inl rfl), value 1 (Or.inr rfl)] at h

/-! ## `reconstruct`, one entry -/

/-- `reconstruct`, lines 292-307, for one entry, number `v` of its group of `V`: digits from the remainders, then
`crt_finish` with the old pair `(c_hi c, c_lo c)` as addend. `res`, `p` are the remainders and the place of the first
entry of the group; `b` is the number of bits of the factor. -/
noncomputable def reconstruct (M : ArithModel) (L : ℕ) (cx : Bool) (V : ℕ) (res : ℤ → BitVec 8) (p chan_stride : ℤ)
    (basis : ModPlan) (b : ℤ) (alpha : Float64Val) (v : ℕ) (c_hi c_lo : Fin (parts cx) → Float64Val) :
    Words (parts cx) :=
  let digits := accumulate_digits M L cx V (fun _ _ _ => float64Zero) res p chan_stride basis
  let sc1 := M.mul_rn alpha (pow2i (-b))
  let sc2 := pow2i (-b)
  let bound := M.mul_ru (pow2i (2 * b)) (lit M (1 + (2 : ℝ) ^ (-40 : ℤ)))
  let r := fun c : Fin (parts cx) => crt_finish M L (digits v c.val) basis bound sc1 sc2 (c_hi c) (c_lo c)
  { bad := ∃ c, (r c).fail
    hi := fun c => (r c).out_hi
    lo := fun c => (r c).out_lo }

/-- **`reconstruct`, one entry.** The bytes of the entry belong to the number `X + i Y` (`N c` is `X` for part 0 and
`Y` for part 1), `b` is the number of bits of the factor, `B` that of the plan, `alpha = ±2^g` (the certified run:
`alpha = -1`). Without report, with `Z = alpha N 4^-b` and the old pair `(h, l)`, part by part: if the new high word is
finite, then `h`, `l`, `l'` are finite, the error is at most `(6/5) u^2 |h'| + 2^-151 (2.01 |Z| + |h| + |l|)` and
`|l'| ≤ u |h'|`; `h'` is finite if `|h|, |l| ≤ 2^1000`; and `N = 0` on a pair `(0, 0)` gives `(0, 0)`.

Suppliers. `tables`, `size`, `v_lt`, `two_digits`, `size_P`, `prod`, `quot`: the plan and its tests. `bytes`: the
caller (`ResidueSum.accumulate`). `size_N`: the caller (Cauchy-Schwarz and the tests of the square sums). -/
theorem reconstruct.contract (M : ArithModel) {L B V v : ℕ} {cx : Bool} {res : ℤ → BitVec 8} {p chan_stride : ℤ} {basis : ModPlan} {root : ℕ → ℕ}
    {b g X Y : ℤ} {alpha : Float64Val} (c_hi c_lo : Fin (parts cx) → Float64Val)
    (tables : CrtTables cx L basis root) (size : V * parts cx ≤ 4) (v_lt : v < V)
    (bytes : ∀ m < basis.n_mod, BytesGood cx res p chan_stride basis root m v X Y)
    (two_digits : 2 ≤ L)
    (size_P : (2 : ℝ) ^ (B + 9) * (1 + (2 : ℝ) ^ (-20 : ℤ)) ≤ plan_product basis)
    (prod : ∀ l < L, basis.prod_digits l = exactly (digit38 (plan_product basis) l))
    (quot : (basis.quot1.IsFin ∧ 0 ≤ basis.quot1.val) ∧ (basis.quot2.IsFin ∧ 0 ≤ basis.quot2.val) ∧
      (basis.quot3.IsFin ∧ 0 ≤ basis.quot3.val))
    (b_nonneg : 0 ≤ b) (b_plan : 2 * b ≤ B)
    (alpha_power : alpha.IsFin ∧ |alpha.val| = (2 : ℝ) ^ g) (g_lo : 2 * b - 1022 ≤ g) (g_hi : g ≤ 700)
    (size_N : |X| ≤ 2 ^ (2 * b).toNat ∧ |Y| ≤ 2 ^ (2 * b).toNat) :
    let out := reconstruct M L cx V res p chan_stride basis b alpha v c_hi c_lo
    ¬ out.bad → ∀ c : Fin (parts cx),
      let N : ℤ := if c.val = 0 then X else Y
      let Z : ℝ := alpha.val * N * (2 : ℝ) ^ (-(2 * b))
      ((out.hi c).IsFin → (c_hi c).IsFin ∧ (c_lo c).IsFin ∧ (out.lo c).IsFin ∧
        |(out.hi c).val + (out.lo c).val - ((c_hi c).val + (c_lo c).val + Z)| ≤
          6 / 5 * u ^ 2 * |(out.hi c).val| +
            (2 : ℝ) ^ (-151 : ℤ) * (201 / 100 * |Z| + |(c_hi c).val| + |(c_lo c).val|) ∧
        |(out.lo c).val| ≤ u * |(out.hi c).val|) ∧
      ((c_hi c).IsFin → (c_lo c).IsFin → |(c_hi c).val| ≤ (2 : ℝ) ^ (1000 : ℤ) →
        |(c_lo c).val| ≤ (2 : ℝ) ^ (1000 : ℤ) → (out.hi c).IsFin) ∧
      (N = 0 → c_hi c = float64Zero → c_lo c = float64Zero → out.hi c = float64Zero ∧ out.lo c = float64Zero) := by
  intro out good c N Z
  have two1 : (1 : ℝ) ≤ 2 := by norm_num
  have two0 : (2 : ℝ) ≠ 0 := by norm_num
  -- `L <= 7` digits of 38 bits hold the plan, so `B + 9 < 266`
  have B_small : B + 9 < 266 := by
    have h1 : (2 : ℝ) ^ (B + 9) ≤ (plan_product basis : ℝ) :=
      le_trans (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))) size_P
    have h2 : 2 ^ (B + 9) ≤ plan_product basis := by exact_mod_cast h1
    have h3 : 2 ^ (38 * L) ≤ 2 ^ 266 := pow_le_pow_right₀ (by norm_num) (by have := tables.digits; omega)
    exact (pow_lt_pow_iff_right₀ (by norm_num : 1 < 2)).1 (lt_of_le_of_lt h2 (lt_of_lt_of_le tables.holds h3))
  have bb : b ≤ 128 := by omega
  have sc2v : pow2i (-b) = .finite ((2 : ℝ) ^ (-b)) (isFloat64_zpow (by omega) (by omega)) := by
    rw [← pow2i_old]; exact pow2i_eq (-b) (by omega) (by omega)
  have pb : (0 : ℝ) < (2 : ℝ) ^ (-b) := by positivity
  -- the factor `alpha 2^-b` is exact
  have prodv : |alpha.val * (2 : ℝ) ^ (-b)| = (2 : ℝ) ^ (g - b) := by
    rw [abs_mul, alpha_power.2, abs_of_pos pb, ← zpow_add₀ two0, sub_eq_add_neg]
  have flp : IsFloat64 (alpha.val * (2 : ℝ) ^ (-b)) := by
    have q : IsFloat64 ((2 : ℝ) ^ (g - b)) := isFloat64_zpow (by omega) (by omega)
    rcases (abs_eq (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (g - b))).1 prodv with h | h
    · rw [h]; exact q
    · rw [h]; exact isFloat64_neg q
  have sc1v : M.mul_rn alpha (pow2i (-b)) = .finite (alpha.val * (2 : ℝ) ^ (-b)) flp := by
    rw [sc2v, mul_rn_finite M alpha_power.1 (show (Float64Val.finite _ _).IsFin from trivial)]
    exact roundRNVal_eq_self M flp
  -- the bound is exact
  have boundf : IsFloat64 ((2 : ℝ) ^ (2 * b) * (1 + (2 : ℝ) ^ (-40 : ℤ))) := by
    have e : (2 : ℝ) ^ (2 * b) * (1 + (2 : ℝ) ^ (-40 : ℤ)) =
        (((2 : ℤ) ^ 40 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (2 * b - 40) := by
      rw [zpow_sub₀ two0]; push_cast; norm_num; ring
    rw [e]
    exact isFloat64_dyadic (by norm_num) (by omega) (by omega)
  have onef : IsFloat64 (1 + (2 : ℝ) ^ (-40 : ℤ)) := by
    have e : (1 + (2 : ℝ) ^ (-40 : ℤ)) = (((2 : ℤ) ^ 40 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-40 : ℤ) := by
      push_cast; norm_num
    rw [e]; exact isFloat64_dyadic (by norm_num) (by norm_num) (by norm_num)
  have boundv : M.mul_ru (pow2i (2 * b)) (lit M (1 + (2 : ℝ) ^ (-40 : ℤ))) = .finite _ boundf := by
    have l1 : lit M (1 + (2 : ℝ) ^ (-40 : ℤ)) = .finite _ onef := roundRNVal_eq_self M onef
    have l2 : pow2i (2 * b) = .finite ((2 : ℝ) ^ (2 * b)) (isFloat64_zpow (by omega) (by omega)) := by
      rw [← pow2i_old]; exact pow2i_eq (2 * b) (by omega) (by omega)
    rw [l2, l1, mul_ru_finite M (show (Float64Val.finite _ _).IsFin from trivial)
      (show (Float64Val.finite _ _).IsFin from trivial)]
    exact roundRUVal_eq_self M boundf
  have size_c : |N| ≤ 2 ^ (2 * b).toNat := by
    simp only [N]; split_ifs
    exacts [size_N.1, size_N.2]
  have sizeB : |N| ≤ 2 ^ B := size_c.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  -- the digits
  have acc := arith.kernels.residue_product.accumulate_digits.contract M (digits := fun _ _ _ => float64Zero)
    (res := res) (p := p) (chan_stride := chan_stride) tables size (fun _ _ _ => rfl) rfl
  have both := ((acc.2 v v_lt X Y).1 bytes)
  have dig : DigitsOf (accumulate_digits M L cx V (fun _ _ _ => float64Zero) res p chan_stride basis) L v c.val N
      (plan_product basis) := by
    have hc := c.isLt
    by_cases h0 : c.val = 0
    · simp only [N, if_pos h0]; rw [h0]; exact both.1
    · have h1 : cx = true := by
        cases hx : cx
        · simp [parts, hx] at hc; omega
        · rfl
      have c1 : c.val = 1 := by simp [parts, h1] at hc; omega
      simp only [N, if_neg h0]; rw [c1]; exact both.2 h1
  obtain ⟨S, digits_S, cong⟩ := dig
  set a := accumulate_digits M L cx V (fun _ _ _ => float64Zero) res p chan_stride basis v c.val with ha
  set bound := M.mul_ru (pow2i (2 * b)) (lit M (1 + (2 : ℝ) ^ (-40 : ℤ))) with hbound
  set sc1 := M.mul_rn alpha (pow2i (-b)) with hsc1
  set sc2 := pow2i (-b) with hsc2
  have bound_le : bound ≠ .posInf ∧ (bound.IsFin → bound.val ≤ 2 ^ B * (1 + (2 : ℝ) ^ (-40 : ℤ))) := by
    rw [boundv]
    refine ⟨by simp, fun _ => ?_⟩
    change (2 : ℝ) ^ (2 * b) * (1 + (2 : ℝ) ^ (-40 : ℤ)) ≤ _
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [← zpow_natCast (2 : ℝ) B]
    exact zpow_le_zpow_right₀ two1 b_plan
  have s1 : sc1.IsFin ∧ |sc1.val| = (2 : ℝ) ^ (g - b) := by rw [sc1v]; exact ⟨trivial, prodv⟩
  have s2 : sc2.IsFin ∧ sc2.val = (2 : ℝ) ^ (-b) := by rw [sc2v]; exact ⟨trivial, rfl⟩
  have page := arith.kernels.residue_product.crt_finish.contract M (L := L) (P := plan_product basis) (B := B)
    (a := a) (basis := basis) (bound := bound)
    (sc1 := sc1) (sc2 := sc2) (c_hi := c_hi c) (c_lo := c_lo c) (N := N) (g1 := g - b) (g2 := -b) (aZ := S)
    (out := crt_finish M L a basis bound sc1 sc2 (c_hi c) (c_lo c))
    two_digits tables.digits digits_S sizeB size_P tables.holds prod quot bound_le s1 s2 (by omega) (by omega) rfl
  obtain ⟨p1, p2, -⟩ := page
  have notbad : ¬ (crt_finish M L a basis bound sc1 sc2 (c_hi c) (c_lo c)).fail := fun h => good ⟨c, h⟩
  have Ze : (N : ℝ) * sc1.val * sc2.val = Z := by
    rw [sc1v, sc2v]
    change (N : ℝ) * (alpha.val * (2 : ℝ) ^ (-b)) * (2 : ℝ) ^ (-b) = alpha.val * N * (2 : ℝ) ^ (-(2 * b))
    rw [show -(2 * b) = -b + -b by ring, zpow_add₀ two0]; ring
  simp only [Ze] at p1 p2
  have main : (out.hi c).IsFin → (c_hi c).IsFin ∧ (c_lo c).IsFin ∧ (out.lo c).IsFin ∧
      |(out.hi c).val + (out.lo c).val - ((c_hi c).val + (c_lo c).val + Z)| ≤
        6 / 5 * u ^ 2 * |(out.hi c).val| +
          (2 : ℝ) ^ (-151 : ℤ) * (201 / 100 * |Z| + |(c_hi c).val| + |(c_lo c).val|) ∧
      |(out.lo c).val| ≤ u * |(out.hi c).val| := by
    intro f
    obtain ⟨⟨a1, a2, a3, -⟩, -, a4, a5, -⟩ := p1 cong notbad f
    refine ⟨a1, a2, a3, ?_, a5⟩
    rw [show (c_hi c).val + (c_lo c).val + Z = Z + (c_hi c).val + (c_lo c).val by ring]
    exact a4
  -- the size of the term
  have Nr : |(N : ℝ)| ≤ (2 : ℝ) ^ (2 * b) := by
    have h : |(N : ℝ)| ≤ (2 : ℝ) ^ (2 * b).toNat := by exact_mod_cast size_c
    rw [← zpow_natCast (2 : ℝ), Int.toNat_of_nonneg (by omega)] at h
    exact h
  have t1 : |(N : ℝ) * sc1.val| ≤ (2 : ℝ) ^ (900 : ℤ) := by
    rw [sc1v]
    change |(N : ℝ) * (alpha.val * (2 : ℝ) ^ (-b))| ≤ _
    rw [abs_mul, prodv]
    refine (mul_le_mul_of_nonneg_right Nr (by positivity)).trans ?_
    rw [← zpow_add₀ two0]
    exact zpow_le_zpow_right₀ two1 (by omega)
  have t2 : |Z| ≤ (2 : ℝ) ^ (900 : ℤ) := by
    have e : |Z| = |(N : ℝ)| * ((2 : ℝ) ^ g * (2 : ℝ) ^ (-(2 * b))) := by
      simp only [Z, abs_mul, alpha_power.2, abs_of_pos (show (0 : ℝ) < (2 : ℝ) ^ (-(2 * b)) by positivity)]
      ring
    rw [e]
    refine (mul_le_mul_of_nonneg_right Nr (by positivity)).trans ?_
    rw [← zpow_add₀ two0, ← zpow_add₀ two0]
    exact zpow_le_zpow_right₀ two1 (by omega)
  have finite : (c_hi c).IsFin → (c_lo c).IsFin → |(c_hi c).val| ≤ (2 : ℝ) ^ (1000 : ℤ) →
      |(c_lo c).val| ≤ (2 : ℝ) ^ (1000 : ℤ) → (out.hi c).IsFin :=
    fun f1 f2 b1 b2 => p2 cong notbad f1 f2 b1 b2 t1 t2
  refine ⟨main, finite, fun n0 h0 l0 => ?_⟩
  have vh : (c_hi c).val = 0 := by rw [h0]; rfl
  have vl : (c_lo c).val = 0 := by rw [l0]; rfl
  have fo := finite (by rw [h0]; trivial) (by rw [l0]; trivial) (by rw [vh, abs_zero]; positivity)
    (by rw [vl, abs_zero]; positivity)
  obtain ⟨-, -, fl, err, low⟩ := main fo
  have Z0 : Z = 0 := by simp [Z, n0]
  rw [vh, vl, Z0] at err
  simp only [add_zero, sub_zero, abs_zero, mul_zero] at err
  have hv : (out.hi c).val = 0 := by
    by_contra hne
    have h1 : |(out.hi c).val| ≤ |(out.hi c).val + (out.lo c).val| + |(out.lo c).val| := by
      have := abs_sub (((out.hi c).val + (out.lo c).val)) (out.lo c).val
      rwa [add_sub_cancel_right] at this
    have h2 : |(out.hi c).val| ≤ (6 / 5 * u ^ 2 + u) * |(out.hi c).val| := by linarith
    have h3 : (6 / 5 * u ^ 2 + u) * |(out.hi c).val| < 1 * |(out.hi c).val| :=
      mul_lt_mul_of_pos_right (by unfold u; norm_num) (abs_pos.2 hne)
    linarith
  have lv : (out.lo c).val = 0 := by
    rw [hv, abs_zero, mul_zero] at low; exact abs_nonpos_iff.1 low
  exact ⟨eq_of_isFin_val fo trivial hv, eq_of_isFin_val fl trivial lv⟩

/-- A plan of two moduli, 251 and 241, with two digits. -/
private noncomputable def small_plan : ModPlan where
  n_mod := 2
  n_chan := 2
  n_digits := 2
  n_words := 3
  modulus := fun m => if m = 0 then 251 else 241
  magic := fun _ => 0
  kind := fun _ => 0
  chan0 := fun m => m
  byte_w := fun _ _ => 0
  byte_w_j := fun _ _ => 0
  off_re := fun _ => 0
  off_plus := fun _ => 0
  off_minus := fun _ => 0
  crt_re := fun m l => exactly (digit38 (if m = 0 then 6025 else 54467) l)
  crt_im := fun _ _ => float64Zero
  prod_digits := fun l => exactly (digit38 60491 l)
  quot1 := float64Zero
  quot2 := float64Zero
  quot3 := float64Zero

/-- The assumptions of `reconstruct.contract` can all hold: a real matrix, `b = 0`, `alpha = -1`, the number 0. -/
example : ∃ (basis : ModPlan) (root : ℕ → ℕ), CrtTables false 2 basis root ∧ 1 * parts false ≤ 4 ∧
    (∀ m < basis.n_mod, BytesGood false (fun _ => 0) 0 0 basis root m 0 0 0) ∧
    (2 : ℝ) ^ (0 + 9) * (1 + (2 : ℝ) ^ (-20 : ℤ)) ≤ plan_product basis ∧
    (∀ l < 2, basis.prod_digits l = exactly (digit38 (plan_product basis) l)) ∧
    ((basis.quot1.IsFin ∧ 0 ≤ basis.quot1.val) ∧ (basis.quot2.IsFin ∧ 0 ≤ basis.quot2.val) ∧
      (basis.quot3.IsFin ∧ 0 ≤ basis.quot3.val)) ∧
    (float64One.neg.IsFin ∧ |float64One.neg.val| = (2 : ℝ) ^ (0 : ℤ)) := by
  have P : plan_product small_plan = 60491 := by
    simp [plan_product, small_plan, Finset.prod_range_succ]
  have two : ∀ m < small_plan.n_mod, m = 0 ∨ m = 1 := fun m hm => by
    have : m < 2 := hm
    omega
  refine ⟨small_plan, fun _ => 0, ?_, by simp [parts], fun m hm => ?_, ?_, fun l _ => ?_, ?_, ?_⟩
  · constructor
    · intro m hm; rcases two m hm with rfl | rfl <;> simp [small_plan]
    · intro m hm m' hm' ne
      rcases two m hm with rfl | rfl <;> rcases two m' hm' with rfl | rfl <;>
        first
          | exact absurd rfl ne
          | (simp only [small_plan]; norm_num)
    · intro m _; simp [small_plan]
    · simp [small_plan, Finset.sum_range_succ]
    · norm_num
    · rw [P]; norm_num
    · intro m hm c hc
      have c0 : c = 0 := by simpa [parts] using hc
      subst c0
      rcases two m hm with rfl | rfl
      · refine ⟨6025, by rw [P]; norm_num, fun l _ => by simp [small_plan], fun m' hm' ne => ?_, ?_⟩
        · rcases two m' hm' with rfl | rfl
          · exact absurd rfl ne
          · simp [small_plan]
        · simp [small_plan, weight_unit]
      · refine ⟨54467, by rw [P]; norm_num, fun l _ => by simp [small_plan], fun m' hm' ne => ?_, ?_⟩
        · rcases two m' hm' with rfl | rfl
          · simp [small_plan]
          · exact absurd rfl ne
        · simp [small_plan, weight_unit]
  · have pos : 0 < small_plan.modulus m := by rcases two m hm with rfl | rfl <;> simp [small_plan]
    refine ⟨fun c' _ => ?_, fun _ => ?_, fun h => absurd h (by simp), fun h => absurd h (by simp)⟩
    · simpa [entry_byte] using pos
    · simp [entry_byte]
  · rw [P]; norm_num
  · rw [P]; simp [small_plan]
  · simp [small_plan, float64Zero, Float64Val.IsFin, Float64Val.val]
  · exact ⟨trivial, by rw [val_neg, val_float64One]; norm_num⟩

end elimination.kernels.factor

#print axioms elimination.kernels.factor.words_to_pair.contract
#print axioms elimination.kernels.factor.extend_add.contract
#print axioms elimination.kernels.factor.unpack_rows.contract
#print axioms elimination.kernels.factor.add_lower.contract
#print axioms elimination.kernels.factor.pack_rows.contract
#print axioms elimination.kernels.factor.pack_piece.contract
#print axioms elimination.kernels.factor.packed_residues.contract
#print axioms elimination.kernels.factor.reconstruct.contract
