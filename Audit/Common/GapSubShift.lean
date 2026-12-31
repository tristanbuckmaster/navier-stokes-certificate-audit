import Audit.Common.GapSubEntry

/-!
# The number of one subtraction of the sweep, in the columns of the front

`update_call` (`Audit/Common/GapSubEntry.lean`) subtracts `sum_k F_ik s_k conj(G_jk)`, `k` the columns of the strips
that `_Sweep.update` hands to `residues_of`, with the padding. Here: it is the sum over the columns `[j0, j0 + w)` of
the factor of the front, `update_Z Fg Fg sigma j0 (j0 + w)`, and each of the two factors of an entry is a row of that
factor. `update_front` puts the two together: each wanted entry of the run of `_Sweep.update` is a `crtSub` result for
the number of the front. Not proved: that the strips are these rows and columns (`rowF`, `rowG`, `signs`), read off the
program.
-/

open NSOrbit NSOrbit.KitFloat Common
open scoped BigOperators ComplexConjugate

namespace Common.GapSub

open arith.residue_product arith.kernels.residue_product arith.MatrixCalls arith.MatrixCallsLong arith.MatrixCallsLow
open elimination.factor (update_Z)
open Common.SweepLink (dim)

/-- `Fg`, `sigma`: factor and signs of the front. Row `i` of the strip `F` is row `i'` of the front from column `j0` on,
row `j` of `G` is row `j'`; the width is `w`, behind it the padded row of `F` is 0. -/
theorem update_Z_strip {F G Fg : ℕ → ℕ → ℂ} {s σ : ℕ → ℂ} {i j i' j' j0 w K : ℕ} (wide : w ≤ K)
    (behind : ∀ k, w ≤ k → F i k = 0) (rowF : ∀ k < w, F i k = Fg i' (j0 + k))
    (rowG : ∀ k < w, G j k = Fg j' (j0 + k)) (signs : ∀ k < w, s k = σ (j0 + k)) :
    update_Z F G s 0 K (i, j) = update_Z Fg Fg σ j0 (j0 + w) (i', j') := by
  unfold update_Z
  dsimp only
  rw [← Finset.range_eq_Ico, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  have short : ∑ k ∈ Finset.range K, F i k * s k * conj (G j k) =
      ∑ k ∈ Finset.range w, F i k * s k * conj (G j k) :=
    (Finset.sum_subset (Finset.range_subset_range.2 wide) fun k _ hk => by
      rw [behind k (by simpa using hk), zero_mul, zero_mul]).symm
  rw [short]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk := Finset.mem_range.1 hk
  rw [rowF k hk, rowG k hk, signs k hk]

/-- The rows that `to_integers` was given are 0 behind their length. -/
theorem rawRows_behind (cx : Bool) (g : RowIntegerArgs) (D : Rows) (i k : ℕ) (h : g.n_inner ≤ k) :
    rawRows cx g D i k = 0 := by
  unfold rawRows
  rw [if_neg (not_lt.2 h)]

/-- **`update_call` in the columns of the front.** `Fg`, `σ`: factor and signs of the front. `io`, `jo`: the row of the
front of row `i` of the block `M` and of row `j` of `D`; `j0`: the first column of the strips, `w` their width.
`rowF`, `rowG`, `signs`: the layout, read off `factor.py` 214-224. -/
theorem update_front (M : ArithModel) {k : Kind} {r : List (ℕ × ℕ)}
    (run : r ∈ choose_moduli 180 (complexKind k))
    {ga gb : RowIntegerArgs} {aR1 bR1 : RowArrays} {aN1 bN1 : Norms} {aQ1 bQ1 : Rests} {aN bN : Norms}
    {aR bR : RowArrays} {aQ bQ : Rests}
    (ha : ResiduesCall M (complexKind k) r ga aR1 aN1 aQ1 aN aR aQ)
    (hb : ResiduesCall M (complexKind k) r gb bR1 bN1 bQ1 bN bR bQ)
    (plain : ga.conj = false) (conjugated : gb.conj = complexKind k) (same : gb.inner_padded = ga.inner_padded)
    (width : 0 < ga.inner_padded) (sg : ℕ → Bool)
    {i0 i1 j0c j1c n_m n_n : ℕ} {diag : Option ℤ} (rows : i1 ≤ ga.n_rows) (cols : j1c ≤ gb.n_rows)
    (pad_m : i1 - i0 ≤ n_m * 128) (pad_n : j1c - j0c ≤ n_n * 256) (junk : ℕ → ℕ → ℕ → ℕ)
    {C_hi C_lo : ℤ → Float64Val} {ld_c ld_o : ℤ} (layout : (((j1c - j0c) * parts (complexKind k) : ℕ) : ℤ) ≤ ld_o)
    {before after : CrtArrays}
    (call : after ∈ crt_tile M (complexKind k) (basisOf M 180 (complexKind k) r 2)
      (tile_buffer (chan90 r) (to_integers.factor_of ga aR aQ) (negated sg (to_integers.factor_of gb bR bQ)) junk i0
        j0c ga.inner_padded n_m n_n diag) (n_m * 128) (n_n * 256) (to_integers.factor_of ga aR aQ)
      (negated sg (to_integers.factor_of gb bR bQ)) i0 i1 j0c j1c float64One.neg (some C_hi) (some C_lo) ld_c true
      false ld_o diag before)
    (no_report : ¬after.fault)
    (Fg : ℕ → ℕ → ℂ) (σ : ℕ → ℂ) (io jo : ℕ → ℕ) (j0 w : ℕ) (wide : w ≤ ga.inner_padded)
    (short : ga.n_inner ≤ w)
    (rowF : ∀ i < ga.n_rows, ∀ c < w,
      rawRows (complexKind k) ga (ga.rows (complexKind k) aR1) i c = Fg (io i) (j0 + c))
    (rowG : ∀ j < gb.n_rows, ∀ c < w,
      rawRows (complexKind k) gb (gb.rows (complexKind k) bR1) j c = Fg (jo j) (j0 + c))
    (signs : ∀ c < w, sign sg c = σ (j0 + c)) :
    ∀ i j, Wanted i0 i1 j0c j1c diag i j →
      readPair k after.o_hi after.o_lo ld_o i j ∈
        crtSub M k (update_Z Fg Fg σ j0 (j0 + w) (io i, jo j)) (readPair k C_hi C_lo ld_c i j) ∧
      ‖update_Z Fg Fg σ j0 (j0 + w) (io i, jo j)‖ ≤ 1 := by
  intro i j hw
  have hi : i < ga.n_rows := lt_of_lt_of_le hw.2.1 rows
  have hj : j < gb.n_rows := lt_of_lt_of_le hw.2.2.2.1 cols
  rw [← update_Z_strip (s := sign sg) wide
    (fun c hc => rawRows_behind (complexKind k) ga (ga.rows (complexKind k) aR1) i c (short.trans hc))
    (rowF i hi) (rowG j hj) signs]
  exact update_call M run ha hb plain conjugated same width sg rows cols pad_m pad_n junk layout call no_report i j hw

/-- The hypotheses of `update_Z_strip` hold together, with entries that are not 0 (width 1, padded length 2). -/
example : update_Z (fun _ k => if k = 0 then 1 else 0) (fun _ _ => 1) (fun _ => -1) 0 2 (0, 0) =
    update_Z (fun _ _ => 1) (fun _ _ => 1) (fun _ => -1) 3 (3 + 1) (5, 7) :=
  update_Z_strip (by norm_num) (fun k hk => if_neg (by omega))
    (fun k hk => by simp [show k = 0 by omega]) (fun _ _ => rfl) (fun _ _ => rfl)

end Common.GapSub

#print axioms Common.GapSub.update_Z_strip
#print axioms Common.GapSub.rawRows_behind
#print axioms Common.GapSub.update_front
