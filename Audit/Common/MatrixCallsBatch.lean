import Audit.Common.MatrixCalls

/-!
# `short_product_batch`, and the direct way of `short_product` (`forcing_mix`)

`arith/balls.py`, `short_product_batch` (lines 1099-1124), and `orbit/box.py`, `forcing_mix` (lines 227-231), which calls
`short_product` with `summation='direct'`, that is `_direct_product` (lines 1030-1052). Pages: `Audit/arith/balls.md`,
`Audit/orbit/box.md`. The kernels are those of `arith/kernels/short_products.cuh` and `balls.cuh`; only their contracts
are used.

`short_product_batch` is modelled on its two-pass way, the only one that a caller takes (the page: the option "direct"
is never given). The mark of the fault word is off if `normal` holds (the test of `_check_normalised`), as for
`short_product` in `MatrixCalls.lean`.

The program passes the number of rows `m` to the kernel as a whole number of 32 bits and does not test it. The model
does not cut it, so the theorems speak of the program for `m <= 2^31 - 16` only (`LIMITS.md`, row 41).
-/

open NSOrbit NSOrbit.KitFloat Common arith.kernels.balls arith.kernels.short_products
open scoped Matrix ComplexOrder

namespace arith.MatrixCalls

open private addresses_inArr apart_outArr avoids_outside run_stores load_written from Audit.Common.MatrixCalls

/-- Every entry encloses the entry of `X` in the weaker sense (`kernels/balls.lean`, `EnclosesLow`). This is all that
`tile_product` asks of a stored factor. -/
def EnclosesLowMat {m n : ℕ} (A : BallMat .complex m n) (X : Matrix (Fin m) (Fin n) ℂ) : Prop :=
  ∀ i j, EnclosesLow (A i j) (X i j)

theorem enclosesLowMat_of_enclosesMat {m n : ℕ} {A : BallMat .complex m n} {X : Matrix (Fin m) (Fin n) ℂ}
    (h : EnclosesMat (k := .complex) A X) : EnclosesLowMat A X := fun i j => enclosesLow_of_encloses (h i j)

/-! ## The batch -/

/-- The arguments of `tile_product` for `nb` products of an `m × k` by a `k × n` matrix. The blocks of memory: all left
factors as they are stored, then all right ones (row-major), then the results. -/
def batchCall (nb m k n : ℕ) (a_zs a_rs a_ks : ℤ) (conj : Bool) : TileCall :=
  { ca := true, cb := true, a := inArr 0 (nb * m * k), a_zs := a_zs, a_rs := a_rs, a_ks := a_ks, conj_a := conj,
    b := inArr (5 * ((nb * m * k : ℕ) : ℤ)) (nb * k * n), b_zs := ((k * n : ℕ) : ℤ), b_ks := n, b_cs := 1, nrow := m,
    ncol := n, depth := k, out := outArr (5 * ((nb * m * k : ℕ) : ℤ) + 5 * ((nb * k * n : ℕ) : ℤ)) (nb * m * n) }

/-- The grid of `gx × gy × count` blocks of `tile_product`. -/
noncomputable def batchLaunch (M : ArithModel) (T : TileCall) (f : Form) (gx gy count : ℕ) (before : Memory) :
    Prog Memory := do
  let writes ← Prog.each fun t : Fin gx × Fin gy × Fin count => tile_product M T f t.1 t.2.1 t.2.2 before
  run (fun t _ => writes t) before

/-- `two_pass_product`: it returns -1 if a side of a grid is above 65535 (line 1123 then stops); the number of tiles is
counted over the whole batch. -/
noncomputable def batchKernels (M : ArithModel) (T : TileCall) (count : ℕ) (before : Memory) : Prog Memory := do
  Prog.require ((T.ncol + 63) / 64 ≤ 65535 ∧ (T.ncol + 31) / 32 ≤ 65535)
  if 200 ≤ (T.nrow + 15) / 16 * ((T.ncol + 63) / 64) * count ∨ T.depth < 64 then
    batchLaunch M T whole_form ((T.nrow + 15) / 16) ((T.ncol + 63) / 64) count before
  else batchLaunch M T split_form ((T.nrow + 1) / 2) ((T.ncol + 31) / 32) count before

/-- `short_product_batch`, on stored factors: entry `(s)` of row `i` of left factor `z` is at the place
`z a_zs + i a_rs + s a_ks` of `a`, the right factors are stored row-major in `b`. -/
noncomputable def short_product_batch (M : ArithModel) (nb m k n : ℕ) (a b : ℕ → ComplexBall) (a_zs a_rs a_ks : ℤ)
    (conj : Bool) (normal : Prop) : Prog ((Fin nb → BallMat .complex m n) × Bool) := do
  Prog.require (k < 2 ^ 20 ∧ nb < 65536)
  let before := twoBlocks true true a b (nb * m * k) (nb * k * n)
  let after ← batchKernels M (batchCall nb m k n a_zs a_rs a_ks conj) nb before
  let mark ← Prog.any fun fault : Bool => normal → fault = false
  pure ((fun z i j => load_as_complex true after
    (outArr (5 * ((nb * m * k : ℕ) : ℤ) + 5 * ((nb * k * n : ℕ) : ℤ)) (nb * m * n)).toRead
    (((z.1 * m + i.1) * n + j.1 : ℕ) : ℤ)), mark)

private theorem batchLaunch_stores (M : ArithModel) {nb m k n : ℕ} {a_zs a_rs a_ks : ℤ} {conj : Bool} {f : Form}
    (form : f = whole_form ∨ f = split_form) {gx gy : ℕ} (gridx : ∀ i < m, i / f.rows < gx)
    (gridy : ∀ j < n, j / f.cols < gy) (depth : k < 2 ^ 20) {before after : Memory} {X Y : ℕ → ℕ → ℕ → ℂ}
    (factors : (batchCall nb m k n a_zs a_rs a_ks conj).Factors nb before X Y)
    (result : after ∈ batchLaunch M (batchCall nb m k n a_zs a_rs a_ks conj) f gx gy nb before) {z i j : ℕ}
    (zc : z < nb) (im : i < m) (jn : j < n) :
    ∃ x, (batchCall nb m k n a_zs a_rs a_ks conj).EntryResult before X Y z i j x ∧
      load_as_complex true after
        (outArr (5 * ((nb * m * k : ℕ) : ℤ) + 5 * ((nb * k * n : ℕ) : ℤ)) (nb * m * n)).toRead
        (((z * m + i) * n + j : ℕ) : ℤ) = x := by
  set T := batchCall nb m k n a_zs a_rs a_ks conj with hT
  unfold batchLaunch at result
  simp only [Prog.mem_bind, Prog.mem_each] at result
  obtain ⟨writes, hw, hr⟩ := result
  have tc := fun t : Fin gx × Fin gy × Fin nb =>
    (tile_product.contract M T form (z := t.2.2) (count := nb) t.2.2.isLt depth factors (hw t)).1
  choose ball hwr hres _ using tc
  have apart : T.out.Apart T.cx ((nb * m * n : ℕ) : ℤ) := apart_outArr _ _ _
  have owns : T.Owns f (i / f.rows) (j / f.cols) i j := ⟨im, jn, rfl, rfl⟩
  set t₀ : Fin gx × Fin gy × Fin nb := (⟨i / f.rows, gridx i im⟩, ⟨j / f.cols, gridy j jn⟩, ⟨z, zc⟩) with ht₀
  refine ⟨ball t₀ i j, hres t₀ i j owns, ?_⟩
  have written : ∀ w ∈ storeAs T.cx T.out (T.place z i j) (ball t₀ i j), after w.1 = w.2 := by
    refine run_stores apart (fun (t : Fin gx × Fin gy × Fin nb) p b => ∃ i j, T.Owns f t.1 t.2.1 i j ∧
      p = T.place t.2.2 i j ∧ b = ball t i j) (fun t w => ?_) (fun t p b h => ?_) (fun t t' p b b' h h' => ?_) hr
      (t := t₀) ⟨i, j, owns, rfl, rfl⟩
    · rw [hwr t w]
      constructor
      · rintro ⟨i, j, o, mw⟩
        exact ⟨_, _, ⟨i, j, o, rfl, rfl⟩, mw⟩
      · rintro ⟨p, b, ⟨i, j, o, rfl, rfl⟩, mw⟩
        exact ⟨i, j, o, mw⟩
    · obtain ⟨i', j', o, rfl, -⟩ := h
      exact T.place_range (count := nb) t.2.2.isLt o.1 o.2.1
    · obtain ⟨i1, j1, o1, rfl, rfl⟩ := h
      obtain ⟨i2, j2, o2, e, rfl⟩ := h'
      obtain ⟨ez, rfl, rfl⟩ := T.place_inj o1.1 o1.2.1 o2.1 o2.2.1 e
      have : t = t' := Prod.ext (Fin.ext (o1.2.2.1.symm.trans o2.2.2.1))
        (Prod.ext (Fin.ext (o1.2.2.2.symm.trans o2.2.2.2)) (Fin.ext ez))
      rw [this]
  exact load_written written

/-- **`short_product_batch`.** `A z` is the left factor `z` as the kernel reads it, at the places `α z i s`; with `conj`
it is conjugated entry by entry. Without any further assumption (the mark only says that the call is to be used): each
result encloses the product, and a finite radius of entry `(i, j)` shows finite high words and radii of row `i` of the
left factor and of column `j` of the right one. -/
theorem short_product_batch.contract (M : ArithModel) {nb m k n : ℕ} (A : Fin nb → BallMat .complex m k)
    (B : Fin nb → BallMat .complex k n) (a b : ℕ → ComplexBall) (a_zs a_rs a_ks : ℤ) (conj : Bool) (normal : Prop)
    (α : Fin nb → Fin m → Fin k → ℕ) (αlt : ∀ z i s, α z i s < nb * m * k)
    (αeq : ∀ (z : Fin nb) (i : Fin m) (s : Fin k), (α z i s : ℤ) = z.1 * a_zs + i.1 * a_rs + s.1 * a_ks)
    (αval : ∀ z i s, a (α z i s) = A z i s) (bval : ∀ z s j, b ((z.1 * k + s.1) * n + j.1) = B z s j)
    {out : (Fin nb → BallMat .complex m n) × Bool}
    (h : out ∈ short_product_batch M nb m k n a b a_zs a_rs a_ks conj normal)
    (X : Fin nb → Matrix (Fin m) (Fin k) ℂ) (Y : Fin nb → Matrix (Fin k) (Fin n) ℂ) 
    (hX : ∀ z, EnclosesLowMat (A z) (X z)) (hY : ∀ z, EnclosesLowMat (B z) (Y z)) (z : Fin nb) :
    EnclosesMat (out.1 z) ((Matrix.of fun i s => if conj then star (X z i s) else X z i s) * Y z) ∧
      ∀ i j, (out.1 z i j).rad.IsFin → (∀ s, (A z i s).hi.IsFin ∧ (A z i s).rad.IsFin) ∧
        ∀ s, (B z s j).hi.IsFin ∧ (B z s j).rad.IsFin := by
  unfold short_product_batch at h
  simp only [Prog.mem_bind, Prog.mem_require, Prog.mem_any, Prog.mem_pure] at h
  obtain ⟨-, ⟨depth, -⟩, after, hafter, mark, -, rfl⟩ := h
  set before := twoBlocks true true a b (nb * m * k) (nb * k * n) with hbefore
  have left := twoBlocks_left true true a b (nb * m * k) (nb * k * n)
  have right := twoBlocks_right true true a b (nb * m * k) (nb * k * n)
  rw [← hbefore] at left right
  set T := batchCall nb m k n a_zs a_rs a_ks conj with hT
  have bat : ∀ (w : Fin nb) (s : Fin k) (j : Fin n), (w.1 * k + s.1) * n + j.1 < nb * k * n := fun w s j =>
    place_lt j.2 (place_lt s.2 w.2)
  have ea : ∀ (w : Fin nb) (i : Fin m) (s : Fin k), T.a_row w i + (s.1 : ℤ) * T.a_ks = (α w i s : ℤ) := by
    intro w i s
    rw [αeq]
    rfl
  have eb : ∀ (w : Fin nb) (s : Fin k) (j : Fin n),
      T.b_col w j + (s.1 : ℤ) * T.b_ks = (((w.1 * k + s.1) * n + j.1 : ℕ) : ℤ) := by
    intro w s j
    show ((w.1 : ℤ) * ((k * n : ℕ) : ℤ) + (j.1 : ℤ) * 1) + (s.1 : ℤ) * (n : ℤ) = _
    push_cast; ring
  have la : ∀ (w : Fin nb) (i : Fin m) (s : Fin k),
      load_as_complex true before (inArr 0 (nb * m * k)) (α w i s : ℤ) = a (α w i s) := fun w i s =>
    load_block (k := .complex) (mem := before) left (αlt w i s) (a := a (α w i s)) rfl
  have lb : ∀ (w : Fin nb) (s : Fin k) (j : Fin n),
      load_as_complex true before (inArr (5 * ((nb * m * k : ℕ) : ℤ)) (nb * k * n))
        (((w.1 * k + s.1) * n + j.1 : ℕ) : ℤ) = B w s j := fun w s j =>
    load_block (k := .complex) (mem := before) right (bat w s j) (a := B w s j) (bval w s j)
  set Xf : ℕ → ℕ → ℕ → ℂ := fun w i s =>
    if h : w < nb ∧ i < m ∧ s < k then X ⟨w, h.1⟩ ⟨i, h.2.1⟩ ⟨s, h.2.2⟩ else 0 with hXf
  set Yf : ℕ → ℕ → ℕ → ℂ := fun w s j =>
    if h : w < nb ∧ s < k ∧ j < n then Y ⟨w, h.1⟩ ⟨s, h.2.1⟩ ⟨j, h.2.2⟩ else 0 with hYf
  have factors : T.Factors nb before Xf Yf := by
    refine ⟨fun w hw i (hi : i < m) s (hs : s < k) => ?_, fun w hw j (hj : j < n) s (hs : s < k) => ?_⟩
    · have e : Xf w i s = X ⟨w, hw⟩ ⟨i, hi⟩ ⟨s, hs⟩ := by
        simp only [hXf, dif_pos (show w < nb ∧ i < m ∧ s < k from ⟨hw, hi, hs⟩)]
      rw [e, show T.a_row w i + (s : ℤ) * T.a_ks = (α ⟨w, hw⟩ ⟨i, hi⟩ ⟨s, hs⟩ : ℤ) from ea ⟨w, hw⟩ ⟨i, hi⟩ ⟨s, hs⟩]
      refine ⟨?_, fun h => by cases h⟩
      show EnclosesLow (load_as_complex true before (inArr 0 (nb * m * k)) _) _
      rw [la, αval]
      exact hX _ _ _
    · have e : Yf w s j = Y ⟨w, hw⟩ ⟨s, hs⟩ ⟨j, hj⟩ := by
        simp only [hYf, dif_pos (show w < nb ∧ s < k ∧ j < n from ⟨hw, hs, hj⟩)]
      rw [e, show T.b_col w j + (s : ℤ) * T.b_ks = (((w * k + s) * n + j : ℕ) : ℤ) from eb ⟨w, hw⟩ ⟨s, hs⟩ ⟨j, hj⟩]
      refine ⟨?_, fun h => by cases h⟩
      show EnclosesLow (load_as_complex true before (inArr (5 * ((nb * m * k : ℕ) : ℤ)) (nb * k * n)) _) _
      rw [lb ⟨w, hw⟩ ⟨s, hs⟩ ⟨j, hj⟩]
      exact hY _ _ _
  have one : ∀ (i : Fin m) (j : Fin n), ∃ x, T.EntryResult before Xf Yf z i j x ∧
      load_as_complex true after
        (outArr (5 * ((nb * m * k : ℕ) : ℤ) + 5 * ((nb * k * n : ℕ) : ℤ)) (nb * m * n)).toRead
        (((z.1 * m + i.1) * n + j.1 : ℕ) : ℤ) = x := by
    intro i j
    unfold batchKernels at hafter
    simp only [Prog.mem_bind, Prog.mem_require] at hafter
    obtain ⟨-, -, hl⟩ := hafter
    have e1 : T.nrow = m := rfl
    have e2 : T.ncol = n := rfl
    have im := i.2
    have jn := j.2
    split_ifs at hl
    · refine batchLaunch_stores M (Or.inl rfl) (fun i' hi' => ?_) (fun j' hj' => ?_) depth factors hl z.2 i.2 j.2
      · have r : whole_form.rows = 16 := rfl
        rw [r, e1]; omega
      · have c : whole_form.cols = 64 := rfl
        rw [c, e2]; omega
    · refine batchLaunch_stores M (Or.inr rfl) (fun i' hi' => ?_) (fun j' hj' => ?_) depth factors hl z.2 i.2 j.2
      · have r : split_form.rows = 2 := rfl
        rw [r, e1]; omega
      · have c : split_form.cols = 32 := rfl
        rw [c, e2]; omega
  have main : ∀ (i : Fin m) (j : Fin n),
      EnclosesC (load_as_complex true after
          (outArr (5 * ((nb * m * k : ℕ) : ℤ) + 5 * ((nb * k * n : ℕ) : ℤ)) (nb * m * n)).toRead
          (((z.1 * m + i.1) * n + j.1 : ℕ) : ℤ))
        (((Matrix.of fun i s => if conj then star (X z i s) else X z i s) * Y z) i j) ∧
      ((load_as_complex true after
          (outArr (5 * ((nb * m * k : ℕ) : ℤ) + 5 * ((nb * k * n : ℕ) : ℤ)) (nb * m * n)).toRead
          (((z.1 * m + i.1) * n + j.1 : ℕ) : ℤ)).rad.IsFin →
        (∀ s, (A z i s).hi.IsFin ∧ (A z i s).rad.IsFin) ∧ ∀ s, (B z s j).hi.IsFin ∧ (B z s j).rad.IsFin) := by
    intro i j
    obtain ⟨x, res, st⟩ := one i j
    rw [st]
    have entry : (∑ s ∈ Finset.Ico 0 T.depth, exact_term T (fun s => Xf z i s) (fun s => Yf z s j) s) =
        ((Matrix.of fun i s => if conj then star (X z i s) else X z i s) * Y z) i j := by
      rw [Matrix.mul_apply, ← Finset.range_eq_Ico]
      have d : T.depth = k := rfl
      rw [d, ← Fin.sum_univ_eq_sum_range
        (fun s => exact_term T (fun s => Xf z i s) (fun s => Yf z s j) s)]
      refine Finset.sum_congr rfl fun s _ => ?_
      have ex : Xf z i s = X z i s := by
        rw [hXf]
        simp only [dif_pos (show z.1 < nb ∧ i.1 < m ∧ s.1 < k from ⟨z.2, i.2, s.2⟩), Fin.eta]
      have ey : Yf z s j = Y z s j := by
        rw [hYf]
        simp only [dif_pos (show z.1 < nb ∧ s.1 < k ∧ j.1 < n from ⟨z.2, s.2, j.2⟩), Fin.eta]
      show (if T.ca && T.conj_a then starRingEnd ℂ (Xf z i s) else Xf z i s) * Yf z s j = _
      rw [ex, ey, Matrix.of_apply]
      rfl
    refine ⟨entry ▸ res.encloses, fun fr => ⟨fun s => ?_, fun s => ?_⟩⟩
    · have f := (res.factors fr s.1 (Finset.mem_Ico.2 ⟨Nat.zero_le _, s.2⟩)).1
      have e : loadA T before (T.a_row z i) s = A z i s := by
        rw [loadA, ea]
        exact (la z i s).trans (αval z i s)
      rw [e] at f
      exact fin_of_toC (k := .complex) _ f.1 f.2.2.1 f.2.2.2.2
    · have f := (res.factors fr s.1 (Finset.mem_Ico.2 ⟨Nat.zero_le _, s.2⟩)).2
      have e : loadB T before (T.b_col z j) s = B z s j := by
        rw [loadB, eb]
        exact lb z s j
      rw [e] at f
      exact fin_of_toC (k := .complex) _ f.1 f.2.2.1 f.2.2.2.2
  exact ⟨fun i j => (main i j).1, fun i j => (main i j).2⟩

/-! ### The two calls of the callers: factors stored row-major, with and without `adjoint` -/

/-- The left or right factors of a batch in memory: matrix `z` begins at `z m k`, row-major. -/
noncomputable def flat3 {nb m k : ℕ} (A : Fin nb → BallMat .complex m k) (t : ℕ) : ComplexBall :=
  if h : t / (m * k) < nb then flat (k := .complex) (A ⟨t / (m * k), h⟩) (t % (m * k))
  else ⟨float64Zero, float64Zero, float64Zero, float64Zero, float64Zero⟩

theorem flat3_at {nb m k : ℕ} (A : Fin nb → BallMat .complex m k) (z : Fin nb) (i : Fin m) (s : Fin k) :
    flat3 A (z.1 * (m * k) + (i.1 * k + s.1)) = A z i s := by
  have l : i.1 * k + s.1 < m * k := place_lt s.2 i.2
  have pos : 0 < m * k := lt_of_le_of_lt (Nat.zero_le _) l
  have d : (z.1 * (m * k) + (i.1 * k + s.1)) / (m * k) = z.1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ pos, Nat.div_eq_of_lt l, Nat.zero_add]
  have r : (z.1 * (m * k) + (i.1 * k + s.1)) % (m * k) = i.1 * k + s.1 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt l]
  unfold flat3
  simp only [d, r, z.2, dif_pos]
  exact flat_at (k := .complex) (A z) i s

private theorem place3 {nb m k : ℕ} (z : Fin nb) (i : Fin m) (s : Fin k) :
    z.1 * (m * k) + (i.1 * k + s.1) < nb * m * k := by
  rw [Nat.mul_assoc]
  exact place_lt (place_lt s.2 i.2) z.2

/-- `short_product_batch(A, B)` for two batches of complex ball matrices. -/
noncomputable def batch_plain (M : ArithModel) {nb m k n : ℕ} (A : Fin nb → BallMat .complex m k)
    (B : Fin nb → BallMat .complex k n) : Prog ((Fin nb → BallMat .complex m n) × Bool) :=
  short_product_batch M nb m k n (flat3 A) (flat3 B) ((m * k : ℕ) : ℤ) k 1 false
    (∀ z, Normalised (A z) ∧ Normalised (B z))

/-- `short_product_batch(A, B, adjoint=True)`: the matrices of `A` are `k × m` and are read transposed and conjugated. -/
noncomputable def batch_adj (M : ArithModel) {nb m k n : ℕ} (A : Fin nb → BallMat .complex k m)
    (B : Fin nb → BallMat .complex k n) : Prog ((Fin nb → BallMat .complex m n) × Bool) :=
  short_product_batch M nb m k n (flat3 A) (flat3 B) ((k * m : ℕ) : ℤ) 1 m true
    (∀ z, Normalised (A z) ∧ Normalised (B z))

private theorem bval_flat3 {nb k n : ℕ} (B : Fin nb → BallMat .complex k n) (z : Fin nb) (s : Fin k) (j : Fin n) :
    flat3 B ((z.1 * k + s.1) * n + j.1) = B z s j := by
  rw [show (z.1 * k + s.1) * n + j.1 = z.1 * (k * n) + (s.1 * n + j.1) by ring]
  exact flat3_at B z s j

theorem batch_plain.contract (M : ArithModel) {nb m k n : ℕ} {A : Fin nb → BallMat .complex m k}
    {B : Fin nb → BallMat .complex k n} {out : (Fin nb → BallMat .complex m n) × Bool} (h : out ∈ batch_plain M A B)
    (X : Fin nb → Matrix (Fin m) (Fin k) ℂ) (Y : Fin nb → Matrix (Fin k) (Fin n) ℂ)
    (hX : ∀ z, EnclosesLowMat (A z) (X z)) (hY : ∀ z, EnclosesLowMat (B z) (Y z)) (z : Fin nb) :
    EnclosesMat (k := .complex) (out.1 z) (X z * Y z) ∧
      ∀ i j, (out.1 z i j).rad.IsFin → ∀ s, (A z i s).hi.IsFin ∧ (A z i s).rad.IsFin := by
  have c := short_product_batch.contract M A B (flat3 A) (flat3 B) _ _ _ _ _
    (fun z i s => z.1 * (m * k) + (i.1 * k + s.1)) place3 (fun z i s => by push_cast; ring)
    (flat3_at A) (bval_flat3 B) h X Y hX hY z
  have e : (Matrix.of fun i s => if false = true then star (X z i s) else X z i s) = X z := by
    ext i s; simp
  rw [e] at c
  exact ⟨c.1, fun i j f => (c.2 i j f).1⟩

theorem batch_adj.contract (M : ArithModel) {nb m k n : ℕ} {A : Fin nb → BallMat .complex k m}
    {B : Fin nb → BallMat .complex k n} {out : (Fin nb → BallMat .complex m n) × Bool} (h : out ∈ batch_adj M A B)
    (X : Fin nb → Matrix (Fin k) (Fin m) ℂ) (Y : Fin nb → Matrix (Fin k) (Fin n) ℂ)
    (hX : ∀ z, EnclosesLowMat (A z) (X z)) (hY : ∀ z, EnclosesLowMat (B z) (Y z)) (z : Fin nb) :
    EnclosesMat (k := .complex) (out.1 z) ((X z)ᴴ * Y z) := by
  have lt : ∀ (z : Fin nb) (i : Fin m) (s : Fin k), z.1 * (k * m) + (s.1 * m + i.1) < nb * m * k := by
    intro z i s
    rw [Nat.mul_right_comm]
    exact place3 z s i
  have c := short_product_batch.contract M (fun z => (fun i s => A z s i : BallMat .complex m k)) B (flat3 A)
    (flat3 B) _ _ _ _ _ (fun z i s => z.1 * (k * m) + (s.1 * m + i.1)) lt
    (fun z i s => by push_cast; ring) (fun z i s => flat3_at A z s i) (bval_flat3 B) h (fun z => (X z).transpose) Y
    (fun z i s => hX z s i) hY z
  have e : (Matrix.of fun i s => if true = true then star ((X z).transpose i s) else (X z).transpose i s)
      = (X z)ᴴ := by
    ext i s; simp [Matrix.conjTranspose_apply]
  rw [e] at c
  exact c.1

/-- A result with the mark off exists, under the tests of lines 1114-1115 and 1122. -/
theorem exists_short_product_batch (M : ArithModel) (nb m k n : ℕ) (a b : ℕ → ComplexBall) (a_zs a_rs a_ks : ℤ)
    (conj : Bool) (normal : Prop) (depth : k < 2 ^ 20) (count : nb < 65536) (cols : n ≤ 2097120) :
    ∃ P, (P, false) ∈ short_product_batch M nb m k n a b a_zs a_rs a_ks conj normal := by
  have grid : ∀ (T : TileCall) (f : Form) (gx gy : ℕ) (before : Memory),
      ∃ after, after ∈ batchLaunch M T f gx gy nb before := fun T f gx gy before =>
    Prog.exists_bind (Prog.exists_each fun _ => exists_tile_product _ _ _ _ _ _ _) fun _ _ => exists_run _ _
  have run : ∃ after, after ∈ batchKernels M (batchCall nb m k n a_zs a_rs a_ks conj) nb
      (twoBlocks true true a b (nb * m * k) (nb * k * n)) := by
    have e : (batchCall nb m k n a_zs a_rs a_ks conj).ncol = n := rfl
    unfold batchKernels
    refine Prog.exists_bind (Prog.exists_require (by rw [e]; omega)) fun _ _ => ?_
    split_ifs <;> exact grid _ _ _ _ _
  obtain ⟨after, ha⟩ := run
  exact ⟨_, (), ⟨depth, count⟩, after, ha, false, fun _ => rfl, rfl⟩

theorem batch_plain.exists_result (M : ArithModel) {nb m k n : ℕ} (A : Fin nb → BallMat .complex m k)
    (B : Fin nb → BallMat .complex k n) (depth : k < 2 ^ 20) (count : nb < 65536) (cols : n ≤ 2097120) :
    ∃ P, (P, false) ∈ batch_plain M A B :=
  exists_short_product_batch M nb m k n _ _ _ _ _ _ _ depth count cols

theorem batch_adj.exists_result (M : ArithModel) {nb m k n : ℕ} (A : Fin nb → BallMat .complex k m)
    (B : Fin nb → BallMat .complex k n) (depth : k < 2 ^ 20) (count : nb < 65536) (cols : n ≤ 2097120) :
    ∃ P, (P, false) ∈ batch_adj M A B :=
  exists_short_product_batch M nb m k n _ _ _ _ _ _ _ depth count cols

end arith.MatrixCalls

#print axioms arith.MatrixCalls.short_product_batch.contract
#print axioms arith.MatrixCalls.batch_plain.contract
#print axioms arith.MatrixCalls.batch_adj.contract
