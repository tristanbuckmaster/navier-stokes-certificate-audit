import Audit.arith.fma_products

/-!
# The matrix product keeps exact zeros

Page: `arith/fma_products.md`, "Computes": `w = 0`, then `w ← RN(x·y + w)`, then the sums of the pieces. Used by
`synthesis` (`adjoint_defect.md`) for a field and node whose modes are all 0.

The result is `product_zero`, a fact about `product` of `arith/fma_products.py`. It and its lemmas belong to
`arith/fma_products.lean`; they stand here because that file is not edited now. `group_zero` and `batched_product_zero`
set up the call of the kernel in the same way as `group_result` and `batched_product.contract` there.

Signs of zero: the model has only one number 0 (`Float64Val` in `Support/NSOrbit/Statements/ArithModel.lean`). So the
statements say "the number 0". That the card gives +0, also for a negative other factor, is not said in Lean; it is read
off by hand: the chain starts at +0, in rounding to nearest `(±0) + (+0) = +0`, and the sum of the pieces adds +0 to +0.
-/

open NSOrbit NSOrbit.KitFloat Common
open arith.fma_products
open arith.kernels.fma_product
open FmaLemmas
open arith.kernels.balls (Memory ApartRange)

namespace adjoint.ZerosStay

/-! ## One entry of the kernels -/

/-- Two finite numbers (real and imaginary part) of which one is 0. -/
private def ZeroPair (x y : ComplexF) : Prop :=
  x.IsFin ∧ y.IsFin ∧ (x = (float64Zero, float64Zero) ∨ y = (float64Zero, float64Zero))

private lemma zeroPair_zero : ZeroPair (float64Zero, float64Zero) (float64Zero, float64Zero) :=
  ⟨⟨isFin_float64Zero, isFin_float64Zero⟩, ⟨isFin_float64Zero, isFin_float64Zero⟩, Or.inl rfl⟩

/-- One fused step from 0 with a product that is exactly 0. -/
private lemma fma_zero (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) (h : a.val * b.val = 0) :
    M.fma_rn a b float64Zero = float64Zero := by
  rw [fma_rn_finite M ha hb isFin_float64Zero, h, val_float64Zero, add_zero]
  exact roundRNVal_eq_self M isFloat64_zero

private lemma factors_zero {x y : ComplexF} (h : ZeroPair x y) (cplx : Bool) (part j : ℕ) :
    (factors cplx part j x y).1.IsFin ∧ (factors cplx part j x y).2.IsFin ∧
      (factors cplx part j x y).1.val * (factors cplx part j x y).2.val = 0 := by
  obtain ⟨⟨x1, x2⟩, ⟨y1, y2⟩, h⟩ := h
  have z : (x.1.val = 0 ∧ x.2.val = 0) ∨ (y.1.val = 0 ∧ y.2.val = 0) := by
    rcases h with h | h
    · exact Or.inl (by rw [h]; exact ⟨val_float64Zero, val_float64Zero⟩)
    · exact Or.inr (by rw [h]; exact ⟨val_float64Zero, val_float64Zero⟩)
  unfold factors
  split_ifs <;> rcases z with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, x1, x2, y1, y2, isFin_neg_iff, val_neg]

/-- The chain of one piece, filled with its zeros, is 0. -/
private lemma piece_value_zero (M : ArithModel) (C : ChainCall) (cplx : Bool) (before : Memory) (p b m j part : ℕ)
    (zero : ∀ k < C.inner, ZeroPair (C.xs cplx before b m k) (C.ys cplx before b j k)) :
    C.piece_value M cplx before p b m j part = float64Zero := by
  have step : ∀ i, M.fma_rn (C.piece_factors cplx before p b m j part i).1
      (C.piece_factors cplx before p b m j part i).2 float64Zero = float64Zero := by
    intro i
    have pair : ∃ x y s, ZeroPair x y ∧ C.piece_factors cplx before p b m j part i = factors cplx part s x y := by
      unfold ChainCall.piece_factors
      dsimp only
      split_ifs with h
      · exact ⟨_, _, _, zero _ (lt_of_lt_of_le h (min_le_right _ _)), rfl⟩
      · exact ⟨_, _, _, zeroPair_zero, rfl⟩
    obtain ⟨x, y, s, h, e⟩ := pair
    rw [e]
    obtain ⟨f1, f2, f0⟩ := factors_zero h cplx part s
    exact fma_zero M f1 f2 f0
  have all : ∀ n, fma_chain M (C.piece_factors cplx before p b m j part) n = float64Zero := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [fma_chain_succ, ih, step]
  exact all _

private lemma add_chain_zero (M : ArithModel) {w : ℕ → Float64Val} {n : ℕ} (hn : 1 ≤ n)
    (zero : ∀ p < n, w p = float64Zero) : add_chain M w n = float64Zero := by
  induction n, hn using Nat.le_induction with
  | base => simpa [add_chain] using zero 0 (by omega)
  | succ n hn ih =>
    rw [add_chain_succ M w hn, ih fun p hp => zero p (by omega), zero n (by omega), add_rn_zero_zero M]

/-- `sum_of_pieces`: if all pieces of the place `i` are 0, the number at `i` is 0. -/
private lemma sum_of_pieces_zero (M : ArithModel) {P out : ℤ} {len pieces blocks : ℕ} {before after : Memory}
    (result : after ∈ sum_of_pieces M P out len pieces blocks before) (pieces_pos : 1 ≤ pieces)
    (blocks_pos : 1 ≤ blocks) (apart : ApartRange P ((pieces * len : ℕ) : ℤ) out len) {i : ℕ} (hi : i < len)
    (zero : ∀ p < pieces, before (P + ((p * len + i : ℕ) : ℤ)) = float64Zero) :
    after (out + (i : ℤ)) = float64Zero := by
  rw [sum_of_pieces_def] at result
  obtain ⟨found, reads, writes⟩ := result
  have g0 : 0 < blocks * 256 := by omega
  have count : ∀ t n, n < (len - t + blocks * 256 - 1) / (blocks * 256) ↔ t + n * (blocks * 256) < len := by
    intro t n
    rw [← Nat.succ_le_iff, Nat.le_div_iff_mul_le g0, Nat.succ_mul]
    omega
  -- what a thread writes
  have form : ∀ (t : ℕ) (mem : Memory), ∀ y ∈ sum_thread M P out len pieces blocks t mem,
      ∃ k < len, y = (out + (k : ℤ), sum_value M mem P len pieces k) := by
    intro t mem y hy
    unfold sum_thread at hy
    dsimp only at hy
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hy
    exact ⟨_, (count _ n).1 (List.mem_range.1 hn), rfl⟩
  -- every thread finds the old numbers of the pieces
  have value : ∀ t : Fin blocks × Fin 256, sum_value M (found t) P len pieces i = float64Zero := by
    intro t
    refine add_chain_zero M pieces_pos fun p hp => ?_
    rcases reads t (P + ((p * len + i : ℕ) : ℤ)) with h | ⟨s, -, h⟩
    · rw [h]; exact zero p hp
    · obtain ⟨k, hk, e⟩ := form _ _ _ h
      have h1 : p * len + i < pieces * len := by
        calc p * len + i < p * len + len := by omega
          _ = (p + 1) * len := by ring
          _ ≤ pieces * len := Nat.mul_le_mul_right _ hp
      have e1 := (Prod.mk.inj e).1
      unfold ApartRange at apart
      generalize p * len + i = x at h1 e1
      generalize pieces * len = y at h1 apart
      omega
  rcases writes (out + (i : ℤ)) with ⟨t, ht⟩ | ⟨-, none⟩
  · obtain ⟨k, -, e⟩ := form _ _ _ ht
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have : i = k := by omega
    rw [e2, ← this]; exact value t
  · exfalso
    have r_lt := Nat.mod_lt i g0
    obtain ⟨t, ht⟩ : ∃ t : Fin blocks × Fin 256, t.1.val * 256 + t.2.val = i % (blocks * 256) := by
      generalize i % (blocks * 256) = r at r_lt ⊢
      exact ⟨(⟨r / 256, by omega⟩, ⟨r % 256, by omega⟩), by dsimp only; omega⟩
    refine none t (sum_value M (found t) P len pieces i) ?_
    unfold sum_thread
    dsimp only
    refine List.mem_map.2 ⟨i / (blocks * 256), List.mem_range.2 ?_, ?_⟩
    · rw [count, ht, Nat.mod_add_div']; exact hi
    · rw [ht, Nat.mod_add_div']

/-- `fma_product`: under the conditions of `fma_product.contract`, an entry all of whose terms have a factor 0 is 0 in
`out`. -/
private lemma fma_product_zero (M : ArithModel) (lastError : List Bool → Prog ℤ) (F : FmaCall) {before after : Memory}
    {status : ℤ} (result : (status, after) ∈ fma_product M lastError F before)
    (sizes : 1 ≤ F.batch ∧ 1 ≤ F.rows ∧ 1 ≤ F.cols ∧ 1 ≤ F.inner)
    (split : 1 ≤ F.pieces ∧ 1 ≤ F.piece_len ∧ (F.pieces - 1) * F.piece_len < F.inner ∧
      F.inner ≤ F.pieces * F.piece_len)
    (grid : F.squares F.S < 2 ^ 31 ∧ F.batch * F.pieces ≤ 65535)
    (one_piece : F.pieces = 1 → F.Z = F.out)
    (two_arrays : 1 < F.pieces → ApartRange F.Z ((F.pieces * F.len : ℕ) : ℤ) F.out F.len)
    (inputs : F.Avoid F.is_complex F.Z ((F.pieces * F.len : ℕ) : ℤ) ∧ F.Avoid F.is_complex F.out F.len)
    (short : ((F.piece_len : ℝ) + F.pieces) * (2 * u) ≤ 1 / 4)
    (last_reported : ∀ l r, r ∈ lastError (l ++ [false]) → r ≠ 0)
    (kept : ∀ r, r ∈ lastError [false, true] → r ≠ 0)
    (accepted : status = 0) {b m j part : ℕ} (hb : b < F.batch) (hm : m < F.rows) (hj : j < F.cols)
    (hpart : part < width F.is_complex)
    (zero : ∀ k < F.inner, ZeroPair (F.xs F.is_complex before b m k) (F.ys F.is_complex before b j k)) :
    after (F.out + width F.is_complex * (((b * F.rows + m) * F.cols + j : ℕ) : ℤ) + part) = float64Zero := by
  obtain ⟨-, -, -, first, chain, sums, one⟩ := fma_product.contract M lastError F result sizes split grid one_piece
    two_arrays inputs short last_reported kept accepted
  have form : F.S = 4 ∨ F.S = 8 ∧ F.is_complex = false := by
    unfold FmaCall.S
    cases F.is_complex
    · simp only [Bool.false_eq_true, if_false, and_true]
      split_ifs <;> simp
    · exact Or.inl rfl
  have room : F.Avoid F.is_complex F.Z (width F.is_complex * (F.pieces * F.batch * F.rows * F.cols)) := by
    have e : ((width F.is_complex : ℕ) : ℤ) * (F.pieces * F.batch * F.rows * F.cols) =
        ((F.pieces * F.len : ℕ) : ℤ) := by
      unfold FmaCall.len; push_cast; ring
    rw [e]; exact inputs.1
  have values := (piece_chain_memory M F.toChainCall chain form split.1 room).1
  have at_first : ∀ p < F.pieces, first (F.place F.is_complex p b m j part) = float64Zero := fun p hp => by
    rw [values p hp b hb m hm j hj part hpart]
    exact piece_value_zero M _ _ _ _ _ _ _ _ zero
  obtain ⟨i, hi⟩ : ∃ i, i = width F.is_complex * ((b * F.rows + m) * F.cols + j) + part := ⟨_, rfl⟩
  have i_lt : i < F.len := by
    have h1 : (b * F.rows + m) * F.cols + j < F.batch * F.rows * F.cols := by
      have h2 : b * F.rows + m < F.batch * F.rows := by
        calc b * F.rows + m < b * F.rows + F.rows := by omega
          _ = (b + 1) * F.rows := by ring
          _ ≤ F.batch * F.rows := Nat.mul_le_mul_right _ hb
      calc (b * F.rows + m) * F.cols + j < (b * F.rows + m) * F.cols + F.cols := by omega
        _ = (b * F.rows + m + 1) * F.cols := by ring
        _ ≤ F.batch * F.rows * F.cols := Nat.mul_le_mul_right _ h2
    calc i < width F.is_complex * ((b * F.rows + m) * F.cols + j + 1) := by rw [hi, Nat.mul_succ]; omega
      _ ≤ width F.is_complex * (F.batch * F.rows * F.cols) := Nat.mul_le_mul_left _ h1
      _ = F.len := by unfold FmaCall.len; ring
  have at_out : F.out + width F.is_complex * (((b * F.rows + m) * F.cols + j : ℕ) : ℤ) + part = F.out + (i : ℤ) := by
    rw [hi]; push_cast; ring
  have at_piece : ∀ p, F.place F.is_complex p b m j part = F.Z + ((p * F.len + i : ℕ) : ℤ) := by
    intro p; rw [hi]; unfold ChainCall.place FmaCall.len; push_cast; ring
  rw [at_out]
  by_cases hp : 1 < F.pieces
  · have len_pos : 0 < F.len := by omega
    refine sum_of_pieces_zero M (sums hp) split.1 (by omega) (two_arrays hp) i_lt fun p p_lt => ?_
    rw [← at_piece]; exact at_first p p_lt
  · have P1 : F.pieces = 1 := by omega
    have h := at_first 0 (by omega)
    rw [at_piece, Nat.zero_mul, Nat.zero_add, one_piece P1] at h
    rw [one P1]; exact h

/-! ## `batched_product` and `product` -/

/-- One group of `batched_product`: every entry with all terms 0 is 0 after its group, and stays 0. -/
private lemma group_zero (M0 : ArithModel) (lastError : List Bool → Prog ℤ) {k : Kind} {n rows inner cols sub P L g : ℕ}
    {lay : Layout} {a : Fin n → Arr k rows inner} {b : Fin n → Arr k inner cols} {mem mem' : Memory}
    (result : mem' ∈ group M0 lastError (is_complex_of k) sub n rows cols inner P L lay g mem)
    (clear : lay.InputsOutside (is_complex_of k) n rows inner cols lay.pz
      (width (is_complex_of k) * (n * rows * cols : ℕ)))
    (hold : lay.Holds mem a b) (inside : g * (65535 / P) < n)
    (rows_pos : 1 ≤ rows) (cols_pos : 1 ≤ cols) (inner_pos : 1 ≤ inner) (short : inner < 2 ^ 50)
    (sub_eq : sub = sub_of (is_complex_of k) rows cols)
    (tiles : ceil_div rows (16 * sub) * ceil_div cols (16 * sub) < 2 ^ 31)
    (P_pos : 1 ≤ P) (P_le : P ≤ 528) (L_pos : 1 ≤ L) (cover : (P - 1) * L < inner ∧ inner ≤ P * L)
    (LP : L + P - 1 ≤ inner)
    (last_reported : ∀ l r, r ∈ lastError (l ++ [false]) → r ≠ 0)
    (kept : ∀ r, r ∈ lastError [false, true] → r ≠ 0) :
    ∀ bi : Fin n, bi.val < (g + 1) * (65535 / P) → ∀ (m : Fin rows) (j : Fin cols),
      (∀ q, ZeroPair (as_complex (a bi m q)) (as_complex (b bi q j))) → ∀ part < width (is_complex_of k),
      (bi.val < g * (65535 / P) →
        mem (lay.pz + width (is_complex_of k) * (((bi.val * rows + m.val) * cols + j.val : ℕ) : ℤ) + part) =
          float64Zero) →
      mem' (lay.pz + width (is_complex_of k) * (((bi.val * rows + m.val) * cols + j.val : ℕ) : ℤ) + part) =
        float64Zero := by
  obtain ⟨cplx, hcplx⟩ : ∃ c, c = is_complex_of k := ⟨_, rfl⟩
  rw [← hcplx] at result clear sub_eq ⊢
  obtain ⟨step, hstep⟩ : ∃ s, s = 65535 / P := ⟨_, rfl⟩
  rw [← hstep] at inside ⊢
  have step_pos : 1 ≤ step := by
    rw [hstep]; exact (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  obtain ⟨c, hc⟩ : ∃ c, c = min (n - g * step) step := ⟨_, rfl⟩
  have c_pos : 1 ≤ c := by omega
  have bc : g * step + c ≤ n := by omega
  unfold group at result
  obtain ⟨pp, hpp, result⟩ := Prog.mem_bind.1 result
  obtain ⟨⟨status, m2⟩, call, result⟩ := Prog.mem_bind.1 result
  obtain ⟨_, req, result⟩ := Prog.mem_bind.1 result
  rw [Prog.mem_require] at req
  rw [Prog.mem_pure] at result
  rw [result]
  dsimp only at req call ⊢
  rw [← hstep] at hpp
  rw [← hc] at hpp
  have width_pos : 0 < width cplx := by unfold width; split_ifs <;> omega
  -- offsets in `out`
  obtain ⟨o, ho⟩ : ∃ o : ℤ, o = width cplx * (g * step * rows * cols : ℕ) := ⟨_, rfl⟩
  obtain ⟨len, hlen⟩ : ∃ l : ℤ, l = width cplx * (c * rows * cols : ℕ) := ⟨_, rfl⟩
  obtain ⟨tot, htot⟩ : ∃ t : ℤ, t = width cplx * (n * rows * cols : ℕ) := ⟨_, rfl⟩
  have olen : o + len ≤ tot := by
    have : width cplx * (g * step * rows * cols) + width cplx * (c * rows * cols) ≤ width cplx * (n * rows * cols) := by
      rw [← Nat.mul_add]
      refine Nat.mul_le_mul_left _ ?_
      have e : g * step * rows * cols + c * rows * cols = (g * step + c) * rows * cols := by ring
      rw [e]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ bc)
    rw [ho, hlen, htot]; exact_mod_cast this
  have o0 : 0 ≤ o := by rw [ho]; positivity
  -- the call
  obtain ⟨F, hF⟩ : ∃ F, F = group_call cplx sub n rows cols inner P L lay g pp := ⟨_, rfl⟩
  rw [← hF] at call
  have Fbatch : F.batch = c := by rw [hF, hc, hstep]; rfl
  have Frows : F.rows = rows := by rw [hF]; rfl
  have Fcols : F.cols = cols := by rw [hF]; rfl
  have Finner : F.inner = inner := by rw [hF]; rfl
  have FP : F.pieces = P := by rw [hF]; rfl
  have FL : F.piece_len = L := by rw [hF]; rfl
  have Fc : F.is_complex = cplx := by rw [hF]; rfl
  have FZ : F.Z = pp := by rw [hF]; rfl
  have Fout : F.out = lay.pz + o := by rw [hF, ho, hstep]; rfl
  have Flen : (F.len : ℤ) = len := by
    unfold FmaCall.len
    rw [Fbatch, Frows, Fcols, Fc, hlen]; push_cast; ring
  have FPlen : ((F.pieces * F.len : ℕ) : ℤ) = width cplx * (P * c * rows * cols : ℕ) := by
    unfold FmaCall.len
    rw [FP, Fbatch, Frows, Fcols, Fc]; push_cast; ring
  have FS : F.S = sub := by
    unfold FmaCall.S
    have : F.sub = (sub : ℤ) := by rw [hF]; rfl
    rw [Fc, this, sub_eq]
    unfold sub_of
    cases cplx
    · simp only [Bool.false_eq_true, if_false, true_and]
      split_ifs <;> omega
    · simp
  have FA : ∀ bi m q w : ℕ, F.A + width F.is_complex * (bi * F.a_batch + m * F.a_row + q * F.a_inner) + w =
      lay.address_a cplx (g * step + bi) m q w := by
    intro bi m q w
    have e1 : F.A = lay.pa + width cplx * ((g * step : ℕ) * lay.sa0) := by rw [hF, hstep]; rfl
    have e2 : F.a_batch = lay.sa0 := by rw [hF]; rfl
    have e3 : F.a_row = lay.sa1 := by rw [hF]; rfl
    have e4 : F.a_inner = lay.sa2 := by rw [hF]; rfl
    rw [e1, e2, e3, e4, Fc]; unfold Layout.address_a; push_cast; ring
  have FB : ∀ bi q j w : ℕ, F.B + width F.is_complex * (bi * F.b_batch + q * F.b_inner + j * F.b_col) + w =
      lay.address_b cplx (g * step + bi) q j w := by
    intro bi q j w
    have e1 : F.B = lay.pb + width cplx * ((g * step : ℕ) * lay.sb0) := by rw [hF, hstep]; rfl
    have e2 : F.b_batch = lay.sb0 := by rw [hF]; rfl
    have e3 : F.b_inner = lay.sb1 := by rw [hF]; rfl
    have e4 : F.b_col = lay.sb2 := by rw [hF]; rfl
    rw [e1, e2, e3, e4, Fc]; unfold Layout.address_b; push_cast; ring
  -- `partial`
  have pp_in : lay.InputsOutside cplx n rows inner cols pp (width cplx * (P * c * rows * cols : ℕ)) := by
    split_ifs at hpp with h1
    · exact hpp.1
    · rw [Prog.mem_pure] at hpp
      have P1 : P = 1 := by omega
      rw [hpp, ← ho, P1, Nat.one_mul, ← hlen]
      rw [← htot] at clear
      refine ⟨fun bi hb m hm q hq w hw h => clear.1 bi hb m hm q hq w hw ?_,
        fun bi hb q hq j hj w hw h => clear.2 bi hb q hq j hj w hw ?_⟩
      · unfold InRange at h ⊢; omega
      · unfold InRange at h ⊢; omega
  have pp_apart : 1 < P → ApartRange pp (width cplx * (P * c * rows * cols : ℕ)) lay.pz tot := by
    intro h1
    rw [if_pos h1] at hpp
    rw [htot]; exact hpp.2
  have pp_one : ¬ 1 < P → pp = lay.pz + o := by
    intro h1
    rw [if_neg h1, Prog.mem_pure] at hpp
    rw [hpp, ho]
  have out_in : lay.InputsOutside cplx n rows inner cols (lay.pz + o) len := by
    rw [← htot] at clear
    refine ⟨fun bi hb m hm q hq w hw h => clear.1 bi hb m hm q hq w hw ?_,
      fun bi hb q hq j hj w hw h => clear.2 bi hb q hq j hj w hw ?_⟩
    · unfold InRange at h ⊢; omega
    · unfold InRange at h ⊢; omega
  have avoid : ∀ p l, lay.InputsOutside cplx n rows inner cols p l → F.Avoid F.is_complex p l := by
    intro p l h
    refine ⟨fun bi hb m hm q hq w hw => ?_, fun bi hb q hq j hj w hw => ?_⟩
    · rw [FA]
      exact h.1 _ (by omega) m (by omega) q (by omega) w (Fc ▸ hw)
    · rw [FB]
      exact h.2 _ (by omega) q (by omega) j (by omega) w (Fc ▸ hw)
  -- the conditions of `fma_product.contract`
  have sizes : 1 ≤ F.batch ∧ 1 ≤ F.rows ∧ 1 ≤ F.cols ∧ 1 ≤ F.inner := ⟨by omega, by omega, by omega, by omega⟩
  have split : 1 ≤ F.pieces ∧ 1 ≤ F.piece_len ∧ (F.pieces - 1) * F.piece_len < F.inner ∧
      F.inner ≤ F.pieces * F.piece_len :=
    ⟨by omega, by omega, by rw [FP, FL, Finner]; exact cover.1, by rw [FP, FL, Finner]; exact cover.2⟩
  have grid : F.squares F.S < 2 ^ 31 ∧ F.batch * F.pieces ≤ 65535 := by
    refine ⟨?_, ?_⟩
    · rw [FS]
      unfold ChainCall.squares ChainCall.col_squares
      rw [Frows, Fcols]
      exact tiles
    · rw [Fbatch, FP]
      have h1 : c * P ≤ step * P := Nat.mul_le_mul_right _ (by omega)
      have h2 : step * P ≤ 65535 := hstep ▸ Nat.div_mul_le_self _ _
      omega
  have one_piece : F.pieces = 1 → F.Z = F.out := fun h => by rw [FZ, Fout]; exact pp_one (by omega)
  have two_arrays : 1 < F.pieces → ApartRange F.Z ((F.pieces * F.len : ℕ) : ℤ) F.out F.len := fun h => by
    have h1 : 1 < P := by omega
    rw [FZ, Fout, FPlen, Flen]
    have := pp_apart h1
    unfold ApartRange at this ⊢
    omega
  have inputs : F.Avoid F.is_complex F.Z ((F.pieces * F.len : ℕ) : ℤ) ∧ F.Avoid F.is_complex F.out F.len :=
    ⟨by rw [FZ, FPlen]; exact avoid _ _ pp_in, by rw [Fout, Flen]; exact avoid _ _ out_in⟩
  have length : ((F.piece_len : ℝ) + F.pieces) * (2 * u) ≤ 1 / 4 := by
    rw [FL, FP]
    have h1 : L + P ≤ 2 ^ 50 := by omega
    have h2 : (L : ℝ) + P ≤ 2 ^ 50 := by exact_mod_cast h1
    have h3 : (2 : ℝ) ^ 50 * (2 * u) = 1 / 4 := by unfold u; norm_num
    have h4 := mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ 2 * u by linarith [u_nonneg])
    linarith
  have frame := (fma_product.contract M0 lastError F call sizes split grid one_piece two_arrays inputs length
    last_reported kept req).2.1
  have frame' : ∀ x : ℤ, ¬ InRange pp (width cplx * (P * c * rows * cols : ℕ)) x → ¬ InRange (lay.pz + o) len x →
      m2 x = mem x := by
    intro x h1 h2
    exact frame x (by rwa [FZ, FPlen]) (by rwa [Fout, Flen])
  intro bi hbi m j zero part hpart old
  have m_lt := m.isLt
  have j_lt := j.isLt
  by_cases earlier : bi.val < g * step
  · have idx : width cplx * (((bi.val * rows + m.val) * cols + j.val : ℕ)) + part <
        width cplx * (g * step * rows * cols) := by
      have h1 : (bi.val * rows + m.val) * cols + j.val < g * step * rows * cols := by
        have h2 : bi.val * rows + m.val < g * step * rows := by
          calc bi.val * rows + m.val < bi.val * rows + rows := by omega
            _ = (bi.val + 1) * rows := by ring
            _ ≤ g * step * rows := Nat.mul_le_mul_right _ earlier
        calc (bi.val * rows + m.val) * cols + j.val < (bi.val * rows + m.val) * cols + cols := by omega
          _ = (bi.val * rows + m.val + 1) * cols := by ring
          _ ≤ g * step * rows * cols := Nat.mul_le_mul_right _ h2
      calc _ < width cplx * (((bi.val * rows + m.val) * cols + j.val) + 1) := by rw [Nat.mul_add_one]; omega
        _ ≤ _ := Nat.mul_le_mul_left _ h1
    obtain ⟨x, hx⟩ : ∃ x : ℤ, x = width cplx * (((bi.val * rows + m.val) * cols + j.val : ℕ) : ℤ) + part := ⟨_, rfl⟩
    have x_lt : x < o := by rw [hx, ho]; exact_mod_cast idx
    have x0 : 0 ≤ x := by rw [hx]; positivity
    have at_x : lay.pz + width cplx * (((bi.val * rows + m.val) * cols + j.val : ℕ) : ℤ) + part = lay.pz + x := by
      rw [hx]; ring
    have same : m2 (lay.pz + x) = mem (lay.pz + x) := by
      refine frame' _ (fun h => ?_) (fun h => ?_)
      · by_cases h1 : 1 < P
        · have := pp_apart h1
          unfold ApartRange at this
          unfold InRange at h
          omega
        · rw [pp_one h1] at h
          unfold InRange at h
          omega
      · unfold InRange at h
        omega
    have before := old earlier
    rw [at_x] at before ⊢
    rw [same]; exact before
  · obtain ⟨bi', hbi'⟩ : ∃ d, bi.val = g * step + d := ⟨bi.val - g * step, by omega⟩
    have bi'_lt : bi' < c := by
      have : (g + 1) * step = g * step + step := by ring
      have := bi.isLt
      omega
    have terms : ∀ q < F.inner, ZeroPair (F.xs F.is_complex mem bi' m q) (F.ys F.is_complex mem bi' j q) := by
      intro q hq
      have hq' : q < inner := by omega
      have eA : F.xs F.is_complex mem bi' m q = as_complex (a bi m ⟨q, hq'⟩) := by
        have e1 : F.A = lay.pa + width cplx * ((g * step : ℕ) * lay.sa0) := by rw [hF, hstep]; rfl
        have e2 : F.a_batch = lay.sa0 := by rw [hF]; rfl
        have e3 : F.a_row = lay.sa1 := by rw [hF]; rfl
        have e4 : F.a_inner = lay.sa2 := by rw [hF]; rfl
        have h := hold.1 bi m ⟨q, hq'⟩
        rw [← hcplx] at h
        unfold ChainCall.xs
        rw [Fc, e1, e2, e3, e4, entry_shift, ← h, hbi']
        congr 1
        push_cast; ring
      have eB : F.ys F.is_complex mem bi' j q = as_complex (b bi ⟨q, hq'⟩ j) := by
        have e1 : F.B = lay.pb + width cplx * ((g * step : ℕ) * lay.sb0) := by rw [hF, hstep]; rfl
        have e2 : F.b_batch = lay.sb0 := by rw [hF]; rfl
        have e3 : F.b_inner = lay.sb1 := by rw [hF]; rfl
        have e4 : F.b_col = lay.sb2 := by rw [hF]; rfl
        have h := hold.2 bi ⟨q, hq'⟩ j
        rw [← hcplx] at h
        unfold ChainCall.ys
        rw [Fc, e1, e2, e3, e4, entry_shift, ← h, hbi']
        congr 1
        push_cast; ring
      rw [eA, eB]; exact zero _
    have value := fma_product_zero M0 lastError F call sizes split grid one_piece two_arrays inputs length
      last_reported kept req (b := bi') (m := m.val) (j := j.val) (part := part) (by omega) (by omega) (by omega)
      (Fc ▸ hpart) terms
    have at_out : F.out + width F.is_complex * (((bi' * F.rows + m.val) * F.cols + j.val : ℕ) : ℤ) + part =
        lay.pz + width cplx * (((bi.val * rows + m.val) * cols + j.val : ℕ) : ℤ) + part := by
      rw [Fout, Frows, Fcols, Fc, ho, hbi']; push_cast; ring
    rwa [at_out] at value

/-- `batched_product`: an entry all of whose terms have two finite factors, one of them 0, is 0. -/
private lemma batched_product_zero (M0 : ArithModel) (lastError : List Bool → Prog ℤ) {k : Kind}
    {n rows inner cols : ℕ} {a : Fin n → Arr k rows inner} {b : Fin n → Arr k inner cols} {r : Out k n rows inner cols}
    (result : r ∈ batched_product M0 lastError a b) (short : inner < 2 ^ 50)
    (last_reported : ∀ l s, s ∈ lastError (l ++ [false]) → s ≠ 0)
    (kept : ∀ s, s ∈ lastError [false, true] → s ≠ 0) (bi : Fin n) (m : Fin rows) (j : Fin cols)
    (zero : ∀ q, ZeroPair (as_complex (a bi m q)) (as_complex (b bi q j))) : r.Z bi m j = zero_of k := by
  unfold batched_product at result
  split_ifs at result with none empty
  · have := bi.isLt
    have := m.isLt
    have := j.isLt
    exact absurd none (Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (by omega)) (by omega))
  · rw [Prog.mem_pure] at result
    subst result
    rfl
  obtain ⟨⟨sub, P, L⟩, split, result⟩ := Prog.mem_bind.1 result
  obtain ⟨lay, clear, result⟩ := Prog.mem_bind.1 result
  obtain ⟨mem0, hold0, result⟩ := Prog.mem_bind.1 result
  obtain ⟨mem, loop, result⟩ := Prog.mem_bind.1 result
  rw [Prog.mem_pure] at result
  subst result
  rw [Prog.mem_any] at clear hold0
  have n_pos : 1 ≤ n := Nat.pos_of_ne_zero fun h => none (by rw [h, Nat.zero_mul, Nat.zero_mul])
  have rows_pos : 1 ≤ rows := Nat.pos_of_ne_zero fun h => none (by rw [h, Nat.mul_zero, Nat.zero_mul])
  have cols_pos : 1 ≤ cols := Nat.pos_of_ne_zero fun h => none (by rw [h, Nat.mul_zero])
  have inner_pos : 1 ≤ inner := Nat.pos_of_ne_zero empty
  obtain ⟨sub_eq, tiles, form, cover, LP, -⟩ := split_of_inner.contract split inner_pos
  have P_pos : 1 ≤ P := by rcases form with h | h <;> omega
  have P_le : P ≤ 528 := by rcases form with h | h <;> omega
  have L_pos : 1 ≤ L := Nat.pos_of_ne_zero fun h => by
    rw [h, Nat.mul_zero] at cover
    omega
  have step_pos : 1 ≤ 65535 / P := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have inv := Prog.foldlM_inv (fun l mem => lay.Holds mem a b ∧ ∀ bi : Fin n, bi.val < l.length * (65535 / P) →
      ∀ (m : Fin rows) (j : Fin cols), (∀ q, ZeroPair (as_complex (a bi m q)) (as_complex (b bi q j))) →
      ∀ part < width (is_complex_of k),
        mem (lay.pz + width (is_complex_of k) * (((bi.val * rows + m.val) * cols + j.val : ℕ) : ℤ) + part) =
          float64Zero)
    (List.range ((n + 65535 / P - 1) / (65535 / P))) mem0 mem ?_ ⟨hold0, fun bi h => by simp at h⟩ loop
  swap
  · intro l₁ g l₂ m1 m2 hl h1 h2
    have hg : g = l₁.length := by
      have len := congrArg List.length hl
      simp only [List.length_range, List.length_append, List.length_cons] at len
      have h := congrArg (fun l => l[l₁.length]?) hl
      simp only [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero] at h
      rw [List.getElem?_range (by omega)] at h
      exact (Option.some.inj h).symm
    have inside : g * (65535 / P) < n := by
      have mem_g : g ∈ List.range ((n + 65535 / P - 1) / (65535 / P)) := by rw [hl]; simp
      have h := List.mem_range.1 mem_g
      rw [← Nat.succ_le_iff, Nat.le_div_iff_mul_le (by omega), Nat.succ_mul] at h
      omega
    have hold2 := (group_result M0 lastError h2 clear h1.1 inside rows_pos cols_pos inner_pos short sub_eq tiles P_pos
      P_le L_pos cover LP last_reported kept).1
    have done := group_zero M0 lastError h2 clear h1.1 inside rows_pos cols_pos inner_pos short sub_eq tiles P_pos
      P_le L_pos cover LP last_reported kept
    refine ⟨hold2, fun bi hbi m j zero part hpart => ?_⟩
    have e : (l₁ ++ [g]).length = g + 1 := by rw [List.length_append, List.length_singleton, hg]
    rw [e] at hbi
    exact done bi hbi m j zero part hpart fun h => h1.2 bi (hg ▸ h) m j zero part hpart
  have all : bi.val < (List.range ((n + 65535 / P - 1) / (65535 / P))).length * (65535 / P) := by
    rw [List.length_range]
    refine lt_of_lt_of_le bi.isLt ?_
    have h1 := Nat.div_add_mod' (n + 65535 / P - 1) (65535 / P)
    have h2 := Nat.mod_lt (n + 65535 / P - 1) (show 0 < 65535 / P by omega)
    omega
  have h := inv.2 bi all m j zero
  dsimp only
  refine of_memory_of_entry ?_
  cases k
  · have h0 := h 0 (by simp [width, is_complex_of])
    simp only [is_complex_of, width, Bool.false_eq_true, if_false, Nat.cast_one, one_mul, Nat.cast_zero,
      add_zero] at h0
    simp only [is_complex_of, entry, Bool.false_eq_true, if_false, h0]
    rfl
  · have h0 := h 0 (by simp [width, is_complex_of])
    have h1 := h 1 (by simp [width, is_complex_of])
    simp only [is_complex_of, width, if_true, Nat.cast_ofNat, Nat.cast_zero, add_zero, Nat.cast_one, add_assoc] at h0 h1
    simp only [is_complex_of, entry, if_true, h0, h1]
    rfl

/-- **`product`** keeps exact zeros. `a` is a matrix `M × K`, `b` a matrix `K × N`, both real or both complex;
`K < 2^50`; the two facts about `cudaGetLastError` of `product.contract`. If every term of the entry `(m, j)` has two
finite factors of which one is 0, then the entry of the result is 0. Nothing is asked about other rows or columns. -/
theorem product_zero (M0 : ArithModel) (lastError : List Bool → Prog ℤ) {k : Kind} {rows inner cols : ℕ}
    {a : Arr k rows inner} {b : Arr k inner cols} {r : Arr k rows cols} (result : r ∈ product M0 lastError a b)
    (short : inner < 2 ^ 50) (last_reported : ∀ l s, s ∈ lastError (l ++ [false]) → s ≠ 0)
    (kept : ∀ s, s ∈ lastError [false, true] → s ≠ 0) (m : Fin rows) (j : Fin cols)
    (zero : ∀ q, (as_complex (a m q)).IsFin ∧ (as_complex (b q j)).IsFin ∧ (a m q = zero_of k ∨ b q j = zero_of k)) :
    r m j = zero_of k := by
  unfold product at result
  obtain ⟨o, ho, result⟩ := Prog.mem_bind.1 result
  rw [Prog.mem_pure] at result
  subst result
  have of_zero : as_complex (zero_of k) = (float64Zero, float64Zero) := by cases k <;> rfl
  refine batched_product_zero M0 lastError ho short last_reported kept 0 m j fun q => ?_
  obtain ⟨fa, fb, h⟩ := zero q
  refine ⟨fa, fb, h.imp (fun h => ?_) (fun h => ?_)⟩
  · rw [h, of_zero]
  · rw [h, of_zero]

/-- The assumptions of `product_zero` can hold: the product of the `1 × 1` matrices 0 and 0 has a result. -/
example (M0 : ArithModel) (lastError : List Bool → Prog ℤ) (one : (0 : ℤ) ∈ lastError [true])
    (two : (0 : ℤ) ∈ lastError [true, true]) :
    let a : Arr .real 1 1 := fun _ _ => (float64Zero : Float64Val)
    (∃ r, r ∈ product M0 lastError a a) ∧
    ∀ q : Fin 1, (as_complex (a 0 q)).IsFin ∧ (as_complex (a q 0)).IsFin ∧ (a 0 q = zero_of .real ∨ a q 0 = zero_of .real) :=
  ⟨exists_product M0 one two _ _ (by decide),
    fun _ => ⟨⟨isFin_float64Zero, isFin_float64Zero⟩, ⟨isFin_float64Zero, isFin_float64Zero⟩, Or.inl rfl⟩⟩

end adjoint.ZerosStay

#print axioms adjoint.ZerosStay.product_zero
