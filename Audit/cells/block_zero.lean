import Audit.arith.front
import Audit.arith.balls
import Audit.arith.kernels.balls
import Audit.arith.kernels.front_kernels
import Audit.Common.Cells
import NSOrbit.Proofs.LapRnd147Aux1
import NSOrbit.Proofs.KitFloat
import NSOrbit.Proofs.OutsideV5WitnessMain
/-!
# `cells/block_zero.py`: the rounded sums of the real leaves and the congruence
Page: `block_zero.md`. `M` is the rounded arithmetic. A list of places is a function into the whole numbers; a number
that is not a place of the matrix (the program writes -1) means "no place". How arrays and lists lie in memory, and that
Python hands them to the kernels as written here, is glue, `Assumptions.md` N27.
-/

open NSOrbit NSOrbit.KitFloat Common
open arith.kernels.balls (Memory Writes run exists_run pair_sum pair_prod)

namespace cells.block_zero

/-! ## `scaled_sum`, lines 86-104 -/

open Classical in
/-- What the thread of one place leaves there: lines 98-103. `o, ol` the old target pair, `x, xl` the source pair. -/
noncomputable def scaled_pair (M : ArithModel) (scale o ol x xl : Float64Val) : Float64Val × Float64Val :=
  if x = float64Zero then (o, ol)
  else
    let pe := pair_prod M scale float64Zero x xl
    pair_sum M o ol pe.1 pe.2

open Classical in
/-- The writes of thread `k`. `tgt r s` and `src r s` are the offsets of lines 96 and 97. -/
noncomputable def scaled_sum_thread (M : ArithModel) (out_hi out_lo src_hi src_lo : ℤ) (tgt src : ℕ → ℕ → ℤ)
    (n_rows n_cols : ℕ) (scale : Float64Val) (m : Memory) (k : ℕ) : Writes :=
  if k < n_rows * n_cols then
    let t := tgt (k / n_cols) (k % n_cols)
    let f := src (k / n_cols) (k % n_cols)
    if m (src_hi + f) = float64Zero then []
    else
      let hl := scaled_pair M scale (m (out_hi + t)) (m (out_lo + t)) (m (src_hi + f)) (m (src_lo + f))
      [(out_hi + t, hl.1), (out_lo + t, hl.2)]
  else []

/-- The kernel on the grid of `add_scaled`: `(total + 255) / 256` blocks of 256 threads. -/
noncomputable def scaled_sum (M : ArithModel) (out_hi out_lo src_hi src_lo : ℤ) (tgt src : ℕ → ℕ → ℤ)
    (n_rows n_cols : ℕ) (scale : Float64Val) (before : Memory) : Prog Memory :=
  run (fun (t : Fin ((n_rows * n_cols + 255) / 256) × Fin 256) m =>
    scaled_sum_thread M out_hi out_lo src_hi src_lo tgt src n_rows n_cols scale m (t.1.val * 256 + t.2.val)) before

theorem scaled_sum.exists_result (M : ArithModel) (out_hi out_lo src_hi src_lo : ℤ) (tgt src : ℕ → ℕ → ℤ)
    (n_rows n_cols : ℕ) (scale : Float64Val) (before : Memory) :
    ∃ after, after ∈ scaled_sum M out_hi out_lo src_hi src_lo tgt src n_rows n_cols scale before :=
  exists_run _ _

lemma u_nn : (0 : ℝ) ≤ u := by unfold u; positivity

lemma u_small : u ≤ 1 / 1000000 := by unfold u; norm_num

/-- A finite double is determined by its value. -/
lemma eq_of_val {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) (h : a.val = b.val) : a = b := by
  cases a <;> cases b <;> simp_all [Float64Val.IsFin, Float64Val.val]

lemma zero_fin : float64Zero.IsFin := trivial

lemma zero_val : float64Zero.val = 0 := rfl

/-- The product with the scale 1 or -1 is exact. -/
lemma unit_prod (M : ArithModel) {scale x xl p e : Float64Val} (sfin : scale.IsFin)
    (sval : scale.val = 1 ∨ scale.val = -1) (xfin : x.IsFin) (lfin : xl.IsFin)
    (out : pair_prod M scale float64Zero x xl = (p, e)) :
    p.IsFin ∧ e.IsFin ∧ p.val = scale.val * x.val ∧ e.val = scale.val * xl.val := by
  have hF : IsFloat64 scale.val := by
    cases scale with
    | finite v h => exact h
    | posInf => exact sfin.elim
    | negInf => exact sfin.elim
    | nan => exact sfin.elim
  have e1 : scale = NSOrbit.Rnd2aDefs.f64 scale.val := by
    have : NSOrbit.Rnd2aDefs.f64 scale.val = Float64Val.finite scale.val hF := dif_pos hF
    rw [this]
    exact eq_of_val sfin trivial rfl
  have := NSOrbit.LapRnd147Aux1.pairProd_unit M scale.val sval x xl xfin lfin
  rw [← e1, ← arith.kernels.balls.pair_prod_eq_old, out] at this
  exact this

/-- The product with the scale 1 or -1 comes from finite numbers if it is finite. -/
lemma prod_args (M : ArithModel) {scale x xl p e : Float64Val} (out : pair_prod M scale float64Zero x xl = (p, e))
    (ef : e.IsFin) : x.IsFin ∧ xl.IsFin := by
  rw [arith.kernels.balls.pair_prod_def] at out
  simp only [Prod.mk.injEq] at out
  obtain ⟨-, rfl⟩ := out
  have h1 := fma_rn_isFin_args M ef
  have h2 := fma_rn_isFin_args M h1.2.2
  have h3 := fma_rn_isFin_args M h2.2.2
  exact ⟨h3.2.1, h1.2.1⟩

/-- A finite double has an exact value that rounding does not change. -/
lemma rn_self (M : ArithModel) {a : Float64Val} (ha : a.IsFin) : M.rn a.val = a.val := by
  cases a with
  | finite v h => exact rn_of_unbounded M h.1
  | posInf => exact ha.elim
  | negInf => exact ha.elim
  | nan => exact ha.elim

/-- A finite rounded sum is the rounding of the exact sum of finite numbers. -/
lemma add_val (M : ArithModel) {a b : Float64Val} (f : (M.add_rn a b).IsFin) :
    a.IsFin ∧ b.IsFin ∧ (M.add_rn a b).val = M.rn (a.val + b.val) := by
  obtain ⟨ha, hb⟩ := add_rn_isFin_args M f
  refine ⟨ha, hb, ?_⟩
  rw [add_rn_finite M ha hb] at f ⊢
  exact roundRNVal_val M f

/-- A pair added to the pair (0, 0) is not changed. -/
lemma sum_from_zero (M : ArithModel) {p e h l : Float64Val} (out : pair_sum M float64Zero float64Zero p e = (h, l))
    (hfin : h.IsFin) (lfin : l.IsFin) : h.val + l.val = p.val + e.val := by
  rw [arith.kernels.balls.pair_sum_def] at out
  obtain ⟨s1, e1, he1⟩ : ∃ s e', arith.kernels.exact_arith.sum_exact M float64Zero p = (s, e') := ⟨_, _, rfl⟩
  simp only [he1] at out
  have c2 := arith.kernels.exact_arith.sum_exact.contract M out
  have h2 := c2.2.2.1 lfin
  have h2' := c2.2.1 hfin
  obtain ⟨e1f, vf, v3⟩ := add_val M h2'.2.1
  obtain ⟨-, ef, v2⟩ := add_val M vf
  have c1 := arith.kernels.exact_arith.sum_exact.contract M he1
  have r1 := c1.2.2.1 e1f
  have r1' := c1.2.1 r1.1
  have pfin := r1'.2.1
  have s1v : s1.val = p.val := by
    rw [r1'.2.2, zero_val, zero_add, rn_self M pfin]
  have e1v : e1.val = 0 := by linarith [r1.2.1, zero_val]
  rw [zero_val, zero_add, rn_self M ef] at v2
  rw [e1v, zero_add, v2, rn_self M ef] at v3
  rw [h2.2.1, s1v, v3]

/-- **One place of `scaled_sum`.** The page's assumptions on the low words are asked where the high word is finite. -/
theorem scaled_pair_spec (M : ArithModel) {scale o ol x xl h l : Float64Val} (sfin : scale.IsFin)
    (sval : scale.val = 1 ∨ scale.val = -1)
    (low_o : o.IsFin → ol.IsFin ∧ |ol.val| ≤ 2 * u * |o.val|)
    (low_x : x.IsFin → xl.IsFin ∧ |xl.val| ≤ 4 * u * |x.val|)
    (out : scaled_pair M scale o ol x xl = (h, l)) :
    (x = float64Zero → h = o ∧ l = ol) ∧
    (h.IsFin → o.IsFin ∧ (x ≠ float64Zero → ol.IsFin ∧ x.IsFin ∧ xl.IsFin)) ∧
    (h.IsFin → l.IsFin ∧ |l.val| ≤ 2 * u * |h.val|) ∧
    (h.IsFin → x ≠ float64Zero →
      |h.val + l.val - (o.val + ol.val) - scale.val * (x.val + xl.val)| ≤
        9 * u ^ 2 * (1 + u) * (|o.val| + |x.val|) ∧ |l.val| ≤ u * |h.val|) ∧
    (h.IsFin → o = float64Zero → ol = float64Zero → h.val + l.val = scale.val * (x.val + xl.val)) := by
  have hu := u_nn
  have hu1 := u_small
  by_cases hx : x = float64Zero
  · unfold scaled_pair at out
    rw [if_pos hx] at out
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ out
    refine ⟨fun _ => ⟨rfl, rfl⟩, fun hf => ⟨hf, fun n => absurd hx n⟩, fun hf => low_o hf, fun _ n => absurd hx n, ?_⟩
    intro _ h0 h1
    have xv : x.val = 0 := by rw [hx, zero_val]
    have xlv : xl.val = 0 := by
      have := (low_x (hx ▸ zero_fin)).2
      rw [xv, abs_zero, mul_zero] at this
      exact abs_nonpos_iff.1 this
    rw [h0, h1, xv, xlv, zero_val]; ring
  · unfold scaled_pair at out
    rw [if_neg hx] at out
    obtain ⟨p, e, hpe⟩ : ∃ p e, pair_prod M scale float64Zero x xl = (p, e) := ⟨_, _, rfl⟩
    simp only [hpe] at out
    have c := arith.kernels.balls.pair_sum.contract M out
    have all : h.IsFin → o.IsFin ∧ ol.IsFin ∧ x.IsFin ∧ xl.IsFin ∧ p.val = scale.val * x.val ∧
        e.val = scale.val * xl.val ∧ l.IsFin ∧ |l.val| ≤ u * |h.val| ∧
        |h.val + l.val - (o.val + ol.val + p.val + e.val)| ≤
          (2 + u) * u * |ol.val + e.val| + u ^ 2 * |o.val + p.val| := by
      intro hf
      obtain ⟨of, olf, -, ef⟩ := c.2.1 hf
      obtain ⟨xf, xlf⟩ := prod_args M hpe ef
      obtain ⟨-, -, pv, ev⟩ := unit_prod M sfin sval xf xlf hpe
      have big : ∀ {a b : Float64Val}, a.IsFin → |b.val| ≤ 4 * u * |a.val| → |b.val| ≤ 2 ^ (1000 : ℤ) := by
        intro a b af hb
        have ha : |a.val| ≤ omegaMax := abs_val_le_omegaMax af
        have : 4 * u * omegaMax ≤ (2 : ℝ) ^ (1000 : ℤ) := by
          have four : 4 * u = (2 : ℝ) ^ (-51 : ℤ) := by unfold u; norm_num
          rw [four]
          calc (2 : ℝ) ^ (-51 : ℤ) * omegaMax ≤ 2 ^ (-51 : ℤ) * 2 ^ (1024 : ℤ) :=
                mul_le_mul_of_nonneg_left omegaMax_lt_two_zpow.le (by positivity)
            _ = 2 ^ (973 : ℤ) := by rw [← zpow_add₀ (two_ne_zero' ℝ)]; rfl
            _ ≤ 2 ^ (1000 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
        exact hb.trans ((mul_le_mul_of_nonneg_left ha (by positivity)).trans this)
      have b1 : |ol.val| ≤ 2 ^ (1000 : ℤ) :=
        big of ((low_o of).2.trans (by have := abs_nonneg o.val; nlinarith))
      have b2 : |e.val| ≤ 2 ^ (1000 : ℤ) := by
        refine big xf ?_
        have : |scale.val| = 1 := by rcases sval with s | s <;> rw [s] <;> norm_num
        rw [ev, abs_mul, this, one_mul]
        exact (low_x xf).2
      obtain ⟨lf, lb, err, -⟩ := c.2.2 hf b1 b2
      exact ⟨of, olf, xf, xlf, pv, ev, lf, lb, err⟩
    refine ⟨fun n => absurd n hx, fun hf => ⟨(all hf).1, fun _ => ⟨(all hf).2.1, (all hf).2.2.1, (all hf).2.2.2.1⟩⟩,
      fun hf => ?_, fun hf _ => ?_, fun hf h0 h1 => ?_⟩
    · obtain ⟨-, -, -, -, -, -, lf, lb, -⟩ := all hf
      exact ⟨lf, lb.trans (by have := abs_nonneg h.val; nlinarith)⟩
    · obtain ⟨of, olf, xf, xlf, pv, ev, lf, lb, err⟩ := all hf
      refine ⟨?_, lb⟩
      have s1 : |scale.val| = 1 := by rcases sval with s | s <;> rw [s] <;> norm_num
      have re : h.val + l.val - (o.val + ol.val) - scale.val * (x.val + xl.val) =
          h.val + l.val - (o.val + ol.val + p.val + e.val) := by rw [pv, ev]; ring
      rw [re]
      refine err.trans ?_
      have hol := (low_o of).2
      have hxl := (low_x xf).2
      have t1 : |ol.val + e.val| ≤ 2 * u * |o.val| + 4 * u * |x.val| := by
        refine (abs_add_le _ _).trans (add_le_add hol ?_)
        rw [ev, abs_mul, s1, one_mul]; exact hxl
      have t2 : |o.val + p.val| ≤ |o.val| + |x.val| := by
        refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [pv, abs_mul, s1, one_mul]
      have A := abs_nonneg o.val
      have X := abs_nonneg x.val
      refine (add_le_add (mul_le_mul_of_nonneg_left t1 (by positivity))
        (mul_le_mul_of_nonneg_left t2 (by positivity))).trans ?_
      have id : 9 * u ^ 2 * (1 + u) * (|o.val| + |x.val|) -
          ((2 + u) * u * (2 * u * |o.val| + 4 * u * |x.val|) + u ^ 2 * (|o.val| + |x.val|)) =
          u ^ 2 * ((4 + 7 * u) * |o.val| + 5 * u * |x.val|) := by ring
      have : 0 ≤ u ^ 2 * ((4 + 7 * u) * |o.val| + 5 * u * |x.val|) := by positivity
      linarith
    · obtain ⟨of, olf, xf, xlf, pv, ev, lf, lb, -⟩ := all hf
      rw [h0, h1] at out
      rw [sum_from_zero M out hf lf, pv, ev]; ring

/-- The low word of each pair of an array is small where the high word is finite. -/
def LowAt (c : ℝ) (h l : Float64Val) : Prop := h.IsFin → l.IsFin ∧ |l.val| ≤ c * |h.val|

/-- **Contract of `scaled_sum`** (lines 86-104). `tgt` names every target place once (tested by `add_scaled`), the two
target arrays and the source arrays do not overlap. No assumption of the page is left out. -/
theorem scaled_sum.contract (M : ArithModel) (out_hi out_lo src_hi src_lo : ℤ) (tgt src : ℕ → ℕ → ℤ)
    (n_rows n_cols : ℕ) (scale : Float64Val) (before after : Memory) (sfin : scale.IsFin)
    (sval : scale.val = 1 ∨ scale.val = -1)
    (distinct : ∀ r < n_rows, ∀ s < n_cols, ∀ r' < n_rows, ∀ s' < n_cols, tgt r s = tgt r' s' → r = r' ∧ s = s')
    (arrays : ∀ r < n_rows, ∀ s < n_cols, ∀ r' < n_rows, ∀ s' < n_cols, out_hi + tgt r s ≠ out_lo + tgt r' s')
    (apart : ∀ r < n_rows, ∀ s < n_cols, ∀ r' < n_rows, ∀ s' < n_cols,
      src_hi + src r s ≠ out_hi + tgt r' s' ∧ src_hi + src r s ≠ out_lo + tgt r' s' ∧
      src_lo + src r s ≠ out_hi + tgt r' s' ∧ src_lo + src r s ≠ out_lo + tgt r' s')
    (low_o : ∀ r < n_rows, ∀ s < n_cols, LowAt (2 * u) (before (out_hi + tgt r s)) (before (out_lo + tgt r s)))
    (low_x : ∀ r < n_rows, ∀ s < n_cols, LowAt (4 * u) (before (src_hi + src r s)) (before (src_lo + src r s)))
    (out : after ∈ scaled_sum M out_hi out_lo src_hi src_lo tgt src n_rows n_cols scale before) :
    (∀ a, (∀ r < n_rows, ∀ s < n_cols, a ≠ out_hi + tgt r s ∧ a ≠ out_lo + tgt r s) → after a = before a) ∧
    ∀ r < n_rows, ∀ s < n_cols,
      let o := before (out_hi + tgt r s)
      let ol := before (out_lo + tgt r s)
      let x := before (src_hi + src r s)
      let xl := before (src_lo + src r s)
      let h := after (out_hi + tgt r s)
      let l := after (out_lo + tgt r s)
      (h, l) = scaled_pair M scale o ol x xl ∧
      (x = float64Zero → h = o ∧ l = ol) ∧
      (h.IsFin → o.IsFin ∧ (x ≠ float64Zero → ol.IsFin ∧ x.IsFin ∧ xl.IsFin)) ∧
      (h.IsFin → l.IsFin ∧ |l.val| ≤ 2 * u * |h.val|) ∧
      (h.IsFin → x ≠ float64Zero →
        |h.val + l.val - (o.val + ol.val) - scale.val * (x.val + xl.val)| ≤
          9 * u ^ 2 * (1 + u) * (|o.val| + |x.val|) ∧ |l.val| ≤ u * |h.val|) ∧
      (h.IsFin → o = float64Zero → ol = float64Zero → h.val + l.val = scale.val * (x.val + xl.val)) := by
  classical
  have index : ∀ k < n_rows * n_cols, k / n_cols < n_rows ∧ k % n_cols < n_cols := by
    intro k hk
    have c0 : 0 < n_cols := Nat.pos_of_ne_zero fun c => by rw [c, mul_zero] at hk; exact Nat.not_lt_zero _ hk
    exact ⟨(Nat.div_lt_iff_lt_mul c0).2 hk, Nat.mod_lt _ c0⟩
  have writes : ∀ (m : Memory) (k : ℕ) (w : ℤ × Float64Val),
      w ∈ scaled_sum_thread M out_hi out_lo src_hi src_lo tgt src n_rows n_cols scale m k →
      k < n_rows * n_cols ∧
        (w.1 = out_hi + tgt (k / n_cols) (k % n_cols) ∨ w.1 = out_lo + tgt (k / n_cols) (k % n_cols)) := by
    intro m k w hw
    unfold scaled_sum_thread at hw
    by_cases hk : k < n_rows * n_cols
    swap
    · rw [if_neg hk] at hw
      cases hw
    rw [if_pos hk] at hw
    dsimp only at hw
    by_cases h0 : m (src_hi + src (k / n_cols) (k % n_cols)) = float64Zero
    · rw [if_pos h0] at hw
      cases hw
    rw [if_neg h0] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨hk, Or.inl rfl⟩
    · exact ⟨hk, Or.inr rfl⟩
  have same_place : ∀ k < n_rows * n_cols, ∀ k' < n_rows * n_cols,
      tgt (k / n_cols) (k % n_cols) = tgt (k' / n_cols) (k' % n_cols) → k = k' := by
    intro k hk k' hk' h
    obtain ⟨e1, e2⟩ := distinct _ (index k hk).1 _ (index k hk).2 _ (index k' hk').1 _ (index k' hk').2 h
    rw [← Nat.div_add_mod k n_cols, ← Nat.div_add_mod k' n_cols, e1, e2]
  have det := KernelRun.run_det out
    (fun t => {a | t.1.val * 256 + t.2.val < n_rows * n_cols ∧
      let r := (t.1.val * 256 + t.2.val) / n_cols
      let s := (t.1.val * 256 + t.2.val) % n_cols
      (a = out_hi + tgt r s ∨ a = out_lo + tgt r s ∨ a = src_hi + src r s ∨ a = src_lo + src r s)})
    (fun t m h => by
      unfold scaled_sum_thread
      by_cases hk : t.1.val * 256 + t.2.val < n_rows * n_cols
      swap
      · rw [if_neg hk, if_neg hk]
      have e1 := h _ ⟨hk, Or.inl rfl⟩
      have e2 := h _ ⟨hk, Or.inr (Or.inl rfl)⟩
      have e3 := h _ ⟨hk, Or.inr (Or.inr (Or.inl rfl))⟩
      have e4 := h _ ⟨hk, Or.inr (Or.inr (Or.inr rfl))⟩
      simp only [e1, e2, e3, e4])
    (fun t s hs m w hw hr => by
      obtain ⟨hq, hw⟩ := writes _ _ _ hw
      obtain ⟨hk, h⟩ := hr
      have ne : s.1.val * 256 + s.2.val ≠ t.1.val * 256 + t.2.val := by
        intro e
        have := s.2.isLt
        have := t.2.isLt
        exact hs (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
      have qi := index _ hq
      have ki := index _ hk
      rcases hw with e | e <;> rcases h with h | h | h | h <;> rw [e] at h
      · exact ne (same_place _ hq _ hk (by omega))
      · exact arrays _ qi.1 _ qi.2 _ ki.1 _ ki.2 h
      · exact (apart _ ki.1 _ ki.2 _ qi.1 _ qi.2).1 h.symm
      · exact (apart _ ki.1 _ ki.2 _ qi.1 _ qi.2).2.2.1 h.symm
      · exact arrays _ ki.1 _ ki.2 _ qi.1 _ qi.2 h.symm
      · exact ne (same_place _ hq _ hk (by omega))
      · exact (apart _ ki.1 _ ki.2 _ qi.1 _ qi.2).2.1 h.symm
      · exact (apart _ ki.1 _ ki.2 _ qi.1 _ qi.2).2.2.2 h.symm)
    (fun t s a v v' h h' => by
      have w1 := writes _ _ _ h
      have w2 := writes _ _ _ h'
      have qi := index _ w1.1
      have ki := index _ w2.1
      have key : t.1.val * 256 + t.2.val = s.1.val * 256 + s.2.val := by
        rcases w1.2 with e | e <;> rcases w2.2 with e' | e'
        · exact same_place _ w1.1 _ w2.1 (by dsimp only at e e'; omega)
        · exact absurd (e.symm.trans e') (arrays _ qi.1 _ qi.2 _ ki.1 _ ki.2)
        · exact absurd (e'.symm.trans e) (arrays _ ki.1 _ ki.2 _ qi.1 _ qi.2)
        · exact same_place _ w1.1 _ w2.1 (by dsimp only at e e'; omega)
      have ts : t = s := by
        have := s.2.isLt
        have := t.2.isLt
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      subst ts
      unfold scaled_sum_thread at h h'
      have hk := w1.1
      rw [if_pos hk] at h h'
      dsimp only at h h'
      by_cases h0 : before (src_hi + src ((t.1.val * 256 + t.2.val) / n_cols)
          ((t.1.val * 256 + t.2.val) % n_cols)) = float64Zero
      · rw [if_pos h0] at h
        cases h
      rw [if_neg h0] at h h'
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h h'
      rcases h with ⟨e, ev⟩ | ⟨e, ev⟩ <;> rcases h' with ⟨e', ev'⟩ | ⟨e', ev'⟩
      · rw [ev, ev']
      · exact absurd (e.symm.trans e') (arrays _ qi.1 _ qi.2 _ qi.1 _ qi.2)
      · exact absurd (e'.symm.trans e) (arrays _ qi.1 _ qi.2 _ qi.1 _ qi.2)
      · rw [ev, ev'])
  refine ⟨fun a ha => det.2 a fun t v hv => ?_, fun r hr s hs => ?_⟩
  · have w := writes _ _ _ hv
    have i := index _ w.1
    rcases w.2 with e | e
    · exact (ha _ i.1 _ i.2).1 e
    · exact (ha _ i.1 _ i.2).2 e
  intro o ol x xl h l
  have c0 : 0 < n_cols := by omega
  set k := r * n_cols + s with hk
  have kr : k / n_cols = r := by
    rw [hk, Nat.add_comm, Nat.add_mul_div_right _ _ c0, Nat.div_eq_of_lt hs, Nat.zero_add]
  have ks : k % n_cols = s := by
    rw [hk, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
  have klt : k < n_rows * n_cols := by
    have : (r + 1) * n_cols ≤ n_rows * n_cols := Nat.mul_le_mul_right _ hr
    rw [Nat.add_mul, one_mul] at this
    omega
  let t : Fin ((n_rows * n_cols + 255) / 256) × Fin 256 := (⟨k / 256, by omega⟩, ⟨k % 256, by omega⟩)
  have tk : t.1.val * 256 + t.2.val = k := by
    show k / 256 * 256 + k % 256 = k
    omega
  have pair : (h, l) = scaled_pair M scale o ol x xl := by
    by_cases h0 : x = float64Zero
    · have never : ∀ a, (a = out_hi + tgt r s ∨ a = out_lo + tgt r s) → after a = before a := by
        intro a ha
        refine det.2 a fun t' v hv => ?_
        have w := writes _ _ _ hv
        have i := index _ w.1
        have keq : t'.1.val * 256 + t'.2.val = k := by
          refine same_place _ w.1 _ klt ?_
          rw [kr, ks]
          rcases w.2 with e | e <;> rcases ha with e' | e' <;> dsimp only at e
          · omega
          · exact absurd (e.symm.trans e') (arrays _ i.1 _ i.2 _ hr _ hs)
          · exact absurd (e'.symm.trans e) (arrays _ hr _ hs _ i.1 _ i.2)
          · omega
        rw [keq] at hv
        unfold scaled_sum_thread at hv
        rw [if_pos klt] at hv
        simp only [kr, ks] at hv
        rw [if_pos (show before (src_hi + src r s) = float64Zero from h0)] at hv
        exact List.not_mem_nil hv
      unfold scaled_pair
      rw [if_pos h0]
      exact Prod.ext (never _ (Or.inl rfl)) (never _ (Or.inr rfl))
    · have mem : ∀ w, w ∈ [(out_hi + tgt r s, (scaled_pair M scale o ol x xl).1),
          (out_lo + tgt r s, (scaled_pair M scale o ol x xl).2)] → after w.1 = w.2 := by
        intro w hw
        refine det.1 t w ?_
        rw [tk]
        unfold scaled_sum_thread
        rw [if_pos klt]
        simp only [kr, ks]
        rw [if_neg (show ¬ before (src_hi + src r s) = float64Zero from h0)]
        exact hw
      exact Prod.ext (mem _ (List.mem_cons_self ..)) (mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  exact ⟨pair, scaled_pair_spec M sfin sval (low_o r hr s hs) (low_x r hr s hs) pair.symm⟩

/-! ## `add_real_form`, lines 154-172 -/

/-- `re_part`, lines 49-54: which of the real and the imaginary part of `Y` is added (0 or 1), and with what sign. -/
noncomputable def re_part (p p2 : Fin 2) (s s2 : ℝ) : ℕ × ℝ :=
  if p = p2 then (if p = 0 then (0, 1) else (0, s * s2))
  else (if p = 0 then (1, -s2) else (1, s))

/-- One summand of one entry: the scale and the source pair of one thread of `scaled_sum`. -/
structure Addend where
  scale : Float64Val
  x : Float64Val
  xl : Float64Val

/-- The double 1 or -1. -/
noncomputable def unit_scale (s : ℝ) : Float64Val := if s = 1 then float64One else float64One.neg

lemma unit_scale_spec {s : ℝ} (h : s = 1 ∨ s = -1) : (unit_scale s).IsFin ∧ (unit_scale s).val = s := by
  have one : float64One.IsFin ∧ float64One.val = 1 := ⟨trivial, rfl⟩
  have mone : float64One.neg.IsFin ∧ float64One.neg.val = -1 := ⟨trivial, rfl⟩
  unfold unit_scale
  split_ifs with h1
  · exact ⟨one.1, by rw [one.2, h1]⟩
  · rcases h with h | h
    · exact absurd h h1
    · exact ⟨mone.1, by rw [mone.2, h]⟩

/-- Part `c` of a complex number of doubles: 0 the real part, otherwise the imaginary part. -/
def cpart (z : ComplexF) (c : ℕ) : Float64Val := if c = 0 then z.1 else z.2

/-- The summand of the pair of rows `(r, p)`, `(r2, p2)`: lines 170-172 with `f` the factor of the caller. -/
noncomputable def addend {a b : ℕ} (Y : PairMat .complex a b) (sa : Fin a → ℝ) (sb : Fin b → ℝ) (f : ℝ)
    (p p2 : Fin 2) (r : Fin a) (r2 : Fin b) : Addend :=
  let ws := re_part p p2 (sa r) (sb r2)
  ⟨unit_scale (f * ws.2), cpart (Y r r2).hi ws.1, cpart (Y r r2).lo ws.1⟩

/-- The summands that the entry `(i, j)` receives, in the order of the loops of lines 162-169: `p, p2`, then the sign of
the row, then the sign of the column (`true` is the sign 1). Within one such call the places are distinct (tested), so
there is at most one row and one column there. -/
noncomputable def addends {a b : ℕ} (Y : PairMat .complex a b) (pa : Fin 2 → Fin a → ℤ) (sa : Fin a → ℝ)
    (pb : Fin 2 → Fin b → ℤ) (sb : Fin b → ℝ) (f : ℝ) (i j : ℕ) : List Addend :=
  (List.finRange 2).flatMap fun p => (List.finRange 2).flatMap fun p2 =>
    [true, false].flatMap fun s => [true, false].flatMap fun s2 =>
      (List.finRange a).flatMap fun r => (List.finRange b).flatMap fun r2 =>
        if (decide (sa r = 1) = s ∧ decide (sb r2 = 1) = s2) ∧ pa p r = (i : ℤ) ∧ pb p2 r2 = (j : ℤ)
        then [addend Y sa sb f p p2 r r2] else []

/-- One addition of `scaled_sum` to a pair. -/
noncomputable def step (M : ArithModel) (o : Float64Val × Float64Val) (a : Addend) : Float64Val × Float64Val :=
  scaled_pair M a.scale o.1 o.2 a.x a.xl

/-- `add_real_form`, lines 154-172, with `a0 = b0 = 0`: every entry of the pair gets its summands by `scaled_sum`.
Only for `f = 1` or `-1` (`unit_scale`); the only call has `f = 1` (line 454). -/
noncomputable def add_real_form (M : ArithModel) {m n a b : ℕ} (H : PairMat .real m n) (Y : PairMat .complex a b)
    (pa : Fin 2 → Fin a → ℤ) (sa : Fin a → ℝ) (pb : Fin 2 → Fin b → ℤ) (sb : Fin b → ℝ) (f : ℝ) :
    PairMat .real m n := fun i j =>
  let o := (addends Y pa sa pb sb f i j).foldl (step M) ((H i j).hi, (H i j).lo)
  ⟨o.1, o.2⟩

/-- The number of the vector `x` at the place `z`; 0 for no place. -/
noncomputable def look {m : ℕ} (x : Fin m → ℝ) (z : ℤ) : ℝ := ∑ i : Fin m, if z = (i.val : ℤ) then x i else 0

/-- The complex vector of line 154: `v_r = x(pa 0 r) + i sa_r x(pa 1 r)`. -/
noncomputable def vec {m a : ℕ} (x : Fin m → ℝ) (pa : Fin 2 → Fin a → ℤ) (sa : Fin a → ℝ) (r : Fin a) : ℂ :=
  ⟨look x (pa 0 r), sa r * look x (pa 1 r)⟩

/-- The exact value of a summand. -/
noncomputable def Addend.value (a : Addend) : ℝ := a.scale.val * (a.x.val + a.xl.val)

lemma sum_flat {n : ℕ} {β : Type*} (f : Fin n → List β) (g : β → ℝ) :
    (((List.finRange n).flatMap f).map g).sum = ∑ i, ((f i).map g).sum := by
  rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map, Fin.sum_univ_def]
  rfl

lemma addends_sum {a b : ℕ} (Y : PairMat .complex a b) (pa : Fin 2 → Fin a → ℤ) (sa : Fin a → ℝ)
    (pb : Fin 2 → Fin b → ℤ) (sb : Fin b → ℝ) (f : ℝ) (i j : ℕ) (g : Addend → ℝ) :
    ((addends Y pa sa pb sb f i j).map g).sum = ∑ p : Fin 2, ∑ p2 : Fin 2, ∑ r, ∑ r2,
      if pa p r = (i : ℤ) ∧ pb p2 r2 = (j : ℤ) then g (addend Y sa sb f p p2 r r2) else 0 := by
  have two : ∀ {β : Type} (h : Bool → List β) (k : β → ℝ),
      (([true, false].flatMap h).map k).sum = ((h true).map k).sum + ((h false).map k).sum := by
    intro β h k
    simp [List.flatMap_cons]
  have split : ∀ (x y : Bool) (P : Prop) [Decidable P] (v : ℝ),
      ((if (x = true ∧ y = true) ∧ P then v else 0) + (if (x = true ∧ y = false) ∧ P then v else 0)) +
        ((if (x = false ∧ y = true) ∧ P then v else 0) + (if (x = false ∧ y = false) ∧ P then v else 0)) =
      if P then v else 0 := by
    intro x y P _ v
    cases x <;> cases y <;> simp
  have one : ∀ (c : Prop) [Decidable c] (x : Addend), (((if c then [x] else []) : List Addend).map g).sum =
      if c then g x else 0 := by
    intro c _ x
    split_ifs <;> simp
  unfold addends
  rw [sum_flat]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [sum_flat]
  refine Finset.sum_congr rfl fun p2 _ => ?_
  simp only [two, sum_flat, one]
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r2 _ => split _ _ _ _

lemma re_part_value {a b : ℕ} (Y : PairMat .complex a b) (sa : Fin a → ℝ) (sb : Fin b → ℝ)
    (hsa : ∀ r, sa r = 1 ∨ sa r = -1) (hsb : ∀ r, sb r = 1 ∨ sb r = -1) (p p2 : Fin 2) (r : Fin a) (r2 : Fin b) :
    (addend Y sa sb 1 p p2 r r2).value =
      (re_part p p2 (sa r) (sb r2)).2 *
        ((cpart (Y r r2).hi (re_part p p2 (sa r) (sb r2)).1).val +
          (cpart (Y r r2).lo (re_part p p2 (sa r) (sb r2)).1).val) := by
  have s : (re_part p p2 (sa r) (sb r2)).2 = 1 ∨ (re_part p p2 (sa r) (sb r2)).2 = -1 := by
    unfold re_part
    rcases hsa r with h1 | h1 <;> rcases hsb r2 with h2 | h2 <;> split_ifs <;> simp [h1, h2]
  simp only [addend, Addend.value, one_mul]
  rw [(unit_scale_spec s).2]

lemma re_identity {a b : ℕ} (Y : PairMat .complex a b) (sa : Fin a → ℝ) (sb : Fin b → ℝ)
    (hsa : ∀ r, sa r = 1 ∨ sa r = -1) (hsb : ∀ r, sb r = 1 ∨ sb r = -1) (r : Fin a) (r2 : Fin b)
    (c c' : Fin 2 → ℝ) :
    ∑ p : Fin 2, ∑ p2 : Fin 2, c p * c' p2 * (addend Y sa sb 1 p p2 r r2).value =
      (star (⟨c 0, sa r * c 1⟩ : ℂ) * (Y r r2).val * ⟨c' 0, sb r2 * c' 1⟩).re := by
  simp only [re_part_value Y sa sb hsa hsb, Fin.sum_univ_two]
  have v : (Y r r2).val = ⟨(Y r r2).hi.1.val + (Y r r2).lo.1.val, (Y r r2).hi.2.val + (Y r r2).lo.2.val⟩ :=
    Complex.ext rfl rfl
  rw [v]
  simp [re_part, cpart, Complex.mul_re, Complex.mul_im]
  ring

/-- A form of numbers made from the summands, written as a sum over the rows of `Y`. -/
lemma addends_form {m n a b : ℕ} (Y : PairMat .complex a b) (pa : Fin 2 → Fin a → ℤ) (sa : Fin a → ℝ)
    (pb : Fin 2 → Fin b → ℤ) (sb : Fin b → ℝ) (f : ℝ) (x : Fin m → ℝ) (y : Fin n → ℝ) (g : Addend → ℝ) :
    ∑ i : Fin m, ∑ j : Fin n, x i * y j * ((addends Y pa sa pb sb f i j).map g).sum =
      ∑ r, ∑ r2, ∑ p : Fin 2, ∑ p2 : Fin 2,
        look x (pa p r) * look y (pb p2 r2) * g (addend Y sa sb f p p2 r r2) := by
  have one : ∀ p p2 r r2, look x (pa p r) * look y (pb p2 r2) * g (addend Y sa sb f p p2 r r2) =
      ∑ i : Fin m, ∑ j : Fin n, x i * y j *
        (if pa p r = (i.val : ℤ) ∧ pb p2 r2 = (j.val : ℤ) then g (addend Y sa sb f p p2 r r2) else 0) := by
    intro p p2 r r2
    unfold look
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : pa p r = (i.val : ℤ) <;> by_cases h2 : pb p2 r2 = (j.val : ℤ) <;> simp [h1, h2]
  simp only [one, addends_sum, Finset.mul_sum]
  let F : Fin m → Fin n → Fin 2 → Fin 2 → Fin a → Fin b → ℝ := fun i j p p2 r r2 =>
    x i * y j * (if pa p r = (i.val : ℤ) ∧ pb p2 r2 = (j.val : ℤ) then g (addend Y sa sb f p p2 r r2) else 0)
  show ∑ i, ∑ j, ∑ p, ∑ p2, ∑ r, ∑ r2, F i j p p2 r r2 = ∑ r, ∑ r2, ∑ p, ∑ p2, ∑ i, ∑ j, F i j p p2 r r2
  have e := fun (G : Fin m × Fin n × Fin 2 × Fin 2 × Fin a × Fin b → ℝ) =>
    Fintype.sum_equiv (M := ℝ) (ι := Fin m × Fin n × Fin 2 × Fin 2 × Fin a × Fin b)
      (κ := Fin a × Fin b × Fin 2 × Fin 2 × Fin m × Fin n)
      { toFun := fun z => (z.2.2.2.2.1, z.2.2.2.2.2, z.2.2.1, z.2.2.2.1, z.1, z.2.1)
        invFun := fun z => (z.2.2.2.2.1, z.2.2.2.2.2, z.2.2.1, z.2.2.2.1, z.1, z.2.1)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl } G
      (fun z => G (z.2.2.2.2.1, z.2.2.2.2.2, z.2.2.1, z.2.2.2.1, z.1, z.2.1)) (fun _ => rfl)
  have := e fun z => F z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2
  simpa only [Fintype.sum_prod_type] using this

/-- **Contract of `add_real_form`**, the step of lines 170-172 with `re_part` (lines 49-54), `f = 1`: the real matrix
of the summands has the form `Re Σ conj(v_r) Y_rr' v'_r'`. -/
theorem add_real_form.contract {m n a b : ℕ} (Y : PairMat .complex a b) (pa : Fin 2 → Fin a → ℤ)
    (sa : Fin a → ℝ) (pb : Fin 2 → Fin b → ℤ) (sb : Fin b → ℝ) (hsa : ∀ r, sa r = 1 ∨ sa r = -1)
    (hsb : ∀ r, sb r = 1 ∨ sb r = -1) (x : Fin m → ℝ) (y : Fin n → ℝ) :
    ∑ i : Fin m, ∑ j : Fin n, x i * y j * ((addends Y pa sa pb sb 1 i j).map Addend.value).sum =
      (∑ r, ∑ r2, star (vec x pa sa r) * Y.exact r r2 * vec y pb sb r2).re := by
  have lhs : ∑ i : Fin m, ∑ j : Fin n, x i * y j * ((addends Y pa sa pb sb 1 i j).map Addend.value).sum =
      ∑ r, ∑ r2, ∑ p : Fin 2, ∑ p2 : Fin 2,
        look x (pa p r) * look y (pb p2 r2) * (addend Y sa sb 1 p p2 r r2).value :=
    addends_form Y pa sa pb sb 1 x y Addend.value
  rw [lhs, Complex.re_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun r2 _ => ?_
  exact re_identity Y sa sb hsa hsb r r2 (fun p => look x (pa p r)) (fun p2 => look y (pb p2 r2))


/-! ## Constants of lines 25-27 -/

/-- `SUM_UP = 1 + 2^-30`, an exact double. -/
noncomputable def SUM_UP (M : ArithModel) : Float64Val := lit M (1 + (2 : ℝ) ^ (-30 : ℤ))

/-- `CR = 4112 * 2^-101`, an exact double. -/
noncomputable def CR (M : ArithModel) : Float64Val := lit M (4112 * (2 : ℝ) ^ (-101 : ℤ))

/-- The least loss `2^-600` of line 194. -/
noncomputable def floorLoss (M : ArithModel) : Float64Val := lit M ((2 : ℝ) ^ (-600 : ℤ))

lemma lit_exact (M : ArithModel) {x : ℝ} (hx : IsFloat64Unbounded x) (hb : |x| ≤ 2) :
    (lit M x).IsFin ∧ (lit M x).val = x := by
  have big : (2 : ℝ) ≤ omegaMax := two_le_omegaMax
  obtain ⟨f, v⟩ := lit_val M (x := x) (hb.trans big)
  exact ⟨f, by rw [v, rn_of_unbounded M hx]⟩

lemma SUM_UP_spec (M : ArithModel) : (SUM_UP M).IsFin ∧ (SUM_UP M).val = 1 + (2 : ℝ) ^ (-30 : ℤ) := by
  refine lit_exact M ⟨2 ^ 30 + 1, -30, by norm_num, by norm_num, ?_⟩ ?_
  · push_cast; norm_num
  · rw [abs_of_nonneg (by positivity)]; norm_num

lemma CR_spec (M : ArithModel) : (CR M).IsFin ∧ (CR M).val = 4112 * (2 : ℝ) ^ (-101 : ℤ) := by
  refine lit_exact M ⟨4112, -101, by norm_num, by norm_num, by push_cast; rfl⟩ ?_
  rw [abs_of_nonneg (by positivity)]; norm_num

lemma floorLoss_spec (M : ArithModel) : (floorLoss M).IsFin ∧ (floorLoss M).val = (2 : ℝ) ^ (-600 : ℤ) := by
  refine lit_exact M ⟨1, -600, by norm_num, by norm_num, by simp⟩ ?_
  rw [abs_of_nonneg (by positivity)]
  exact (zpow_le_zpow_right₀ one_le_two (show (-600 : ℤ) ≤ 1 by norm_num)).trans (le_of_eq (zpow_one _))

lemma one_fin : float64One.IsFin ∧ float64One.val = 1 := by
  have : float64One = .finite 1 NSOrbit.LapRnd147Aux1.isF_one := rfl
  rw [this]; exact ⟨trivial, rfl⟩

/-! ## `schur_loss`, lines 175-184 -/

/-- The number `m_rs`: the sum of the moduli of the four words of a complex pair. -/
noncomputable def msize (p : PairOf .complex) : ℝ :=
  |(cpart p.hi 0).val| + |(cpart p.hi 1).val| + |(cpart p.lo 0).val| + |(cpart p.lo 1).val|

lemma msize_nonneg (p : PairOf .complex) : 0 ≤ msize p := by
  unfold msize; positivity

/-- The type of `front.abs_sums` on a complex pair: matrix, weights of the rows, weights of the columns; it returns the
row sums and the column sums. -/
abbrev AbsSums := ∀ r c : ℕ, PairMat .complex r c → (Fin r → Float64Val) → (Fin c → Float64Val) →
  Prog ((Fin r → Float64Val) × (Fin c → Float64Val))

/-- What `schur_loss` uses of `front.abs_sums`, started on sums that are 0. Supplier: `fk_abs_sums.contract` of
`arith/kernels/front_kernels.lean`; no lemma derives this `Prop` from it (the step through the wrapper `front.abs_sums`
is read only), and how the arrays lie in memory is glue, `Assumptions.md` N27. -/
def AbsSumsUp (abs_sums : AbsSums) : Prop :=
  ∀ r c (X : PairMat .complex r c) (row_w : Fin r → Float64Val) (col_w : Fin c → Float64Val),
    (∀ i, NonNegOrInf (row_w i)) → (∀ j, NonNegOrInf (col_w j)) → ∀ out ∈ abs_sums r c X row_w col_w,
      (∀ i, NonNegOrInf (out.1 i) ∧ ((out.1 i).IsFin →
        (∀ j, (X i j).IsFin ∧ (col_w j).IsFin) ∧ ∑ j, msize (X i j) * (col_w j).val ≤ (out.1 i).val)) ∧
      (∀ j, NonNegOrInf (out.2 j) ∧ ((out.2 j).IsFin →
        (∀ i, (row_w i).IsFin) ∧ ∑ i, msize (X i j) * (row_w i).val ≤ (out.2 j).val))

open Classical in
/-- `schur_loss`, lines 175-184, for a pair (the only call). An empty `X` is not handed to `abs_sums` (line 179). -/
noncomputable def schur_loss (abs_sums : AbsSums) (M : ArithModel) {r c : ℕ} (X : PairMat .complex r c)
    (wa : Fin r → Float64Val) (wb : Fin c → Float64Val) (cr : Float64Val) :
    Prog ((Fin r → Float64Val) × (Fin c → Float64Val)) := do
  let sums ← (if r * c = 0 then pure (fun _ => float64Zero, fun _ => float64Zero)
    else abs_sums r c X (fun i => M.div_rn float64One (wa i)) (fun j => M.div_rn float64One (wb j)))
  let last := fun (w s : Float64Val) =>
    M.mul_rn (M.mul_rn w (M.add_rn (M.mul_rn s cr) float64Zero)) (SUM_UP M)
  pure (fun i => last (wa i) (sums.1 i), fun j => last (wb j) (sums.2 j))

private lemma chain_final (w Q t e R K : ℝ)
    (s3 : Q + t / 2 * Q - ((w + 1) * e + t * ((w + 1) * e)) - e ≤ R)
    (big : t * ((w + 1) * e) ≤ t / 2 * Q + ((w + 1) * e - e)) (key : K = 2 * ((w + 1) * e)) : Q - K ≤ R := by
  linarith

private lemma chain_loss (S t e R : ℝ) (s2 : S + t / 2 * S - e ≤ R) (h5 : e ≤ t / 2 * S) : S ≤ R := by linarith

private lemma size_alg (c w s X Y : ℝ) (hc : c ≠ 0) :
    w / 2 * s * X + w / 2 * s * Y = 1 / (2 * c) * ((c * w * X + c * w * Y) * s) := by
  rw [eq_comm, one_div, inv_mul_eq_iff_eq_mul₀ (mul_ne_zero two_ne_zero hc)]
  ring

/-- A positive finite power of two. -/
def Pow2 (w : Float64Val) : Prop := w.IsFin ∧ ∃ e : ℤ, w.val = (2 : ℝ) ^ e

lemma Pow2.pos {w : Float64Val} (h : Pow2 w) : 0 < w.val := by
  obtain ⟨-, e, he⟩ := h
  rw [he]; positivity

lemma rn_nn (M : ArithModel) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ M.rn x := by
  have h := (NSOrbit.rnd_01 M).1.1 hx
  rwa [rn_of_unbounded M ⟨0, 0, by norm_num, by norm_num, by simp⟩] at h

/-- The weight `1 / w` of a power of two: exact where it is finite. -/
lemma inv_weight (M : ArithModel) {w : Float64Val} (h : Pow2 w) :
    NonNegOrInf (M.div_rn float64One w) ∧
      ((M.div_rn float64One w).IsFin → (M.div_rn float64One w).val = 1 / w.val) := by
  obtain ⟨wf, e, he⟩ := h
  cases w with
  | posInf => exact wf.elim
  | negInf => exact wf.elim
  | nan => exact wf.elim
  | finite v hv =>
    have vv : v = (2 : ℝ) ^ e := he
    have v0 : v ≠ 0 := by rw [vv]; positivity
    have one : float64One = .finite 1 NSOrbit.LapRnd147Aux1.isF_one := rfl
    rw [one, M.div_rn_fin 1 _ v hv v0]
    have inv : 1 / v = (2 : ℝ) ^ (-e) := by rw [vv, zpow_neg, one_div]
    have e_top : e ≤ 1023 := by
      by_contra c
      have h1 : (2 : ℝ) ^ (1024 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ one_le_two (by omega)
      have h2 : |v| ≤ omegaMax := hv.2
      rw [vv, abs_of_nonneg (by positivity)] at h2
      exact absurd (h1.trans h2) (not_le.2 omegaMax_lt_two_zpow)
    have ex : M.rn (1 / v) = 1 / v := by
      rw [inv]; exact rn_of_unbounded M (isFloat64Unbounded_zpow (by omega))
    have pos : (0 : ℝ) < 1 / v := by rw [inv]; positivity
    unfold roundRNVal
    split_ifs with big
    · exact ⟨nonNegOrInf_of_fin trivial (by show 0 ≤ M.rn (1 / v); rw [ex]; exact pos.le), fun _ => ex⟩
    · exact ⟨⟨by simp, fun f => f.elim⟩, fun f => f.elim⟩

lemma Pow2_cast {w : Float64Val} (h : Pow2 w) : w.IsFin := h.1

/-- The number of one row or column: what it is worth if it is finite. -/
lemma last_step (M : ArithModel) {w s cr : Float64Val} (wpos : 0 < w.val) (crpos : 0 ≤ cr.val)
    (snn : NonNegOrInf s)
    (fin : (M.mul_rn (M.mul_rn w (M.add_rn (M.mul_rn s cr) float64Zero)) (SUM_UP M)).IsFin) :
    s.IsFin ∧ 0 ≤ (M.mul_rn (M.mul_rn w (M.add_rn (M.mul_rn s cr) float64Zero)) (SUM_UP M)).val ∧
      w.val * (s.val * cr.val) - (w.val + 1) * etaMin ≤
        (M.mul_rn (M.mul_rn w (M.add_rn (M.mul_rn s cr) float64Zero)) (SUM_UP M)).val := by
  have hu := u_nn
  have eta : (0 : ℝ) < etaMin := by unfold etaMin; positivity
  obtain ⟨f1, pfin⟩ := mul_rn_isFin_args M fin
  obtain ⟨wfin, f2⟩ := mul_rn_isFin_args M f1
  obtain ⟨f3, -⟩ := add_rn_isFin_args M f2
  obtain ⟨sfin, crfin⟩ := mul_rn_isFin_args M f3
  have s0 : 0 ≤ s.val := snn.2 sfin
  -- the three rounded numbers
  have T : (M.mul_rn s cr).val = M.rn (s.val * cr.val) := by
    have g := f3
    rw [mul_rn_finite M sfin crfin] at g ⊢
    exact roundRNVal_val M g
  have T0 : 0 ≤ (M.mul_rn s cr).val := by rw [T]; exact rn_nn M (mul_nonneg s0 crpos)
  have T' : (M.add_rn (M.mul_rn s cr) float64Zero).val = (M.mul_rn s cr).val := by
    rw [(add_val M f2).2.2, zero_val, add_zero, rn_self M f3]
  have A1 : (M.mul_rn w (M.add_rn (M.mul_rn s cr) float64Zero)).val =
      M.rn (w.val * (M.mul_rn s cr).val) := by
    have g := f1
    rw [mul_rn_finite M wfin f2] at g ⊢
    rw [roundRNVal_val M g, T']
  set A := (M.mul_rn w (M.add_rn (M.mul_rn s cr) float64Zero)).val with hA
  have A0 : 0 ≤ A := by rw [A1]; exact rn_nn M (mul_nonneg wpos.le T0)
  have p := SUM_UP_spec M
  have a : (M.mul_rn (M.mul_rn w (M.add_rn (M.mul_rn s cr) float64Zero)) (SUM_UP M)).val =
      M.rn (A * (1 + (2 : ℝ) ^ (-30 : ℤ))) := by
    have g := fin
    rw [mul_rn_finite M f1 pfin] at g ⊢
    rw [roundRNVal_val M g, p.2]
  set t := (2 : ℝ) ^ (-30 : ℤ) with ht
  have t0 : 0 ≤ t := by positivity
  have Am : A ≤ M.rn (A * (1 + t)) := by
    have : M.rn A = A := by rw [A1]; exact rn_of_unbounded M (M.rn_mem _)
    calc A = M.rn A := this.symm
      _ ≤ M.rn (A * (1 + t)) := (NSOrbit.rnd_01 M).1.1 (le_mul_of_one_le_right A0 (by linarith))
  refine ⟨sfin, by rw [a]; exact A0.trans Am, ?_⟩
  rw [a]
  set Q := w.val * (s.val * cr.val) with hQ
  have Q0 : 0 ≤ Q := mul_nonneg wpos.le (mul_nonneg s0 crpos)
  have Tl : (1 - u) * (s.val * cr.val) - etaMin / 2 ≤ (M.mul_rn s cr).val := by
    rw [T]
    have := (abs_le.1 (abs_rn_sub_le_of_nonneg M (mul_nonneg s0 crpos))).1
    linarith
  have Al : (1 - u) ^ 2 * Q - (w.val + 1) * (etaMin / 2) ≤ A := by
    have h1 := (abs_le.1 (abs_rn_sub_le_of_nonneg M (mul_nonneg wpos.le T0))).1
    rw [← A1] at h1
    have h2 := mul_le_mul_of_nonneg_left Tl wpos.le
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 - u by unfold u; norm_num)
    have h4 : u * (w.val * (etaMin / 2)) ≥ 0 := by positivity
    have e1 : (1 - u) * (w.val * ((1 - u) * (s.val * cr.val) - etaMin / 2)) =
        (1 - u) ^ 2 * Q - w.val * (etaMin / 2) + u * (w.val * (etaMin / 2)) := by rw [hQ]; ring
    have e2 : (1 - u) * (w.val * (M.mul_rn s cr).val) =
        w.val * (M.mul_rn s cr).val - u * (w.val * (M.mul_rn s cr).val) := by ring
    linarith
  have half : etaMin / 2 ≤ etaMin := by linarith
  have w1 : (1 : ℝ) ≤ w.val + 1 := by linarith
  have key : (w.val + 1) * etaMin = 2 * ((w.val + 1) * (etaMin / 2)) := by ring
  have E : etaMin / 2 ≤ (w.val + 1) * (etaMin / 2) := le_mul_of_one_le_left (by positivity) w1
  rcases le_or_gt Q ((2 : ℝ) ^ (-1050 : ℤ)) with small | large
  · have uQ : 2 * u * Q ≤ etaMin / 2 := by
      have h1 : 2 * u * (2 : ℝ) ^ (-1050 : ℤ) ≤ etaMin / 2 := by
        have two : 2 * u = (2 : ℝ) ^ (-52 : ℤ) := by unfold u; norm_num
        have half : etaMin / 2 = (2 : ℝ) ^ (-1075 : ℤ) := by
          unfold etaMin
          rw [show (-1075 : ℤ) = -1074 - 1 by norm_num, zpow_sub₀ (two_ne_zero' ℝ), zpow_one]
        rw [two, half, ← zpow_add₀ (two_ne_zero' ℝ)]
        exact zpow_le_zpow_right₀ one_le_two (by norm_num)
      exact (mul_le_mul_of_nonneg_left small (by positivity)).trans h1
    have sq : Q - 2 * u * Q ≤ (1 - u) ^ 2 * Q := by
      have : (1 - u) ^ 2 * Q = Q - 2 * u * Q + u ^ 2 * Q := by ring
      have : 0 ≤ u ^ 2 * Q := by positivity
      linarith
    linarith
  · have h1 := (abs_le.1 (abs_rn_sub_le_of_nonneg M (mul_nonneg A0 (show 0 ≤ 1 + t by linarith)))).1
    have c1 : 1 + t / 2 ≤ (1 - u) ^ 3 * (1 + t) := by rw [ht]; unfold u; norm_num
    have c2 : (1 - u) * (1 + t) ≤ 1 + t := by
      exact mul_le_of_le_one_left (by linarith) (by linarith)
    have c3 : 1 ≤ (1 - u) * (1 + t) := by rw [ht]; unfold u; norm_num
    have h2 := mul_le_mul_of_nonneg_left Al (show 0 ≤ (1 - u) * (1 + t) by linarith)
    have h3 := mul_le_mul_of_nonneg_right c1 Q0
    have h4 := mul_le_mul_of_nonneg_right c2 (show 0 ≤ (w.val + 1) * (etaMin / 2) by positivity)
    have h5 : t * etaMin ≤ t / 2 * Q - t * (etaMin / 2) ∨ True := Or.inr trivial
    have big : t * ((w.val + 1) * (etaMin / 2)) ≤ t / 2 * Q + ((w.val + 1) * (etaMin / 2) - etaMin / 2) := by
      have h6 : t * (etaMin / 2) ≤ t / 2 * Q := by
        have : etaMin ≤ Q := by
          refine le_trans ?_ large.le
          unfold etaMin; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
        have := mul_le_mul_of_nonneg_left this (show 0 ≤ t / 2 by positivity)
        linarith
      have h7 : (w.val + 1) * (etaMin / 2) = etaMin / 2 + w.val * (etaMin / 2) := by ring
      have h8 : t * (w.val * (etaMin / 2)) ≤ w.val * (etaMin / 2) :=
        mul_le_of_le_one_left (by positivity) (by rw [ht]; norm_num)
      rw [h7, mul_add]
      linarith
    have e1 : (1 - u) * (1 + t) * ((1 - u) ^ 2 * Q - (w.val + 1) * (etaMin / 2)) =
        (1 - u) ^ 3 * (1 + t) * Q - (1 - u) * (1 + t) * ((w.val + 1) * (etaMin / 2)) := by ring
    have e2 : (1 - u) * (1 + t) * A = A * (1 + t) - u * (A * (1 + t)) := by ring
    have e3 : (1 + t / 2) * Q = Q + t / 2 * Q := by ring
    have e4 : (1 + t) * ((w.val + 1) * (etaMin / 2)) =
        (w.val + 1) * (etaMin / 2) + t * ((w.val + 1) * (etaMin / 2)) := by ring
    have s1 : (1 - u) * (1 + t) * A - etaMin / 2 ≤ M.rn (A * (1 + t)) := by
      rw [e2]; linarith only [h1]
    have s2 : (1 - u) * (1 + t) * ((1 - u) ^ 2 * Q - (w.val + 1) * (etaMin / 2)) - etaMin / 2 ≤
        M.rn (A * (1 + t)) := le_trans (sub_le_sub_right h2 _) s1
    rw [e1] at s2
    have s3 : (1 + t / 2) * Q - (1 + t) * ((w.val + 1) * (etaMin / 2)) - etaMin / 2 ≤ M.rn (A * (1 + t)) :=
      le_trans (sub_le_sub_right (sub_le_sub h3 h4) _) s2
    rw [e3, e4] at s3
    exact chain_final w.val Q t (etaMin / 2) _ _ s3 big key

/-- The exact number `A_r` of the page: `cr wa_r Σ_s m_rs / wb_s`. -/
noncomputable def rowLoss {r c : ℕ} (X : PairMat .complex r c) (wa : Fin r → Float64Val) (wb : Fin c → Float64Val)
    (cr : ℝ) (i : Fin r) : ℝ := cr * (wa i).val * ∑ j, msize (X i j) / (wb j).val

/-- The exact number `B_s` of the page. -/
noncomputable def colLoss {r c : ℕ} (X : PairMat .complex r c) (wa : Fin r → Float64Val) (wb : Fin c → Float64Val)
    (cr : ℝ) (j : Fin c) : ℝ := cr * (wb j).val * ∑ i, msize (X i j) / (wa i).val

/-- Conclusion 3 of the page: the two allowances bound every form of a matrix of rounding errors. -/
lemma schur_form {r c : ℕ} (X : PairMat .complex r c) (wa : Fin r → Float64Val) (wb : Fin c → Float64Val)
    (ha : ∀ i, 0 < (wa i).val) (hb : ∀ j, 0 < (wb j).val) {cr : ℝ} (hcr : 0 ≤ cr)
    (E : Fin r → Fin c → ℂ) (hE : ∀ i j, ‖E i j‖ ≤ cr * msize (X i j)) (x : Fin r → ℂ) (y : Fin c → ℂ) :
    2 * ‖∑ i, ∑ j, star (x i) * E i j * y j‖ ≤
      (∑ i, rowLoss X wa wb cr i * ‖x i‖ ^ 2) + ∑ j, colLoss X wa wb cr j * ‖y j‖ ^ 2 := by
  have one : ∀ i j, 2 * ‖star (x i) * E i j * y j‖ ≤
      cr * (wa i).val * (msize (X i j) / (wb j).val) * ‖x i‖ ^ 2 +
      cr * (wb j).val * (msize (X i j) / (wa i).val) * ‖y j‖ ^ 2 := by
    intro i j
    have A := ha i
    have B := hb j
    have m := msize_nonneg (X i j)
    rw [norm_mul, norm_mul, norm_star]
    set a := ‖x i‖
    set b := ‖y j‖
    have a0 : 0 ≤ a := norm_nonneg _
    have b0 : 0 ≤ b := norm_nonneg _
    have h1 : 2 * (a * ‖E i j‖ * b) ≤ cr * msize (X i j) * (2 * a * b) := by
      have := mul_le_mul_of_nonneg_left (hE i j) (show 0 ≤ 2 * a * b by positivity)
      linarith
    have h2 : 2 * a * b ≤ (wa i).val / (wb j).val * a ^ 2 + (wb j).val / (wa i).val * b ^ 2 := by
      have e : (wa i).val / (wb j).val * a ^ 2 + (wb j).val / (wa i).val * b ^ 2 - 2 * a * b =
          ((wa i).val * a - (wb j).val * b) ^ 2 / ((wa i).val * (wb j).val) := by
        field_simp
        ring
      have : 0 ≤ ((wa i).val * a - (wb j).val * b) ^ 2 / ((wa i).val * (wb j).val) := by positivity
      linarith
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 (mul_nonneg hcr m)).trans (le_of_eq ?_))
    field_simp
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun i _ => norm_sum_le _ _)) zero_le_two).trans ?_
  have e1 : ∑ i, rowLoss X wa wb cr i * ‖x i‖ ^ 2 =
      ∑ i, ∑ j, cr * (wa i).val * (msize (X i j) / (wb j).val) * ‖x i‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold rowLoss
    rw [Finset.mul_sum, Finset.sum_mul]
  have e2 : ∑ j, colLoss X wa wb cr j * ‖y j‖ ^ 2 =
      ∑ i, ∑ j, cr * (wb j).val * (msize (X i j) / (wa i).val) * ‖y j‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold colLoss
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [e1, e2, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => one i j

/-- **Contract of `schur_loss`** (lines 175-184), for a pair `X`; `abs_sums` is assumed to give upper bounds
(`AbsSumsUp`). Conclusions 1, 2 and 3 of the page. -/
theorem schur_loss.contract (abs_sums : AbsSums) (hsum : AbsSumsUp abs_sums) (M : ArithModel) {r c : ℕ}
    (X : PairMat .complex r c) (wa : Fin r → Float64Val) (wb : Fin c → Float64Val) (cr : Float64Val)
    (ha : ∀ i, Pow2 (wa i)) (hb : ∀ j, Pow2 (wb j)) (crfin : cr.IsFin) (cr0 : 0 ≤ cr.val)
    (out : (Fin r → Float64Val) × (Fin c → Float64Val)) (hout : out ∈ schur_loss abs_sums M X wa wb cr) :
    (∀ i, (out.1 i).IsFin → 0 ≤ (out.1 i).val ∧
      rowLoss X wa wb cr.val i - ((wa i).val + 1) * etaMin ≤ (out.1 i).val) ∧
    (∀ j, (out.2 j).IsFin → 0 ≤ (out.2 j).val ∧
      colLoss X wa wb cr.val j - ((wb j).val + 1) * etaMin ≤ (out.2 j).val) ∧
    ((∀ i, (out.1 i).IsFin) → X.AllFin) ∧
    (∀ E : Fin r → Fin c → ℂ, (∀ i j, ‖E i j‖ ≤ cr.val * msize (X i j)) → ∀ (x : Fin r → ℂ) (y : Fin c → ℂ),
      2 * ‖∑ i, ∑ j, star (x i) * E i j * y j‖ ≤
        (∑ i, rowLoss X wa wb cr.val i * ‖x i‖ ^ 2) + ∑ j, colLoss X wa wb cr.val j * ‖y j‖ ^ 2) := by
  classical
  unfold schur_loss at hout
  obtain ⟨sums, hs, hp⟩ := Prog.mem_bind.1 hout
  have hp' := Prog.mem_pure.1 hp
  subst hp'
  have facts : (∀ i, NonNegOrInf (sums.1 i) ∧ ((sums.1 i).IsFin →
        (∀ j, (X i j).IsFin) ∧ ∑ j, msize (X i j) / (wb j).val ≤ (sums.1 i).val)) ∧
      (∀ j, NonNegOrInf (sums.2 j) ∧ ((sums.2 j).IsFin → ∑ i, msize (X i j) / (wa i).val ≤ (sums.2 j).val)) := by
    split_ifs at hs with h0
    · have := Prog.mem_pure.1 hs
      subst this
      have empty : ∀ (i : Fin r) (j : Fin c), False := fun i j => by
        rcases Nat.mul_eq_zero.1 h0 with h | h
        · exact absurd i.2 (by omega)
        · exact absurd j.2 (by omega)
      have z : NonNegOrInf float64Zero := nonNegOrInf_of_fin trivial le_rfl
      refine ⟨fun i => ⟨z, fun _ => ⟨fun j => (empty i j).elim, ?_⟩⟩, fun j => ⟨z, fun _ => ?_⟩⟩
      · rw [Finset.sum_eq_zero fun j _ => (empty i j).elim]; exact le_rfl
      · rw [Finset.sum_eq_zero fun i _ => (empty i j).elim]; exact le_rfl
    · have h := hsum r c X _ _ (fun i => (inv_weight M (ha i)).1) (fun j => (inv_weight M (hb j)).1) sums hs
      refine ⟨fun i => ⟨(h.1 i).1, fun f => ?_⟩, fun j => ⟨(h.2 j).1, fun f => ?_⟩⟩
      · obtain ⟨all, le⟩ := (h.1 i).2 f
        refine ⟨fun j => (all j).1, le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) le⟩
        rw [(inv_weight M (hb j)).2 (all j).2, mul_one_div]
      · obtain ⟨all, le⟩ := (h.2 j).2 f
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) le
        rw [(inv_weight M (ha i)).2 (all i), mul_one_div]
  have rows : ∀ i, (M.mul_rn (M.mul_rn (wa i) (M.add_rn (M.mul_rn (sums.1 i) cr) float64Zero)) (SUM_UP M)).IsFin →
      (sums.1 i).IsFin ∧ 0 ≤ (M.mul_rn (M.mul_rn (wa i) (M.add_rn (M.mul_rn (sums.1 i) cr) float64Zero)) (SUM_UP M)).val ∧
      rowLoss X wa wb cr.val i - ((wa i).val + 1) * etaMin ≤
        (M.mul_rn (M.mul_rn (wa i) (M.add_rn (M.mul_rn (sums.1 i) cr) float64Zero)) (SUM_UP M)).val := by
    intro i f
    obtain ⟨sf, a0, al⟩ := last_step M (ha i).pos cr0 (facts.1 i).1 f
    refine ⟨sf, a0, le_trans (sub_le_sub_right ?_ _) al⟩
    have le := ((facts.1 i).2 sf).2
    unfold rowLoss
    calc cr.val * (wa i).val * ∑ j, msize (X i j) / (wb j).val
        ≤ cr.val * (wa i).val * (sums.1 i).val := mul_le_mul_of_nonneg_left le (mul_nonneg cr0 (ha i).pos.le)
      _ = (wa i).val * ((sums.1 i).val * cr.val) := by ring
  refine ⟨fun i f => (rows i f).2, fun j f => ?_, fun all i j => ?_, fun E hE x y => ?_⟩
  · obtain ⟨sf, b0, bl⟩ := last_step M (hb j).pos cr0 (facts.2 j).1 f
    refine ⟨b0, le_trans (sub_le_sub_right ?_ _) bl⟩
    have le := (facts.2 j).2 sf
    unfold colLoss
    calc cr.val * (wb j).val * ∑ i, msize (X i j) / (wa i).val
        ≤ cr.val * (wb j).val * (sums.2 j).val := mul_le_mul_of_nonneg_left le (mul_nonneg cr0 (hb j).pos.le)
      _ = (wb j).val * ((sums.2 j).val * cr.val) := by ring
  · exact ((facts.1 i).2 (rows i (all i)).1).1 j
  · exact schur_form X wa wb (fun i => (ha i).pos) (fun j => (hb j).pos) cr0 E hE x y

/-! ## `subtract_loss`, lines 187-194 -/

/-- The numbers that are added at the place `mu`: line 192 and 193. -/
def lossTerms {L : ℕ} (a0 : ℤ) (positions : List (Fin L → ℤ)) (lam : Fin L → Float64Val) (mu : ℕ) :
    List Float64Val :=
  positions.flatMap fun p => (List.finRange L).flatMap fun r => if p r - a0 = (mu : ℤ) then [lam r] else []

/-- `index_add_` on the card: each number is added to its place with rounding to nearest, in some order (N24). -/
noncomputable def index_add (M : ArithModel) (n : ℕ) {L : ℕ} (a0 : ℤ) (positions : List (Fin L → ℤ))
    (lam : Fin L → Float64Val) : Prog (Fin n → Float64Val) :=
  Prog.any fun v => ∀ mu : Fin n, ∃ l : List Float64Val,
    l.Perm (lossTerms a0 positions lam mu.val) ∧ v mu = l.foldl M.add_rn float64Zero

open Classical in
/-- `clamp(x, min=2^-600)` of line 194, for `x` that is a number. -/
noncomputable def clampLoss (M : ArithModel) : Float64Val → Float64Val
  | .finite v h => if v < (2 : ℝ) ^ (-600 : ℤ) then floorLoss M else .finite v h
  | .posInf => .posInf
  | .negInf => floorLoss M
  | .nan => .nan

/-- One entry of `diag_add_kernel` with sign -1, `front_kernels.cuh:534-537` (`add_to_diagonal`, `arith/front.py:49-55`). -/
noncomputable def diagPair (M : ArithModel) (h l v : Float64Val) : Float64Val × Float64Val :=
  let se := arith.kernels.exact_arith.sum_exact M h (M.mul_rn float64One.neg v)
  arith.kernels.exact_arith.sum_exact M se.1 (arith.kernels.front_kernels.add_rd M l se.2)

/-- `diagPair` is what a thread of the kernel writes. -/
theorem diagPair_thread (M : ArithModel) (hi lo ld : ℤ) (n : ℕ) (p : ℤ) (z : Float64Val) (m : Memory) (i : ℕ)
    (h : i < n) :
    arith.kernels.front_kernels.diag_add_thread M hi lo ld n (some p) z float64One.neg m i =
      [(hi + i * ld, (diagPair M (m (hi + i * ld)) (m (lo + i * ld)) (m (p + i))).1),
       (lo + i * ld, (diagPair M (m (hi + i * ld)) (m (lo + i * ld)) (m (p + i))).2)] := by
  unfold arith.kernels.front_kernels.diag_add_thread diagPair
  rw [if_pos h]
  rfl

/-- `subtract_loss`, lines 187-194. `H` has `n = a1 - a0` rows and its whole diagonal is lowered; a place `p` stands
for the row `p - a0`. The only call has `a0 = 0`, `a1 = n` (line 461). -/
noncomputable def subtract_loss (M : ArithModel) {n L : ℕ} (H : PairMat .real n n) (a0 : ℤ)
    (positions : List (Fin L → ℤ)) (lam : Fin L → Float64Val) : Prog (PairMat .real n n) := do
  Prog.require (∀ r, (lam r).IsFin ∧ 0 ≤ (lam r).val)
  let v ← index_add M n a0 positions lam
  pure (fun i j => if i = j then
    let d := diagPair M (H i j).hi (H i j).lo (clampLoss M (M.mul_rn (v i) (SUM_UP M)))
    ⟨d.1, d.2⟩ else H i j)

/-- One diagonal entry: if the new high word is finite, the number `v` was taken off, rounded down. -/
lemma diag_spec (M : ArithModel) {h l v h' l' : Float64Val} (low : h.IsFin → l.IsFin ∧ |l.val| ≤ 2 * u * |h.val|)
    (out : diagPair M h l v = (h', l')) (fin : h'.IsFin) :
    h.IsFin ∧ l'.IsFin ∧ v.IsFin ∧ h'.val + l'.val ≤ h.val + l.val - v.val ∧ |l'.val| ≤ u * |h'.val| := by
  have hu := u_nn
  have mone : float64One.neg.IsFin ∧ float64One.neg.val = -1 := by
    have : float64One = .finite 1 NSOrbit.LapRnd147Aux1.isF_one := rfl
    rw [this]; exact ⟨trivial, rfl⟩
  unfold diagPair at out
  obtain ⟨s, e, first⟩ : ∃ s e, arith.kernels.exact_arith.sum_exact M h (M.mul_rn float64One.neg v) = (s, e) :=
    ⟨_, _, rfl⟩
  simp only [first] at out
  set x := M.mul_rn float64One.neg v with hx
  have c1 := arith.kernels.exact_arith.sum_exact.contract M first
  have c2 := arith.kernels.exact_arith.sum_exact.contract M out
  obtain ⟨sf, bf, -⟩ := c2.2.1 fin
  obtain ⟨hf, xf, sv⟩ := c1.2.1 sf
  have vf : v.IsFin := (mul_rn_isFin_args M xf).2
  have xv : x.val = -v.val := by
    have g := xf
    rw [hx, mul_rn_finite M mone.1 vf] at g
    rw [hx, mul_rn_finite M mone.1 vf, roundRNVal_val M g, mone.2, neg_one_mul]
    have : M.rn (-v.val) = -v.val := by
      cases v with
      | finite w hw =>
        obtain ⟨a, b, ha, hb, e⟩ := hw.1
        exact rn_of_unbounded M ⟨-a, b, by rwa [abs_neg], hb, by
          show -w = _
          rw [e]; push_cast; ring⟩
      | posInf => exact vf.elim
      | negInf => exact vf.elim
      | nan => exact vf.elim
    exact this
  have rd := arith.kernels.front_kernels.add_rd.contract M (x := l) (y := e) rfl
  have lf := (rd.1 bf).1
  have ef := (rd.1 bf).2.1
  have bsum := (rd.1 bf).2.2
  obtain ⟨-, se, ebound⟩ := c1.2.2.1 ef
  have om : omegaMax < (2 : ℝ) ^ (1024 : ℤ) := omegaMax_lt_two_zpow
  have hb : |h.val| ≤ omegaMax := abs_val_le_omegaMax hf
  have sb : |s.val| ≤ omegaMax := abs_val_le_omegaMax sf
  have size : |l.val + e.val| ≤ 3 * u * (2 : ℝ) ^ (1024 : ℤ) := by
    refine (abs_add_le _ _).trans ?_
    have h1 : |l.val| ≤ 2 * u * (2 : ℝ) ^ (1024 : ℤ) :=
      (low hf).2.trans (mul_le_mul_of_nonneg_left (hb.trans om.le) (by positivity))
    have h2 : |e.val| ≤ u * (2 : ℝ) ^ (1024 : ℤ) :=
      ebound.trans (mul_le_mul_of_nonneg_left (sb.trans om.le) hu)
    linarith
  have top : 3 * u * (2 : ℝ) ^ (1024 : ℤ) ≤ (2 : ℝ) ^ (973 : ℤ) := by
    have e1 : u * (2 : ℝ) ^ (1024 : ℤ) = (2 : ℝ) ^ (971 : ℤ) := by
      unfold u
      rw [← zpow_add₀ (two_ne_zero' ℝ)]; rfl
    have e2 : (2 : ℝ) ^ (973 : ℤ) = (2 : ℝ) ^ (971 : ℤ) * 4 := by
      rw [show (973 : ℤ) = 971 + 2 by norm_num, zpow_add₀ (two_ne_zero' ℝ)]
      norm_num
    have e3 : (0 : ℝ) < (2 : ℝ) ^ (971 : ℤ) := zpow_pos two_pos _
    rw [mul_assoc, e1, e2, mul_comm (3 : ℝ)]
    exact mul_le_mul_of_nonneg_left (by norm_num) e3.le
  have lo973 : (2 : ℝ) ^ (973 : ℤ) < omegaMax :=
    lt_of_lt_of_le (zpow_lt_zpow_right₀ one_lt_two (show (973 : ℤ) < 974 by norm_num))
      (two_zpow_le_omegaMax (by norm_num))
  have bb : |(arith.kernels.front_kernels.add_rd M l e).val| < omegaMax := by
    have range := abs_le.1 (size.trans top)
    have down := (rd.2.2.2.2 lf ef (le_trans (neg_le_neg lo973.le) range.1)).2
    have f973 : IsFloat64 (-(2 : ℝ) ^ (973 : ℤ)) := by
      refine ⟨⟨-1, 973, by norm_num, by norm_num, by push_cast; ring⟩, ?_⟩
      rw [abs_neg, abs_of_pos (by positivity)]; exact lo973.le
    have l1 := down.2 _ f973 range.1
    refine lt_of_le_of_lt (abs_le.2 ⟨l1, down.1.trans range.2⟩) lo973
  have l'f : l'.IsFin := c2.2.2.2.2 fin bb
  obtain ⟨-, tsum, tb⟩ := c2.2.2.1 l'f
  refine ⟨hf, l'f, vf, ?_, tb⟩
  rw [tsum]
  linarith

/-- The sum in any order of numbers `>= 0`, then the factor `SUM_UP` and the least loss. -/
lemma loss_number (M : ArithModel) (terms l : List Float64Val) (perm : l.Perm terms)
    (count : terms.length ≤ 2 ^ 20) (pos : ∀ t ∈ terms, t.IsFin ∧ 0 ≤ t.val)
    (fin : (clampLoss M (M.mul_rn (l.foldl M.add_rn float64Zero) (SUM_UP M))).IsFin) :
    max (terms.map Float64Val.val).sum ((2 : ℝ) ^ (-600 : ℤ)) ≤
      (clampLoss M (M.mul_rn (l.foldl M.add_rn float64Zero) (SUM_UP M))).val := by
  have hu := u_nn
  have eta : (0 : ℝ) < etaMin := by unfold etaMin; positivity
  set S := (terms.map Float64Val.val).sum with hS
  have S0 : 0 ≤ S := List.sum_nonneg fun a ha => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
    exact (pos t ht).2
  have p := SUM_UP_spec M
  have fl := floorLoss_spec M
  have fa := NSOrbit.LapRnd147Aux3.fold_add M l fun t ht => pos t (perm.mem_iff.1 ht)
  rw [(perm.map _).sum_eq, perm.length_eq, ← hS] at fa
  have lam : (fun (acc t : Float64Val) => M.add_rn acc t) = M.add_rn := rfl
  rw [lam] at fa
  set w := l.foldl M.add_rn float64Zero with hw
  set t := (2 : ℝ) ^ (-30 : ℤ) with ht
  have t0 : 0 ≤ t := by positivity
  have mfin : (M.mul_rn w (SUM_UP M)).IsFin ∨ M.mul_rn w (SUM_UP M) = .negInf := by
    cases hm : M.mul_rn w (SUM_UP M) with
    | finite _ _ => exact Or.inl trivial
    | negInf => exact Or.inr rfl
    | posInf => rw [hm] at fin; exact fin.elim
    | nan => rw [hm] at fin; exact fin.elim
  have nn : NonNegOrInf (M.mul_rn w (SUM_UP M)) := by
    refine Common.nonNegOrInf_mul_rn M ?_ (nonNegOrInf_of_fin p.1 (by rw [p.2]; positivity))
    rcases fa with h | ⟨h1, h2, -⟩
    · rw [h]; exact ⟨by simp, fun f => f.elim⟩
    · exact nonNegOrInf_of_fin h1 h2
  have mf : (M.mul_rn w (SUM_UP M)).IsFin := by
    rcases mfin with h | h
    · exact h
    · rw [h] at nn; exact absurd rfl nn.1
  obtain ⟨wf, -⟩ := mul_rn_isFin_args M mf
  have low : (1 - u) ^ terms.length * S ≤ w.val := by
    rcases fa with h | ⟨-, -, h3⟩
    · rw [h] at wf; exact wf.elim
    · exact h3
  have w0 : 0 ≤ w.val := le_trans (mul_nonneg (pow_nonneg (by unfold u; norm_num) _) S0) low
  have mv : (M.mul_rn w (SUM_UP M)).val = M.rn (w.val * (1 + t)) := by
    have g := mf
    rw [mul_rn_finite M wf p.1] at g ⊢
    rw [roundRNVal_val M g, p.2]
  have N : (1 : ℝ) - 2 ^ (-33 : ℤ) ≤ (1 - u) ^ terms.length := by
    have b := one_add_mul_le_pow (a := -u) (by unfold u; norm_num) terms.length
    rw [← sub_eq_add_neg] at b
    refine le_trans ?_ b
    have : (terms.length : ℝ) * u ≤ 2 ^ (-33 : ℤ) := by
      have h1 : (terms.length : ℝ) ≤ 2 ^ 20 := by exact_mod_cast count
      refine (mul_le_mul_of_nonneg_right h1 hu).trans ?_
      unfold u; norm_num
    linarith
  have clamp : (clampLoss M (M.mul_rn w (SUM_UP M))).val =
      max (M.mul_rn w (SUM_UP M)).val ((2 : ℝ) ^ (-600 : ℤ)) := by
    cases hm : M.mul_rn w (SUM_UP M) with
    | finite v hv =>
      simp only [clampLoss]
      split_ifs with h
      · rw [fl.2]; exact (max_eq_right h.le).symm
      · exact (max_eq_left (not_lt.1 h)).symm
    | posInf => rw [hm] at mf; exact mf.elim
    | negInf => rw [hm] at mf; exact mf.elim
    | nan => rw [hm] at mf; exact mf.elim
  rw [clamp]
  refine max_le ?_ (le_max_right _ _)
  rcases le_total S ((2 : ℝ) ^ (-600 : ℤ)) with small | large
  · exact small.trans (le_max_right _ _)
  refine le_trans ?_ (le_max_left _ _)
  rw [mv]
  have h1 := (abs_le.1 (abs_rn_sub_le_of_nonneg M (mul_nonneg w0 (show 0 ≤ 1 + t by linarith)))).1
  have c : 1 + t / 2 ≤ (1 - u) * (1 - 2 ^ (-33 : ℤ)) * (1 + t) := by rw [ht]; unfold u; norm_num
  have h2 : (1 - 2 ^ (-33 : ℤ)) * S ≤ w.val := (mul_le_mul_of_nonneg_right N S0).trans low
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (1 - u) * (1 + t) by
    have : 0 ≤ 1 - u := by unfold u; norm_num
    positivity)
  have h4 := mul_le_mul_of_nonneg_right c S0
  have h5 : etaMin / 2 ≤ t / 2 * S := by
    have a : etaMin ≤ t * S := by
      have h6 : etaMin ≤ t * (2 : ℝ) ^ (-600 : ℤ) := by
        rw [ht]; unfold etaMin
        rw [← zpow_add₀ (two_ne_zero' ℝ)]
        exact zpow_le_zpow_right₀ one_le_two (by norm_num)
      exact h6.trans (mul_le_mul_of_nonneg_left large t0)
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right a zero_le_two
  have e1 : (1 - u) * (1 + t) * ((1 - 2 ^ (-33 : ℤ)) * S) = (1 - u) * (1 - 2 ^ (-33 : ℤ)) * (1 + t) * S := by ring
  have e2 : (1 - u) * (1 + t) * w.val = w.val * (1 + t) - u * (w.val * (1 + t)) := by ring
  have e3 : (1 + t / 2) * S = S + t / 2 * S := by ring
  have s1 : (1 - u) * (1 + t) * w.val - etaMin / 2 ≤ M.rn (w.val * (1 + t)) := by
    rw [e2]; linarith only [h1]
  rw [e1] at h3
  have s2 : (1 + t / 2) * S - etaMin / 2 ≤ M.rn (w.val * (1 + t)) :=
    le_trans (sub_le_sub_right (le_trans h4 h3) _) s1
  rw [e3] at s2
  exact chain_loss S t (etaMin / 2) _ s2 h5

/-- **Contract of `subtract_loss`** (lines 187-194). Each place is met at most `2^20` times and the old low word on the
diagonal is small where the high word is finite, as on the page. `v` is the exact sum of the losses of a place. -/
theorem subtract_loss.contract (M : ArithModel) {n L : ℕ} (H : PairMat .real n n) (a0 : ℤ)
    (positions : List (Fin L → ℤ)) (lam : Fin L → Float64Val)
    (count : ∀ mu < n, (lossTerms a0 positions lam mu).length ≤ 2 ^ 20)
    (low : ∀ i : Fin n, LowAt (2 * u) (H i i).hi (H i i).lo)
    (res : PairMat .real n n) (out : res ∈ subtract_loss M H a0 positions lam) :
    (∀ r, (lam r).IsFin ∧ 0 ≤ (lam r).val) ∧
    (∀ i j, i ≠ j → res i j = H i j) ∧
    ∀ i : Fin n, Float64Val.IsFin (res i i).hi →
      Float64Val.IsFin (H i i).hi ∧ Float64Val.IsFin (res i i).lo ∧
      Float64Val.val (res i i).hi + Float64Val.val (res i i).lo ≤
        Float64Val.val (H i i).hi + Float64Val.val (H i i).lo -
          max ((lossTerms a0 positions lam i).map Float64Val.val).sum ((2 : ℝ) ^ (-600 : ℤ)) ∧
      |Float64Val.val (res i i).lo| ≤ u * |Float64Val.val (res i i).hi| := by
  unfold subtract_loss at out
  obtain ⟨_, hreq, out⟩ := Prog.mem_bind.1 out
  have req := (Prog.mem_require.1 hreq)
  obtain ⟨v, hv, out⟩ := Prog.mem_bind.1 out
  have out' := Prog.mem_pure.1 out
  subst out'
  refine ⟨req, fun i j h => if_neg h, fun i fin => ?_⟩
  simp only [if_pos rfl] at fin ⊢
  obtain ⟨l, perm, hl⟩ := hv i
  have d := diag_spec M (low i) rfl fin
  have pos : ∀ t ∈ lossTerms a0 positions lam i, t.IsFin ∧ 0 ≤ t.val := by
    intro t ht
    unfold lossTerms at ht
    simp only [List.mem_flatMap] at ht
    obtain ⟨p, -, r, -, h⟩ := ht
    split_ifs at h
    · rw [List.mem_singleton] at h
      exact h ▸ req r
    · exact absurd h List.not_mem_nil
  have vfin := d.2.2.1
  rw [hl] at vfin
  have ln := loss_number M _ l perm (count i i.2) pos vfin
  rw [← hl] at ln
  refine ⟨d.1, d.2.1, ?_, d.2.2.2.2⟩
  have := d.2.2.2.1
  exact this.trans (sub_le_sub_left ln _)


theorem schur_loss.exists_result (abs_sums : AbsSums) (total : ∀ r c X row_w col_w, ∃ out, out ∈ abs_sums r c X row_w col_w)
    (M : ArithModel) {r c : ℕ} (X : PairMat .complex r c) (wa : Fin r → Float64Val) (wb : Fin c → Float64Val)
    (cr : Float64Val) : ∃ out, out ∈ schur_loss abs_sums M X wa wb cr := by
  classical
  unfold schur_loss
  by_cases h0 : r * c = 0
  · exact ⟨_, Prog.mem_bind.2 ⟨_, by rw [if_pos h0]; exact Prog.mem_pure.2 rfl, Prog.mem_pure.2 rfl⟩⟩
  · obtain ⟨s, hs⟩ := total r c X (fun i => M.div_rn float64One (wa i)) (fun j => M.div_rn float64One (wb j))
    exact ⟨_, Prog.mem_bind.2 ⟨s, by rw [if_neg h0]; exact hs, Prog.mem_pure.2 rfl⟩⟩

theorem subtract_loss.exists_result (M : ArithModel) {n L : ℕ} (H : PairMat .real n n) (a0 : ℤ)
    (positions : List (Fin L → ℤ)) (lam : Fin L → Float64Val) (h : ∀ r, (lam r).IsFin ∧ 0 ≤ (lam r).val) :
    ∃ res, res ∈ subtract_loss M H a0 positions lam := by
  obtain ⟨v, hv⟩ : ∃ v, v ∈ index_add M n a0 positions lam :=
    ⟨fun mu => (lossTerms a0 positions lam mu.val).foldl M.add_rn float64Zero,
      fun mu => ⟨_, List.Perm.refl _, rfl⟩⟩
  unfold subtract_loss
  exact ⟨_, Prog.mem_bind.2 ⟨(), Prog.mem_require.2 h, Prog.mem_bind.2 ⟨v, hv, Prog.mem_pure.2 rfl⟩⟩⟩

/-! ## `RealBlockZero.real_leaf`, lines 442-462 -/

/-- One piece of a leaf: the Hermitian pair `S` of `m` rows (line 453), the places and signs of `positions` (line 452)
and the column weights of lines 455-457. -/
structure Piece where
  m : ℕ
  S : PairMat .complex m m
  pa : Fin 2 → Fin m → ℤ
  sa : Fin m → ℝ
  w : Fin m → Float64Val

/-- What the page assumes of a piece, for a leaf of `n` real unknowns. `herm` is line 453, `low` is conclusion 3 of
`congruence_pair`, `distinct` and `one_part` are conclusions 2 and 3 of `positions`, `weight` and `large` are `column_weights_of` with the least weight of
line 457. -/
structure Piece.Ok (n : ℕ) (q : Piece) : Prop where
  sign : ∀ r, q.sa r = 1 ∨ q.sa r = -1
  herm : ∀ r r2, (cpart (q.S r r2).hi 0).val = (cpart (q.S r2 r).hi 0).val ∧
    (cpart (q.S r r2).hi 1).val = -(cpart (q.S r2 r).hi 1).val ∧
    (cpart (q.S r r2).lo 0).val = (cpart (q.S r2 r).lo 0).val ∧
    (cpart (q.S r r2).lo 1).val = -(cpart (q.S r2 r).lo 1).val
  low : ∀ r r2 c, LowAt (2 * u) (cpart (q.S r r2).hi c) (cpart (q.S r r2).lo c)
  distinct : ∀ p r r2 (i : Fin n), q.sa r = q.sa r2 → q.pa p r = (i.val : ℤ) → q.pa p r2 = (i.val : ℤ) → r = r2
  one_part : ∀ r r2 (i : Fin n), q.pa 0 r = (i.val : ℤ) → q.pa 1 r2 ≠ (i.val : ℤ)
  weight : ∀ r, Pow2 (q.w r)
  large : ∀ r, 1 < (q.w r).val → (q.w r).val ^ 2 ≤ 8 * |(cpart (q.S r r).hi 0).val|

/-- The summands of the entry `(i, j)` from one piece. -/
noncomputable def Piece.addends (q : Piece) (i j : ℕ) : List Addend :=
  cells.block_zero.addends q.S q.pa q.sa q.pa q.sa 1 i j

/-- Lines 447-454: zeros, then `add_real_form` for each piece. -/
noncomputable def real_leaf_sum (M : ArithModel) (n : ℕ) (pieces : List Piece) : PairMat .real n n :=
  pieces.foldl (fun H q => add_real_form M H q.S q.pa q.sa q.pa q.sa 1) (fun _ _ => ⟨float64Zero, float64Zero⟩)

/-- Line 460: the loss of one row. -/
noncomputable def leaf_loss (M : ArithModel) (a b : Float64Val) : Float64Val := M.mul_rn (M.add_rn a b) (SUM_UP M)

/-- `RealBlockZero.real_leaf`, lines 447-462: the sums, then for each piece the losses of `schur_loss` with the
constant `CR`, taken off by `subtract_loss`. -/
noncomputable def RealBlockZero.real_leaf (abs_sums : AbsSums) (M : ArithModel) (n : ℕ) (pieces : List Piece) :
    Prog (PairMat .real n n) :=
  pieces.foldlM (fun H q => do
    let ab ← schur_loss abs_sums M q.S q.w q.w (CR M)
    subtract_loss M H 0 [q.pa 0, q.pa 1] (fun r => leaf_loss M (ab.1 r) (ab.2 r))) (real_leaf_sum M n pieces)

/-- One entry of the sums: the chain of the summands, started at `(0, 0)`. -/
noncomputable def chain (M : ArithModel) (l : List Addend) : Float64Val × Float64Val :=
  l.foldl (step M) (float64Zero, float64Zero)

lemma sum_entry (M : ArithModel) (n : ℕ) (pieces : List Piece) (i j : Fin n) :
    (real_leaf_sum M n pieces i j).hi = (chain M (pieces.flatMap fun q => q.addends i j)).1 ∧
    (real_leaf_sum M n pieces i j).lo = (chain M (pieces.flatMap fun q => q.addends i j)).2 := by
  have h : ∀ (l : List Piece) (H : PairMat .real n n),
      ((l.foldl (fun H q => add_real_form M H q.S q.pa q.sa q.pa q.sa 1) H i j).hi,
       (l.foldl (fun H q => add_real_form M H q.S q.pa q.sa q.pa q.sa 1) H i j).lo) =
      (l.flatMap fun q => q.addends i j).foldl (step M) ((H i j).hi, (H i j).lo) := by
    intro l
    induction l with
    | nil => intro H; rfl
    | cons q l ih =>
      intro H
      rw [List.foldl_cons, ih, List.flatMap_cons, List.foldl_append]
      rfl
  have := h pieces (fun _ _ => ⟨float64Zero, float64Zero⟩)
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

/-- A summand that `scaled_sum` can take. -/
def Addend.Ok (a : Addend) : Prop :=
  a.scale.IsFin ∧ (a.scale.val = 1 ∨ a.scale.val = -1) ∧ LowAt (4 * u) a.x a.xl

/-- **Error of one entry** (page, "Why"): at most four summands, started at `(0, 0)`. -/
lemma chain_spec (M : ArithModel) (l : List Addend) (ok : ∀ a ∈ l, a.Ok) (len : l.length ≤ 4)
    (fin : (chain M l).1.IsFin) :
    (chain M l).2.IsFin ∧ |(chain M l).2.val| ≤ u * |(chain M l).1.val| ∧
    |(chain M l).1.val + (chain M l).2.val - (l.map Addend.value).sum| ≤
      27 * u ^ 2 * (1 + 2 ^ (-40 : ℤ)) * (l.map fun a => |a.x.val|).sum := by
  have hu := u_nn
  have hu1 := u_small
  set C := 9 * u ^ 2 * (1 + u) * (1 + 6 * u) with hC
  have C0 : 0 ≤ C := by positivity
  have main : ∀ l : List Addend, (∀ a ∈ l, a.Ok) → l.length ≤ 4 → (chain M l).1.IsFin →
      (chain M l).2.IsFin ∧ |(chain M l).2.val| ≤ u * |(chain M l).1.val| ∧
      |(chain M l).1.val + (chain M l).2.val - (l.map Addend.value).sum| ≤
        C * ((l.length : ℝ) - if l = [] then 0 else 1) * (l.map fun a => |a.x.val|).sum ∧
      |(chain M l).1.val| ≤ (1 + 6 * u) * (l.map fun a => |a.x.val|).sum ∧
      (l = [] → chain M l = (float64Zero, float64Zero)) ∧ (∀ b ∈ l, b.x.IsFin) := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      intro _ _ _
      refine ⟨trivial, ?_, ?_, ?_, fun _ => rfl, fun b hb => absurd hb List.not_mem_nil⟩ <;>
        simp [chain, float64Zero, Float64Val.val]
    | append_singleton l a ih =>
      intro ok len fin
      have oka : a.Ok := ok a (by simp)
      have split : chain M (l ++ [a]) = step M (chain M l) a := by
        unfold chain
        rw [List.foldl_append]; rfl
      rw [split] at fin ⊢
      obtain ⟨h, hl⟩ : ∃ p, p = step M (chain M l) a := ⟨_, rfl⟩
      rw [← hl] at fin ⊢
      have len' : l.length + 1 ≤ 4 := by simpa using len
      -- the step
      have spec := fun low => scaled_pair_spec M (o := (chain M l).1) (ol := (chain M l).2) (h := h.1) (l := h.2)
        oka.1 oka.2.1 low oka.2.2 hl.symm
      have before : (chain M l).1.IsFin := by
        by_contra nf
        have low : (chain M l).1.IsFin → (chain M l).2.IsFin ∧ |(chain M l).2.val| ≤ 2 * u * |(chain M l).1.val| :=
          fun f => absurd f nf
        exact nf ((spec low).2.1 fin).1
      obtain ⟨lf, lb, err, hb, empty, xs⟩ := ih (fun b hb => ok b (by simp [hb])) (by omega) before
      have low : (chain M l).1.IsFin → (chain M l).2.IsFin ∧ |(chain M l).2.val| ≤ 2 * u * |(chain M l).1.val| :=
        fun _ => ⟨lf, lb.trans (by have := abs_nonneg (chain M l).1.val; nlinarith)⟩
      obtain ⟨s1, s2, s3, s4, s5⟩ := spec low
      have xfin : a.x.IsFin := by
        by_cases hx : a.x = float64Zero
        · rw [hx]; trivial
        · exact ((s2 fin).2 hx).2.1
      have xl0 : a.x = float64Zero → a.value = 0 := by
        intro hx
        have := (oka.2.2 xfin).2
        rw [hx, zero_val, abs_zero, mul_zero] at this
        unfold Addend.value
        rw [hx, zero_val, abs_nonpos_iff.1 this]; ring
      set X := (l.map fun a => |a.x.val|).sum with hX
      have X0 : 0 ≤ X := List.sum_nonneg fun t ht => by
        obtain ⟨b, -, rfl⟩ := List.mem_map.1 ht
        exact abs_nonneg _
      have sumX : ((l ++ [a]).map fun a => |a.x.val|).sum = X + |a.x.val| := by simp [hX]
      have sumV : ((l ++ [a]).map Addend.value).sum = (l.map Addend.value).sum + a.value := by simp
      have x0 := abs_nonneg a.x.val
      have ne : l ++ [a] ≠ [] := by simp
      rw [sumX, sumV, if_neg ne]
      have res_low : h.2.IsFin ∧ |h.2.val| ≤ u * |h.1.val| := by
        by_cases hx : a.x = float64Zero
        · obtain ⟨e1, e2⟩ := s1 hx
          rw [e1, e2]; exact ⟨lf, lb⟩
        · exact ⟨(s3 fin).1, (s4 fin hx).2⟩
      -- the error
      have step_err : |h.1.val + h.2.val - ((chain M l).1.val + (chain M l).2.val) - a.value| ≤
          if l = [] then 0 else 9 * u ^ 2 * (1 + u) * (|(chain M l).1.val| + |a.x.val|) := by
        by_cases hx : a.x = float64Zero
        · obtain ⟨e1, e2⟩ := s1 hx
          rw [e1, e2, xl0 hx, sub_self, sub_zero, abs_zero]
          split_ifs
          · exact le_rfl
          · positivity
        · split_ifs with he
          · have z := empty he
            have e := s5 fin (by rw [z]) (by rw [z])
            rw [z]
            unfold Addend.value
            rw [← e]
            simp [zero_val]
          · exact (s4 fin hx).1
      have err' : |h.1.val + h.2.val - ((l.map Addend.value).sum + a.value)| ≤
          C * (l.length : ℝ) * (X + |a.x.val|) := by
        have re : h.1.val + h.2.val - ((l.map Addend.value).sum + a.value) =
            (h.1.val + h.2.val - ((chain M l).1.val + (chain M l).2.val) - a.value) +
            ((chain M l).1.val + (chain M l).2.val - (l.map Addend.value).sum) := by ring
        rw [re]
        refine (abs_add_le _ _).trans ?_
        by_cases he : l = []
        · rw [if_pos he] at step_err
          rw [if_pos he] at err
          have : (l.length : ℝ) = 0 := by simp [he]
          rw [this] at err ⊢
          simp only [sub_zero, mul_zero, zero_mul] at err ⊢
          linarith
        · rw [if_neg he] at step_err
          rw [if_neg he] at err
          have s : 9 * u ^ 2 * (1 + u) * (|(chain M l).1.val| + |a.x.val|) ≤ C * (X + |a.x.val|) := by
            have t : |(chain M l).1.val| + |a.x.val| ≤ (1 + 6 * u) * (X + |a.x.val|) := by
              have : |a.x.val| ≤ (1 + 6 * u) * |a.x.val| := le_mul_of_one_le_left x0 (by linarith)
              rw [mul_add]; exact add_le_add hb this
            refine (mul_le_mul_of_nonneg_left t (by positivity)).trans (le_of_eq ?_)
            rw [hC]; ring
          have e : C * ((l.length : ℝ) - 1) * X ≤ C * ((l.length : ℝ) - 1) * (X + |a.x.val|) := by
            have n1 : (1 : ℝ) ≤ l.length := by
              exact_mod_cast List.length_pos_iff.2 he
            exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg C0 (by linarith))
          have id : C * (X + |a.x.val|) + C * ((l.length : ℝ) - 1) * (X + |a.x.val|) =
              C * (l.length : ℝ) * (X + |a.x.val|) := by ring
          linarith
      have finx : ∀ b ∈ l ++ [a], b.Ok ∧ b.x.IsFin := by
        intro b hb
        refine ⟨ok b hb, ?_⟩
        rcases List.mem_append.1 hb with hb | hb
        · exact xs b hb
        · rw [List.mem_singleton] at hb
          rw [hb]; exact xfin
      have llen : ((l ++ [a]).length : ℝ) - 1 = (l.length : ℝ) := by simp
      refine ⟨res_low.1, res_low.2, by rw [llen]; exact err', ?_, fun h => absurd h ne,
        fun b hb => (finx b hb).2⟩
      -- the size of the new high word
      have one : ∀ b : Addend, b.Ok → b.x.IsFin → |b.value| ≤ (1 + 4 * u) * |b.x.val| := by
        intro b okb bf
        have s : |b.scale.val| = 1 := by rcases okb.2.1 with s | s <;> rw [s] <;> norm_num
        unfold Addend.value
        rw [abs_mul, s, one_mul]
        refine (abs_add_le _ _).trans ?_
        have := (okb.2.2 bf).2
        linarith
      have all : ∀ (l : List Addend), (∀ b ∈ l, b.Ok ∧ b.x.IsFin) →
          |(l.map Addend.value).sum| ≤ (1 + 4 * u) * (l.map fun a => |a.x.val|).sum := by
        intro l
        induction l with
        | nil => simp
        | cons b l ih =>
          intro hb
          simp only [List.map_cons, List.sum_cons]
          refine (abs_add_le _ _).trans ?_
          rw [mul_add]
          exact add_le_add (one b (hb b (by simp)).1 (hb b (by simp)).2)
            (ih fun c hc => hb c (by simp [hc]))
      have vX : |(l.map Addend.value).sum + a.value| ≤ (1 + 4 * u) * (X + |a.x.val|) := by
        have := all (l ++ [a]) finx
        rwa [sumV, sumX] at this
      have X1 : 0 ≤ X + |a.x.val| := by linarith
      have E : C * (l.length : ℝ) * (X + |a.x.val|) ≤ 3 * C * (X + |a.x.val|) := by
        have : (l.length : ℝ) ≤ 3 := by exact_mod_cast (show l.length ≤ 3 by omega)
        refine mul_le_mul_of_nonneg_right ?_ X1
        have := mul_le_mul_of_nonneg_left this C0
        linarith
      have h1 : |h.1.val + h.2.val| ≤ (1 + 4 * u + 3 * C) * (X + |a.x.val|) := by
        have re : h.1.val + h.2.val = ((l.map Addend.value).sum + a.value) +
            (h.1.val + h.2.val - ((l.map Addend.value).sum + a.value)) := by ring
        rw [re]
        refine (abs_add_le _ _).trans ?_
        have e : (1 + 4 * u + 3 * C) * (X + |a.x.val|) =
            (1 + 4 * u) * (X + |a.x.val|) + 3 * C * (X + |a.x.val|) := by ring
        linarith
      have h2 : (1 - u) * |h.1.val| ≤ |h.1.val + h.2.val| := by
        have t : |h.1.val| ≤ |h.1.val + h.2.val| + |h.2.val| := by
          have := abs_sub_abs_le_abs_add h.1.val h.2.val
          linarith
        have := res_low.2
        linarith
      have k : 1 + 4 * u + 3 * C ≤ (1 - u) * (1 + 6 * u) := by rw [hC]; unfold u; norm_num
      have h3 := h2.trans (h1.trans (mul_le_mul_of_nonneg_right k X1))
      rw [mul_assoc] at h3
      exact le_of_mul_le_mul_left h3 (by unfold u; norm_num)
  obtain ⟨a, b, c, -, -, -⟩ := main l ok len fin
  refine ⟨a, b, c.trans (mul_le_mul_of_nonneg_right ?_ ?_)⟩
  · have n3 : ((l.length : ℝ) - if l = [] then 0 else 1) ≤ 3 := by
      have : (l.length : ℝ) ≤ 4 := by exact_mod_cast len
      split_ifs with h
      · simp [h]
      · linarith
    refine (mul_le_mul_of_nonneg_left n3 C0).trans ?_
    rw [hC]; unfold u; norm_num
  · exact List.sum_nonneg fun t ht => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 ht
      exact abs_nonneg _


lemma Piece.addends_ok {n : ℕ} {q : Piece} (ok : q.Ok n) (i j : ℕ) : ∀ a ∈ q.addends i j, a.Ok := by
  intro a ha
  unfold Piece.addends cells.block_zero.addends at ha
  simp only [List.mem_flatMap, List.mem_finRange, true_and] at ha
  obtain ⟨p, p2, s0, -, s1, -, r, r2, h⟩ := ha
  split_ifs at h
  swap
  · exact absurd h List.not_mem_nil
  rw [List.mem_singleton] at h
  subst h
  have s : (re_part p p2 (q.sa r) (q.sa r2)).2 = 1 ∨ (re_part p p2 (q.sa r) (q.sa r2)).2 = -1 := by
    unfold re_part
    rcases ok.sign r with h1 | h1 <;> rcases ok.sign r2 with h2 | h2 <;> split_ifs <;> simp [h1, h2]
  have s' : 1 * (re_part p p2 (q.sa r) (q.sa r2)).2 = 1 ∨ 1 * (re_part p p2 (q.sa r) (q.sa r2)).2 = -1 := by
    rwa [one_mul]
  have us := unit_scale_spec s'
  refine ⟨us.1, ?_, fun f => ?_⟩
  · show (unit_scale _).val = 1 ∨ (unit_scale _).val = -1
    rw [us.2]; exact s'
  · have h := ok.low r r2 (re_part p p2 (q.sa r) (q.sa r2)).1 f
    exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) u_nn) (abs_nonneg _))⟩

/-- A number made from the summands is the same for `(i, j)` and `(j, i)`. -/
lemma Piece.addends_symm {n : ℕ} {q : Piece} (ok : q.Ok n) (g : Addend → ℝ)
    (hg : ∀ p p2 r r2, g (addend q.S q.sa q.sa 1 p p2 r r2) = g (addend q.S q.sa q.sa 1 p2 p r2 r)) (i j : ℕ) :
    ((q.addends i j).map g).sum = ((q.addends j i).map g).sum := by
  unfold Piece.addends
  rw [addends_sum, addends_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p2 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r2 _ => ?_
  rw [hg]
  exact if_congr and_comm rfl rfl

lemma Piece.value_symm {n : ℕ} {q : Piece} (ok : q.Ok n) (p p2 : Fin 2) (r r2 : Fin q.m) :
    (addend q.S q.sa q.sa 1 p p2 r r2).value = (addend q.S q.sa q.sa 1 p2 p r2 r).value ∧
    |(addend q.S q.sa q.sa 1 p p2 r r2).x.val| = |(addend q.S q.sa q.sa 1 p2 p r2 r).x.val| := by
  have h := ok.herm r r2
  rw [re_part_value q.S q.sa q.sa ok.sign ok.sign, re_part_value q.S q.sa q.sa ok.sign ok.sign]
  simp only [addend]
  have two : ∀ p : Fin 2, p = 0 ∨ p = 1 := fun p => by omega
  rcases two p with rfl | rfl <;> rcases two p2 with rfl | rfl <;>
    simp [re_part, h.1, h.2.1, h.2.2.1, h.2.2.2, abs_neg] <;> (try ring_nf) <;> (try exact Or.inl trivial)

/-- `T_ij`: the exact sum of the summands of an entry. -/
noncomputable def entry_sum (pieces : List Piece) (i j : ℕ) : ℝ :=
  ((pieces.flatMap fun q => q.addends i j).map Addend.value).sum

/-- `X_ij`: the sum of the moduli of the high words of the summands. -/
noncomputable def entry_size (pieces : List Piece) (i j : ℕ) : ℝ :=
  ((pieces.flatMap fun q => q.addends i j).map fun a => |a.x.val|).sum

lemma flat_sum {α β : Type*} (l : List α) (f : α → List β) (g : β → ℝ) :
    ((l.flatMap f).map g).sum = (l.map fun q => ((f q).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

lemma pieces_symm {n : ℕ} {pieces : List Piece} (ok : ∀ q ∈ pieces, q.Ok n) (i j : ℕ) :
    entry_sum pieces i j = entry_sum pieces j i ∧ entry_size pieces i j = entry_size pieces j i := by
  unfold entry_sum entry_size
  rw [flat_sum, flat_sum, flat_sum, flat_sum]
  constructor
  · refine congrArg List.sum (List.map_congr_left fun q hq => ?_)
    exact Piece.addends_symm (ok q hq) _ (fun p p2 r r2 => (Piece.value_symm (ok q hq) p p2 r r2).1) i j
  · refine congrArg List.sum (List.map_congr_left fun q hq => ?_)
    exact Piece.addends_symm (ok q hq) _ (fun p p2 r r2 => (Piece.value_symm (ok q hq) p p2 r r2).2) i j

/-- The sums before the losses. -/
lemma sum_spec (M : ArithModel) {n : ℕ} {pieces : List Piece} (ok : ∀ q ∈ pieces, q.Ok n)
    (four : ∀ i j : Fin n, (pieces.flatMap fun q => q.addends i j).length ≤ 4) (i j : Fin n)
    (fin : Float64Val.IsFin (real_leaf_sum M n pieces i j).hi) :
    Float64Val.IsFin (real_leaf_sum M n pieces i j).lo ∧
    |Float64Val.val (real_leaf_sum M n pieces i j).lo| ≤
      u * |Float64Val.val (real_leaf_sum M n pieces i j).hi| ∧
    |Float64Val.val (real_leaf_sum M n pieces i j).hi + Float64Val.val (real_leaf_sum M n pieces i j).lo -
      entry_sum pieces i j| ≤ 27 * u ^ 2 * (1 + 2 ^ (-40 : ℤ)) * entry_size pieces i j := by
  have e := sum_entry M n pieces i j
  rw [e.1] at fin ⊢
  rw [e.2]
  refine chain_spec M _ (fun a ha => ?_) (four i j) fin
  obtain ⟨q, hq, ha⟩ := List.mem_flatMap.1 ha
  exact Piece.addends_ok (ok q hq) i j a ha

lemma look_nonneg {n : ℕ} {f : Fin n → ℝ} (hf : ∀ i, 0 ≤ f i) (z : ℤ) : 0 ≤ look f z :=
  Finset.sum_nonneg fun i _ => by split_ifs <;> simp [hf i]

lemma look_sq {n : ℕ} (x : Fin n → ℝ) (z : ℤ) :
    (look (fun i => |x i|) z) ^ 2 = look (fun i => x i ^ 2) z := by
  unfold look
  by_cases h : ∃ i : Fin n, z = (i.val : ℤ)
  · obtain ⟨i, hi⟩ := h
    have other : ∀ j : Fin n, j ≠ i → ¬ z = (j.val : ℤ) := fun j hj hz => by
      exact hj (Fin.ext (by omega))
    rw [Finset.sum_eq_single i (fun j _ hj => if_neg (other j hj)) (by simp),
      Finset.sum_eq_single i (fun j _ hj => if_neg (other j hj)) (by simp), if_pos hi, if_pos hi, sq_abs]
  · rw [Finset.sum_eq_zero fun j _ => if_neg fun hz => h ⟨j, hz⟩,
      Finset.sum_eq_zero fun j _ => if_neg fun hz => h ⟨j, hz⟩]
    ring

lemma lossTerms_sum {L : ℕ} (pa : Fin 2 → Fin L → ℤ) (lam : Fin L → Float64Val) (mu : ℕ) (g : Float64Val → ℝ) :
    ((lossTerms 0 [pa 0, pa 1] lam mu).map g).sum =
      ∑ p : Fin 2, ∑ r, if pa p r = (mu : ℤ) then g (lam r) else 0 := by
  have one : ∀ p : Fin L → ℤ, (((List.finRange L).flatMap fun r =>
      if p r - 0 = (mu : ℤ) then [lam r] else []).map g).sum = ∑ r, if p r = (mu : ℤ) then g (lam r) else 0 := by
    intro p
    rw [sum_flat]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [sub_zero]
    split_ifs <;> simp
  unfold lossTerms
  rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append,
    List.sum_append, one, one, Fin.sum_univ_two]

/-- A place is met by at most two rows of a piece, one of each sign, and only for one `p`. -/
lemma two_rows {n : ℕ} {q : Piece} (ok : q.Ok n) (i : Fin n) :
    ∑ p : Fin 2, ∑ r, (if q.pa p r = (i.val : ℤ) then (1 : ℝ) else 0) ≤ 2 := by
  have one : ∀ p : Fin 2, ∑ r, (if q.pa p r = (i.val : ℤ) then (1 : ℝ) else 0) ≤ 2 := by
    intro p
    rw [Finset.sum_boole]
    have : (Finset.univ.filter fun r => q.pa p r = (i.val : ℤ)).card ≤ (Finset.univ : Finset Bool).card := by
      refine Finset.card_le_card_of_injOn (fun r => decide (q.sa r = 1)) (fun _ _ => Finset.mem_univ _) ?_
      intro a ha b hb e
      have same : q.sa a = q.sa b := by
        have e' : q.sa a = 1 ↔ q.sa b = 1 := decide_eq_decide.1 e
        rcases ok.sign a with ha1 | ha1 <;> rcases ok.sign b with hb1 | hb1
        · rw [ha1, hb1]
        · exact absurd (e'.1 ha1) (by rw [hb1]; norm_num)
        · exact absurd (e'.2 hb1) (by rw [ha1]; norm_num)
        · rw [ha1, hb1]
      rw [Finset.coe_filter] at ha hb
      exact ok.distinct p a b i same ha.2 hb.2
    exact_mod_cast this
  have none : ∀ p : Fin 2, (∀ r, q.pa p r ≠ (i.val : ℤ)) →
      ∑ r, (if q.pa p r = (i.val : ℤ) then (1 : ℝ) else 0) = 0 := fun p h =>
    Finset.sum_eq_zero fun r _ => if_neg (h r)
  rw [Fin.sum_univ_two]
  by_cases h : ∃ r, q.pa 0 r = (i.val : ℤ)
  · obtain ⟨r, hr⟩ := h
    rw [none 1 fun r2 => ok.one_part r r2 i hr, add_zero]
    exact one 0
  · rw [none 0 fun r hr => h ⟨r, hr⟩, zero_add]
    exact one 1

/-- The form of the moduli of one piece is at most the two sides of `schur_loss`. -/
lemma size_form {n : ℕ} {q : Piece} (ok : q.Ok n) (x : Fin n → ℝ) {cr : ℝ} (hcr : 0 < cr) :
    ∑ i : Fin n, ∑ j : Fin n, |x i| * |x j| * ((q.addends i j).map fun a => |a.x.val|).sum ≤
      (1 / (2 * cr)) * ∑ r, (rowLoss q.S q.w q.w cr r + colLoss q.S q.w q.w cr r) *
        ∑ p : Fin 2, (look (fun i => |x i|) (q.pa p r)) ^ 2 := by
  set y := fun i => |x i| with hy
  have y0 : ∀ i, 0 ≤ y i := fun i => abs_nonneg _
  have form : ∑ i : Fin n, ∑ j : Fin n, |x i| * |x j| * ((q.addends i j).map fun a => |a.x.val|).sum =
      ∑ r, ∑ r2, ∑ p : Fin 2, ∑ p2 : Fin 2,
        look y (q.pa p r) * look y (q.pa p2 r2) * |(addend q.S q.sa q.sa 1 p p2 r r2).x.val| :=
    addends_form q.S q.pa q.sa q.pa q.sa 1 y y (fun a => |a.x.val|)
  rw [form]
  set α := fun (p : Fin 2) (r : Fin q.m) => look y (q.pa p r) with hα
  set s := fun r => ∑ p : Fin 2, α p r ^ 2 with hs
  have wpos : ∀ r, 0 < (q.w r).val := fun r => (ok.weight r).pos
  have one : ∀ r r2, ∑ p : Fin 2, ∑ p2 : Fin 2, α p r * α p2 r2 * |(addend q.S q.sa q.sa 1 p p2 r r2).x.val| ≤
      msize (q.S r r2) * ((q.w r).val / (q.w r2).val) / 2 * s r +
      msize (q.S r r2) * ((q.w r2).val / (q.w r).val) / 2 * s r2 := by
    intro r r2
    have val : ∀ p p2 : Fin 2, |(addend q.S q.sa q.sa 1 p p2 r r2).x.val| =
        |(cpart (q.S r r2).hi (if p = p2 then 0 else 1)).val| := by
      intro p p2
      have two : ∀ p : Fin 2, p = 0 ∨ p = 1 := fun p => by omega
      rcases two p with rfl | rfl <;> rcases two p2 with rfl | rfl <;> simp [addend, re_part]
    simp only [val, Fin.sum_univ_two, hs]
    simp only [if_pos rfl, show ¬ (0 : Fin 2) = 1 by decide, show ¬ (1 : Fin 2) = 0 by decide, if_false, if_true]
    set R := |(cpart (q.S r r2).hi 0).val| with hR
    set I := |(cpart (q.S r r2).hi 1).val| with hI
    have RI : R + I ≤ msize (q.S r r2) := by
      unfold msize
      have := abs_nonneg (cpart (q.S r r2).lo 0).val
      have := abs_nonneg (cpart (q.S r r2).lo 1).val
      linarith
    set t := (q.w r).val / (q.w r2).val with ht
    have t0 : 0 < t := div_pos (wpos r) (wpos r2)
    have ti : (q.w r2).val / (q.w r).val = 1 / t := by rw [ht, one_div_div]
    rw [ti]
    have am : ∀ a b : ℝ, a * b ≤ (t * a ^ 2 + 1 / t * b ^ 2) / 2 := by
      intro a b
      have e : (t * a ^ 2 + 1 / t * b ^ 2) / 2 - a * b = (t * a - b) ^ 2 / (2 * t) := by
        field_simp
        ring
      have : 0 ≤ (t * a - b) ^ 2 / (2 * t) := by positivity
      linarith
    have h1 := mul_le_mul_of_nonneg_right (add_le_add (am (α 0 r) (α 0 r2)) (am (α 1 r) (α 1 r2)))
      (abs_nonneg (cpart (q.S r r2).hi 0).val)
    have h2 := mul_le_mul_of_nonneg_right (add_le_add (am (α 0 r) (α 1 r2)) (am (α 1 r) (α 0 r2)))
      (abs_nonneg (cpart (q.S r r2).hi 1).val)
    rw [← hR] at h1
    rw [← hI] at h2
    have side : 0 ≤ (t * (α 0 r ^ 2 + α 1 r ^ 2) + 1 / t * (α 0 r2 ^ 2 + α 1 r2 ^ 2)) / 2 := by positivity
    have h3 := mul_le_mul_of_nonneg_left RI side
    have e1 : α 0 r * α 0 r2 * R + α 0 r * α 1 r2 * I + (α 1 r * α 0 r2 * I + α 1 r * α 1 r2 * R) =
        (α 0 r * α 0 r2 + α 1 r * α 1 r2) * R + (α 0 r * α 1 r2 + α 1 r * α 0 r2) * I := by ring
    have e2 : ((t * α 0 r ^ 2 + 1 / t * α 0 r2 ^ 2) / 2 + (t * α 1 r ^ 2 + 1 / t * α 1 r2 ^ 2) / 2) * R +
        ((t * α 0 r ^ 2 + 1 / t * α 1 r2 ^ 2) / 2 + (t * α 1 r ^ 2 + 1 / t * α 0 r2 ^ 2) / 2) * I =
        (t * (α 0 r ^ 2 + α 1 r ^ 2) + 1 / t * (α 0 r2 ^ 2 + α 1 r2 ^ 2)) / 2 * (R + I) := by ring
    have e3 : (t * (α 0 r ^ 2 + α 1 r ^ 2) + 1 / t * (α 0 r2 ^ 2 + α 1 r2 ^ 2)) / 2 * msize (q.S r r2) =
        msize (q.S r r2) * t / 2 * (α 0 r ^ 2 + α 1 r ^ 2) +
        msize (q.S r r2) * (1 / t) / 2 * (α 0 r2 ^ 2 + α 1 r2 ^ 2) := by ring
    linarith
  refine (Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun r2 _ => one r r2).trans (le_of_eq ?_)
  simp only [Finset.sum_add_distrib]
  have swap : ∑ r, ∑ r2, msize (q.S r r2) * ((q.w r2).val / (q.w r).val) / 2 * s r2 =
      ∑ r, ∑ r2, msize (q.S r2 r) * ((q.w r).val / (q.w r2).val) / 2 * s r := Finset.sum_comm
  rw [swap, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold rowLoss colLoss
  have A : ∑ r2, msize (q.S r r2) * ((q.w r).val / (q.w r2).val) / 2 * s r =
      ((q.w r).val / 2 * s r) * ∑ r2, msize (q.S r r2) / (q.w r2).val :=
    (Finset.sum_congr rfl fun r2 _ => by ring).trans (Finset.mul_sum _ _ _).symm
  have B : ∑ r2, msize (q.S r2 r) * ((q.w r).val / (q.w r2).val) / 2 * s r =
      ((q.w r).val / 2 * s r) * ∑ r2, msize (q.S r2 r) / (q.w r2).val :=
    (Finset.sum_congr rfl fun r2 _ => by ring).trans (Finset.mul_sum _ _ _).symm
  rw [A, B]
  exact size_alg _ _ _ _ _ hcr.ne'

/-- **The losses of one piece pay for the errors of its summands**, also for very small numbers. -/
lemma piece_bound (abs_sums : AbsSums) (hsum : AbsSumsUp abs_sums) (M : ArithModel) {n : ℕ} {q : Piece}
    (ok : q.Ok n) (ab : (Fin q.m → Float64Val) × (Fin q.m → Float64Val))
    (hab : ab ∈ schur_loss abs_sums M q.S q.w q.w (CR M))
    (lam : ∀ r, (leaf_loss M (ab.1 r) (ab.2 r)).IsFin) (x : Fin n → ℝ) :
    q.S.AllFin ∧
    27 * u ^ 2 * (1 + 2 ^ (-40 : ℤ)) *
        (∑ i : Fin n, ∑ j : Fin n, |x i| * |x j| * ((q.addends i j).map fun a => |a.x.val|).sum) ≤
      ∑ i : Fin n, x i ^ 2 * max ((lossTerms 0 [q.pa 0, q.pa 1]
        (fun r => leaf_loss M (ab.1 r) (ab.2 r)) i).map Float64Val.val).sum ((2 : ℝ) ^ (-600 : ℤ)) := by
  have hu := u_nn
  have eta : (0 : ℝ) < etaMin := by unfold etaMin; positivity
  have cr := CR_spec M
  have crpos : (0 : ℝ) < (CR M).val := by rw [cr.2]; positivity
  have s := schur_loss.contract abs_sums hsum M q.S q.w q.w (CR M) ok.weight ok.weight cr.1 crpos.le ab hab
  have fins : ∀ r, (ab.1 r).IsFin ∧ (ab.2 r).IsFin ∧ (M.add_rn (ab.1 r) (ab.2 r)).IsFin := by
    intro r
    have h := (mul_rn_isFin_args M (lam r)).1
    obtain ⟨a, b⟩ := add_rn_isFin_args M h
    exact ⟨a, b, h⟩
  refine ⟨s.2.2.1 fun r => (fins r).1, ?_⟩
  set cr0 := (CR M).val with hcr0
  set K := 27 * u ^ 2 * (1 + 2 ^ (-40 : ℤ)) with hK
  have K0 : 0 ≤ K := by positivity
  set lv := fun r => (leaf_loss M (ab.1 r) (ab.2 r)).val with hlv
  have Kc : K * (1 / (2 * cr0)) ≤ 1 / 4096 := by
    rw [mul_one_div, div_le_iff₀ (by positivity), cr.2, hK]
    unfold u; norm_num
  have A0 : ∀ r, 0 ≤ rowLoss q.S q.w q.w cr0 r := fun r => by
    unfold rowLoss
    refine mul_nonneg (mul_nonneg crpos.le (ok.weight r).pos.le) (Finset.sum_nonneg fun j _ => ?_)
    exact div_nonneg (msize_nonneg _) (ok.weight j).pos.le
  have B0 : ∀ r, 0 ≤ colLoss q.S q.w q.w cr0 r := fun r => by
    unfold colLoss
    refine mul_nonneg (mul_nonneg crpos.le (ok.weight r).pos.le) (Finset.sum_nonneg fun j _ => ?_)
    exact div_nonneg (msize_nonneg _) (ok.weight j).pos.le
  have row : ∀ r, 1 / 4096 * (rowLoss q.S q.w q.w cr0 r + colLoss q.S q.w q.w cr0 r) ≤
      lv r / 2 + (2 : ℝ) ^ (-700 : ℤ) := by
    intro r
    obtain ⟨af, bf, sf⟩ := fins r
    obtain ⟨a0, al⟩ := s.1 r af
    obtain ⟨b0, bl⟩ := s.2.1 r bf
    set a := (ab.1 r).val with ha
    set b := (ab.2 r).val with hb
    set w := (q.w r).val with hw
    set A := rowLoss q.S q.w q.w cr0 r with hA
    set B := colLoss q.S q.w q.w cr0 r with hB
    have wpos : 0 < w := (ok.weight r).pos
    have lam_low : (1 - u) * (a + b) - etaMin / 2 ≤ lv r := by
      have p := SUM_UP_spec M
      have sv : (M.add_rn (ab.1 r) (ab.2 r)).val = M.rn (a + b) := (add_val M sf).2.2
      have s0 : 0 ≤ (M.add_rn (ab.1 r) (ab.2 r)).val := by rw [sv]; exact rn_nn M (add_nonneg a0 b0)
      have mf := lam r
      have mv : lv r = M.rn ((M.add_rn (ab.1 r) (ab.2 r)).val * (1 + (2 : ℝ) ^ (-30 : ℤ))) := by
        show (M.mul_rn _ _).val = _
        unfold leaf_loss at mf
        rw [mul_rn_finite M sf p.1] at mf ⊢
        rw [roundRNVal_val M mf, p.2]
      have h1 : (M.add_rn (ab.1 r) (ab.2 r)).val ≤ lv r := by
        rw [mv]
        have e : M.rn (M.add_rn (ab.1 r) (ab.2 r)).val = (M.add_rn (ab.1 r) (ab.2 r)).val := rn_self M sf
        calc (M.add_rn (ab.1 r) (ab.2 r)).val = M.rn (M.add_rn (ab.1 r) (ab.2 r)).val := e.symm
          _ ≤ _ := (NSOrbit.rnd_01 M).1.1 (le_mul_of_one_le_right s0 (le_add_of_nonneg_right (by positivity)))
      have h2 := (abs_le.1 (abs_rn_sub_le_of_nonneg M (add_nonneg a0 b0))).1
      rw [← sv] at h2
      linarith
    have tiny : etaMin ≤ (2 : ℝ) ^ (-800 : ℤ) := by
      unfold etaMin; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
    have t7 : (2 : ℝ) ^ (-800 : ℤ) ≤ (2 : ℝ) ^ (-700 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
    have u4 : (1 : ℝ) / 1024 ≤ 1 - u := by unfold u; norm_num
    have ab0 : 0 ≤ a + b := add_nonneg a0 b0
    have h4 := mul_le_mul_of_nonneg_right u4 ab0
    rcases le_or_gt w 1 with small | large
    · have e1 : (w + 1) * etaMin ≤ 2 * etaMin := mul_le_mul_of_nonneg_right (by linarith) eta.le
      linarith
    · have w8 := ok.large r large
      have m : |(cpart (q.S r r).hi 0).val| ≤ msize (q.S r r) := by
        unfold msize
        have := abs_nonneg (cpart (q.S r r).hi 1).val
        have := abs_nonneg (cpart (q.S r r).lo 0).val
        have := abs_nonneg (cpart (q.S r r).lo 1).val
        linarith
      have diag : ∀ f : Fin q.m → ℝ, (∀ j, f j = msize (q.S r j) / (q.w j).val) ∨
          (∀ j, f j = msize (q.S j r) / (q.w j).val) → cr0 * msize (q.S r r) ≤ cr0 * w * ∑ j, f j := by
        intro f hf
        have nn : ∀ j, 0 ≤ f j := fun j => by
          rcases hf with h | h <;> rw [h j] <;> exact div_nonneg (msize_nonneg _) (ok.weight j).pos.le
        have fr : f r = msize (q.S r r) / w := by rcases hf with h | h <;> rw [h r]
        have le := Finset.single_le_sum (fun j _ => nn j) (Finset.mem_univ r)
        have := mul_le_mul_of_nonneg_left le (mul_nonneg crpos.le wpos.le)
        rw [fr] at this
        have e : cr0 * w * (msize (q.S r r) / w) = cr0 * msize (q.S r r) := by field_simp
        rwa [e] at this
      have Am : cr0 * msize (q.S r r) ≤ A := by rw [hA]; exact diag _ (Or.inl fun j => rfl)
      have Bm : cr0 * msize (q.S r r) ≤ B := by rw [hB]; exact diag _ (Or.inr fun j => rfl)
      have big : cr0 * (w ^ 2 / 8) ≤ cr0 * msize (q.S r r) :=
        mul_le_mul_of_nonneg_left (by linarith) crpos.le
      have e1 : (w + 1) * etaMin ≤ cr0 * (w ^ 2 / 8) / 2 := by
        have h1 : (w + 1) * etaMin ≤ 2 * w ^ 2 * etaMin := by
          refine mul_le_mul_of_nonneg_right ?_ eta.le
          have : w ≤ w ^ 2 := by nlinarith
          linarith
        have h2 : 2 * etaMin ≤ cr0 / 16 := by
          have a : 2 * etaMin ≤ (2 : ℝ) ^ (-101 : ℤ) := by
            have : 2 * etaMin = (2 : ℝ) ^ (-1073 : ℤ) := by
              unfold etaMin
              rw [show (-1073 : ℤ) = 1 + -1074 by norm_num, zpow_add₀ (two_ne_zero' ℝ), zpow_one]
            rw [this]; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
          have b : (0 : ℝ) < (2 : ℝ) ^ (-101 : ℤ) := zpow_pos two_pos _
          rw [cr.2]
          refine a.trans ?_
          have c := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 4112 / 16 by norm_num) b.le
          rw [one_mul] at c
          exact c.trans (le_of_eq (by ring))
        have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg w)
        linarith
      have half : A + B ≤ 2 * (a + b) := by
        have h1 : A / 2 ≤ a := by linarith
        have h2 : B / 2 ≤ b := by linarith
        linarith
      linarith
  -- the sum over the rows and places
  have Aab : ∑ r, (rowLoss q.S q.w q.w cr0 r + colLoss q.S q.w q.w cr0 r) *
      ∑ p : Fin 2, (look (fun i => |x i|) (q.pa p r)) ^ 2 =
      ∑ i : Fin n, x i ^ 2 * ∑ p : Fin 2, ∑ r, if q.pa p r = (i.val : ℤ)
        then rowLoss q.S q.w q.w cr0 r + colLoss q.S q.w q.w cr0 r else 0 := by
    set G := fun r => rowLoss q.S q.w q.w cr0 r + colLoss q.S q.w q.w cr0 r
    have l : ∑ r, G r * ∑ p : Fin 2, (look (fun i => |x i|) (q.pa p r)) ^ 2 =
        ∑ r, ∑ p : Fin 2, ∑ i : Fin n, x i ^ 2 * (if q.pa p r = (i.val : ℤ) then G r else 0) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [look_sq]
      unfold look
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
    rw [l, Finset.sum_comm]
    have r : ∑ i : Fin n, x i ^ 2 * ∑ p : Fin 2, ∑ r, (if q.pa p r = (i.val : ℤ) then G r else 0) =
        ∑ i : Fin n, ∑ p : Fin 2, ∑ r, x i ^ 2 * (if q.pa p r = (i.val : ℤ) then G r else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by rw [Finset.mul_sum]
    rw [r]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
  have first := mul_le_mul_of_nonneg_left (size_form ok x crpos) K0
  refine first.trans ?_
  rw [Aab, ← mul_assoc]
  have X0 : 0 ≤ ∑ i : Fin n, x i ^ 2 * ∑ p : Fin 2, ∑ r, if q.pa p r = (i.val : ℤ)
      then rowLoss q.S q.w q.w cr0 r + colLoss q.S q.w q.w cr0 r else 0 := by
    refine Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun p _ =>
      Finset.sum_nonneg fun r _ => ?_)
    split_ifs
    · exact add_nonneg (A0 r) (B0 r)
    · exact le_rfl
  refine (mul_le_mul_of_nonneg_right Kc X0).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [lossTerms_sum]
  set v := ∑ p : Fin 2, ∑ r, (if q.pa p r = (i.val : ℤ) then lv r else 0) with hv
  have step : 1 / 4096 * (∑ p : Fin 2, ∑ r, if q.pa p r = (i.val : ℤ)
        then rowLoss q.S q.w q.w cr0 r + colLoss q.S q.w q.w cr0 r else 0) ≤
      v / 2 + (2 : ℝ) ^ (-700 : ℤ) * ∑ p : Fin 2, ∑ r, (if q.pa p r = (i.val : ℤ) then (1 : ℝ) else 0) := by
    rw [hv, Finset.mul_sum, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun r _ => ?_
    split_ifs
    · rw [mul_one]; exact row r
    · simp
  refine step.trans ?_
  have two := mul_le_mul_of_nonneg_left (two_rows ok i) (show 0 ≤ (2 : ℝ) ^ (-700 : ℤ) by positivity)
  have t : (2 : ℝ) ^ (-700 : ℤ) * 2 ≤ (2 : ℝ) ^ (-600 : ℤ) / 2 := by
    have a : (2 : ℝ) ^ (-700 : ℤ) * 4 ≤ (2 : ℝ) ^ (-600 : ℤ) := by
      have : (2 : ℝ) ^ (-700 : ℤ) * 4 = (2 : ℝ) ^ (-698 : ℤ) := by
        rw [show (-698 : ℤ) = -700 + 2 by norm_num, zpow_add₀ (two_ne_zero' ℝ)]
        norm_num
      rw [this]; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
    linarith
  have m1 := le_max_left v ((2 : ℝ) ^ (-600 : ℤ))
  have m2 := le_max_right v ((2 : ℝ) ^ (-600 : ℤ))
  show v / 2 + _ ≤ max v _
  linarith

lemma qf_real {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℝ) :
    Cells.qf A (fun i => (x i : ℂ)) = ∑ i, ∑ j, x i * x j * (A i j).re := by
  unfold Cells.qf
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.mul_re, Complex.mul_im]
  ring

lemma herm_real {n : ℕ} (a : PairMat .real n n) (i j : Fin n) :
    (a.herm i j).re = Float64Val.val (a (max i j) (min i j)).hi + Float64Val.val (a (max i j) (min i j)).lo := by
  have e : ∀ i j, (a.exact i j).re = Float64Val.val (a i j).hi + Float64Val.val (a i j).lo := by
    intro i j
    show ((a i j).val).re = _
    unfold PairOf.val
    rw [Complex.add_re]
    rfl
  unfold PairMat.herm Cells.herm
  rcases lt_trichotomy j i with h | h | h
  · rw [if_pos h, max_eq_left h.le, min_eq_right h.le, e]
  · subst h
    rw [if_neg (lt_irrefl _), if_neg (lt_irrefl _), max_self, min_self, Complex.ofReal_re, e]
  · rw [if_neg (not_lt.2 h.le), if_pos h, max_eq_right h.le, min_eq_left h.le]
    show (star (a.exact j i)).re = _
    rw [Complex.star_def, Complex.conj_re, e]

/-- The form of one piece is that of its summands. -/
lemma piece_form {n : ℕ} {q : Piece} (ok : q.Ok n) (x : Fin n → ℝ) :
    Cells.qf q.S.herm (vec x q.pa q.sa) =
      ∑ i : Fin n, ∑ j : Fin n, x i * x j * ((q.addends i j).map Addend.value).sum := by
  have H : q.S.exact.IsHermitian := by
    refine Matrix.IsHermitian.ext fun i j => ?_
    have h := ok.herm i j
    have v : ∀ a b, q.S.exact a b = ⟨(cpart (q.S a b).hi 0).val + (cpart (q.S a b).lo 0).val,
        (cpart (q.S a b).hi 1).val + (cpart (q.S a b).lo 1).val⟩ := fun a b => Complex.ext rfl rfl
    rw [v, v]
    refine Complex.ext ?_ ?_
    · simp only [Complex.star_def, Complex.conj_re]
      rw [h.1, h.2.2.1]
    · simp only [Complex.star_def, Complex.conj_im]
      rw [h.2.1, h.2.2.2]; ring
  unfold PairMat.herm
  rw [Cells.herm_of_isHermitian H]
  have c := add_real_form.contract q.S q.pa q.sa q.pa q.sa ok.sign ok.sign x x
  unfold Piece.addends
  rw [c]
  unfold Cells.qf
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc]

theorem RealBlockZero.real_leaf.exists_result (abs_sums : AbsSums)
    (total : ∀ r c X row_w col_w, ∃ out, out ∈ abs_sums r c X row_w col_w) (M : ArithModel) (n : ℕ)
    (pieces : List Piece)
    (losses : ∀ q ∈ pieces, ∀ ab ∈ schur_loss abs_sums M q.S q.w q.w (CR M),
      ∀ r, (leaf_loss M (ab.1 r) (ab.2 r)).IsFin ∧ 0 ≤ (leaf_loss M (ab.1 r) (ab.2 r)).val) :
    ∃ res, res ∈ RealBlockZero.real_leaf abs_sums M n pieces := by
  unfold RealBlockZero.real_leaf
  generalize real_leaf_sum M n pieces = H
  induction pieces generalizing H with
  | nil => exact ⟨H, Prog.mem_pure.2 rfl⟩
  | cons q l ih =>
    rw [List.foldlM_cons]
    refine Prog.exists_bind (Prog.exists_bind (schur_loss.exists_result abs_sums total M q.S q.w q.w (CR M))
      fun ab hab => ?_) fun H' _ => ih (fun q hq => losses q (List.mem_cons_of_mem _ hq)) H'
    exact subtract_loss.exists_result M H 0 _ _ (losses q (List.mem_cons_self ..) ab hab)

/-- **Contract of `RealBlockZero.real_leaf`** (lines 454-461 and the sums before them), the three conclusions of the
page; the third holds for every entry with a finite high word, also above the diagonal. `abs_sums` is assumed to give
upper bounds (`AbsSumsUp`). `four`: each entry gets at most four summands. The weights of lines 455-457 are not
computed here; each piece brings its own (`Piece.Ok.weight`, `Piece.Ok.large`). -/
theorem RealBlockZero.real_leaf.contract (abs_sums : AbsSums) (hsum : AbsSumsUp abs_sums) (M : ArithModel) (n : ℕ)
    (pieces : List Piece) (ok : ∀ q ∈ pieces, q.Ok n)
    (four : ∀ i j : Fin n, (pieces.flatMap fun q => q.addends i j).length ≤ 4)
    (res : PairMat .real n n) (out : res ∈ RealBlockZero.real_leaf abs_sums M n pieces)
    (fin : ∀ i j : Fin n, j ≤ i → Float64Val.IsFin (res i j).hi) :
    (∀ q ∈ pieces, q.S.AllFin) ∧
    (∀ x : Fin n → ℝ, Cells.qf res.herm (fun i => (x i : ℂ)) ≤
      (pieces.map fun q => Cells.qf q.S.herm (vec x q.pa q.sa)).sum) ∧
    (∀ i j : Fin n, Float64Val.IsFin (res i j).hi →
      |Float64Val.val (res i j).lo| ≤ u * |Float64Val.val (res i j).hi|) := by
  have hu := u_nn
  set Hpre := real_leaf_sum M n pieces with hH
  set K := 27 * u ^ 2 * (1 + 2 ^ (-40 : ℤ)) with hK
  let Inv : List Piece → PairMat .real n n → Prop := fun done H =>
    (∀ q ∈ done, q ∈ pieces) ∧ (∀ i j, i ≠ j → H i j = Hpre i j) ∧
    (∀ q ∈ done, q.S.AllFin) ∧
    ∃ D : Fin n → ℝ,
      (∀ x : Fin n → ℝ, K * (∑ i : Fin n, ∑ j : Fin n, |x i| * |x j| * entry_size done i j) ≤
        ∑ i, x i ^ 2 * D i) ∧
      ∀ i : Fin n, Float64Val.IsFin (H i i).hi → Float64Val.IsFin (Hpre i i).hi ∧ Float64Val.IsFin (H i i).lo ∧
        |Float64Val.val (H i i).lo| ≤ u * |Float64Val.val (H i i).hi| ∧
        Float64Val.val (H i i).hi + Float64Val.val (H i i).lo ≤
          Float64Val.val (Hpre i i).hi + Float64Val.val (Hpre i i).lo - D i
  have start : Inv [] Hpre := by
    refine ⟨fun q hq => absurd hq List.not_mem_nil, fun _ _ _ => rfl, fun q hq => absurd hq List.not_mem_nil,
      fun _ => 0, fun x => ?_, fun i f => ?_⟩
    · simp [entry_size]
    · have s := sum_spec M ok four i i f
      exact ⟨f, s.1, s.2.1, by rw [sub_zero]⟩
  have final : Inv pieces res := by
    refine Prog.foldlM_inv (fun done H => Inv done H) pieces Hpre res ?_ start out
    intro l₁ q l₂ H H' split inv step
    have qm : q ∈ pieces := by rw [split]; simp
    obtain ⟨sub, off, sfin, D, bound, diag⟩ := inv
    obtain ⟨ab, hab, step⟩ := Prog.mem_bind.1 step
    have low : ∀ i : Fin n, LowAt (2 * u) (H i i).hi (H i i).lo := by
      intro i f
      obtain ⟨-, l1, l2, -⟩ := diag i f
      exact ⟨l1, l2.trans (by
        have := mul_nonneg hu (abs_nonneg (Float64Val.val (H i i).hi))
        linarith)⟩
    have count : ∀ mu < n, (lossTerms 0 [q.pa 0, q.pa 1]
        (fun r => leaf_loss M (ab.1 r) (ab.2 r)) mu).length ≤ 2 ^ 20 := by
      intro mu hmu
      have h := two_rows (ok q qm) ⟨mu, hmu⟩
      have e := lossTerms_sum q.pa (fun r => leaf_loss M (ab.1 r) (ab.2 r)) mu (fun _ => (1 : ℝ))
      have len : ∀ l : List Float64Val, (l.map fun _ => (1 : ℝ)).sum = (l.length : ℝ) := by simp
      rw [len] at e
      rw [← e] at h
      have : (lossTerms 0 [q.pa 0, q.pa 1] (fun r => leaf_loss M (ab.1 r) (ab.2 r)) mu).length ≤ 2 := by
        exact_mod_cast h
      omega
    have c := subtract_loss.contract M H 0 _ _ count low H' step
    have pb := fun x => piece_bound abs_sums hsum M (ok q qm) ab hab (fun r => (c.1 r).1) x
    refine ⟨fun p hp => ?_, fun i j h => (c.2.1 i j h).trans (off i j h), fun p hp => ?_,
      fun i => D i + max ((lossTerms 0 [q.pa 0, q.pa 1] (fun r => leaf_loss M (ab.1 r) (ab.2 r)) i).map
        Float64Val.val).sum ((2 : ℝ) ^ (-600 : ℤ)), fun x => ?_, fun i f => ?_⟩
    · rcases List.mem_append.1 hp with h | h
      · exact sub p h
      · rw [List.mem_singleton] at h; exact h ▸ qm
    · rcases List.mem_append.1 hp with h | h
      · exact sfin p h
      · rw [List.mem_singleton] at h; exact h ▸ (pb 0).1
    · have split_size : ∀ i j : ℕ, entry_size (l₁ ++ [q]) i j =
          entry_size l₁ i j + ((q.addends i j).map fun a => |a.x.val|).sum := by
        intro i j
        simp [entry_size, List.flatMap_append]
      simp only [split_size, mul_add, Finset.sum_add_distrib]
      exact add_le_add (bound x) (pb x).2
    · obtain ⟨f0, -, -, le⟩ := c.2.2 i f |>.imp_right fun h => h
      obtain ⟨g1, -, -, g4⟩ := diag i f0
      obtain ⟨-, l1, step_le, l2⟩ := c.2.2 i f
      exact ⟨g1, l1, l2, by linarith⟩
  obtain ⟨-, off, sfin, D, bound, diag⟩ := final
  -- the entries of the sums that are used are finite
  have pre : ∀ i j : Fin n, j ≤ i → Float64Val.IsFin (Hpre i j).hi := by
    intro i j h
    by_cases e : i = j
    · subst e
      exact (diag i (fin i i le_rfl)).1
    · rw [← off i j e]; exact fin i j h
  have lows : ∀ i j : Fin n, Float64Val.IsFin (res i j).hi →
      |Float64Val.val (res i j).lo| ≤ u * |Float64Val.val (res i j).hi| := by
    intro i j h
    by_cases e : i = j
    · subst e
      exact (diag i h).2.2.1
    · rw [off i j e] at h ⊢
      exact (sum_spec M ok four i j h).2.1
  refine ⟨sfin, fun x => ?_, lows⟩
  -- the form
  have rhs : (pieces.map fun q => Cells.qf q.S.herm (vec x q.pa q.sa)).sum =
      ∑ i : Fin n, ∑ j : Fin n, x i * x j * entry_sum pieces i j := by
    have gen : ∀ l : List Piece, (∀ q ∈ l, q.Ok n) →
        (l.map fun q => Cells.qf q.S.herm (vec x q.pa q.sa)).sum =
          ∑ i : Fin n, ∑ j : Fin n, x i * x j * entry_sum l i j := by
      intro l
      induction l with
      | nil => intro _; simp [entry_sum]
      | cons q l ih =>
        intro h
        have cons : ∀ i j : ℕ, entry_sum (q :: l) i j =
            ((q.addends i j).map Addend.value).sum + entry_sum l i j := by
          intro i j
          simp [entry_sum, List.flatMap_cons]
        rw [List.map_cons, List.sum_cons, ih fun p hp => h p (List.mem_cons_of_mem _ hp),
          piece_form (h q (List.mem_cons_self ..))]
        simp only [cons, mul_add, Finset.sum_add_distrib]
    exact gen pieces ok
  have entry : ∀ i j : Fin n, x i * x j * (res.herm i j).re ≤
      x i * x j * entry_sum pieces i j + K * (|x i| * |x j| * entry_size pieces i j) -
        (if i = j then x i ^ 2 * D i else 0) := by
    intro i j
    have sym := pieces_symm ok (i : ℕ) (j : ℕ)
    have near : ∀ a b : Fin n, b ≤ a → x i * x j *
        (Float64Val.val (Hpre a b).hi + Float64Val.val (Hpre a b).lo - entry_sum pieces a b) ≤
          K * (|x i| * |x j| * entry_size pieces a b) := by
      intro a b h
      have s := (sum_spec M ok four a b (pre a b h)).2.2
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul]
      refine (mul_le_mul_of_nonneg_left s (by positivity)).trans (le_of_eq ?_)
      rw [hK]; ring
    rw [herm_real]
    by_cases e : i = j
    · subst e
      rw [max_self, min_self, if_pos rfl]
      have d := (diag i (fin i i le_rfl)).2.2.2
      have h1 := mul_le_mul_of_nonneg_left d (mul_self_nonneg (x i))
      have h2 := near i i le_rfl
      have e1 : x i * x i * (Float64Val.val (Hpre i i).hi + Float64Val.val (Hpre i i).lo - D i) =
          x i * x i * (Float64Val.val (Hpre i i).hi + Float64Val.val (Hpre i i).lo - entry_sum pieces i i) +
            x i * x i * entry_sum pieces i i - x i ^ 2 * D i := by ring
      linarith
    · rw [if_neg e, sub_zero]
      have mm : min i j ≤ max i j := min_le_max
      have ne : max i j ≠ min i j := fun h => e (by
        rcases le_total i j with c | c
        · rw [max_eq_right c, min_eq_left c] at h; exact h.symm
        · rwa [max_eq_left c, min_eq_right c] at h)
      have T : entry_sum pieces (max i j : Fin n) (min i j : Fin n) = entry_sum pieces i j ∧
          entry_size pieces (max i j : Fin n) (min i j : Fin n) = entry_size pieces i j := by
        rcases le_total i j with c | c
        · rw [max_eq_right c, min_eq_left c]; exact ⟨sym.1.symm, sym.2.symm⟩
        · rw [max_eq_left c, min_eq_right c]; exact ⟨rfl, rfl⟩
      have h2 := near (max i j) (min i j) mm
      rw [T.1, T.2] at h2
      rw [off _ _ ne]
      have e1 : x i * x j * (Float64Val.val (Hpre (max i j) (min i j)).hi +
          Float64Val.val (Hpre (max i j) (min i j)).lo) =
          x i * x j * (Float64Val.val (Hpre (max i j) (min i j)).hi +
          Float64Val.val (Hpre (max i j) (min i j)).lo - entry_sum pieces i j) +
            x i * x j * entry_sum pieces i j := by ring
      linarith
  rw [qf_real, rhs]
  have total := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => entry i j
  refine total.trans ?_
  have diagsum : ∑ i : Fin n, ∑ j : Fin n, (if i = j then x i ^ 2 * D i else 0) = ∑ i, x i ^ 2 * D i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have fac : ∑ i : Fin n, ∑ j : Fin n, K * (|x i| * |x j| * entry_size pieces i j) =
      K * ∑ i : Fin n, ∑ j : Fin n, |x i| * |x j| * entry_size pieces i j := by
    simp only [Finset.mul_sum]
  rw [diagsum, fac]
  have := bound x
  linarith

/-! ## `congruence_pair`, lines 202-243 -/

/-- One map of line 202: the array `Ts[i]`, as exact numbers, and the ball map `Bs[i]`, if there is one. -/
structure CMap (K m : ℕ) where
  T : Fin K → Fin m → ℝ
  B : Option (BallMat .real K m)

/-- `_is_selection`, lines 197-199: entries 0 and 1, one 1 in each column. -/
def IsSelection {K m : ℕ} (T : Fin K → Fin m → ℝ) : Prop :=
  (∀ r c, T r c = 0 ∨ T r c = 1) ∧ ∀ c, ∃! r, T r c = 1

/-- The complex conjugate of a stored pair. -/
def conjPair (p : PairOf .complex) : PairOf .complex :=
  ⟨((cpart p.hi 0, (cpart p.hi 1).neg) : ComplexF), ((cpart p.lo 0, (cpart p.lo 1).neg) : ComplexF)⟩

/-- A stored pair with the imaginary part set to 0. -/
def realPair (p : PairOf .complex) : PairOf .complex :=
  ⟨((cpart p.hi 0, float64Zero) : ComplexF), ((cpart p.lo 0, float64Zero) : ComplexF)⟩

/-- Lines 206-208: the Hermitian pair of the lower triangle, with a real diagonal. -/
def hermPair {N : ℕ} (X : PairMat .complex N N) : PairMat .complex N N := fun r s =>
  if s < r then X r s else if r < s then conjPair (X s r) else realPair (X r r)

/-- A ball that is 0. -/
def zeroBall : ComplexBall := ⟨float64Zero, float64Zero, float64Zero, float64Zero, float64Zero⟩

/-- `short_product` with "adjoint": a real left factor `A` with `K` rows, `B`, and the fault bit 32. -/
abbrev ShortProduct := ∀ K m n : ℕ, BallMat .real K m → BallMat .complex K n → Prog (BallMat .complex m n × Bool)

/-- What `congruence_pair` uses of `short_product` (`arith/balls.py:1071-1096`, by hand, not in Lean) on the two-pass way,
`K < 2^20` and at most 2,000,000 columns: without a fault it encloses `X^H Y` for all enclosed `X, Y`, and an entry
with a finite radius has finite words, parts of the high word below `2^1019` and a small low word. -/
def AdjointProduct (mul : ShortProduct) : Prop :=
  ∀ K m n, K < 2 ^ 20 → n ≤ 2000000 → ∀ A B P, (P, false) ∈ mul K m n A B →
    ∀ (X : Matrix (Fin K) (Fin m) ℂ) (Y : Matrix (Fin K) (Fin n) ℂ), EnclosesMat A X → EnclosesMat B Y →
      EnclosesMat P (X.conjTranspose * Y) ∧
      ∀ i j, (P i j).rad.IsFin → (PairOf.ofBall (k := .complex) (P i j)).IsFin ∧
        (PairOf.ofBall (k := .complex) (P i j)).Low u ∧
        |(cpart (BallOf.hi (k := .complex) (P i j)) 0).val| < 2 ^ (1019 : ℤ) ∧
        |(cpart (BallOf.hi (k := .complex) (P i j)) 1).val| < 2 ^ (1019 : ℤ)

section Congruence

variable {k : ℕ} (K m : Fin k → ℕ)

/-- The number of columns before block `i` (`col_end`, line 210). -/
def colStart (i : Fin k) : ℕ := ∑ j : Fin i.val, m (Fin.castLE i.2.le j)

lemma colStart_add (i : Fin k) (b : Fin (m i)) :
    (finSigmaFinEquiv (⟨i, b⟩ : Σ i, Fin (m i))).val = colStart m i + b.val :=
  finSigmaFinEquiv_apply _

lemma colStart_le (c : Fin (∑ i, m i)) : colStart m (finSigmaFinEquiv.symm c).1 ≤ c.val := by
  have h := colStart_add m (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2
  rw [show (⟨(finSigmaFinEquiv.symm c).1, (finSigmaFinEquiv.symm c).2⟩ : Σ i, Fin (m i)) =
    finSigmaFinEquiv.symm c from rfl, Equiv.apply_symm_apply] at h
  omega

/-- The exact matrix `T = diag(T_1, ..., T_k)`. -/
noncomputable def diagMap (T : ∀ i, CMap (K i) (m i)) : Matrix (Fin (∑ i, K i)) (Fin (∑ i, m i)) ℂ :=
  (Matrix.blockDiagonal' fun i => Matrix.of fun r c => (((T i).T r c : ℝ) : ℂ)).submatrix
    finSigmaFinEquiv.symm finSigmaFinEquiv.symm

/-- The rows of block `i`, read in a matrix whose columns or rows are numbered in one line. -/
def rowOf (i : Fin k) (r : Fin (K i)) : Fin (∑ i, K i) := finSigmaFinEquiv ⟨i, r⟩

/-- Lines 224-230: one block row of `Y = T^T S`. -/
noncomputable def firstPiece (mul : ShortProduct) (T : ∀ i, CMap (K i) (m i))
    (pk : ∀ i, (T i).B = none → Fin (m i) → Fin (K i))
    (S : BallMat .complex (∑ i, K i) (∑ i, K i)) (i : Fin k) :
    Prog (BallMat .complex (m i) (∑ i, K i) × Bool) :=
  if h : (T i).B = none then pure (fun b s => S (rowOf K i (pk i h b)) s, false)
  else mul (K i) (m i) _ ((T i).B.get (Option.isSome_iff_ne_none.2 h)) fun r s => S (rowOf K i r) s

/-- Lines 234-240: one block column of `Z = Y T`, from the row where the block starts; transposed. -/
noncomputable def secondPiece (mul : ShortProduct) (T : ∀ i, CMap (K i) (m i))
    (pk : ∀ i, (T i).B = none → Fin (m i) → Fin (K i))
    (Y : BallMat .complex (∑ i, m i) (∑ i, K i)) (i : Fin k) :
    Prog (BallMat .complex (m i) ((∑ i, m i) - colStart m i) × Bool) :=
  if h : (T i).B = none then
    pure (fun b t => Y ⟨colStart m i + t.val, by have := t.2; omega⟩ (rowOf K i (pk i h b)), false)
  else mul (K i) (m i) _ ((T i).B.get (Option.isSome_iff_ne_none.2 h))
    fun r t => Y ⟨colStart m i + t.val, by have := t.2; omega⟩ (rowOf K i r)

/-- `Z` of lines 232-240: zero where no block column is written. -/
noncomputable def joinZ (P2 : ∀ i, BallMat .complex (m i) ((∑ i, m i) - colStart m i) × Bool) :
    BallMat .complex (∑ i, m i) (∑ i, m i) := fun a b =>
  if h : colStart m (finSigmaFinEquiv.symm b).1 ≤ a.val then
    (P2 (finSigmaFinEquiv.symm b).1).1 (finSigmaFinEquiv.symm b).2
      ⟨a.val - colStart m (finSigmaFinEquiv.symm b).1, by have := a.2; omega⟩
  else zeroBall

open Classical in
/-- `congruence_pair`, lines 202-243. `X` is the pair `(h, l)`; only its lower triangle is read. The second result says
whether a product set bit 32. `column_weights` (line 242) may give any weights. -/
noncomputable def congruence_pair (M : ArithModel) (Lb : ArithLibsV5) (clampNaN : Float64Val) (frexpExp : ℝ → ℤ)
    (mul : ShortProduct) (X : PairMat .complex (∑ i, K i) (∑ i, K i)) (T : ∀ i, CMap (K i) (m i)) :
    Prog (PairMat .complex (∑ i, m i) (∑ i, m i) × Bool) := do
  let S := hermPair X
  Prog.require (∀ i, (T i).B = none → IsSelection (T i).T)
  let pk ← Prog.any fun pk : ∀ i, (T i).B = none → Fin (m i) → Fin (K i) => ∀ i h c, (T i).T (pk i h c) c = 1
  if hall : ∀ i, (T i).B = none then
    let o : Fin (∑ i, m i) → Fin (∑ i, K i) := fun c =>
      rowOf K (finSigmaFinEquiv.symm c).1 (pk _ (hall _) (finSigmaFinEquiv.symm c).2)
    pure (fun a b => S (o a) (o b), false)
  else
    let Sb : BallMat .complex (∑ i, K i) (∑ i, K i) := fun r s =>
      arith.balls.ball_of_pair (k := .complex) (fun p => (S p.1 p.2).hi) (fun p => (S p.1 p.2).lo) (r, s)
    let P1 ← Prog.each fun i => firstPiece K m mul T pk Sb i
    let Y : BallMat .complex (∑ i, m i) (∑ i, K i) := fun a s =>
      (P1 (finSigmaFinEquiv.symm a).1).1 (finSigmaFinEquiv.symm a).2 s
    let P2 ← Prog.each fun i => secondPiece K m mul T pk Y i
    let weights ← Prog.any fun _ : ℕ → Float64Val => True
    let out ← arith.front.form_below_ball M Lb clampNaN frexpExp (k := .complex) (joinZ m P2) 0 (some (0, weights))
    pure (out.1, decide ((∃ i, (P1 i).2 = true) ∨ ∃ i, (P2 i).2 = true))

end Congruence

/-- The downward sum of the old library is `add_rd`, so the old diagonal step is `diagPair`. -/
lemma diagAdd_eq (M : ArithModel) (Lb : ArithLibsV5) (hO : OutsideFactsV5 M Lb) (h l v : Float64Val) :
    Rnd2aDefs.diagAdd M Lb (h, l) v float64One.neg = diagPair M h l v := by
  unfold Rnd2aDefs.diagAdd diagPair
  have rd : ∀ a b, Lb.add_rd a b = arith.kernels.front_kernels.add_rd M a b := by
    intro a b
    rw [hO.out1_card.2.1, arith.kernels.front_kernels.add_rd_def]
    rfl
  simp only [rd, arith.kernels.exact_arith.sum_exact_eq_old]

/-- What `form_below_ball` with `n_add = 0` leaves, word by word. No finiteness is assumed. -/
lemma below_words (M : ArithModel) (Lb : ArithLibsV5) (hO : OutsideFactsV5 M Lb) (frexpExp : ℝ → ℤ)
    (hFrexp : ∀ v : ℝ, 0 < v → v < 2 ^ frexpExp v) (hL11 : ∀ v : ℝ, 0 < v → (2 : ℝ) ^ (frexpExp v - 1) ≤ v)
    {n : ℕ} (hn : n + 256 < 2 ^ 32) (ball : BallMat .complex n n) (v : ℕ → Float64Val)
    (res : PairMat .complex n n × Float64Val)
    (h : res ∈ arith.front.form_below_ball M Lb .nan frexpExp (k := .complex) ball 0 (some (0, v))) :
    (∀ i j, i ≠ j → res.1 i j = PairOf.ofBall (k := .complex) (ball i j)) ∧
    (∀ i, cpart (res.1 i i).hi 1 = float64Zero ∧ cpart (res.1 i i).lo 1 = float64Zero ∧
      ∃ rb, (cpart (res.1 i i).hi 0, cpart (res.1 i i).lo 0) =
        diagPair M (cpart (BallOf.hi (k := .complex) (ball i i)) 0) (cpart (BallOf.lo (k := .complex) (ball i i)) 0) rb) ∧
    (∀ i j, j ≤ i → (BallOf.rad (k := .complex) (ball i j)).IsFin) := by
  obtain ⟨rows, e⟩ := arith.front.mem_form_below_ball M Lb frexpExp hFrexp hL11 (k := .complex) ball 0 _ res h
  have word : ∀ (X : Fin n → Fin n → ℕ → Float64Val) (i j : Fin n) (c : ℕ), arith.front.words X i j c = X i j c :=
    fun X i j c => arith.front.words_apply X i j c
  have cp : ∀ (z : ComplexF), cpart z 0 = z.1 ∧ cpart z 1 = z.2 := fun z => ⟨rfl, rfl⟩
  refine ⟨fun i j hij => ?_, fun i => ?_, fun i j hji => ?_⟩
  · have ne : (i : ℕ) ≠ (j : ℕ) := fun c => hij (Fin.ext c)
    rw [e]
    unfold arith.front.mat arith.front.fbbOld Rnd2bDefs.formBelowBall
    simp only [Rnd2bDefs.diagAddMat, Rnd2bDefs.zeroDiagImag, ne, false_and, and_false, if_false,
      arith.front.hiWords, arith.front.loWords, word]
    rfl
  · rw [e]
    unfold arith.front.mat arith.front.fbbOld Rnd2bDefs.formBelowBall
    have i2 : (i : ℕ) < n := i.2
    simp only [Rnd2bDefs.diagAddMat, Rnd2bDefs.zeroDiagImag, arith.front.hiWords, arith.front.loWords, word,
      arith.front.isCx, i2, true_and, and_true]
    refine ⟨rfl, rfl, ?_⟩
    exact ⟨_, diagAdd_eq M Lb hO _ _ _⟩
  · have hf := rows i i.2
    unfold arith.front.fbbOld Rnd2bDefs.formBelowBall at hf
    simp only [if_true] at hf
    set S0 := Rnd2aDefs.absSumsSame M false (arith.front.radWords (k := .complex) ball) none n
      (some fun i => Rnd2bDefs.exactPow2 (-Rnd2bDefs.pow2Exponent
        (match arith.front.shiftWeights (some (0, v)) with
          | some (kw, w) => if i < kw then M.sqrt_rn (Rnd2bDefs.zeroDiagImag (arith.front.isCx .complex)
              (arith.front.hiWords (k := .complex) ball) i i 0).abs else w i
          | none => M.sqrt_rn (Rnd2bDefs.zeroDiagImag (arith.front.isCx .complex)
              (arith.front.hiWords (k := .complex) ball) i i 0).abs))) (some 0) Rnd2bDefs.zeroVec i with hS
    have Sf : S0.IsFin := by
      have nS : NonNegOrInf S0 :=
        arith.front.absSumsSame_nn M _ _ _ n _ (fun _ => arith.front.nn_exactPow2 _) _ _
      have nf : ∀ x : ℝ, 0 ≤ x → NonNegOrInf (Rnd2aDefs.f64 x) := by
        intro x hx
        unfold Rnd2aDefs.f64
        split
        · exact nonNegOrInf_of_fin trivial hx
        · exact ⟨by simp, fun h => h.elim⟩
      have nsf : NonNegOrInf Rnd2aDefs.sumFactor := nf _ (by positivity)
      have nc : NonNegOrInf (M.mul_rn float64Pow2Neg103 (Rnd2aDefs.f64 ((0 : ℕ) : ℝ))) :=
        Common.nonNegOrInf_mul_rn M (nonNegOrInf_of_fin trivial
          (show (0 : ℝ) ≤ (2 : ℝ) ^ (-103 : ℤ) by positivity)) (nf _ (by simp))
      have key : ∀ w s1 c S : Float64Val, NonNegOrInf w → NonNegOrInf s1 → NonNegOrInf c → NonNegOrInf S →
          (Rnd2bDefs.fClampMin (Rnd2aDefs.f64 ((2 : ℝ) ^ (-600 : ℤ)))
            (M.mul_rn (M.mul_rn (M.mul_rn w (M.add_rn S (M.mul_rn s1 c))) Rnd2aDefs.sumFactor)
              Rnd2aDefs.sumFactor)).IsFin → S.IsFin := by
        intro w s1 c S nw ns nc nS hf
        have nt : NonNegOrInf (M.mul_rn (M.mul_rn (M.mul_rn w (M.add_rn S (M.mul_rn s1 c)))
            Rnd2aDefs.sumFactor) Rnd2aDefs.sumFactor) :=
          Common.nonNegOrInf_mul_rn M (Common.nonNegOrInf_mul_rn M (Common.nonNegOrInf_mul_rn M nw
            (NSOrbit.KitFloat.nonNegOrInf_add_rn M nS (Common.nonNegOrInf_mul_rn M ns nc))) nsf) nsf
        have tf : (M.mul_rn (M.mul_rn (M.mul_rn w (M.add_rn S (M.mul_rn s1 c))) Rnd2aDefs.sumFactor)
            Rnd2aDefs.sumFactor).IsFin := by
          have lofin : (Rnd2aDefs.f64 ((2 : ℝ) ^ (-600 : ℤ))).IsFin := by
            unfold Rnd2aDefs.f64
            rw [dif_pos (RoundingBallsAux.isFloat64_zpow (-600) (by norm_num) (by norm_num))]
            trivial
          obtain ⟨v, hv, ev⟩ := NSOrbit.LapRnd119Main.isFin_fin lofin
          unfold Rnd2bDefs.fClampMin at hf
          rw [ev] at hf
          generalize M.mul_rn (M.mul_rn (M.mul_rn w (M.add_rn S (M.mul_rn s1 c))) Rnd2aDefs.sumFactor)
            Rnd2aDefs.sumFactor = y at hf nt ⊢
          cases y with
          | finite a ha => trivial
          | posInf => simp [Rnd2bDefs.fMax, Float64Val.IsFin] at hf
          | negInf => exact absurd rfl nt.1
          | nan => simp [Rnd2bDefs.fMax, Float64Val.IsFin] at hf
        have h1 := (NSOrbit.LapRnd147Aux3.mul_fin M _ _ tf).1
        have h2 := (NSOrbit.LapRnd147Aux3.mul_fin M _ _ h1).1
        have h3 := (NSOrbit.LapRnd147Aux3.mul_fin M _ _ h2).2.1
        exact (NSOrbit.LapRnd147Aux1.add_fin M _ _ h3).1
      exact key _ float64Zero _ S0 (arith.front.nn_exactPow2 _) nonNegOrInf_zero nc nS hf
    rw [hS] at Sf
    unfold Rnd2aDefs.absSumsSame at Sf
    have rowf := NSOrbit.LapRnd118F.col_back M Sf
    have h := arith.front.row_back_w M rowf j j.2 (arith.front.not_skip_lower hn i.2 hji)
      (NSOrbit.LapRnd118F.stored_tri hji j.2)
    have := (h 0 (by decide)).1
    rwa [arith.front.radWords, word, if_pos rfl] at this

/-! ### The contract of `congruence_pair` -/

/-- The real map as a complex matrix. -/
noncomputable def cmap {a b : ℕ} (T : Fin a → Fin b → ℝ) : Matrix (Fin a) (Fin b) ℂ := Matrix.of fun r c => (T r c : ℂ)

lemma qf_congr {a b : ℕ} (R : Matrix (Fin a) (Fin b) ℂ) (Y : Matrix (Fin a) (Fin a) ℂ) (v : Fin b → ℂ) :
    Cells.qf (R.conjTranspose * Y * R) v = Cells.qf Y (R.mulVec v) := by
  unfold Cells.qf
  rw [Matrix.star_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (star v)]

lemma neg_val' (x : Float64Val) : x.neg.val = -x.val := by cases x <;> simp [Float64Val.neg, Float64Val.val]

lemma neg_isFin' (x : Float64Val) : x.neg.IsFin ↔ x.IsFin := by cases x <;> simp [Float64Val.neg, Float64Val.IsFin]

lemma conj_val (p : PairOf .complex) : (conjPair p).val = star p.val := by
  obtain ⟨h, l⟩ := p
  apply Complex.ext
  · simp [conjPair, PairOf.val, NumOf.val, ComplexF.val, cpart]
  · simp [conjPair, PairOf.val, NumOf.val, ComplexF.val, cpart, neg_val', add_comm]

lemma real_val (p : PairOf .complex) : (realPair p).val = ((p.val.re : ℝ) : ℂ) := by
  obtain ⟨h, l⟩ := p
  apply Complex.ext <;>
    simp [realPair, PairOf.val, NumOf.val, ComplexF.val, cpart, float64Zero, Float64Val.val]

lemma hermPair_exact {N : ℕ} (X : PairMat .complex N N) : (hermPair X).exact = X.herm := by
  funext r s
  show (hermPair X r s).val = Cells.herm X.exact r s
  unfold Cells.herm hermPair PairMat.exact
  split_ifs
  · rfl
  · exact conj_val _
  · exact real_val _

/-- What is used of an entry of the given pair. -/
def Fine (p : PairOf .complex) : Prop :=
  p.IsFin ∧ p.Low (2 * u) ∧ arith.balls.LowWhereBig p ∧
    |(cpart p.hi 0).val| < 10 ^ 300 ∧ |(cpart p.hi 1).val| < 10 ^ 300

lemma fine_conj {p : PairOf .complex} (h : Fine p) : Fine (conjPair p) := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := p
  obtain ⟨⟨⟨af, bf⟩, ⟨cf, df⟩⟩, low, big, s0, s1⟩ := h
  refine ⟨⟨⟨af, (neg_isFin' b).2 bf⟩, ⟨cf, (neg_isFin' d).2 df⟩⟩, ⟨low.1, fun f => ?_⟩, ⟨big.1, fun f => ?_⟩,
    s0, ?_⟩
  · obtain ⟨g, le⟩ := low.2 bf
    refine ⟨(neg_isFin' d).2 g, ?_⟩
    change |d.neg.val| ≤ 2 * u * |b.neg.val|
    rw [neg_val', neg_val', abs_neg, abs_neg]; exact le
  · change (2 : ℝ) ^ (-969 : ℤ) ≤ |b.neg.val| at f
    change |d.neg.val| ≤ u * |b.neg.val|
    rw [neg_val', abs_neg] at f
    rw [neg_val', neg_val', abs_neg, abs_neg]
    exact big.2 f
  · change |b.neg.val| < 10 ^ 300
    rw [neg_val', abs_neg]; exact s1

lemma fine_real {p : PairOf .complex} (h : Fine p) : Fine (realPair p) := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := p
  obtain ⟨⟨⟨af, bf⟩, ⟨cf, df⟩⟩, low, big, s0, s1⟩ := h
  have zv : float64Zero.val = 0 := rfl
  refine ⟨⟨⟨af, trivial⟩, ⟨cf, trivial⟩⟩, ⟨low.1, fun _ => ⟨trivial, ?_⟩⟩, ⟨big.1, fun _ => ?_⟩, s0, ?_⟩
  · change |float64Zero.val| ≤ 2 * u * |float64Zero.val|
    simp [zv]
  · change |float64Zero.val| ≤ u * |float64Zero.val|
    simp [zv]
  · change |float64Zero.val| < 10 ^ 300
    rw [zv, abs_zero]; positivity

lemma hermPair_fine {N : ℕ} (X : PairMat .complex N N) (h : ∀ i j, j ≤ i → Fine (X i j)) :
    ∀ r s, Fine (hermPair X r s) := by
  intro r s
  unfold hermPair
  split_ifs with h1 h2
  · exact h r s h1.le
  · exact fine_conj (h s r h2.le)
  · exact fine_real (h r r le_rfl)

lemma joinZ_cases {k : ℕ} (m : Fin k → ℕ) (P2 : ∀ i, BallMat .complex (m i) ((∑ i, m i) - colStart m i) × Bool)
    (a : Fin (∑ i, m i)) (q : Σ i, Fin (m i)) (P : ComplexBall → Prop)
    (h1 : ∀ _hs : colStart m q.1 ≤ a.val, P ((P2 q.1).1 q.2 ⟨a.val - colStart m q.1, by have := a.2; omega⟩))
    (h2 : ¬ colStart m q.1 ≤ a.val → P zeroBall) : P (joinZ m P2 a (finSigmaFinEquiv q)) := by
  have key : ∀ r : Σ i, Fin (m i), r = q → P (if _h : colStart m r.1 ≤ a.val then
      (P2 r.1).1 r.2 ⟨a.val - colStart m r.1, by have := a.2; omega⟩ else zeroBall) := by
    intro r hr
    subst hr
    by_cases hs : colStart m r.1 ≤ a.val
    · exact (congrArg P (dif_pos hs)).mpr (h1 hs)
    · exact (congrArg P (dif_neg hs)).mpr (h2 hs)
  exact key _ (Equiv.symm_apply_apply _ _)

lemma selection_entry {K m : ℕ} {T : Fin K → Fin m → ℝ} (sel : IsSelection T) (p : Fin m → Fin K)
    (hp : ∀ c, T (p c) c = 1) (r : Fin K) (c : Fin m) : T r c = if r = p c then 1 else 0 := by
  split
  next h => rw [h, hp c]
  next h =>
    rcases sel.1 r c with z | o
    · exact z
    · obtain ⟨r0, -, uniq⟩ := sel.2 c
      exact absurd ((uniq r o).trans (uniq (p c) (hp c)).symm) h

/-- What is used of a ball after the products: with a finite radius its words are those of a good pair. -/
def Good (b : ComplexBall) : Prop :=
  b.rad.IsFin → (PairOf.ofBall (k := .complex) b).IsFin ∧ (PairOf.ofBall (k := .complex) b).Low u ∧
    |(cpart (BallOf.hi (k := .complex) b) 0).val| < 2 ^ (1019 : ℤ) ∧
    |(cpart (BallOf.hi (k := .complex) b) 1).val| < 2 ^ (1019 : ℤ)

lemma ten300 : (10 : ℝ) ^ 300 < 2 ^ (997 : ℤ) := by
  have h : (10 : ℝ) ^ 60 ≤ 2 ^ 199 * (5 / 4) := by norm_num
  have e : (2 : ℝ) ^ (997 : ℤ) = (2 ^ 199) ^ 5 * 2 ^ 2 := by
    rw [show (997 : ℤ) = ((199 * 5 + 2 : ℕ) : ℤ) by norm_num, zpow_natCast, pow_add, pow_mul]
  rw [e, show (10 : ℝ) ^ 300 = (10 ^ 60) ^ 5 by rw [← pow_mul]]
  refine lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) h 5) ?_
  rw [mul_pow]
  exact mul_lt_mul_of_pos_left (by norm_num) (by positivity)

lemma good_zero : Good zeroBall := by
  intro _
  have z : float64Zero.IsFin ∧ float64Zero.val = 0 := ⟨trivial, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨⟨z.1, z.1⟩, ⟨z.1, z.1⟩⟩
  · exact ⟨fun _ => ⟨z.1, by simp [zeroBall, BallOf.lo, BallOf.hi, PairOf.ofBall, z.2]⟩,
      fun _ => ⟨z.1, by simp [zeroBall, BallOf.lo, BallOf.hi, PairOf.ofBall, z.2]⟩⟩
  · show |float64Zero.val| < _
    rw [z.2, abs_zero]; positivity
  · show |float64Zero.val| < _
    rw [z.2, abs_zero]; positivity

/-- The diagonal step keeps a finite high word together with a small low word. -/
lemma diagPair_low (M : ArithModel) (zh zl rb : Float64Val) (size : |zh.val| < 2 ^ (1019 : ℤ))
    (low : LowWord u zh zl) (zf : zh.IsFin) : LowWord u (diagPair M zh zl rb).1 (diagPair M zh zl rb).2 := by
  intro fin
  rcases h1 : arith.kernels.exact_arith.sum_exact M zh (M.mul_rn float64One.neg rb) with ⟨s1, e1⟩
  set l' := arith.kernels.front_kernels.add_rd M zl e1 with hl'
  rcases h2 : arith.kernels.exact_arith.sum_exact M s1 l' with ⟨s2, e2⟩
  have eq : diagPair M zh zl rb = (s2, e2) := by
    unfold diagPair
    simp only [h1, ← hl', h2]
  rw [eq] at fin ⊢
  have c1 := arith.kernels.exact_arith.sum_exact.contract M h1
  have c2 := arith.kernels.exact_arith.sum_exact.contract M h2
  obtain ⟨s1f, lf, -⟩ := c2.2.1 fin
  have rd := arith.kernels.front_kernels.add_rd.contract M hl'.symm
  obtain ⟨zlf, e1f, -⟩ := rd.1 lf
  obtain ⟨-, -, e1b⟩ := c1.2.2.1 e1f
  have u0 : (0 : ℝ) ≤ u := by unfold u; positivity
  have uU : u * (2 : ℝ) ^ (1024 : ℤ) = 2 ^ (971 : ℤ) := by
    unfold u
    rw [← zpow_add₀ (two_ne_zero' ℝ)]; rfl
  have e1s : |e1.val| ≤ 2 ^ (971 : ℤ) := by
    refine e1b.trans ?_
    rw [← uU]
    exact mul_le_mul_of_nonneg_left ((abs_val_le_omegaMax s1f).trans omegaMax_lt_two_zpow.le) u0
  have zls : |zl.val| ≤ 2 ^ (971 : ℤ) := by
    refine (low zf).2.trans ?_
    rw [← uU]
    exact mul_le_mul_of_nonneg_left
      (size.le.trans (zpow_le_zpow_right₀ one_le_two (by norm_num))) u0
  have sum : |zl.val + e1.val| ≤ 2 ^ (973 : ℤ) := by
    refine (abs_add_le _ _).trans ((add_le_add zls e1s).trans ?_)
    have e2' : (2 : ℝ) ^ (973 : ℤ) = 2 ^ (971 : ℤ) * 4 := by
      rw [show (973 : ℤ) = 971 + 2 by norm_num, zpow_add₀ (two_ne_zero' ℝ)]
      norm_num
    have pos : (0 : ℝ) < 2 ^ (971 : ℤ) := zpow_pos two_pos _
    rw [e2', ← mul_two]
    exact mul_le_mul_of_nonneg_left (by norm_num) pos.le
  have big : (2 : ℝ) ^ (973 : ℤ) < omegaMax :=
    lt_of_lt_of_le (zpow_lt_zpow_right₀ one_lt_two (show (973 : ℤ) < 974 by norm_num))
      (two_zpow_le_omegaMax (by norm_num))
  have below : -omegaMax ≤ zl.val + e1.val := le_trans (neg_le_neg big.le) (abs_le.1 sum).1
  obtain ⟨-, le, best⟩ := rd.2.2.2.2 zlf e1f below
  have flo : IsFloat64 (-(2 : ℝ) ^ (973 : ℤ)) :=
    NSOrbit.KitFloat.isFloat64_neg (RoundingBallsAux.isFloat64_zpow 973 (by norm_num) (by norm_num))
  have low' := best _ flo (abs_le.1 sum).1
  have lsize : |l'.val| < omegaMax :=
    lt_of_le_of_lt (abs_le.2 ⟨low', le.trans (abs_le.1 sum).2⟩) big
  have e2f := c2.2.2.2.2 fin lsize
  exact ⟨e2f, (c2.2.2.1 e2f).2.2⟩

section Proof

variable {k : ℕ} (K m : Fin k → ℕ)

lemma colSum (T : ∀ i, CMap (K i) (m i)) (f : Fin (∑ i, K i) → ℂ) (i : Fin k) (b : Fin (m i)) :
    ∑ a, diagMap K m T a (finSigmaFinEquiv ⟨i, b⟩) * f a = ∑ r, (((T i).T r b : ℝ) : ℂ) * f (rowOf K i r) := by
  rw [← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma, Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun r _ => ?_
    simp [diagMap, rowOf, Matrix.blockDiagonal'_apply]
  · intro i' _ ne
    refine Finset.sum_eq_zero fun r _ => ?_
    simp [diagMap, Matrix.blockDiagonal'_apply, ne]
  · simp

lemma adj_apply (T : ∀ i, CMap (K i) (m i)) {p : ℕ} (H : Matrix (Fin (∑ i, K i)) (Fin p) ℂ) (i : Fin k)
    (b : Fin (m i)) (s : Fin p) :
    ((diagMap K m T).conjTranspose * H) (finSigmaFinEquiv ⟨i, b⟩) s =
      ∑ r, (((T i).T r b : ℝ) : ℂ) * H (rowOf K i r) s := by
  rw [Matrix.mul_apply, ← colSum K m T (fun a => H a s) i b]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.conjTranspose_apply]
  congr 1
  simp only [diagMap, Matrix.submatrix_apply, Matrix.blockDiagonal'_apply]
  split <;> simp

lemma mul_apply' (T : ∀ i, CMap (K i) (m i)) {p : ℕ} (H : Matrix (Fin p) (Fin (∑ i, K i)) ℂ) (i : Fin k)
    (b : Fin (m i)) (a : Fin p) :
    (H * diagMap K m T) a (finSigmaFinEquiv ⟨i, b⟩) = ∑ r, (((T i).T r b : ℝ) : ℂ) * H a (rowOf K i r) := by
  rw [Matrix.mul_apply, ← colSum K m T (fun c => H a c) i b]
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

/-- With a selection, the sum over the rows of a block is one term. -/
lemma selection_sum {K m : ℕ} {T : Fin K → Fin m → ℝ} (sel : IsSelection T) (p : Fin m → Fin K)
    (hp : ∀ c, T (p c) c = 1) (f : Fin K → ℂ) (b : Fin m) : ∑ r, ((T r b : ℝ) : ℂ) * f r = f (p b) := by
  rw [Finset.sum_eq_single (p b)]
  · rw [hp b]; simp
  · intro r _ ne
    rw [selection_entry sel p hp r b, if_neg ne]
    simp
  · simp

/-- **`congruence_pair`** (`block_zero.md`). `X` is the pair `(h, l)`, so `X.herm` is the matrix `S` of the page, and
`diagMap` is `T`. Conclusions: (1) with a finite diagonal the form of the result at `y` is at most the form of `S` at
`T y`; (2) the diagonal is real; (3) the low words are small in the lower triangle; (4) below the diagonal the words
are finite; (5) without ball maps all is finite and exact; (6) with ball maps the diagonal has `|l| ≤ u |h|` and the
part above the diagonal blocks is 0. Named hypotheses: `short_product` (`AdjointProduct`), the lower triangle of the
input (`eliminate_front`), the ball maps (`skeleton_maps`), the specification of `clamp` and `frexp`, and the sizes
(memory: the unknowns before and after `T` are at most 2,000,000, so that both products take the two-pass way). -/
theorem congruence_pair.contract (M : ArithModel) (Lb : ArithLibsV5) (hO : OutsideFactsV5 M Lb)
    (clampNaN : Float64Val) (hL6 : clampNaN = .nan) (frexpExp : ℝ → ℤ)
    (hFrexp : ∀ v : ℝ, 0 < v → v < 2 ^ frexpExp v) (hL11 : ∀ v : ℝ, 0 < v → (2 : ℝ) ^ (frexpExp v - 1) ≤ v)
    (mul : ShortProduct) (short_product : AdjointProduct mul)
    (memory : (∑ i, K i) ≤ 2000000 ∧ (∑ i, m i) ≤ 2000000)
    (X : PairMat .complex (∑ i, K i) (∑ i, K i)) (fin : X.LowerFin)
    (low : ∀ i j, j ≤ i → (X i j).Low (2 * u)) (whereBig : ∀ i j, j ≤ i → arith.balls.LowWhereBig (X i j))
    (small : ∀ i j, j ≤ i → |(cpart (X i j).hi 0).val| < 10 ^ 300 ∧ |(cpart (X i j).hi 1).val| < 10 ^ 300)
    (T : ∀ i, CMap (K i) (m i)) (rows : ∀ i, (T i).B ≠ none → K i < 2 ^ 20)
    (maps : ∀ i B, (T i).B = some B → EnclosesMat B (cmap (T i).T))
    (out : PairMat .complex (∑ i, m i) (∑ i, m i))
    (h : (out, false) ∈ congruence_pair K m M Lb clampNaN frexpExp mul X T) :
    ((∀ a, (out a a).IsFin) → ∀ y, Cells.qf out.herm y ≤ Cells.qf X.herm ((diagMap K m T).mulVec y)) ∧
    (∀ a, cpart (out a a).hi 1 = float64Zero ∧ cpart (out a a).lo 1 = float64Zero) ∧
    (∀ a b, b ≤ a → (out a b).Low (2 * u)) ∧
    (∀ a b, b < a → (out a b).IsFin ∧ |(cpart (out a b).hi 0).val| < 2 ^ (1020 : ℤ) ∧
      |(cpart (out a b).hi 1).val| < 2 ^ (1020 : ℤ)) ∧
    ((∀ i, (T i).B = none) → out.AllFin ∧
      (∀ a b, |(cpart (out a b).hi 0).val| < 2 ^ (997 : ℤ) ∧ |(cpart (out a b).hi 1).val| < 2 ^ (997 : ℤ)) ∧
      ∀ y, Cells.qf out.herm y = Cells.qf X.herm ((diagMap K m T).mulVec y)) ∧
    ((¬ ∀ i, (T i).B = none) → (∀ a, (out a a).Low u) ∧
      ∀ a b : Fin (∑ i, m i), a.val < colStart m (finSigmaFinEquiv.symm b).1 →
        out a b = PairOf.ofBall (k := .complex) zeroBall) := by
  have u0 : (0 : ℝ) ≤ u := by unfold u; positivity
  have le2 : u ≤ 2 * u := by linarith
  have order : (∑ i, m i) + 256 < 2 ^ 32 := by
    have := memory.2
    omega
  have lowMono : ∀ p : PairOf .complex, p.Low u → p.Low (2 * u) := fun p hp =>
    ⟨LowWord.mono le2 hp.1, LowWord.mono le2 hp.2⟩
  set S := hermPair X with hS
  have fineS : ∀ r s, Fine (S r s) := hermPair_fine X fun i j hji =>
    ⟨fin i j hji, low i j hji, whereBig i j hji, (small i j hji).1, (small i j hji).2⟩
  have exS : ∀ r s, (S r s).val = X.herm r s := fun r s => by
    rw [← hermPair_exact X]; rfl
  have XH : X.herm.IsHermitian := X.herm_isHermitian
  set Tc := diagMap K m T with hTc
  have H0 : (Tc.conjTranspose * X.herm * Tc).IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul _ XH
  unfold congruence_pair at h
  simp only [Prog.mem_bind, Prog.mem_require, Prog.mem_any, ← hS] at h
  obtain ⟨-, sel, pk, hpk, h⟩ := h
  have entry : ∀ (i : Fin k) (hn : (T i).B = none) (f : Fin (K i) → ℂ) (b : Fin (m i)),
      ∑ r, (((T i).T r b : ℝ) : ℂ) * f r = f (pk i hn b) := fun i hn f b =>
    selection_sum (sel i hn) (pk i hn) (hpk i hn) f b
  by_cases hall : ∀ i, (T i).B = none
  · -- no ball map
    rw [dif_pos hall, Prog.mem_pure] at h
    obtain ⟨hout, -⟩ := Prod.mk.inj h
    set o : Fin (∑ i, m i) → Fin (∑ i, K i) := fun c =>
      rowOf K (finSigmaFinEquiv.symm c).1 (pk _ (hall _) (finSigmaFinEquiv.symm c).2) with ho
    have oa : ∀ a b, out a b = S (o a) (o b) := fun a b => by rw [hout]
    have ov : ∀ (i : Fin k) (b : Fin (m i)), o (finSigmaFinEquiv ⟨i, b⟩) = rowOf K i (pk i (hall i) b) := by
      intro i b
      simp only [ho]
      have e : finSigmaFinEquiv.symm (finSigmaFinEquiv (⟨i, b⟩ : Σ i, Fin (m i))) = ⟨i, b⟩ :=
        Equiv.symm_apply_apply _ _
      generalize finSigmaFinEquiv.symm (finSigmaFinEquiv (⟨i, b⟩ : Σ i, Fin (m i))) = q at e ⊢
      subst e
      rfl
    have left : ∀ (p : ℕ) (H : Matrix (Fin (∑ i, K i)) (Fin p) ℂ) c s, (Tc.conjTranspose * H) c s = H (o c) s := by
      intro p H c s
      obtain ⟨⟨i, b⟩, rfl⟩ := finSigmaFinEquiv.surjective c
      rw [hTc, adj_apply, entry i (hall i) (fun r => H (rowOf K i r) s), ov]
    have right : ∀ (p : ℕ) (H : Matrix (Fin p) (Fin (∑ i, K i)) ℂ) a c, (H * Tc) a c = H a (o c) := by
      intro p H a c
      obtain ⟨⟨i, b⟩, rfl⟩ := finSigmaFinEquiv.surjective c
      rw [hTc, mul_apply', entry i (hall i) (fun r => H a (rowOf K i r)), ov]
    have exact : out.exact = Tc.conjTranspose * X.herm * Tc := by
      funext a b
      show (out a b).val = _
      rw [oa, exS, right, left]
    have form : ∀ y, Cells.qf out.herm y = Cells.qf X.herm (Tc.mulVec y) := by
      intro y
      rw [← qf_congr, PairMat.herm, exact, Cells.herm_of_isHermitian H0]
    have imag : ∀ a, cpart (out a a).hi 1 = float64Zero ∧ cpart (out a a).lo 1 = float64Zero := by
      intro a
      rw [oa]
      simp only [hS, hermPair, lt_irrefl, if_false]
      exact ⟨rfl, rfl⟩
    refine ⟨fun _ y => (form y).le, imag, fun a b _ => ?_, fun a b _ => ?_, fun _ => ?_, fun hn => absurd hall hn⟩
    · rw [oa]; exact (fineS _ _).2.1
    · rw [oa]
      have big : (10 : ℝ) ^ 300 < 2 ^ (1020 : ℤ) :=
        ten300.trans (zpow_lt_zpow_right₀ one_lt_two (by norm_num))
      exact ⟨(fineS _ _).1, (fineS _ _).2.2.2.1.trans big, (fineS _ _).2.2.2.2.trans big⟩
    · refine ⟨fun a b => ?_, fun a b => ?_, form⟩
      · rw [oa]; exact (fineS _ _).1
      · rw [oa]
        exact ⟨(fineS _ _).2.2.2.1.trans ten300, (fineS _ _).2.2.2.2.trans ten300⟩
  · -- at least one ball map
    rw [dif_neg hall] at h
    simp only [Prog.mem_bind, Prog.mem_each, Prog.mem_any, Prog.mem_pure] at h
    obtain ⟨P1, hP1, P2, hP2, w, -, res, hres, e⟩ := h
    obtain ⟨hout, flag⟩ := Prod.mk.inj e
    have flags : ¬((∃ i, (P1 i).2 = true) ∨ ∃ i, (P2 i).2 = true) := of_decide_eq_false flag.symm
    rw [not_or, not_exists, not_exists] at flags
    set Sb : BallMat .complex (∑ i, K i) (∑ i, K i) := fun r s =>
      arith.balls.ball_of_pair (k := .complex) (fun p => (S p.1 p.2).hi) (fun p => (S p.1 p.2).lo) (r, s) with hSb
    have SbP : ∀ r s, (Sb r s).Encloses (X.herm r s) ∧ Good (Sb r s) := by
      intro r s
      have c := arith.balls.ball_of_pair.contract (k := .complex) (h := fun p => (S p.1 p.2).hi)
        (l := fun p => (S p.1 p.2).lo) (fun p => (fineS p.1 p.2).1.1) (fun p => (fineS p.1 p.2).1.2)
        (fun p => (fineS p.1 p.2).2.1) (r, s)
      obtain ⟨⟨hhi, hlo, -⟩, lof, -, -, -, encl⟩ := c
      obtain ⟨lowu, en⟩ := encl (fineS r s).2.2.1
      refine ⟨by rw [← exS]; exact en, fun _ => ?_⟩
      have ob : PairOf.ofBall (k := .complex) (Sb r s) =
          PairOf.mk (S r s).hi (arith.balls.cleanedNum (S r s).hi (S r s).lo) := by
        show PairOf.mk _ _ = _
        rw [hhi, hlo]
      have big : (10 : ℝ) ^ 300 < 2 ^ (1019 : ℤ) :=
        ten300.trans (zpow_lt_zpow_right₀ one_lt_two (by norm_num))
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [ob]; exact ⟨(fineS r s).1.1, lof⟩
      · rw [ob]; exact lowu
      · have : BallOf.hi (k := .complex) (Sb r s) = (S r s).hi := hhi
        rw [this]; exact (fineS r s).2.2.2.1.trans big
      · have : BallOf.hi (k := .complex) (Sb r s) = (S r s).hi := hhi
        rw [this]; exact (fineS r s).2.2.2.2.trans big
    set Y0 := Tc.conjTranspose * X.herm with hY0
    set Y : BallMat .complex (∑ i, m i) (∑ i, K i) := fun a s =>
      (P1 (finSigmaFinEquiv.symm a).1).1 (finSigmaFinEquiv.symm a).2 s with hY
    have F1 : ∀ i (b : Fin (m i)) s, ((P1 i).1 b s).Encloses (Y0 (finSigmaFinEquiv ⟨i, b⟩) s) ∧
        Good ((P1 i).1 b s) := by
      intro i b s
      have val : Y0 (finSigmaFinEquiv ⟨i, b⟩) s = ∑ r, (((T i).T r b : ℝ) : ℂ) * X.herm (rowOf K i r) s := by
        rw [hY0, hTc, adj_apply]
      have p := hP1 i
      unfold firstPiece at p
      by_cases hn : (T i).B = none
      · rw [dif_pos hn, Prog.mem_pure] at p
        rw [p, val, entry i hn (fun r => X.herm (rowOf K i r) s)]
        exact SbP _ _
      · rw [dif_neg hn] at p
        have f : (P1 i).2 = false := by simpa using flags.1 i
        have p' : ((P1 i).1, false) ∈ mul (K i) (m i) (∑ i, K i)
            ((T i).B.get (Option.isSome_iff_ne_none.2 hn)) (fun r s => Sb (rowOf K i r) s) := by
          rw [← f]; exact p
        obtain ⟨en, gd⟩ := short_product _ _ _ (rows i hn) memory.1 _ _ _ p' (cmap (T i).T)
          (Matrix.of fun r s => X.herm (rowOf K i r) s)
          (maps i _ (Option.some_get _).symm) (fun r s => (SbP (rowOf K i r) s).1)
        refine ⟨?_, gd b s⟩
        have := en b s
        rw [Matrix.mul_apply] at this
        rw [val]
        simpa [cmap, Matrix.conjTranspose_apply] using this
    have YP : ∀ a s, (Y a s).Encloses (Y0 a s) ∧ Good (Y a s) := by
      intro a s
      have := F1 (finSigmaFinEquiv.symm a).1 (finSigmaFinEquiv.symm a).2 s
      rwa [show (⟨(finSigmaFinEquiv.symm a).1, (finSigmaFinEquiv.symm a).2⟩ : Σ i, Fin (m i)) =
        finSigmaFinEquiv.symm a from rfl, Equiv.apply_symm_apply] at this
    have F2 : ∀ i (b : Fin (m i)) (t : Fin ((∑ i, m i) - colStart m i)),
        ((P2 i).1 b t).Encloses ((Y0 * Tc) ⟨colStart m i + t.val, by have := t.2; omega⟩
          (finSigmaFinEquiv ⟨i, b⟩)) ∧ Good ((P2 i).1 b t) := by
      intro i b t
      have val : (Y0 * Tc) ⟨colStart m i + t.val, by have := t.2; omega⟩ (finSigmaFinEquiv ⟨i, b⟩) =
          ∑ r, (((T i).T r b : ℝ) : ℂ) * Y0 ⟨colStart m i + t.val, by have := t.2; omega⟩ (rowOf K i r) := by
        rw [hTc, mul_apply']
      have p := hP2 i
      unfold secondPiece at p
      by_cases hn : (T i).B = none
      · rw [dif_pos hn, Prog.mem_pure] at p
        rw [p, val, entry i hn (fun r => Y0 _ (rowOf K i r))]
        exact YP _ _
      · rw [dif_neg hn] at p
        have f : (P2 i).2 = false := by simpa using flags.2 i
        have p' : ((P2 i).1, false) ∈ mul (K i) (m i) _ ((T i).B.get (Option.isSome_iff_ne_none.2 hn))
            (fun r t => Y ⟨colStart m i + t.val, by have := t.2; omega⟩ (rowOf K i r)) := by
          rw [← f]; exact p
        obtain ⟨en, gd⟩ := short_product _ _ _ (rows i hn) (le_trans (Nat.sub_le _ _) memory.2) _ _ _ p'
          (cmap (T i).T)
          (Matrix.of fun r t => Y0 ⟨colStart m i + t.val, by have := t.2; omega⟩ (rowOf K i r))
          (maps i _ (Option.some_get _).symm)
          (fun r t => (YP ⟨colStart m i + t.val, by have := t.2; omega⟩ (rowOf K i r)).1)
        refine ⟨?_, gd b t⟩
        have := en b t
        rw [Matrix.mul_apply] at this
        rw [val]
        simpa [cmap, Matrix.conjTranspose_apply] using this
    set Z := joinZ m P2 with hZ
    have main : ∀ (a : Fin (∑ i, m i)) (q : Σ i, Fin (m i)) (_ : colStart m q.1 ≤ a.val),
        Good ((P2 q.1).1 q.2 ⟨a.val - colStart m q.1, by have := a.2; omega⟩) ∧
        ((P2 q.1).1 q.2 ⟨a.val - colStart m q.1, by have := a.2; omega⟩).Encloses
          ((Y0 * Tc) a (finSigmaFinEquiv q)) := by
      intro a q hs
      have f := F2 q.1 q.2 ⟨a.val - colStart m q.1, by have := a.2; omega⟩
      have ea : (⟨colStart m q.1 + (a.val - colStart m q.1), by have := a.2; omega⟩ : Fin (∑ i, m i)) = a :=
        Fin.ext (by show colStart m q.1 + (a.val - colStart m q.1) = a.val; omega)
      rw [ea] at f
      exact ⟨f.2, f.1⟩
    have ZP : ∀ a b, Good (Z a b) ∧ (b ≤ a → (Z a b).Encloses ((Y0 * Tc) a b)) := by
      intro a b
      obtain ⟨q, rfl⟩ := finSigmaFinEquiv.surjective b
      have start : colStart m q.1 ≤ (finSigmaFinEquiv q).val := by
        obtain ⟨i, c⟩ := q
        rw [colStart_add]; exact Nat.le_add_right _ _
      exact joinZ_cases m P2 a q (fun z => Good z ∧ (finSigmaFinEquiv q ≤ a →
          BallOf.Encloses (k := .complex) z ((Y0 * Tc) a (finSigmaFinEquiv q))))
        (fun hs => ⟨(main a q hs).1, fun _ => (main a q hs).2⟩)
        (fun hs => ⟨good_zero, fun hle => absurd (le_trans start (Fin.le_def.1 hle)) hs⟩)
    have below := below_words M Lb hO frexpExp hFrexp hL11 order Z w res (hL6 ▸ hres)
    have radf : ∀ a b, b ≤ a → (Z a b).rad.IsFin := below.2.2
    have off : ∀ a b, b < a → res.1 a b = PairOf.ofBall (k := .complex) (Z a b) := fun a b hab =>
      below.1 a b (ne_of_gt hab)
    have offP : ∀ a b, b < a → (res.1 a b).IsFin ∧ (res.1 a b).Low u ∧
        |(cpart (res.1 a b).hi 0).val| < 2 ^ (1019 : ℤ) ∧ |(cpart (res.1 a b).hi 1).val| < 2 ^ (1019 : ℤ) := by
      intro a b hab
      rw [off a b hab]
      exact (ZP a b).1 (radf a b hab.le)
    have diag : ∀ a, (res.1 a a).Low u ∧ cpart (res.1 a a).hi 1 = float64Zero ∧
        cpart (res.1 a a).lo 1 = float64Zero := by
      intro a
      obtain ⟨i1, i2, rb, e⟩ := below.2.1 a
      refine ⟨?_, i1, i2⟩
      obtain ⟨zf, zlow, z0, -⟩ := (ZP a a).1 (radf a a le_rfl)
      have d : LowWord u
          (diagPair M (cpart (BallOf.hi (k := .complex) (Z a a)) 0) (cpart (BallOf.lo (k := .complex) (Z a a)) 0)
            rb).1
          (diagPair M (cpart (BallOf.hi (k := .complex) (Z a a)) 0) (cpart (BallOf.lo (k := .complex) (Z a a)) 0)
            rb).2 := diagPair_low M _ _ rb z0 zlow.1 zf.1.1
      rw [← e] at d
      refine ⟨d, ?_⟩
      show LowWord u (cpart (res.1 a a).hi 1) (cpart (res.1 a a).lo 1)
      rw [i1, i2]
      intro _
      exact ⟨trivial, by simp [float64Zero, Float64Val.val]⟩
    rw [hout]
    refine ⟨fun dfin y => ?_, fun a => (diag a).2, fun a b hab => ?_, fun a b hab => ?_, fun hn => absurd hn hall,
      fun _ => ⟨fun a => (diag a).1, fun a b hab => ?_⟩⟩
    · have lf : res.1.LowerFin := fun a b hab => by
        rcases lt_or_eq_of_le hab with h' | h'
        · exact (offP a b h').1
        · rw [h']; exact dfin a
      have c := arith.front.form_below_ball.contract M Lb hO clampNaN hL6 frexpExp hFrexp hL11 (k := .complex)
        order Z 0 (some (0, w)) res hres lf
      have q := (c.2.2 (Tc.conjTranspose * X.herm * Tc) H0 (fun a b hab => by
        have := (ZP a b).2 hab
        rwa [hY0] at this)).1 y
      rwa [qf_congr] at q
    · rcases lt_or_eq_of_le hab with h' | h'
      · exact lowMono _ (offP a b h').2.1
      · rw [h']; exact lowMono _ (diag a).1
    · have big : (2 : ℝ) ^ (1019 : ℤ) < 2 ^ (1020 : ℤ) := zpow_lt_zpow_right₀ one_lt_two (by norm_num)
      exact ⟨(offP a b hab).1, (offP a b hab).2.2.1.trans big, (offP a b hab).2.2.2.trans big⟩
    · have hs := colStart_le m b
      have ne : a ≠ b := fun e => by rw [e] at hab; omega
      rw [below.1 a b ne]
      congr 1
      simp only [hZ, joinZ]
      exact dif_neg (by omega)

/-- With ball maps left out there is a result, for selections. -/
theorem congruence_pair.exists_result (M : ArithModel) (Lb : ArithLibsV5) (clampNaN : Float64Val) (frexpExp : ℝ → ℤ)
    (mul : ShortProduct) (X : PairMat .complex (∑ i, K i) (∑ i, K i)) (T : ∀ i, CMap (K i) (m i))
    (none_ : ∀ i, (T i).B = none) (sel : ∀ i, IsSelection (T i).T) :
    ∃ out, (out, false) ∈ congruence_pair K m M Lb clampNaN frexpExp mul X T := by
  have pk : ∀ i (c : Fin (m i)), ∃ r, (T i).T r c = 1 := fun i c => ((sel i).2 c).exists
  choose p hp using pk
  let o : Fin (∑ i, m i) → Fin (∑ i, K i) := fun c =>
    rowOf K (finSigmaFinEquiv.symm c).1 (p _ (finSigmaFinEquiv.symm c).2)
  refine ⟨fun a b => hermPair X (o a) (o b), ?_⟩
  unfold congruence_pair
  simp only [Prog.mem_bind, Prog.mem_require, Prog.mem_any]
  refine ⟨(), fun i _ => sel i, fun i _ => p i, fun i _ => hp i, ?_⟩
  rw [dif_pos none_, Prog.mem_pure]

/-- The hypotheses on the short products can hold: a product that knows nothing. -/
theorem adjointProduct_example : ∃ mul : ShortProduct, AdjointProduct mul := by
  refine ⟨fun _ _ _ _ _ => pure (fun _ _ => BallOf.unknown .complex, false), ?_⟩
  intro K m n _ _ A B P hP X Y _ _
  rw [Prog.mem_pure, Prod.mk.injEq] at hP
  rw [hP.1]
  refine ⟨fun i j => BallOf.unknown_encloses .complex (by simp), fun i j fin => ?_⟩
  exact fin.elim

/-- The hypotheses on the input can hold: the pair of zeros. -/
theorem congruence_pair.exists_example (N : ℕ) :
    ∃ X : PairMat .complex N N, X.LowerFin ∧ (∀ i j, j ≤ i → (X i j).Low (2 * u)) ∧
      (∀ i j, j ≤ i → arith.balls.LowWhereBig (X i j)) ∧
      (∀ i j, j ≤ i → |(cpart (X i j).hi 0).val| < 10 ^ 300 ∧ |(cpart (X i j).hi 1).val| < 10 ^ 300) := by
  let z : NumOf .complex := ((float64Zero, float64Zero) : ComplexF)
  have zv : float64Zero.val = 0 := rfl
  have u0 : (0 : ℝ) ≤ u := by unfold u; positivity
  have lw : LowWord (2 * u) float64Zero float64Zero := fun _ => ⟨trivial, by simp [zv]⟩
  refine ⟨fun _ _ => ⟨z, z⟩, fun _ _ _ => ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩, fun _ _ _ => ⟨lw, lw⟩,
    fun _ _ _ => ?_, fun _ _ _ => ?_⟩
  · refine ⟨fun h => ?_, fun h => ?_⟩ <;> simp [z, zv] <;> positivity
  · constructor <;> simp [z, cpart, zv]

end Proof

/-! ### Examples: the hypotheses of the contracts with several assumptions can all hold -/

theorem scaled_sum.exists_example (M : ArithModel) :
    ∃ (scale : Float64Val) (before after : Memory), scale.IsFin ∧ (scale.val = 1 ∨ scale.val = -1) ∧
      (∀ r < 1, ∀ s < 1, ∀ r' < 1, ∀ s' < 1, (0 : ℤ) = 0 → r = r' ∧ s = s') ∧
      (∀ r < 1, ∀ s < 1, ∀ r' < 1, ∀ s' < 1, (0 : ℤ) + 0 ≠ 1 + 0) ∧
      (∀ r < 1, ∀ s < 1, ∀ r' < 1, ∀ s' < 1,
        (2 : ℤ) + 0 ≠ 0 + 0 ∧ (2 : ℤ) + 0 ≠ 1 + 0 ∧ (3 : ℤ) + 0 ≠ 0 + 0 ∧ (3 : ℤ) + 0 ≠ 1 + 0) ∧
      (∀ r < 1, ∀ s < 1, LowAt (2 * u) (before (0 + 0)) (before (1 + 0))) ∧
      (∀ r < 1, ∀ s < 1, LowAt (4 * u) (before (2 + 0)) (before (3 + 0))) ∧
      after ∈ scaled_sum M 0 1 2 3 (fun _ _ => 0) (fun _ _ => 0) 1 1 scale before := by
  have zv : float64Zero.val = 0 := rfl
  have u0 : (0 : ℝ) ≤ u := by unfold u; positivity
  have low : ∀ c : ℝ, LowAt c float64Zero float64Zero := fun c _ => ⟨trivial, by simp [zv]⟩
  obtain ⟨after, h⟩ := scaled_sum.exists_result M 0 1 2 3 (fun _ _ => 0) (fun _ _ => 0) 1 1 float64One
    (fun _ => float64Zero)
  exact ⟨float64One, _, after, trivial, Or.inl rfl,
    fun r hr s hs r' hr' s' hs' _ => by omega,
    fun _ _ _ _ _ _ _ _ => by norm_num, fun _ _ _ _ _ _ _ _ => by norm_num,
    fun _ _ _ _ => low _, fun _ _ _ _ => low _, h⟩

theorem schur_loss.exists_example (M : ArithModel) (r c : ℕ) (X : PairMat .complex r c) :
    ∃ (abs_sums : AbsSums) (wa : Fin r → Float64Val) (wb : Fin c → Float64Val) (cr : Float64Val),
      AbsSumsUp abs_sums ∧ (∀ i, Pow2 (wa i)) ∧ (∀ j, Pow2 (wb j)) ∧ cr.IsFin ∧ 0 ≤ cr.val ∧
      ∃ out, out ∈ schur_loss abs_sums M X wa wb cr := by
  have one : Pow2 float64One := ⟨trivial, 0, by rw [zpow_zero]; rfl⟩
  let inf : AbsSums := fun _ _ _ _ _ => pure (fun _ => Float64Val.posInf, fun _ => Float64Val.posInf)
  have nn : NonNegOrInf Float64Val.posInf := ⟨by simp, fun f => f.elim⟩
  refine ⟨inf, fun _ => float64One, fun _ => float64One, float64Zero, ?_, fun _ => one, fun _ => one, trivial,
    le_of_eq rfl, schur_loss.exists_result inf (fun _ _ _ _ _ => ⟨_, rfl⟩) M X _ _ _⟩
  intro r c X row_w col_w _ _ out h
  rw [show out = (fun _ => Float64Val.posInf, fun _ => Float64Val.posInf) from h]
  exact ⟨fun _ => ⟨nn, fun f => f.elim⟩, fun _ => ⟨nn, fun f => f.elim⟩⟩

theorem subtract_loss.exists_example (M : ArithModel) (n : ℕ) :
    ∃ (H : PairMat .real n n) (lam : Fin 0 → Float64Val) (res : PairMat .real n n),
      (∀ mu < n, (lossTerms 0 [] lam mu).length ≤ 2 ^ 20) ∧ (∀ i : Fin n, LowAt (2 * u) (H i i).hi (H i i).lo) ∧
      res ∈ subtract_loss M H 0 [] lam := by
  have zv : float64Zero.val = 0 := rfl
  have u0 : (0 : ℝ) ≤ u := by unfold u; positivity
  have low : LowAt (2 * u) float64Zero float64Zero := fun _ => ⟨trivial, by simp [zv]⟩
  obtain ⟨res, h⟩ := subtract_loss.exists_result M (fun _ _ : Fin n => (⟨float64Zero, float64Zero⟩ : PairOf .real)) 0 []
    (fun i : Fin 0 => i.elim0) (fun i => i.elim0)
  exact ⟨_, _, res, fun mu _ => by simp [lossTerms], fun _ => low, h⟩

private lemma rn_zero (M : ArithModel) : M.rn 0 = 0 :=
  rn_of_unbounded M ⟨0, 0, by norm_num, by norm_num, by simp⟩

/-- A product of two finite doubles that is itself a double is exact. -/
private lemma mul_exact (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) {y : ℝ}
    (hy : a.val * b.val = y) (rep : M.rn y = y) (top : |y| ≤ omegaMax) :
    (M.mul_rn a b).IsFin ∧ (M.mul_rn a b).val = y := by
  have f : (M.mul_rn a b).IsFin := by
    rw [mul_rn_finite M ha hb, roundRNVal_isFin_iff, hy, rep]; exact top
  refine ⟨f, ?_⟩
  rw [mul_rn_finite M ha hb] at f ⊢
  rw [roundRNVal_val M f, hy, rep]

private lemma mul_zero_val (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin)
    (h : a.val * b.val = 0) : M.mul_rn a b = float64Zero := by
  have om : (0 : ℝ) ≤ omegaMax := le_trans zero_le_two two_le_omegaMax
  have e := mul_exact M ha hb h (rn_zero M) (by rwa [abs_zero])
  exact eq_of_val e.1 trivial e.2

/-- The diagonal step on the pair of zeros with the least loss gives a finite high word. -/
private lemma diag_floor_fin (M : ArithModel) : (diagPair M float64Zero float64Zero (floorLoss M)).1.IsFin := by
  have f := floorLoss_spec M
  have mone : float64One.neg.IsFin ∧ float64One.neg.val = -1 := ⟨trivial, rfl⟩
  have small : |-(2 : ℝ) ^ (-600 : ℤ)| ≤ omegaMax := by
    rw [abs_neg, abs_of_pos (by positivity)]
    exact ((zpow_le_zpow_right₀ one_le_two (show (-600 : ℤ) ≤ 1 by norm_num)).trans_eq (zpow_one _)).trans
      two_le_omegaMax
  have rep : M.rn (-(2 : ℝ) ^ (-600 : ℤ)) = -(2 : ℝ) ^ (-600 : ℤ) :=
    rn_of_unbounded M ⟨-1, -600, by norm_num, by norm_num, by push_cast; ring⟩
  have X := mul_exact M mone.1 f.1 (y := -(2 : ℝ) ^ (-600 : ℤ)) (by rw [mone.2, f.2, neg_one_mul]) rep small
  set x := M.mul_rn float64One.neg (floorLoss M) with hx
  have xtop : |x.val| < omegaMax := by
    rw [X.2, abs_neg, abs_of_pos (by positivity)]
    exact lt_of_lt_of_le (zpow_lt_zpow_right₀ one_lt_two (show (-600 : ℤ) < 1 by norm_num))
      ((zpow_one (2 : ℝ)).le.trans two_le_omegaMax)
  have zx : (M.add_rn float64Zero x).IsFin ∧ (M.add_rn float64Zero x).val = x.val := by
    have v : M.rn (float64Zero.val + x.val) = x.val := by rw [zero_val, zero_add, rn_self M X.1]
    have fi : (M.add_rn float64Zero x).IsFin := by
      rw [add_rn_isFin_iff]
      refine ⟨trivial, X.1, ?_⟩
      rw [v]; exact xtop.le
    exact ⟨fi, by rw [(add_val M fi).2.2, v]⟩
  unfold diagPair
  rw [← hx]
  obtain ⟨s1, e1, h1⟩ : ∃ s e, arith.kernels.exact_arith.sum_exact M float64Zero x = (s, e) := ⟨_, _, rfl⟩
  simp only [h1]
  have c1 := arith.kernels.exact_arith.sum_exact.contract M h1
  have s1f : s1.IsFin := c1.1 ▸ zx.1
  have s1v : s1.val = x.val := by rw [c1.1, zx.2]
  have e1f : e1.IsFin := c1.2.2.2.2 s1f xtop
  have e1v : e1.val = 0 := by
    have := (c1.2.2.1 e1f).2.1
    rw [zero_val, zero_add, s1v] at this
    linarith
  have rd := arith.kernels.front_kernels.add_rd.contract M (x := float64Zero) (y := e1) rfl
  set l1 := arith.kernels.front_kernels.add_rd M float64Zero e1
  have low : -omegaMax ≤ float64Zero.val + e1.val := by
    rw [zero_val, e1v, add_zero]
    exact neg_nonpos.2 (le_trans zero_le_two two_le_omegaMax)
  obtain ⟨lf, lle, lge⟩ := rd.2.2.2.2 trivial e1f low
  have l1v : l1.val = 0 := by
    refine le_antisymm (by rwa [zero_val, e1v, add_zero] at lle) (lge 0 ?_ (by rw [zero_val, e1v, add_zero]))
    refine ⟨⟨0, 0, by norm_num, by norm_num, by simp⟩, ?_⟩
    rw [abs_zero]; exact le_trans zero_le_two two_le_omegaMax
  have c2 : (M.add_rn s1 l1).IsFin := by
    rw [add_rn_isFin_iff]
    refine ⟨s1f, lf, ?_⟩
    rw [l1v, add_zero, rn_self M s1f, s1v]; exact xtop.le
  exact (arith.kernels.exact_arith.sum_exact.contract M (a := s1) (b := l1) rfl).1 ▸ c2

/-- With one piece of one row, the matrix 0 at the place 0 and no place for the imaginary part, and sums that are exact
for the matrix 0: all hypotheses of the contract hold together, and there is a result with finite high words. -/
theorem RealBlockZero.real_leaf.exists_example (M : ArithModel) :
    ∃ (abs_sums : AbsSums) (pieces : List Piece) (res : PairMat .real 1 1), pieces ≠ [] ∧ AbsSumsUp abs_sums ∧
      (∀ q ∈ pieces, q.Ok 1) ∧ (∀ i j : Fin 1, (pieces.flatMap fun q => q.addends i j).length ≤ 4) ∧
      res ∈ RealBlockZero.real_leaf abs_sums M 1 pieces ∧ ∀ i j : Fin 1, j ≤ i → Float64Val.IsFin (res i j).hi := by
  classical
  let z : PairOf .complex :=
    ⟨((float64Zero, float64Zero) : ComplexF), ((float64Zero, float64Zero) : ComplexF)⟩
  have cz : ∀ c : ℕ, cpart z.hi c = float64Zero ∧ cpart z.lo c = float64Zero := by
    intro c
    unfold cpart
    constructor <;> split <;> rfl
  have mz : msize z = 0 := by simp [msize, (cz 0).1, (cz 0).2, (cz 1).1, (cz 1).2, zero_val]
  have nn : NonNegOrInf Float64Val.posInf := ⟨by simp, fun f => f.elim⟩
  have zn : NonNegOrInf float64Zero := nonNegOrInf_of_fin trivial le_rfl
  let inf : AbsSums := fun _ _ X row_w col_w => pure
    (fun i => if ∀ j, X i j = z ∧ (col_w j).IsFin then float64Zero else Float64Val.posInf,
     fun j => if ∀ i, X i j = z ∧ (row_w i).IsFin then float64Zero else Float64Val.posInf)
  have up : AbsSumsUp inf := by
    intro r c X row_w col_w _ _ out h
    replace h := Prog.mem_pure.1 h
    subst h
    refine ⟨fun i => ?_, fun j => ?_⟩
    · dsimp only
      split_ifs with H
      · exact ⟨zn, fun _ => ⟨fun j => ⟨(H j).1 ▸ ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩, (H j).2⟩,
          le_of_eq (Finset.sum_eq_zero fun j _ => by rw [(H j).1, mz, zero_mul])⟩⟩
      · exact ⟨nn, fun f => f.elim⟩
    · dsimp only
      split_ifs with H
      · exact ⟨zn, fun _ => ⟨fun i => (H i).2,
          le_of_eq (Finset.sum_eq_zero fun i _ => by rw [(H i).1, mz, zero_mul])⟩⟩
      · exact ⟨nn, fun f => f.elim⟩
  let q : Piece := ⟨1, fun _ _ => z, fun p _ => if p = 0 then 0 else -1, fun _ => 1, fun _ => float64One⟩
  have one : Pow2 float64One := ⟨trivial, 0, by rw [zpow_zero]; rfl⟩
  have ok : q.Ok 1 := by
    refine ⟨fun _ => Or.inl rfl, fun _ _ => ?_, fun _ _ c => ?_, fun _ r r2 _ _ _ _ => ?_, fun _ _ i _ h => ?_,
      fun _ => one, fun _ h => ?_⟩
    · refine ⟨rfl, ?_, rfl, ?_⟩
      · show (cpart z.hi 1).val = -(cpart z.hi 1).val
        rw [(cz 1).1, zero_val, neg_zero]
      · show (cpart z.lo 1).val = -(cpart z.lo 1).val
        rw [(cz 1).2, zero_val, neg_zero]
    · have h : LowAt (2 * u) float64Zero float64Zero := fun _ => ⟨trivial, by simp [zero_val]⟩
      show LowAt (2 * u) (cpart z.hi c) (cpart z.lo c)
      -- the two words of `z` are the same pair, so one rewrite changes both
      rw [(cz c).1]
      exact h
    · exact Subsingleton.elim (α := Fin 1) r r2
    · change (-1 : ℤ) = (i.val : ℤ) at h
      omega
    · change 1 < float64One.val at h
      rw [one_fin.2] at h
      exact absurd h (lt_irrefl _)
  have four : ∀ i j : Fin 1, (([q] : List Piece).flatMap fun p => p.addends i j).length ≤ 4 := by
    intro i j
    have len : ∀ l : List Addend, (l.map fun _ => (1 : ℝ)).sum = (l.length : ℝ) := by simp
    have h : ((q.addends i j).length : ℝ) ≤ 4 := by
      rw [← len]
      unfold Piece.addends
      rw [addends_sum]
      have t : ∀ p p2 : Fin 2, (∑ r : Fin q.m, ∑ r2 : Fin q.m,
          if q.pa p r = ((i : ℕ) : ℤ) ∧ q.pa p2 r2 = ((j : ℕ) : ℤ) then (1 : ℝ) else 0) ≤ 1 := by
        intro p p2
        show (∑ r : Fin 1, ∑ r2 : Fin 1, _) ≤ (1 : ℝ)
        rw [Fin.sum_univ_one, Fin.sum_univ_one]
        split <;> norm_num
      refine (Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun p2 _ => t p p2).trans ?_
      norm_num
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact_mod_cast h
  -- the sums are 0
  have hpre : real_leaf_sum M 1 [q] = fun _ _ => (⟨float64Zero, float64Zero⟩ : PairOf .real) := by
    funext i j
    have e := sum_entry M 1 [q] i j
    have still : ∀ l : List Addend, (∀ a ∈ l, a.x = float64Zero) → chain M l = (float64Zero, float64Zero) := by
      intro l h
      unfold chain
      induction l with
      | nil => rfl
      | cons a l ih =>
        have : step M (float64Zero, float64Zero) a = (float64Zero, float64Zero) := by
          unfold step scaled_pair
          rw [if_pos (h a (List.mem_cons_self ..))]
        rw [List.foldl_cons, this]
        exact ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    have c := still ([q].flatMap fun p => p.addends i j) (fun a ha => by
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at ha
      unfold Piece.addends cells.block_zero.addends at ha
      simp only [List.mem_flatMap, List.mem_finRange, true_and] at ha
      obtain ⟨p, p2, s0, -, s1, -, r, r2, h⟩ := ha
      split_ifs at h
      swap
      · exact absurd h List.not_mem_nil
      rw [List.mem_singleton] at h
      subst h
      exact (cz _).1)
    rw [c] at e
    have h1 := e.1
    have h2 := e.2
    revert h1 h2
    generalize real_leaf_sum M 1 [q] i j = w
    obtain ⟨a, b⟩ := w
    intro h1 h2
    exact congr (congrArg PairOf.mk h1) h2
  -- the losses are 0
  have c0 := CR_spec M
  have p0 := SUM_UP_spec M
  have m1 : M.mul_rn float64Zero (CR M) = float64Zero := mul_zero_val M trivial c0.1 (by rw [zero_val, zero_mul])
  have a1 : M.add_rn float64Zero float64Zero = float64Zero := add_rn_zero_zero M
  have m2 : M.mul_rn float64One float64Zero = float64Zero :=
    mul_zero_val M one.1 trivial (by rw [zero_val, mul_zero])
  have m3 : M.mul_rn float64Zero (SUM_UP M) = float64Zero := mul_zero_val M trivial p0.1 (by rw [zero_val, zero_mul])
  have wfin : (M.div_rn float64One float64One).IsFin := by
    have d : float64One = .finite 1 NSOrbit.LapRnd147Aux1.isF_one := rfl
    rw [d, M.div_rn_fin 1 _ 1 _ one_ne_zero, roundRNVal_isFin_iff]
    rw [show (1 : ℝ) / 1 = 1 by norm_num,
      show M.rn 1 = 1 from rn_of_unbounded M ⟨1, 0, by norm_num, by norm_num, by simp⟩, abs_one]
    exact le_trans one_le_two two_le_omegaMax
  have sl : (fun _ : Fin 1 => float64Zero, fun _ : Fin 1 => float64Zero) ∈
      schur_loss inf M q.S q.w q.w (CR M) := by
    unfold schur_loss
    refine Prog.mem_bind.2 ⟨(fun _ => float64Zero, fun _ => float64Zero), ?_, Prog.mem_pure.2 ?_⟩
    · rw [if_neg (show ¬ q.m * q.m = 0 by decide)]
      refine Prog.mem_pure.2 (Prod.ext (funext fun i => ?_) (funext fun j => ?_))
      · exact (if_pos fun _ => ⟨rfl, wfin⟩).symm
      · exact (if_pos fun _ => ⟨rfl, wfin⟩).symm
    · have w : ∀ i, q.w i = float64One := fun _ => rfl
      simp only [w, m1, a1, m2, m3]
      rfl
  have lam : leaf_loss M float64Zero float64Zero = float64Zero := by
    unfold leaf_loss; rw [a1, m3]
  have vz : (fun _ : Fin 1 => float64Zero) ∈
      index_add M 1 0 [q.pa 0, q.pa 1] (fun _ : Fin q.m => float64Zero) := by
    intro mu
    refine ⟨_, List.Perm.refl _, ?_⟩
    have still : ∀ l : List Float64Val, (∀ t ∈ l, t = float64Zero) → l.foldl M.add_rn float64Zero = float64Zero := by
      intro l h
      induction l with
      | nil => rfl
      | cons a l ih =>
        rw [List.foldl_cons, h a (List.mem_cons_self ..), a1]
        exact ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    refine (still _ fun t ht => ?_).symm
    unfold lossTerms at ht
    simp only [List.mem_flatMap] at ht
    obtain ⟨p, -, r, -, h⟩ := ht
    split_ifs at h
    · exact List.mem_singleton.1 h
    · exact absurd h List.not_mem_nil
  have cl : clampLoss M float64Zero = floorLoss M := by
    show (if (0 : ℝ) < (2 : ℝ) ^ (-600 : ℤ) then floorLoss M else _) = floorLoss M
    rw [if_pos (by positivity)]
  let d := diagPair M float64Zero float64Zero (floorLoss M)
  refine ⟨inf, [q], fun _ _ => ⟨d.1, d.2⟩, List.cons_ne_nil _ _, up,
    fun p hp => List.mem_singleton.1 hp ▸ ok, four, ?_, fun _ _ _ => diag_floor_fin M⟩
  unfold RealBlockZero.real_leaf
  rw [hpre, List.foldlM_cons]
  refine Prog.mem_bind.2 ⟨fun _ _ => ⟨d.1, d.2⟩, Prog.mem_bind.2 ⟨_, sl, ?_⟩, Prog.mem_pure.2 rfl⟩
  dsimp only
  rw [lam]
  unfold subtract_loss
  refine Prog.mem_bind.2 ⟨(), Prog.mem_require.2 fun _ => ⟨trivial, le_of_eq rfl⟩,
    Prog.mem_bind.2 ⟨_, vz, Prog.mem_pure.2 ?_⟩⟩
  funext i j
  rw [if_pos (Subsingleton.elim i j), m3, cl]

theorem congruence_pair.exists_all :
    ∃ (M : ArithModel) (Lb : ArithLibsV5) (frexpExp : ℝ → ℤ) (mul : ShortProduct)
      (X : PairMat .complex (∑ _i : Fin 1, 1) (∑ _i : Fin 1, 1)) (T : ∀ _i : Fin 1, CMap 1 1)
      (out : PairMat .complex (∑ _i : Fin 1, 1) (∑ _i : Fin 1, 1)),
      OutsideFactsV5 M Lb ∧ (∀ v : ℝ, 0 < v → v < 2 ^ frexpExp v) ∧
      (∀ v : ℝ, 0 < v → (2 : ℝ) ^ (frexpExp v - 1) ≤ v) ∧
      AdjointProduct mul ∧ ((∑ _i : Fin 1, 1) ≤ 2000000 ∧ (∑ _i : Fin 1, 1) ≤ 2000000) ∧ X.LowerFin ∧
      (∀ i j, j ≤ i → (X i j).Low (2 * u)) ∧ (∀ i j, j ≤ i → arith.balls.LowWhereBig (X i j)) ∧
      (∀ i j, j ≤ i → |(cpart (X i j).hi 0).val| < 10 ^ 300 ∧ |(cpart (X i j).hi 1).val| < 10 ^ 300) ∧
      (∀ i, (T i).B ≠ none → (1 : ℕ) < 2 ^ 20) ∧
      (∀ i B, (T i).B = some B → EnclosesMat B (cmap (T i).T)) ∧
      (out, false) ∈ congruence_pair (fun _ => 1) (fun _ => 1) M Lb .nan frexpExp mul X T := by
  obtain ⟨M, Lb, hO⟩ := NSOrbit.outside_v5_witness
  obtain ⟨mul, hmul⟩ := adjointProduct_example
  obtain ⟨X, h1, h2, h3, h4⟩ := congruence_pair.exists_example (∑ _i : Fin 1, 1)
  let T : ∀ _i : Fin 1, CMap 1 1 := fun _ => ⟨fun _ _ => 1, none⟩
  have sel : ∀ i, IsSelection (T i).T := fun _ =>
    ⟨fun _ _ => Or.inr rfl, fun _ => ⟨0, rfl, fun y _ => Subsingleton.elim y 0⟩⟩
  obtain ⟨out, h⟩ := congruence_pair.exists_result (fun _ => 1) (fun _ => 1) M Lb .nan
    (fun v => Int.log 2 v + 1) mul X T (fun _ => rfl) sel
  refine ⟨M, Lb, fun v => Int.log 2 v + 1, mul, X, T, out, hO,
    fun v _ => Int.lt_zpow_succ_log_self (by norm_num : 1 < 2) v, fun v hv => ?_, hmul,
    by simp, h1, h2, h3, h4, fun _ _ => by norm_num, fun _ _ e => (by simp [T] at e), h⟩
  rw [add_sub_cancel_right]
  exact Int.zpow_log_le_self (by norm_num : 1 < 2) hv

end cells.block_zero
