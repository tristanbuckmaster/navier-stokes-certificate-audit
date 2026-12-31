import Audit.Common.FrontSumsModel

/-!
# `diag_add_kernel`, `scale_pow2_kernel`, `product_of_integers` and the array model of the old proofs

* `diag_add_value`: the two words are exactly `diagAdd`. `diag_add_lowered`: `RND-112` from the contract.
* `scale_pow2_model`: without the bit of the fault word every word is `scalePow2` of the old word, and
  `ScaleNoReport` holds, from the contract (what `RND-113` has as hypotheses).
* `product_words`: of `product_of_integers`, the facts "low word at most `u` times the high word" and "exact value 0
  and added words 0 give 0", from `EntryDone` (a conclusion of `product_of_integers.contract`).

Not here: the values of `to_integers` and `product_of_integers` as the model computes them (digits, norms, rests,
residues, transform), so also not the error bound of the product in the form of the old proofs; and the glue between
the calls (which array is which argument).
-/

open NSOrbit NSOrbit.KitFloat Common
open arith.kernels.exact_arith arith.kernels.front_kernels
open arith.kernels.balls (Memory)
open Assume.cuda (by_warp)

namespace Common.FrontModel

/-! ## `diag_add` -/

/-- The two words of a diagonal entry after `diag_add_kernel` are those of the model, with the library function
`add_rd` of the old proofs (`rd`: the clause of `OUT-1`). -/
theorem diag_add_value (M : ArithModel) (Lb : ArithLibsV5)
    (rd : ∀ a b, Lb.add_rd a b = OutsideFactsV2.addRD M a b)
    (hi lo ld : ℤ) (n : ℕ) (v : Option ℤ) (v_const sgn : Float64Val) (blocks : ℕ) (before after : Memory)
    (enough : n ≤ 128 * blocks)
    (distinct : ∀ i < n, ∀ j < n, (i : ℤ) * ld = j * ld → i = j)
    (arrays : ∀ i < n, ∀ j < n, hi + i * ld ≠ lo + j * ld)
    (list : ∀ p, v = some p → ∀ i < n, ∀ j < n, p + i ≠ hi + j * ld ∧ p + i ≠ lo + j * ld)
    (out : after ∈ diag_add_kernel M hi lo ld n v v_const sgn blocks before) (i : ℕ) (hin : i < n) :
    let d := Rnd2aDefs.diagAdd M Lb (before (hi + i * ld), before (lo + i * ld))
      (v.elim v_const fun p => before (p + i)) sgn
    after (hi + i * ld) = d.1 ∧ after (lo + i * ld) = d.2 := by
  intro d
  have thread : ∀ (m : Memory) (k : ℕ), k < n → diag_add_thread M hi lo ld n v v_const sgn m k =
      [(hi + k * ld, (Rnd2aDefs.diagAdd M Lb (m (hi + k * ld), m (lo + k * ld))
          (v.elim v_const fun p => m (p + k)) sgn).1),
        (lo + k * ld, (Rnd2aDefs.diagAdd M Lb (m (hi + k * ld), m (lo + k * ld))
          (v.elim v_const fun p => m (p + k)) sgn).2)] := by
    intro m k hk
    have e : ∀ a b, add_rd M a b = Lb.add_rd a b := fun a b => by
      rw [rd, add_rd_def]; rfl
    unfold diag_add_thread
    rw [if_pos hk]
    unfold Rnd2aDefs.diagAdd
    simp only [sum_exact_eq_old, e]
  have writes : ∀ (m : Memory) (k : ℕ) (w : ℤ × Float64Val), w ∈ diag_add_thread M hi lo ld n v v_const sgn m k →
      k < n ∧ (w.1 = hi + k * ld ∨ w.1 = lo + k * ld) := by
    intro m k w hw
    by_cases hk : k < n
    · rw [thread m k hk] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact ⟨hk, Or.inl rfl⟩
      · exact ⟨hk, Or.inr rfl⟩
    · unfold diag_add_thread at hw
      rw [if_neg hk] at hw
      exact absurd hw List.not_mem_nil
  rw [diag_add_kernel_def] at out
  have det := KernelRun.run_det out
    (fun t => {x | t.1.val * 128 + t.2.val < n ∧ (x = hi + (t.1.val * 128 + t.2.val : ℕ) * ld ∨
      x = lo + (t.1.val * 128 + t.2.val : ℕ) * ld ∨
      ∃ p, v = some p ∧ x = p + (t.1.val * 128 + t.2.val : ℕ))})
    (fun t m h => by
      by_cases hl : t.1.val * 128 + t.2.val < n
      · have e1 := h _ ⟨hl, Or.inl rfl⟩
        have e2 := h _ ⟨hl, Or.inr (Or.inl rfl)⟩
        have e3 : (v.elim v_const fun p => m (p + (t.1.val * 128 + t.2.val : ℕ))) =
            v.elim v_const fun p => before (p + (t.1.val * 128 + t.2.val : ℕ)) := by
          rcases hv : v with _ | p
          · rfl
          · exact h _ ⟨hl, Or.inr (Or.inr ⟨p, hv, rfl⟩)⟩
        rw [thread m _ hl, thread before _ hl, e1, e2, e3]
      · unfold diag_add_thread
        rw [if_neg hl, if_neg hl])
    (fun t s hs m w hw hr => by
      obtain ⟨hq, w1⟩ := writes _ _ _ hw
      obtain ⟨hl, h⟩ := hr
      have ne : s.1.val * 128 + s.2.val ≠ t.1.val * 128 + t.2.val := by
        intro e
        have := s.2.isLt
        have := t.2.isLt
        exact hs (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
      rcases w1 with e | e <;> rcases h with h | h | ⟨p, hp, h⟩ <;> rw [e] at h
      · exact ne (distinct _ hq _ hl (by omega))
      · exact arrays _ hq _ hl h
      · exact (list p hp _ hl _ hq).1 h.symm
      · exact arrays _ hl _ hq h.symm
      · exact ne (distinct _ hq _ hl (by omega))
      · exact (list p hp _ hl _ hq).2 h.symm)
    (fun t s a x x' h h' => by
      have hq := (writes _ _ _ h).1
      have hq' := (writes _ _ _ h').1
      rw [thread before _ hq] at h
      rw [thread before _ hq'] at h'
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h h'
      rcases h with ⟨e, ex⟩ | ⟨e, ex⟩ <;> rcases h' with ⟨e', ex'⟩ | ⟨e', ex'⟩
      · have q := distinct _ hq _ hq' (by omega)
        rw [ex, ex', q]
      · exact absurd (e.symm.trans e') (arrays _ hq _ hq')
      · exact absurd (e'.symm.trans e) (arrays _ hq' _ hq)
      · have q := distinct _ hq _ hq' (by omega)
        rw [ex, ex', q])
  have ht : i / 128 < blocks := by omega
  have hm : i % 128 < 128 := Nat.mod_lt _ (by norm_num)
  have eq : i / 128 * 128 + i % 128 = i := by omega
  have mem : ∀ w ∈ diag_add_thread M hi lo ld n v v_const sgn before i, after w.1 = w.2 := fun w hw =>
    det.1 (⟨i / 128, ht⟩, ⟨i % 128, hm⟩) w (by dsimp only; rw [eq]; exact hw)
  rw [thread before i hin] at mem
  exact ⟨mem _ List.mem_cons_self, mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩

/-- `RND-112` from the conclusion of `diag_add_kernel.contract`: with `sgn = -1` and a finite new low word, the new pair
is at most the old pair minus `v`. -/
theorem diag_add_lowered (M : ArithModel) (hi lo ld : ℤ) (n : ℕ) (v : Option ℤ) (v_const : Float64Val)
    (blocks : ℕ) (before after : Memory) (enough : n ≤ 128 * blocks)
    (distinct : ∀ i < n, ∀ j < n, (i : ℤ) * ld = j * ld → i = j)
    (arrays : ∀ i < n, ∀ j < n, hi + i * ld ≠ lo + j * ld)
    (list : ∀ p, v = some p → ∀ i < n, ∀ j < n, p + i ≠ hi + j * ld ∧ p + i ≠ lo + j * ld)
    (out : after ∈ diag_add_kernel M hi lo ld n v v_const float64One.neg blocks before) (i : ℕ) (hin : i < n)
    (fin : (after (lo + i * ld)).IsFin) :
    (before (hi + i * ld)).IsFin ∧ (before (lo + i * ld)).IsFin ∧ (v.elim v_const fun p => before (p + i)).IsFin ∧
    (after (hi + i * ld)).IsFin ∧
    (after (hi + i * ld)).val + (after (lo + i * ld)).val ≤
      (before (hi + i * ld)).val + (before (lo + i * ld)).val - (v.elim v_const fun p => before (p + i)).val ∧
    |(after (lo + i * ld)).val| ≤ u * |(after (hi + i * ld)).val| := by
  have c := ((diag_add_kernel.contract M hi lo ld n v v_const float64One.neg blocks before after enough distinct
    arrays list (Or.inr rfl) out).2 i hin).1 fin
  obtain ⟨a, b, d, e, -, le, low, -⟩ := c
  refine ⟨a, b, d, e, ?_, low⟩
  have one : (float64One.neg).val = -1 := by simp [float64One, Float64Val.neg, Float64Val.val]
  rw [one] at le
  linarith

/-! ## `scale_pow2` -/

lemma fLt_iff (a b : Float64Val) : Rnd2aDefs.fLt a b ↔ Float64Val.lt a b := by
  cases a <;> cases b <;> exact Iff.rfl

lemma lost_iff (M : ArithModel) (s : Bool) (E : ℤ) (x : Float64Val) : Lost M s E x ↔ Rnd2aDefs.ScaleLost M s E x := by
  unfold Lost Rnd2aDefs.ScaleLost
  simp only [fLt_iff]
  exact Iff.rfl

/-- Without the bit of the fault word: for every treated entry `|E| ≤ 900`, each word is `scalePow2` of the old one,
and the old model reports nothing for it. -/
theorem scale_pow2_model (M : ArithModel) (C : ScaleCall) (grid : ℕ × ℕ) (before after : Memory)
    (changes : List FaultWord.Change) (blocks : grid = ((C.ncol + 255) / 256, C.nrow))
    (sums : ∀ i j, C.Counted i j → -2 ^ 31 ≤ C.exp i j ∧ C.exp i j < 2 ^ 31)
    (places : ∀ i j i' j', C.Counted i j → C.Counted i' j' → (i : ℤ) * C.ld + j = i' * C.ld + j' → i = i' ∧ j = j')
    (apart : ∀ lo, C.lo = some lo → ∀ i j i' j' c c', C.Counted i j → C.Counted i' j' → c < width C.cx →
      c' < width C.cx → C.hi + C.place i j c ≠ lo + C.place i' j' c')
    (out : (after, changes) ∈ scale_pow2_kernel M C grid before) (quiet : ¬ FaultWord.Mark changes)
    (i j : ℕ) (counted : C.Counted i j) (c : ℕ) (hc : c < width C.cx) :
    (after (C.hi + C.place i j c) = Rnd2aDefs.scalePow2 M (C.exp i j) (before (C.hi + C.place i j c)) ∧
      Rnd2aDefs.ScaleNoReport M C.strict true (C.exp i j) (before (C.hi + C.place i j c))) ∧
    (∀ lo, C.lo = some lo →
      after (lo + C.place i j c) = Rnd2aDefs.scalePow2 M (C.exp i j) (before (lo + C.place i j c)) ∧
      Rnd2aDefs.ScaleNoReport M C.strict false (C.exp i j) (before (lo + C.place i j c))) := by
  obtain ⟨-, mark, -, -, ok, -⟩ := scale_pow2_kernel.contract M C grid before after changes blocks sums places apart out
  obtain ⟨small, words⟩ := ok quiet i j counted
  obtain ⟨⟨-, high, sc⟩, low⟩ := words c hc
  have e900 := abs_le.1 small
  have noif : ¬ (C.exp i j > 900 ∨ C.exp i j < -900) := by omega
  have value : ∀ x, Rnd2aDefs.scalePow2 M (C.exp i j) x = M.mul_rn x (Rnd2aDefs.pow2i (C.exp i j)) := fun x => by
    unfold Rnd2aDefs.scalePow2; rw [if_neg noif]
  have kept : ∀ x, (HighBad M C.strict (C.exp i j) (before (C.hi + C.place i j c)) ∨
      ∃ lo, C.lo = some lo ∧ x = before (lo + C.place i j c) ∧ Lost M C.strict (C.exp i j) x) → False := by
    intro x h
    refine quiet (mark.2 ⟨i, j, counted, Or.inr ⟨c, hc, ?_⟩⟩)
    rcases h with h | ⟨lo, hlo, ex, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨lo, hlo, ex ▸ h⟩
  refine ⟨⟨?_, e900.1, e900.2, fun h => ?_, fun _ => ?_⟩, fun lo hlo => ?_⟩
  · rw [value]; exact sc.1
  · exact kept float64Zero (Or.inl (Or.inr ((lost_iff _ _ _ _).2 h)))
  · rw [fLt_iff, ← sc.1]; exact high
  · obtain ⟨sl, -, -⟩ := low lo hlo
    refine ⟨by rw [value]; exact sl.1, e900.1, e900.2, fun h => ?_, fun h => absurd h (by simp)⟩
    exact kept _ (Or.inr ⟨lo, hlo, rfl, (lost_iff _ _ _ _).2 h⟩)

/-! ## `product_of_integers` -/

/-- Where the high word of a part is finite: the low word is finite and at most `u |high|`, and both are 0 if the exact
value of the product and the added words are 0. -/
theorem product_words (M : ArithModel) (cx has_o_3 : Bool) (ld_o : ℤ)
    (after : arith.kernels.residue_product.CrtArrays) (i j : ℕ) (Z : ℕ → ℝ) (c_hi c_lo : ℕ → Float64Val) (sure : Prop)
    (done : arith.residue_product.EntryDone M cx true has_o_3 ld_o after i j Z c_hi c_lo sure) (c : ℕ)
    (hc : c < arith.kernels.residue_product.parts cx)
    (fin : (after.o_hi (arith.residue_product.place cx ld_o i j c)).IsFin) :
    let h := after.o_hi (arith.residue_product.place cx ld_o i j c)
    let l := after.o_lo (arith.residue_product.place cx ld_o i j c)
    l.IsFin ∧ |l.val| ≤ u * |h.val| ∧ (Z c = 0 → (c_hi c).val = 0 → (c_lo c).val = 0 → h.val = 0 ∧ l.val = 0) := by
  intro h l
  obtain ⟨out, eh, el, -, ok, -, zero⟩ := done c hc
  have eh' : h = out.out_hi := eh
  have el' : l = out.out_lo := el rfl
  have fin' : out.out_hi.IsFin := eh' ▸ fin
  obtain ⟨-, -, lf, -, -, low, -⟩ := ok fin'
  rw [eh', el']
  exact ⟨lf, low, fun z a b => zero fin' z a b⟩

end Common.FrontModel

#print axioms Common.FrontModel.diag_add_value
#print axioms Common.FrontModel.diag_add_lowered
#print axioms Common.FrontModel.scale_pow2_model
#print axioms Common.FrontModel.product_words
