import Audit.elimination.stored_forms
import Audit.arith.residue_product
import Audit.Common.Cells

/-!
# `assembly/final_system.py`

Page: `final_system.md`. `M` is the rounded arithmetic of the card.

`real_form` is ONE STEP (`LEAN_SCOPE.md`): the losses of lines 93 and 96-97 and the change of a complex entry into a real
`2 x 2` block of lines 156-163. `unpack_rows` and `form_from_pieces`, which it calls, enter as hypotheses.

`sweep_phase` is ONE STEP: line 694 with `FinalSystem.count` (lines 589-596). The contracts of
`FinalSystem.complex_stage` and `FinalSystem.real_stage` enter as hypotheses.
-/

open NSOrbit NSOrbit.KitFloat Common
open scoped BigOperators ComplexConjugate Matrix

namespace assembly.final_system

open elimination.stored_forms (SUM_FACTOR UNDERFLOW_FLOOR)
open arith.residue_product (exact_pow2)
open Cells (qf herm)

/-- Lines 93 and 96-97, one real row: `((s 4^e) c σ + 2^-900) σ`. `4^e` is `pow2(2 * expo)`; in the range of its test it
is the number of `exact_pow2`. -/
noncomputable def real_form.loss (M : ArithModel) (sur : Float64Val) (e : ℤ) (factor : Float64Val) : Float64Val :=
  M.mul_rn (M.add_rn (M.mul_rn (M.mul_rn (M.mul_rn sur (exact_pow2 (2 * e))) factor) SUM_FACTOR) UNDERFLOW_FLOOR)
    SUM_FACTOR

/-- Lines 156-158: entry `(p, q)` of the real block of one word of an entry. -/
def real_form.block (W : ComplexF) (p q : ℕ) : Float64Val :=
  if p = q then W.1 else if p = 0 then W.2.neg else W.2

/-- Lines 162-163: the block times the signs and the factor. -/
noncomputable def real_form.entry (M : ArithModel) (w sa sb factor : Float64Val) : Float64Val :=
  M.mul_rn (M.mul_rn w (M.mul_rn sa factor)) sb

/-- `real_form`, ONE STEP: the real matrix of one word (high or low) of the stored form and the losses, with `κ = 1` or
`2` real rows for each unknown. `W`: the words as `unpack_rows` returns them. -/
noncomputable def real_form (M : ArithModel) {n κ : ℕ} (W : Fin n → Fin n → ComplexF)
    (sign : Fin n → Fin κ → Float64Val) (factor : Float64Val) (sur : Fin n → Float64Val) (e : Fin n → ℤ) :
    (Fin n → Fin κ → Fin n → Fin κ → Float64Val) × (Fin n → Fin κ → Float64Val) :=
  (fun i p j q => real_form.entry M (real_form.block (W i j) p q) (sign i p) (sign j q) factor,
    fun i _ => real_form.loss M (sur i) (e i) factor)

/-- The loss is finite and not below 0 (tests of `form_from_pieces`): then it is at least `c s 4^e`. -/
private lemma loss_ge (M : ArithModel) {sur factor : Float64Val} {e : ℤ} {c : ℝ} (fv : factor.val = c)
    (c1 : 1 ≤ c) (c4 : c ≤ 4) (range : -1022 ≤ 2 * e ∧ 2 * e ≤ 1023)
    (fin : (real_form.loss M sur e factor).IsFin) (pos : 0 ≤ (real_form.loss M sur e factor).val) :
    sur.IsFin ∧ c * sur.val * (4 : ℝ) ^ e ≤ (real_form.loss M sur e factor).val := by
  unfold real_form.loss at fin pos ⊢
  have f1 := mul_rn_isFin_args M fin
  have f2 := add_rn_isFin_args M f1.1
  have f3 := mul_rn_isFin_args M f2.1
  have f4 := mul_rn_isFin_args M f3.1
  have f5 := mul_rn_isFin_args M f4.1
  refine ⟨f5.1, ?_⟩
  have pw := (arith.residue_product.exact_pow2.contract (2 * e)).1 (by omega) range.2
  have four : (4 : ℝ) ^ e = 2 ^ (2 * e) := by rw [zpow_mul]; norm_num
  have w0 : (0 : ℝ) ≤ (4 : ℝ) ^ e := zpow_nonneg (by norm_num) _
  have c0 : 0 ≤ c := le_trans zero_le_one c1
  by_cases neg : sur.val < 0
  · have h : c * sur.val * (4 : ℝ) ^ e ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos c0 neg.le) w0
    exact h.trans pos
  push Not at neg
  set w : ℝ := (4 : ℝ) ^ e with hw
  set t1 := M.mul_rn sur (exact_pow2 (2 * e)) with ht1
  have x1 : 0 ≤ sur.val * w := mul_nonneg neg w0
  have v1 : t1.val = M.rn (sur.val * w) := by rw [ht1, mul_rn_val M f4.1, pw.2, ← four]
  have l1 : (1 - u) * (sur.val * w) - etaMin / 2 ≤ t1.val := by rw [v1]; exact rn_ge M x1
  have p1 : 0 ≤ t1.val := by rw [v1]; exact rn_nonneg M x1
  set t2 := M.mul_rn t1 factor with ht2
  have x2 : 0 ≤ t1.val * c := mul_nonneg p1 c0
  have v2 : t2.val = M.rn (t1.val * c) := by rw [ht2, mul_rn_val M f3.1, fv]
  have l2 : (1 - u) * (t1.val * c) - etaMin / 2 ≤ t2.val := by rw [v2]; exact rn_ge M x2
  have p2 : 0 ≤ t2.val := by rw [v2]; exact rn_nonneg M x2
  have sf : SUM_FACTOR.val = 1 + 2 ^ (-30 : ℤ) := rfl
  have ff : UNDERFLOW_FLOOR.val = 2 ^ (-900 : ℤ) := rfl
  set σ : ℝ := 1 + 2 ^ (-30 : ℤ) with hσ
  have σ0 : (0 : ℝ) ≤ σ := by rw [hσ]; norm_num
  set t3 := M.mul_rn t2 SUM_FACTOR with ht3
  have x3 : 0 ≤ t2.val * σ := mul_nonneg p2 σ0
  have v3 : t3.val = M.rn (t2.val * σ) := by rw [ht3, mul_rn_val M f2.1, sf]
  have l3 : (1 - u) * (t2.val * σ) - etaMin / 2 ≤ t3.val := by rw [v3]; exact rn_ge M x3
  have p3 : 0 ≤ t3.val := by rw [v3]; exact rn_nonneg M x3
  set F : ℝ := (2 : ℝ) ^ (-900 : ℤ) with hF
  have F0 : 0 ≤ F := by positivity
  set t4 := M.add_rn t3 UNDERFLOW_FLOOR with ht4
  have v4 : t4.val = M.rn (t3.val + F) := by rw [ht4, add_rn_val M f1.1, ff]
  have l4 : (1 - u) * (t3.val + F) ≤ t4.val := by
    rw [v4, ← ff]
    exact rn_add_ge M (isFloat64Unbounded_val f2.1) (isFloat64Unbounded_val f2.2) (by rw [ff]; linarith)
  have p4 : 0 ≤ t4.val := by rw [v4]; exact rn_nonneg M (by linarith)
  have l5 : (1 - u) * (t4.val * σ) - etaMin / 2 ≤ (M.mul_rn t4 SUM_FACTOR).val := by
    rw [mul_rn_val M fin, sf]
    exact rn_ge M (mul_nonneg p4 σ0)
  have u0 := one_sub_u_nonneg
  set q : ℝ := (1 - u) * σ with hq
  have q0 : 0 ≤ q := mul_nonneg u0 σ0
  have q2 : q ≤ 2 := by rw [hq, hσ]; unfold u; norm_num
  set η : ℝ := etaMin / 2 with hη
  have η0 : 0 ≤ η := by rw [hη]; unfold etaMin; positivity
  -- the chain, from the inside
  have s2 : (1 - u) * c * ((1 - u) * (sur.val * w) - η) - η ≤ t2.val := by
    refine le_trans (sub_le_sub_right ?_ _) l2
    have h := mul_le_mul_of_nonneg_left l1 (mul_nonneg u0 c0)
    have e : (1 - u) * c * t1.val = (1 - u) * (t1.val * c) := by ring
    linarith
  have s3 : q * ((1 - u) * c * ((1 - u) * (sur.val * w) - η) - η) - η ≤ t3.val := by
    refine le_trans (sub_le_sub_right ?_ _) l3
    have h := mul_le_mul_of_nonneg_left s2 q0
    have e : q * t2.val = (1 - u) * (t2.val * σ) := by rw [hq]; ring
    linarith
  have s4 : (1 - u) * (q * ((1 - u) * c * ((1 - u) * (sur.val * w) - η) - η) - η + F) ≤ t4.val :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith) u0) l4
  have s5 : q * ((1 - u) * (q * ((1 - u) * c * ((1 - u) * (sur.val * w) - η) - η) - η + F)) - η
      ≤ (M.mul_rn t4 SUM_FACTOR).val := by
    refine le_trans (sub_le_sub_right ?_ _) l5
    have h := mul_le_mul_of_nonneg_left s4 q0
    have e : q * t4.val = (1 - u) * (t4.val * σ) := by rw [hq]; ring
    linarith
  set r : ℝ := q * (1 - u) with hr
  have r0 : 0 ≤ r := mul_nonneg q0 u0
  have r1 : 1 ≤ r := by rw [hr, hq, hσ]; unfold u; norm_num
  have r2 : r ≤ 2 := by rw [hr, hq, hσ]; unfold u; norm_num
  have main : 1 ≤ r * r * (1 - u) := by rw [hr, hq, hσ]; unfold u; norm_num
  have expand : q * ((1 - u) * (q * ((1 - u) * c * ((1 - u) * (sur.val * w) - η) - η) - η + F)) - η
      = r * r * (1 - u) * (c * sur.val * w) + r * F - η * (r * q * (1 - u) * c + r * q + r + 1) := by
    rw [hr]; ring
  have X : c * sur.val * w ≤ r * r * (1 - u) * (c * sur.val * w) := by
    refine le_mul_of_one_le_left ?_ main
    exact mul_nonneg (mul_nonneg c0 neg) w0
  have FF : F ≤ r * F := le_mul_of_one_le_left F0 r1
  have tail : η * (r * q * (1 - u) * c + r * q + r + 1) ≤ F := by
    have u1 : 1 - u ≤ 1 := by linarith [u_nonneg]
    have rq : r * q ≤ 4 := (mul_le_mul r2 q2 q0 (by norm_num)).trans (by norm_num)
    have rqu : r * q * (1 - u) ≤ 4 :=
      (mul_le_of_le_one_right (mul_nonneg r0 q0) u1).trans rq
    have rquc : r * q * (1 - u) * c ≤ 16 :=
      (mul_le_mul rqu c4 c0 (by norm_num)).trans (by norm_num)
    have sum : r * q * (1 - u) * c + r * q + r + 1 ≤ 32 := by linarith
    have h1 := mul_le_mul_of_nonneg_left sum η0
    have h2 : η * 32 ≤ F := by
      have a : etaMin ≤ (2 : ℝ) ^ (-906 : ℤ) := by
        unfold etaMin; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have b : (2 : ℝ) ^ (-906 : ℤ) * 16 ≤ F := by
        rw [hF, show (-900 : ℤ) = -906 + 6 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        have : (0 : ℝ) ≤ (2 : ℝ) ^ (-906 : ℤ) := by positivity
        norm_num
      have c' : η * 32 = etaMin * 16 := by rw [hη]; ring
      linarith
    linarith
  rw [expand] at s5
  linarith

private lemma entry_val (M : ArithModel) {w sa sb factor : Float64Val} {a b c : ℝ} (av : sa.val = a)
    (bv : sb.val = b) (fv : factor.val = c) (a1 : a = 1 ∨ a = -1) (b1 : b = 1 ∨ b = -1)
    (fc : c = 1 ∨ c = 2 ∨ c = 4) (fin : (real_form.entry M w sa sb factor).IsFin) :
    w.IsFin ∧ (real_form.entry M w sa sb factor).val = a * b * c * w.val := by
  unfold real_form.entry at fin ⊢
  have f1 := mul_rn_isFin_args M fin
  have f2 := mul_rn_isFin_args M f1.1
  have f3 := mul_rn_isFin_args M f2.2
  refine ⟨f2.1, ?_⟩
  have scaled : ∀ x : ℝ, IsFloat64Unbounded x → ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ d : ℝ, d = 1 ∨ d = 2 ∨ d = 4 →
      IsFloat64Unbounded (x * (s * d)) := by
    rintro x ⟨m, f, hm, hf, rfl⟩ s hs d hd
    have : ∃ k : ℕ, d = 2 ^ k := by
      rcases hd with h | h | h
      · exact ⟨0, by simp [h]⟩
      · exact ⟨1, by simp [h]⟩
      · exact ⟨2, by rw [h]; norm_num⟩
    obtain ⟨k, rfl⟩ := this
    have z : (m : ℝ) * (2 : ℝ) ^ f * (s * 2 ^ k) = s * m * (2 : ℝ) ^ (f + k) := by
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]; ring
    rcases hs with h | h
    · exact ⟨m, f + k, hm, by omega, by rw [z, h, one_mul]⟩
    · exact ⟨-m, f + k, by rwa [abs_neg], by omega, by rw [z, h]; push_cast; ring⟩
  have d1 : (M.mul_rn sa factor).val = a * c := by
    rw [mul_rn_val M f2.2, av, fv]
    refine rn_of_unbounded M ?_
    have one : IsFloat64Unbounded (1 : ℝ) := isFloat64Unbounded_one
    have := scaled 1 one a a1 c fc
    rwa [one_mul] at this
  have d2 : (M.mul_rn w (M.mul_rn sa factor)).val = w.val * (a * c) := by
    rw [mul_rn_val M f1.1, d1]
    exact rn_of_unbounded M (scaled _ (isFloat64Unbounded_val f2.1) a a1 c fc)
  rw [mul_rn_val M fin, d2, bv]
  have h := scaled _ (scaled _ (isFloat64Unbounded_val f2.1) a a1 c fc) b b1 1 (Or.inl rfl)
  rw [mul_one] at h
  rw [rn_of_unbounded M h]; ring

/-- `Σ_(p, q) v_p B_pq v'_q = Re(conj z (a + ib) z')` with `z = v_0 + i v_1`, for one or two parts. -/
private lemma block_identity {κ : ℕ} (κ2 : κ = 1 ∨ κ = 2) (a b : ℝ) (v v' : Fin κ → ℝ) :
    ∑ p : Fin κ, ∑ q : Fin κ, v p * (if (p : ℕ) = (q : ℕ) then a else if (p : ℕ) = 0 then -b else b) * v' q
      = (conj (∑ p : Fin κ, (if (p : ℕ) = 0 then (1 : ℂ) else Complex.I) * (v p : ℂ)) * (⟨a, b⟩ : ℂ)
          * ∑ q : Fin κ, (if (q : ℕ) = 0 then (1 : ℂ) else Complex.I) * (v' q : ℂ)).re := by
  rcases κ2 with rfl | rfl
  · simp [Complex.mul_re, Complex.mul_im]
  · simp [Fin.sum_univ_two, Complex.mul_re, Complex.mul_im]
    ring

/-- **`real_form`** (lines 58-197; page), one step. `κ = 1` for a real stored form `S`, `2` for a complex one; `c` is
the factor, `s i p = ±1` the sign of the real row `(i, p)`.

Hypotheses:
* `range`: the test of line 53; `signs`, `factors`: the tests of lines 70 and 79;
* `words`: the contract of `unpack_rows` (`elimination/kernels/factor.cu:183-239`), with the mirrored entries: the high
  and low words of the entry `(i, j)` are exactly `2^(e_i + e_j - 92) N_ij` together;
* `finite`: nothing overflows.

Concludes:
1. every real entry is exactly the sign, factor and block of the words, high and low words together;
2. every loss that passes the tests of `form_from_pieces` (finite, not below 0: `elimination/stored_forms.py:748, 805`)
   is at least `c s_i 4^(e_i)`;
3. for every real vector `v` whose rows with `v ≠ 0` have such a loss, and every number `t` with
   `t ≤ v* (real matrix) v - Σ loss v^2` (that is the contract of `form_from_pieces` for the value `t` of the new form):
   `t ≤ c S[z]` with `z_i = s_(i,0) v_(i,0) + i s_(i,1) v_(i,1)`. -/
theorem real_form.contract (M : ArithModel) {n κ : ℕ} (κ2 : κ = 1 ∨ κ = 2)
    (Whi Wlo : Fin n → Fin n → ComplexF) (sign : Fin n → Fin κ → Float64Val) (factor : Float64Val)
    (sur : Fin n → Float64Val) (e : Fin n → ℤ) (ids : Fin n → ℕ) (N : Fin n → Fin n → ℤ × ℤ)
    (s : Fin n → Fin κ → ℝ) (c : ℝ) (sv : ∀ i p, (sign i p).val = s i p) (signs : ∀ i p, s i p = 1 ∨ s i p = -1)
    (fv : factor.val = c) (factors : c = 1 ∨ c = 2 ∨ c = 4)
    (range : ∀ i, -1022 ≤ 2 * e i ∧ 2 * e i ≤ 1023)
    (words : ∀ i j, (Whi i j).val + (Wlo i j).val
      = (2 : ℂ) ^ (e i) * herm (fun i j => (2 : ℂ) ^ (-92 : ℤ) * ⟨(N i j).1, (N i j).2⟩) i j * (2 : ℂ) ^ (e j))
    (finite : ∀ i (p : Fin κ) j (q : Fin κ), ((real_form M Whi sign factor sur e).1 i p j q).IsFin ∧
      ((real_form M Wlo sign factor sur e).1 i p j q).IsFin) :
    let hi := real_form M Whi sign factor sur e
    let lo := real_form M Wlo sign factor sur e
    let z := fun (v : Fin n → Fin κ → ℝ) i =>
      ∑ p : Fin κ, (if (p : ℕ) = 0 then (1 : ℂ) else Complex.I) * (s i p * v i p : ℝ)
    (∀ i (p : Fin κ) j (q : Fin κ), (hi.1 i p j q).val + (lo.1 i p j q).val
      = s i p * s j q * c * (if (p : ℕ) = q then ((Whi i j).val + (Wlo i j).val).re
          else if (p : ℕ) = 0 then -((Whi i j).val + (Wlo i j).val).im else ((Whi i j).val + (Wlo i j).val).im)) ∧
    (∀ i p, (hi.2 i p).IsFin → 0 ≤ (hi.2 i p).val → (sur i).IsFin ∧ c * (sur i).val * (4 : ℝ) ^ (e i) ≤ (hi.2 i p).val) ∧
    (∀ (v : Fin n → Fin κ → ℝ), (∀ i p, v i p ≠ 0 → (hi.2 i p).IsFin ∧ 0 ≤ (hi.2 i p).val) →
      ∀ t : ℝ, t ≤ ∑ i, ∑ p : Fin κ, ∑ j, ∑ q : Fin κ, v i p * ((hi.1 i p j q).val + (lo.1 i p j q).val) * v j q
          - ∑ i, ∑ p : Fin κ, (hi.2 i p).val * v i p ^ 2 →
        t ≤ c * qf (Cells.StoredForm.value ⟨ids, N, e, sur⟩) (z v)) := by
  intro hi lo z
  have c1 : 1 ≤ c := by rcases factors with h | h | h <;> rw [h] <;> norm_num
  have c4 : c ≤ 4 := by rcases factors with h | h | h <;> rw [h] <;> norm_num
  have c0 : 0 ≤ c := le_trans zero_le_one c1
  have one : ∀ (W : ComplexF) (p q : ℕ) (i : Fin n) (p' : Fin κ) (j : Fin n) (q' : Fin κ),
      (real_form.entry M (real_form.block W p q) (sign i p') (sign j q') factor).IsFin →
      (real_form.entry M (real_form.block W p q) (sign i p') (sign j q') factor).val
        = s i p' * s j q' * c * (if p = q then W.1.val else if p = 0 then -W.2.val else W.2.val) := by
    intro W p q i p' j q' f
    rw [(entry_val M (sv i p') (sv j q') fv (signs i p') (signs j q') factors f).2]
    congr 1
    unfold real_form.block
    split_ifs
    exacts [rfl, val_neg _, rfl]
  have entries : ∀ i (p : Fin κ) j (q : Fin κ), (hi.1 i p j q).val + (lo.1 i p j q).val
      = s i p * s j q * c * (if (p : ℕ) = q then ((Whi i j).val + (Wlo i j).val).re
          else if (p : ℕ) = 0 then -((Whi i j).val + (Wlo i j).val).im else ((Whi i j).val + (Wlo i j).val).im) := by
    intro i p j q
    have a : (hi.1 i p j q).val = _ := one (Whi i j) p q i p j q (finite i p j q).1
    have b : (lo.1 i p j q).val = _ := one (Wlo i j) p q i p j q (finite i p j q).2
    rw [a, b, ← mul_add]
    congr 1
    split_ifs
    · rfl
    · simp only [Complex.add_im, ComplexF.val]; ring
    · rfl
  have losses : ∀ i (p : Fin κ), (hi.2 i p).IsFin → 0 ≤ (hi.2 i p).val →
      (sur i).IsFin ∧ c * (sur i).val * (4 : ℝ) ^ (e i) ≤ (hi.2 i p).val := fun i _ f p =>
    loss_ge M fv c1 c4 (range i) f p
  refine ⟨entries, losses, fun v pass t ht => ?_⟩
  set W : Matrix (Fin n) (Fin n) ℂ := fun i j => (Whi i j).val + (Wlo i j).val with hW
  set x : Fin n → ℂ := z v with hx
  -- the real matrix
  have form : ∑ i, ∑ p : Fin κ, ∑ j, ∑ q : Fin κ, v i p * ((hi.1 i p j q).val + (lo.1 i p j q).val) * v j q
      = c * qf W x := by
    have inner : ∀ i j, ∑ p : Fin κ, ∑ q : Fin κ, v i p * ((hi.1 i p j q).val + (lo.1 i p j q).val) * v j q
        = c * (conj (x i) * W i j * x j).re := by
      intro i j
      have h := block_identity κ2 (W i j).re (W i j).im (fun p => s i p * v i p) (fun q => s j q * v j q)
      rw [Complex.eta] at h
      rw [hx]
      simp only [z]
      rw [← h, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [entries]
      simp only [hW]
      ring
    have swap : ∑ i, ∑ p : Fin κ, ∑ j, ∑ q : Fin κ, v i p * ((hi.1 i p j q).val + (lo.1 i p j q).val) * v j q
        = ∑ i, ∑ j, ∑ p : Fin κ, ∑ q : Fin κ, v i p * ((hi.1 i p j q).val + (lo.1 i p j q).val) * v j q :=
      Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [swap]
    unfold Cells.qf dotProduct Matrix.mulVec dotProduct
    rw [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner, Pi.star_apply, mul_assoc]
    rfl
  have sq : ∀ i, ‖x i‖ ^ 2 = ∑ p : Fin κ, v i p ^ 2 := by
    intro i
    have s2 : ∀ p, (s i p * v i p) ^ 2 = v i p ^ 2 := fun p => by
      rcases signs i p with h | h <;> rw [h] <;> ring
    have key : ∀ (κ' : ℕ), κ' = 1 ∨ κ' = 2 → ∀ w : Fin κ' → ℝ,
        ‖∑ p : Fin κ', (if (p : ℕ) = 0 then (1 : ℂ) else Complex.I) * (w p : ℝ)‖ ^ 2 = ∑ p, w p ^ 2 := by
      rintro κ' (rfl | rfl) w
      · simp
      · rw [Complex.sq_norm, Complex.normSq_apply]
        simp [Fin.sum_univ_two, sq]
    rw [hx]
    simp only [z]
    rw [key κ κ2]
    exact Finset.sum_congr rfl fun p _ => s2 p
  have loss : c * ∑ i, (sur i).val * (4 : ℝ) ^ (e i) * ‖x i‖ ^ 2 ≤ ∑ i, ∑ p : Fin κ, (hi.2 i p).val * v i p ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [sq, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    by_cases h : v i p = 0
    · rw [h]; simp
    · have l := (losses i p (pass i p h).1 (pass i p h).2).2
      have := mul_le_mul_of_nonneg_right l (sq_nonneg (v i p))
      have e' : c * ((sur i).val * (4 : ℝ) ^ (e i) * v i p ^ 2) = c * (sur i).val * (4 : ℝ) ^ (e i) * v i p ^ 2 := by
        ring
      linarith
  have value : qf (Cells.StoredForm.value ⟨ids, N, e, sur⟩) x
      = qf W x - ∑ i, (sur i).val * (4 : ℝ) ^ (e i) * ‖x i‖ ^ 2 := by
    have split : Cells.StoredForm.value ⟨ids, N, e, sur⟩
        = W - Matrix.diagonal (fun i => (((sur i).val * (4 : ℝ) ^ (e i) : ℝ) : ℂ)) := by
      unfold Cells.StoredForm.value
      dsimp only
      ext i j
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.sub_apply, Matrix.sub_apply, mul_sub, sub_mul, hW]
      simp only
      rw [words i j]
      congr 1
      by_cases h : i = j
      · subst h
        rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
        have four : ((4 : ℝ) ^ (e i) : ℂ) = (2 : ℂ) ^ (e i) * (2 : ℂ) ^ (e i) := by
          rw [← mul_zpow]; norm_num
        push_cast
        rw [show (4 : ℂ) ^ (e i) = (2 : ℂ) ^ (e i) * (2 : ℂ) ^ (e i) by rw [← mul_zpow]; norm_num]
        ring
      · rw [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ h]
        ring
    rw [split]
    unfold Cells.qf
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
    congr 1
    unfold dotProduct
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_diagonal, Pi.star_apply, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  rw [form] at ht
  rw [value, mul_sub]
  linarith

/-- The assumptions of `real_form.contract` can be met: one real row, the stored form 0. -/
example (M : ArithModel) : ∃ (W : Fin 1 → Fin 1 → ComplexF) (sign : Fin 1 → Fin 1 → Float64Val),
    (∀ i p, (sign i p).val = 1) ∧ float64One.val = 1 ∧
    (∀ i j, (W i j).val + (W i j).val
      = (2 : ℂ) ^ (0 : ℤ) * herm (fun (_ _ : Fin 1) => (2 : ℂ) ^ (-92 : ℤ) * ⟨((0 : ℤ) : ℝ), ((0 : ℤ) : ℝ)⟩) i j
        * (2 : ℂ) ^ (0 : ℤ)) ∧
    (∀ i p j q, ((real_form M W sign float64One (fun _ => float64Zero) (fun _ => 0)).1 i p j q).IsFin) := by
  refine ⟨fun _ _ => (float64Zero, float64Zero), fun _ _ => float64One, fun _ _ => val_float64One, val_float64One,
    fun i j => ?_, fun i p j q => ?_⟩
  · have z : (⟨((0 : ℤ) : ℝ), ((0 : ℤ) : ℝ)⟩ : ℂ) = 0 := Complex.ext (by simp) (by simp)
    have h : herm (fun (_ _ : Fin 1) => (0 : ℂ)) i j = 0 := by
      unfold Cells.herm; split_ifs <;> simp
    rw [z, mul_zero, h]
    simp [ComplexF.val, val_float64Zero, Complex.ext_iff]
  · have b : real_form.block (float64Zero, float64Zero) p q = float64Zero := by
      have h : (p : ℕ) = q := by omega
      unfold real_form.block; rw [if_pos h]
    have o : M.mul_rn float64One float64One = float64One := by
      have h : IsFloat64 (float64One.val * float64One.val) := by
        rw [val_float64One, one_mul]; exact isFloat64_one
      rw [mul_rn_of_exact M isFin_float64One isFin_float64One h]
      exact eq_of_isFin_val trivial trivial (by rw [val_finite, val_float64One, one_mul])
    have zz : M.mul_rn float64Zero float64One = float64Zero := by
      have h : IsFloat64 (float64Zero.val * float64One.val) := by
        rw [val_float64Zero, zero_mul]; exact isFloat64_zero
      rw [mul_rn_of_exact M isFin_float64Zero isFin_float64One h]
      exact eq_of_isFin_val trivial trivial (by rw [val_finite, val_float64Zero, zero_mul])
    show (real_form.entry M (real_form.block (float64Zero, float64Zero) p q) float64One float64One float64One).IsFin
    unfold real_form.entry
    rw [b, o, zz, zz]
    trivial

/-- `sweep_phase`, ONE STEP: the number `n_neg` that line 694 forms with `FinalSystem.count` (lines 589-596) from the
numbers of negative squares of the real roots, of the complex blocks, of the complex stage and of the real stage. -/
def sweep_phase {ρ β : Type} [Fintype ρ] [Fintype β] (t_real : ρ → ℕ) (t_block : β → ℕ) (t_c t_r : ℕ) : ℕ :=
  (∑ a, t_real a) + 2 * (∑ l, t_block l) + 2 * t_c + t_r

/-- **`sweep_phase`** (lines 641-717; page), one step.

`x : Fin n → ℝ` are the real variables of the real stage, `KP` the passive keys, `KF` the other keys of the complex
stage. A vector of the complex stage is `z : KP ⊕ KF → ℂ`; a vector of the last system is `y = (x, w)` with
`z = (P x, w)`.

* `S z`: the sum of the forms of the blocks `l ≥ l1` and of the credits; `C`: the form that is left.
* `R x`: `S_0[A_0 x]`, plus `(H+L)` and the ties, plus `2 S_l[A_l x]` for the blocks of the real stage.
* `complex_stage`: conclusion 1 of `FinalSystem.complex_stage`; `real_stage`: conclusion 1 of
  `FinalSystem.real_stage`. Without a complement `KP` and `KF` are empty, `C`, `S`, `p` are 0 and `t_c = 0`.

Concludes: there are `2 t_c + t_r` real linear functionals such that the form of the last system plus their squares is
positive, and this number is the one that enters `n_neg`. -/
theorem sweep_phase.contract {ρ β : Type} [Fintype ρ] [Fintype β] (t_real : ρ → ℕ) (t_block : β → ℕ) (t_c t_r : ℕ)
    {n : ℕ} {KP KF : Type} (P : (Fin n → ℝ) →ₗ[ℝ] (KP → ℂ)) (S p : (KP ⊕ KF → ℂ) → ℝ) (C : (KP → ℂ) → ℝ)
    (c : Fin t_c → ((KP ⊕ KF → ℂ) →ₗ[ℂ] ℂ)) (R : (Fin n → ℝ) → ℝ) (d : Fin t_r → ((Fin n → ℝ) →ₗ[ℝ] ℝ))
    (C0 : C 0 = 0) (R0 : R 0 = 0)
    (complex_stage : ∀ z, C (fun k => z (Sum.inl k)) + p z ≤ S z + ∑ j, ‖c j z‖ ^ 2)
    (p_nonneg : ∀ z, 0 ≤ p z) (p_pos : ∀ z, (∃ k, z (Sum.inr k) ≠ 0) → 0 < p z)
    (real_stage : ∀ x, x ≠ 0 → 0 < 2 * C (P x) + R x + ∑ j, d j x ^ 2) :
    ∃ e : Fin (2 * t_c + t_r) → (((Fin n → ℝ) × (KF → ℂ)) →ₗ[ℝ] ℝ),
      (∀ y : (Fin n → ℝ) × (KF → ℂ), y ≠ 0 → 0 < R y.1 + 2 * S (Sum.elim (P y.1) y.2) + ∑ j, e j y ^ 2) ∧
      _root_.assembly.final_system.sweep_phase t_real t_block t_c t_r
        = (∑ a, t_real a) + 2 * (∑ l, t_block l) + (2 * t_c + t_r) := by
  -- `y ↦ z`
  let Z : ((Fin n → ℝ) × (KF → ℂ)) →ₗ[ℝ] (KP ⊕ KF → ℂ) :=
    { toFun := fun y => Sum.elim (P y.1) y.2
      map_add' := fun a b => by
        funext k
        rcases k with k | k <;> simp [map_add]
      map_smul' := fun r a => by
        funext k
        rcases k with k | k <;> simp [map_smul] }
  let re : Fin t_c → (((Fin n → ℝ) × (KF → ℂ)) →ₗ[ℝ] ℝ) := fun j =>
    √2 • (Complex.reLm ∘ₗ ((c j).restrictScalars ℝ) ∘ₗ Z)
  let im : Fin t_c → (((Fin n → ℝ) × (KF → ℂ)) →ₗ[ℝ] ℝ) := fun j =>
    √2 • (Complex.imLm ∘ₗ ((c j).restrictScalars ℝ) ∘ₗ Z)
  let real : Fin t_r → (((Fin n → ℝ) × (KF → ℂ)) →ₗ[ℝ] ℝ) := fun j =>
    d j ∘ₗ LinearMap.fst ℝ (Fin n → ℝ) (KF → ℂ)
  let all : (Fin t_c ⊕ Fin t_c) ⊕ Fin t_r → (((Fin n → ℝ) × (KF → ℂ)) →ₗ[ℝ] ℝ) := Sum.elim (Sum.elim re im) real
  let σ : Fin (2 * t_c + t_r) ≃ (Fin t_c ⊕ Fin t_c) ⊕ Fin t_r :=
    (finCongr (by omega)).trans (finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)))
  refine ⟨fun j => all (σ j), fun y hy => ?_, ?_⟩
  swap
  · unfold _root_.assembly.final_system.sweep_phase; omega
  have squares : ∑ j, (all (σ j)) y ^ 2
      = 2 * (∑ j, ‖c j (Sum.elim (P y.1) y.2)‖ ^ 2) + ∑ j, d j y.1 ^ 2 := by
    rw [Equiv.sum_comp σ (fun k => (all k) y ^ 2), Fintype.sum_sum_type, Fintype.sum_sum_type, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have two : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    change (√2 * (c j (Sum.elim (P y.1) y.2)).re) ^ 2 + (√2 * (c j (Sum.elim (P y.1) y.2)).im) ^ 2 = _
    rw [mul_pow, mul_pow, two, Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [squares]
  have join := complex_stage (Sum.elim (P y.1) y.2)
  simp only [Sum.elim_inl] at join
  by_cases x0 : y.1 = 0
  · have w0 : ∃ k, y.2 k ≠ 0 := by
      by_contra h
      push Not at h
      exact hy (Prod.ext x0 (funext h))
    have pp := p_pos (Sum.elim (P y.1) y.2) w0
    have z1 : C (P y.1) = 0 := by rw [x0, map_zero, C0]
    have z2 : R y.1 = 0 := by rw [x0, R0]
    have z3 : 0 ≤ ∑ j, d j y.1 ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  · have h := real_stage y.1 x0
    have pp := p_nonneg (Sum.elim (P y.1) y.2)
    linarith

/-- The assumptions of `sweep_phase.contract` can be met: one real variable, one passive and one other key. -/
example : ∃ (P : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℂ)) (S p : (Fin 1 ⊕ Fin 1 → ℂ) → ℝ) (C : (Fin 1 → ℂ) → ℝ)
    (R : (Fin 1 → ℝ) → ℝ), C 0 = 0 ∧ R 0 = 0 ∧ (∀ z, C (fun k => z (Sum.inl k)) + p z ≤ S z) ∧
    (∀ z, 0 ≤ p z) ∧ (∀ z, (∃ k, z (Sum.inr k) ≠ 0) → 0 < p z) ∧ (∀ x, x ≠ 0 → 0 < 2 * C (P x) + R x) := by
  refine ⟨0, fun z => ‖z (Sum.inr 0)‖ ^ 2, fun z => ‖z (Sum.inr 0)‖ ^ 2, fun _ => 0, fun x => x 0 ^ 2, rfl,
    by norm_num, fun z => le_of_eq (zero_add _), fun z => sq_nonneg _, ?_, ?_⟩
  · rintro z ⟨k, hk⟩
    rw [Subsingleton.elim k 0] at hk
    exact pow_pos (norm_pos_iff.2 hk) 2
  · intro x hx
    have h : x 0 ≠ 0 := fun h0 => hx (funext fun i => by rw [Subsingleton.elim i 0, h0]; rfl)
    have := pow_two_pos_of_ne_zero h
    linarith

end assembly.final_system

#print axioms assembly.final_system.real_form.contract
#print axioms assembly.final_system.sweep_phase.contract
