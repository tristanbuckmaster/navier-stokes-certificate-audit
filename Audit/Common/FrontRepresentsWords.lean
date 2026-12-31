import Audit.Common.FrontRepresentsGather
import Audit.Common.PackedFront

/-!
# `represents`: the words that are added

Third part of `Audit/Common/FrontRepresents.lean`. `Exact` (in `FrontRepresentsGather.lean`) says that the pairs which
are added to a front stand for the entries of the part, in the scale of the front. Here it is derived from the
contracts of the two kernels:

* `leafSource`, `leafSource_exact`: a plain leaf, `add_lower` with the exponent `-p_P - p_Q`;
* `storedWords`, `childSource_exact`: a stored form, `unpack_rows` with the exponent `e_a - p_P - 92 + e_b - p_Q`.

In both the hypothesis is that the kernel reports no range (the program reads the fault word).

Also here: `form_increasing` (the unknowns of a complement increase, as `childSource_exact` asks) and
`contract_any_order`, the form of `contract` to use for the program: its parts may come in any order.

`packed_qf`: `represents` for a packed front given by a run, from the places of the forms of the run.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace elimination.front_represents

open elimination.numeric
open elimination.kernels.factor (add_lower lower_factor lower_sign lower_ok unpack_rows OnGrid)
open arith.kernels.residue_product (word_int pow2i pow2i_val)
open Cells (qf herm)

/-! ## The two suppliers of `Exact` -/

/-- One word of a plain leaf times `± 2^e` is exact, if the kernel's test against underflow passes. -/
private lemma scaled (M : ArithModel) {a f : Float64Val} (fa : a.IsFin) (ff : f.IsFin) (e : ℤ) (s : Bool)
    (vf : f.val = (if s then -1 else 1) * (2 : ℝ) ^ e) (top : |a.val * f.val| ≤ (2 : ℝ) ^ (700 : ℤ))
    (big : a ≠ float64Zero → ¬ Float64Val.lt (M.mul_rn a f).abs (lit M (1 / 10 ^ 280))) :
    (M.mul_rn a f).val = a.val * f.val := by
  have fin : (M.mul_rn a f).IsFin := (mul_rn_isFin_iff M).2 ⟨fa, ff,
    (abs_rn_le_of_abs_le M (isFloat64Unbounded_zpow (e := 700) (by norm_num)) top).trans
      (two_zpow_le_omegaMax (by norm_num))⟩
  rw [mul_rn_val M fin]
  refine rn_of_unbounded M ?_
  by_cases a0 : a.val = 0
  · rw [a0, zero_mul]; exact isFloat64Unbounded_zero
  have ne : a ≠ float64Zero := fun c => a0 (by rw [c, val_float64Zero])
  have b : |(1 : ℝ) / 10 ^ 280| ≤ omegaMax := by
    rw [abs_of_nonneg (by positivity)]
    exact le_trans (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)) one_le_omegaMax
  have h1 : (2 : ℝ) ^ (-1000 : ℤ) ≤ (lit M (1 / 10 ^ 280)).val := by
    rw [(Common.lit_val M b).2]
    refine le_rn_of_le M (isFloat64Unbounded_zpow (by norm_num)) ?_
    rw [show (-1000 : ℤ) = -(1000 : ℕ) by norm_num, zpow_neg, zpow_natCast, one_div]
    exact inv_anti₀ (by positivity) (by
      calc (10 : ℝ) ^ 280 = (10 ^ 28) ^ 10 := by rw [← pow_mul]
        _ ≤ (2 ^ 100) ^ 10 := pow_le_pow_left₀ (by positivity) (by norm_num) _
        _ = 2 ^ 1000 := by rw [← pow_mul])
  have h2 : (lit M (1 / 10 ^ 280)).val ≤ |(M.mul_rn a f).val| := by
    have fl := (Common.lit_val M b).1
    have nlt := big ne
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
  -- a float times `± 2^e` above the smallest normal number is a float
  obtain ⟨m, g, hm, hg, ev⟩ := isFloat64Unbounded_val fa
  set m' : ℤ := if s then -m else m with hm'
  have mm : |m'| = |m| := by
    rw [hm']; split_ifs
    exacts [abs_neg m, rfl]
  have eq : a.val * f.val = (m' : ℝ) * (2 : ℝ) ^ (g + e) := by
    rw [ev, vf, hm', zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    split_ifs <;> push_cast <;> ring
  refine ⟨m', g + e, by rw [mm]; exact hm, ?_, eq⟩
  by_contra hc
  rw [eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (g + e))] at h4
  have small : |(m' : ℝ)| < (2 : ℝ) ^ (53 : ℤ) := by
    have : |m'| < 2 ^ 53 := by rw [mm]; omega
    exact_mod_cast this
  have l2 : (2 : ℝ) ^ (g + e) ≤ (2 : ℝ) ^ (-1075 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have l3 : |(m' : ℝ)| * (2 : ℝ) ^ (g + e) < (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (-1075 : ℤ) :=
    mul_lt_mul small l2 (by positivity) (by positivity)
  rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)] at l3
  norm_num only at h4 l3
  linarith

private lemma word_val_real (w : Fin (eliminate_fronts.parts .real) → Float64Val × Float64Val) :
    (eliminate_fronts.word w).val
      = ((w ⟨0, Nat.one_pos⟩).1.val : ℂ) + ((w ⟨0, Nat.one_pos⟩).2.val : ℂ) := rfl

private lemma word_val_complex (w : Fin (eliminate_fronts.parts .complex) → Float64Val × Float64Val) :
    (eliminate_fronts.word w).val
      = ⟨(w ⟨0, Nat.two_pos⟩).1.val + (w ⟨0, Nat.two_pos⟩).2.val,
          (w ⟨1, Nat.one_lt_two⟩).1.val + (w ⟨1, Nat.one_lt_two⟩).2.val⟩ := by
  apply Complex.ext <;> rfl

/-- **The words of a plain leaf** (`add_lower`, line 356). `(x0, y0)` is the leaf entry, `e = -p_P - p_Q`, `mirrored`
says that the entry is conjugated. If the kernel reports nothing (`good`; supplier: the fault word is read), the added
pair is the leaf entry `H + L` times `2^e`, conjugated if mirrored. From `add_lower.contract`. -/
theorem leaf_word (M : ArithModel) {κ : Kind} (x0 y0 h l : Fin (eliminate_fronts.parts κ) → Float64Val) (e : ℤ)
    (mirrored diag : Bool) (m seen : Float64Val)
    (good : ¬ (add_lower M e mirrored diag x0 y0 h l m seen).bad) :
    (eliminate_fronts.word fun c => (M.mul_rn (x0 c) (lower_factor e mirrored c),
        M.mul_rn (y0 c) (lower_factor e mirrored c))).val
      = (if mirrored then star (eliminate_fronts.word fun c => (x0 c, y0 c)).val
          else (eliminate_fronts.word fun c => (x0 c, y0 c)).val) * (2 : ℂ) ^ e := by
  have good0 : ¬ (add_lower M e mirrored diag x0 y0 (fun _ => float64Zero) (fun _ => float64Zero) m seen).bad := good
  have grid : ∀ g : ℤ, OnGrid g float64Zero.val := fun g => ⟨0, by simp [val_float64Zero]⟩
  obtain ⟨⟨⟨lo, hi, fins, -⟩, low, sizes, -⟩, -⟩ := elimination.kernels.factor.add_lower.contract M e mirrored diag
    x0 y0 (fun _ => float64Zero) (fun _ => float64Zero) m seen (fun _ _ => grid _) (fun _ _ => grid _)
    (fun _ _ => ⟨isFin_float64Zero, by simp [val_float64Zero]⟩) |>.imp (fun f => f good0) id
  have parts : ∀ c : Fin (eliminate_fronts.parts κ),
      (M.mul_rn (x0 c) (lower_factor e mirrored c)).val = lower_sign mirrored c * (x0 c).val * (2 : ℝ) ^ e ∧
      (M.mul_rn (y0 c) (lower_factor e mirrored c)).val = lower_sign mirrored c * (y0 c).val * (2 : ℝ) ^ e := by
    intro c
    have ok : lower_ok M (x0 c) (y0 c) (M.mul_rn (x0 c) (lower_factor e mirrored c))
        (M.mul_rn (y0 c) (lower_factor e mirrored c)) ((c : ℕ) = 1 ∧ diag = true) := by
      by_contra hc
      exact good (Or.inr ⟨c, hc⟩)
    obtain ⟨-, t2, t3, -, -⟩ := ok
    have p : (pow2i e).IsFin ∧ (pow2i e).val = (2 : ℝ) ^ e := pow2i_val (by omega) (by omega)
    have fac : lower_factor e mirrored c
        = if decide ((c : ℕ) = 1 ∧ mirrored = true) then (pow2i e).neg else pow2i e := by
      have : ¬ (e < -600 ∨ 600 < e) := by omega
      simp only [lower_factor, if_neg this, decide_eq_true_eq]
    have ff : (lower_factor e mirrored c).IsFin := by
      rw [fac]; split_ifs
      exacts [isFin_neg_iff.2 p.1, p.1]
    have vf : (lower_factor e mirrored c).val
        = (if decide ((c : ℕ) = 1 ∧ mirrored = true) then -1 else 1) * (2 : ℝ) ^ e := by
      rw [fac]; split_ifs <;> simp [val_neg, p.2]
    have sg : lower_sign mirrored c = if decide ((c : ℕ) = 1 ∧ mirrored = true) then (-1 : ℝ) else 1 := by
      simp only [lower_sign, decide_eq_true_eq]
    have prod : ∀ a : Float64Val, a.val * (lower_factor e mirrored c).val
        = lower_sign mirrored c * a.val * (2 : ℝ) ^ e := fun a => by
      rw [vf, sg]; ring
    have b200 : (10 : ℝ) ^ 200 ≤ (2 : ℝ) ^ (699 : ℤ) := by
      calc (10 : ℝ) ^ 200 = (10 ^ 20) ^ 10 := by rw [← pow_mul]
        _ ≤ (2 ^ 69) ^ 10 := pow_le_pow_left₀ (by positivity) (by norm_num) _
        _ ≤ (2 : ℝ) ^ (699 : ℤ) := by
          rw [← pow_mul, show (699 : ℤ) = (699 : ℕ) by norm_num, zpow_natCast]
          exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    have s699 : (2 : ℝ) ^ (699 : ℤ) ≤ (2 : ℝ) ^ (700 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have zx := (sizes c).1
    have top1 : |(x0 c).val * (lower_factor e mirrored c).val| ≤ (2 : ℝ) ^ (700 : ℤ) := by
      rw [prod]; exact (zx.le.trans b200).trans s699
    have top2 : |(y0 c).val * (lower_factor e mirrored c).val| ≤ (2 : ℝ) ^ (700 : ℤ) := by
      rw [prod]
      refine (low c).1.trans ?_
      have a1 : u * |lower_sign mirrored c * (x0 c).val * (2 : ℝ) ^ e| ≤ (2 : ℝ) ^ (699 : ℤ) := by
        refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (zx.le.trans b200)
        unfold u; norm_num
      have a2 : (2 : ℝ) ^ (max e 0 - 1074) ≤ (2 : ℝ) ^ (699 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have two : (2 : ℝ) ^ (700 : ℤ) = (2 : ℝ) ^ (699 : ℤ) + (2 : ℝ) ^ (699 : ℤ) := by
        rw [show (700 : ℤ) = 699 + 1 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; ring
      rw [two]; exact add_le_add a1 a2
    exact ⟨(scaled M (fins c).1 ff e _ vf top1 (fun n c => t2 ⟨n, c⟩)).trans (prod _),
      (scaled M (fins c).2 ff e _ vf top2 (fun n c => t3 ⟨n, c⟩)).trans (prod _)⟩
  cases κ with
  | real =>
    have s : lower_sign mirrored ((⟨0, Nat.one_pos⟩ : Fin (eliminate_fronts.parts .real)) : ℕ) = 1 := by
      simp [lower_sign]
    obtain ⟨a, b⟩ := parts ⟨0, Nat.one_pos⟩
    rw [s, one_mul] at a b
    have star_real : ∀ q : Prop, [Decidable q] → ∀ r s : ℝ,
        (if q then star ((r : ℂ) + (s : ℂ)) else (r : ℂ) + (s : ℂ)) = (r : ℂ) + (s : ℂ) := by
      intro q _ r s
      split_ifs
      · rw [star_add, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
      · rfl
    rw [word_val_real, word_val_real, star_real, a, b, two_zpow_real]
    push_cast
    ring
  | complex =>
    have s0 : lower_sign mirrored ((⟨0, Nat.two_pos⟩ : Fin (eliminate_fronts.parts .complex)) : ℕ) = 1 := by
      simp [lower_sign]
    have s1 : lower_sign mirrored ((⟨1, Nat.one_lt_two⟩ : Fin (eliminate_fronts.parts .complex)) : ℕ)
        = if mirrored then -1 else 1 := by
      simp [lower_sign]
    obtain ⟨a, b⟩ := parts ⟨0, Nat.two_pos⟩
    obtain ⟨c, d⟩ := parts ⟨1, Nat.one_lt_two⟩
    rw [s0, one_mul] at a b
    rw [s1] at c d
    rw [word_val_complex, word_val_complex, a, b, c, d, two_zpow_real]
    cases mirrored <;> apply Complex.ext <;>
      simp only [Complex.re_mul_ofReal, Complex.im_mul_ofReal, Complex.star_def, Complex.conj_re, Complex.conj_im,
        Bool.false_eq_true, if_true, if_false] <;> ring

/-- **The words of a stored form** (`unpack_rows` in `Addend.add_into`). `w` holds the whole number `N` of the entry,
`E = e_a - p_P - 92 + e_b - p_Q` (`row_exp`, `col_exp`, `GRID_BITS`). If the kernel reports nothing, the added pair is
`N 2^E`. From `unpack_rows.contract`. `holds`: the words on the card are those of the form (the test of the check sum,
line 247). `realN`: a real form has no imaginary part (`pack_pair`). -/
theorem stored_word (M : ArithModel) {κ : Kind} (w : Fin (eliminate_fronts.parts κ) → ℕ → BitVec 32) (N : ℤ × ℤ)
    (E : ℤ) (h l : Fin (eliminate_fronts.parts κ) → Float64Val) (m : Float64Val)
    (holds : ∀ c : Fin (eliminate_fronts.parts κ), word_int 3 (w c) = if (c : ℕ) = 0 then N.1 else N.2)
    (realN : κ = .real → N.2 = 0) (good : ¬ (unpack_rows M E true false w h l m).bad) :
    (eliminate_fronts.word fun c => ((unpack_rows M E true false w h l m).hi c,
        (unpack_rows M E true false w h l m).lo c)).val = (⟨N.1, N.2⟩ : ℂ) * (2 : ℂ) ^ E := by
  have each : ∀ c, ((unpack_rows M E true false w h l m).hi c).val + ((unpack_rows M E true false w h l m).lo c).val
      = (word_int 3 (w c) : ℝ) * (2 : ℝ) ^ E := fun c =>
    ((((elimination.kernels.factor.unpack_rows.contract M E true false w h l m (fun c => absurd c Bool.false_ne_true)).2.1
      good).1 rfl c).1 rfl).2.2.2.1
  rw [two_zpow_real]
  cases κ with
  | real =>
    have a := each ⟨0, Nat.one_pos⟩
    have v : word_int 3 (w ⟨0, Nat.one_pos⟩) = N.1 := (holds _).trans (if_pos rfl)
    rw [v] at a
    rw [word_val_real, ← Complex.ofReal_add, a, realN rfl]
    apply Complex.ext
    · rw [Complex.re_mul_ofReal, Complex.ofReal_re]
    · rw [Complex.im_mul_ofReal, Complex.ofReal_im]
      simp
  | complex =>
    have a := each ⟨0, Nat.two_pos⟩
    have b := each ⟨1, Nat.one_lt_two⟩
    have v0 : word_int 3 (w ⟨0, Nat.two_pos⟩) = N.1 := (holds _).trans (if_pos rfl)
    have v1 : word_int 3 (w ⟨1, Nat.one_lt_two⟩) = N.2 := (holds _).trans (if_neg one_ne_zero)
    rw [v0] at a
    rw [v1] at b
    rw [word_val_complex, a, b]
    apply Complex.ext
    · rw [Complex.re_mul_ofReal]
    · rw [Complex.im_mul_ofReal]

/-! ## The sources of the two kinds of part -/

/-- A place is not smaller for a larger unknown. -/
private lemma place_mono {n : ℕ} (ids : Fin n → ℕ) {x y : ℕ} (h : x ≤ y) : place ids x ≤ place ids y :=
  Finset.card_le_card fun _ hi =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.1 hi).2 h⟩

/-- A plain leaf with the entries `x0 + y0` (high and low words) on the unknowns `lids`, and the pairs that `add_lower`
forms for it in the front with unknowns `ids` and exponents `p`. -/
noncomputable def leafSource (M : ArithModel) (κ : Kind) {n m : ℕ} (ids : Fin n → ℕ) (p : ℕ → ℤ) (lids : Fin m → ℕ)
    (x0 y0 : Fin m → Fin m → Fin (eliminate_fronts.parts κ) → Float64Val) : Source κ :=
  ⟨⟨m, lids, fun _ => 0, fun a b => (eliminate_fronts.word fun c => (x0 a b c, y0 a b c)).val, fun _ => 0⟩,
    fun a b mirrored c =>
      (M.mul_rn (x0 a b c) (lower_factor (-p (place ids (lids a)) - p (place ids (lids b))) mirrored c),
        M.mul_rn (y0 a b c) (lower_factor (-p (place ids (lids a)) - p (place ids (lids b))) mirrored c)),
    none⟩

/-- **A plain leaf is exact** if `add_lower` reports nothing at any entry (`good`; `bad` does not read the target, so
the target is written as 0 here). -/
theorem leafSource_exact (M : ArithModel) (κ : Kind) {n m : ℕ} (ids : Fin n → ℕ) (p : ℕ → ℤ) (lids : Fin m → ℕ)
    (x0 y0 : Fin m → Fin m → Fin (eliminate_fronts.parts κ) → Float64Val)
    (good : ∀ a b, b ≤ a → ¬ (add_lower M (-p (place ids (lids a)) - p (place ids (lids b)))
      (decide (place ids (lids a) < place ids (lids b))) (decide (a = b)) (x0 a b) (y0 a b) (fun _ => float64Zero)
      (fun _ => float64Zero) float64Zero float64Zero).bad) :
    Exact ids p (leafSource M κ ids p lids x0 y0) := by
  refine ⟨fun a b ba => ?_, fun _ => rfl⟩
  have h := leaf_word M (x0 a b) (y0 a b) _ _ _ _ _ _ _ (good a b ba)
  simp only [decide_eq_true_eq] at h
  refine h.trans ?_
  have s : ∀ P Q : ℤ, (2 : ℂ) ^ (-P - Q) = (2 : ℂ) ^ (0 - P) * (2 : ℂ) ^ (0 - Q) := fun P Q => by
    rw [← zpow_add₀ two_ne_zero, zero_sub, zero_sub, ← sub_eq_add_neg]
  rw [s, ← mul_assoc]
  rfl

/-- The pairs that `unpack_rows` forms for a stored form: `w a b` are the words of the entry `(a, b)`. -/
noncomputable def storedWords (M : ArithModel) (κ : Kind) {n : ℕ} (ids : Fin n → ℕ) (p : ℕ → ℤ)
    (s : eliminate_fronts.Left) (w : Fin s.m → Fin s.m → Fin (eliminate_fronts.parts κ) → ℕ → BitVec 32) :
    Fin s.m → Fin s.m → Bool → (Fin (eliminate_fronts.parts κ) → Float64Val × Float64Val) :=
  fun a b _ c =>
    let out := unpack_rows M (s.form.e a - p (place ids (s.form.ids a)) - 92
      + (s.form.e b - p (place ids (s.form.ids b)))) true false (w a b) (fun _ => float64Zero) (fun _ => float64Zero)
      float64Zero
    (out.hi c, out.lo c)

/-- **A stored form is exact** if `unpack_rows` reports nothing at any entry. `mono`: its unknowns increase, so no
entry is mirrored (`form_increasing` below for a complement of a turn; `_pack_form` tests it,
`stored_forms.py:457`).
`holds`: the words are those of the form. `realN`: a real form has no imaginary part. -/
theorem childSource_exact (M : ArithModel) (κ : Kind) {n : ℕ} (ids : Fin n → ℕ) (p : ℕ → ℤ)
    (s : eliminate_fronts.Left) (w : Fin s.m → Fin s.m → Fin (eliminate_fronts.parts κ) → ℕ → BitVec 32)
    (mono : Monotone s.form.ids)
    (holds : ∀ a b, b ≤ a → ∀ c : Fin (eliminate_fronts.parts κ),
      word_int 3 (w a b c) = if (c : ℕ) = 0 then (s.form.N a b).1 else (s.form.N a b).2)
    (realN : κ = .real → ∀ a b, b ≤ a → (s.form.N a b).2 = 0)
    (good : ∀ a b, b ≤ a → ¬ (unpack_rows M (s.form.e a - p (place ids (s.form.ids a)) - 92
      + (s.form.e b - p (place ids (s.form.ids b)))) true false (w a b) (fun _ => float64Zero) (fun _ => float64Zero)
      float64Zero).bad) :
    Exact ids p (childSource κ s (storedWords M κ ids p s w)) := by
  refine ⟨fun a b ba => ?_, fun _ => rfl⟩
  have keep : ¬ place ids (s.form.ids a) < place ids (s.form.ids b) :=
    not_lt.2 (place_mono ids (mono ba))
  have h := stored_word M (w a b) (s.form.N a b) _ _ _ _ (holds a b ba) (fun r => realN r a b ba) (good a b ba)
  refine h.trans ?_
  have e : ∀ x y P Q : ℤ, (2 : ℂ) ^ (x - P - 92 + (y - Q))
      = (2 : ℂ) ^ (-92 : ℤ) * (2 : ℂ) ^ (x - P) * (2 : ℂ) ^ (y - Q) := fun x y P Q => by
    rw [← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]
    congr 1
    ring
  change _ = (if place ids (s.form.ids a) < place ids (s.form.ids b) then
        star ((2 : ℂ) ^ (-92 : ℤ) * ⟨(s.form.N a b).1, (s.form.N a b).2⟩)
      else (2 : ℂ) ^ (-92 : ℤ) * ⟨(s.form.N a b).1, (s.form.N a b).2⟩)
    * (2 : ℂ) ^ (s.form.e a - p (place ids (s.form.ids a)))
    * (2 : ℂ) ^ (s.form.e b - p (place ids (s.form.ids b)))
  rw [if_neg keep, e]
  ring

/-! ## The loop, with the parts in the order of the program -/

/-- The unknowns of the complement of a turn increase, if those of its front do. -/
theorem form_increasing (M : ArithModel) (cx : Bool) {κ : Kind} {kids : List eliminate_fronts.Left}
    {S : List (Source κ)} {p : ℕ → ℤ} {t : eliminate_fronts.Task κ} {n k : ℕ} {ids : Fin n → ℕ}
    (g : Gathers kids S p t n k ids) (sorted : StrictMono ids) (s : eliminate_fronts.Left)
    (out : s ∈ eliminate_fronts.turn M cx t kids) : StrictMono s.form.ids := by
  have packIds : ∀ {m : ℕ} {rescale : PairMat κ m m → Prog ((Fin m → ℤ) × PairMat κ m m)} {ids : Fin m → ℕ}
      {e : Fin m → ℤ} {sur : Option (Fin m → Float64Val)} {H : PairMat κ m m} {form : Cells.StoredForm m},
      form ∈ eliminate_fronts.pack M cx rescale ids e sur H → form.ids = ids := by
    intro m rescale ids e sur H form h
    obtain ⟨⟨d, H'⟩, r, N, hN, ef⟩ := h
    obtain rfl : form = _ := ef
    rfl
  have tail : ∀ (k m : ℕ) (ids : Fin (k + m) → ℕ), StrictMono ids →
      StrictMono fun i : Fin m => ids (Fin.natAdd k i) := fun k m ids h a b ab =>
    h (Fin.lt_def.2 (by
      rw [Fin.val_natAdd, Fin.val_natAdd]
      exact Nat.add_lt_add_left (Fin.lt_def.1 ab) k))
  cases g with
  | none amax N h =>
    obtain ⟨T, -, lam, -, form, hf, e⟩ := out
    obtain rfl : s = _ := e
    change StrictMono form.ids
    rw [packIds hf]
    exact sorted
  | @dense k m C rescale ids delta gather amax N h =>
    obtain ⟨T, -, O, -, form, hf, e⟩ := out
    obtain rfl : s = _ := e
    change StrictMono form.ids
    rw [packIds hf]
    exact tail k m ids sorted
  | @packed k m ids delta gather exps entries losses =>
    obtain ⟨o, -, e⟩ := out
    obtain rfl : s = _ := e
    exact tail k m ids sorted

/-- **`eliminate_fronts.contract` with `represents` derived, for parts in any order.** `contract` asks for the list
"leaves, then complements". The program adds the plain leaves, then the complements, then the leaves that are stored
forms (`numeric.py:285-286`), and rounded sums depend on the order. Here `S f` is any order of these parts, so it can
be the program's. The other hypotheses are those of `contract`; `words f g` are the words of the complement of `g` in
the front `f` (`storedWords`). -/
theorem contract_any_order (M : ArithModel) (cx : Bool) {κ : Kind} (cx_eq : cx = true ↔ κ = .complex)
    (nF : ℕ) (children : ℕ → List ℕ) (task : ℕ → eliminate_fronts.Task κ) (some_front : 0 < nF)
    (earlier : ∀ f < nF, ∀ g ∈ children f, g < f)
    (once : ((List.range nF).flatMap children).Perm (List.range (nF - 1)))
    (x : ℕ → ℂ) (done : ℕ → eliminate_fronts.Left)
    (out : done ∈ eliminate_fronts nF children (fun f kids => eliminate_fronts.turn M cx (task f) kids)
      eliminate_fronts.Left.empty)
    (facts : ∀ f < nF, (task f).Facts M cx ((children f).map done))
    (order npiv : ℕ → ℕ) (ids : ∀ f, Fin (order f) → ℕ) (p : ℕ → ℕ → ℤ) (leaves S : ℕ → List (Source κ))
    (words : ℕ → ∀ g : ℕ, Fin (done g).m → Fin (done g).m → Bool →
      (Fin (eliminate_fronts.parts κ) → Float64Val × Float64Val))
    (sorted : ∀ f < nF, StrictMono (ids f))
    (leaf_lies : ∀ f < nF, ∀ s ∈ leaves f, Lies (ids f) s.toPart)
    (left : ∀ f < nF, ∀ g ∈ children f, ∀ i : Fin (order g), npiv g ≤ (i : ℕ) → ∃ j, ids f j = ids g i)
    (parts : ∀ f < nF, (S f).Perm (leaves f ++ (children f).map fun g => childSource κ (done g) (words f g)))
    (gathers : ∀ f < nF, Gathers ((children f).map done) (S f) (p f) (task f) (order f) (npiv f) (ids f))
    (exact : ∀ f < nF, ∀ s ∈ S f, Exact (ids f) (p f) s) :
    (∀ f < nF, (done f).Good) ∧
    (∑ f ∈ Finset.range nF, (done f).piv x) + (done (nF - 1)).value x
      ≤ (∑ f ∈ Finset.range nF, ((leaves f).map fun s => s.toPart.value x).sum)
        + ∑ f ∈ Finset.range nF, (done f).neg x := by
  have each := eliminate_fronts.each_turn nF children _ _ earlier done out
  refine eliminate_fronts.contract M cx cx_eq nF children task some_front earlier once x
    (fun f => ((leaves f).map fun s => s.toPart.value x).sum) done out facts fun f hf => ?_
  have lies : ∀ s ∈ S f, Lies (ids f) s.toPart := by
    intro s hs
    rcases List.mem_append.1 ((parts f hf).mem_iff.1 hs) with h | h
    · exact leaf_lies f hf s h
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 h
    have gf : g < nF := lt_trans (earlier f hf g hg) hf
    obtain ⟨φ, inj, above, ei⟩ := turn_form M cx (gathers g gf) (done g) (each g gf)
    change Lies (ids f) (childPart (done g))
    refine ⟨?_, fun a => ?_⟩
    · change Function.Injective (done g).form.ids
      rw [ei]
      exact (sorted g gf).injective.comp inj
    · obtain ⟨j, hj⟩ := left f hf g hg (φ a) (above a)
      exact ⟨j, hj.trans (congrFun ei a).symm⟩
  rw [(gathers f hf).energy (sorted f hf) lies (exact f hf) x, ((parts f hf).map _).sum_eq, List.map_append,
    List.sum_append, List.map_map]
  rfl

/-! ## A packed front given by a run -/

/-- A stored form of a run of the packed way as a part on the unknowns `v`. -/
noncomputable def runPart (cx : Bool) (S : NSOrbit.Rnd2aDefs.StoredForm) (v : Fin S.m → ℕ) : Part :=
  ⟨S.m, v, fun a => S.expo a,
    fun a b => NSOrbit.Rnd2aDefs.FrontPart.value cx (NSOrbit.Rnd2aDefs.FrontPart.form S) a b,
    fun a => (S.sur a).val⟩

/-- **`represents` for a packed front given by a run**: `x* A x` of the matrix of `run_data` is the sum of the forms of
the run. `run_data` takes the loaded entries and the losses as the sums of these forms at their places (a model written
by hand). `places`: the place of a row of a form is the searched place of its unknown (`stored_forms.py:537`).
`increasing`: `stored_forms.py:457`. `mem`: `stored_forms.py:538-539`. That the forms of a run are the complements of the
children and the leaves of the front is not said here: `elimination.gap_parts.Front` (`GapPartsLoop.lean`) takes
it as part of what a packed front is made of. -/
theorem packed_qf (M : ArithModel) (Lb : ArithLibsV5) (I : NSOrbit.Rnd2aDefs.PackedInput) (site k m : ℕ)
    {ids : Fin (k + m) → ℕ} (sorted : StrictMono ids)
    (v : (S : NSOrbit.Rnd2aDefs.StoredForm) → Fin S.m → ℕ)
    (increasing : ∀ S ∈ I.forms, StrictMono (v S))
    (mem : ∀ S ∈ I.forms, ∀ a, ∃ i, ids i = v S a)
    (places : ∀ S ∈ I.forms, ∀ a : Fin S.m, S.place a = place ids (v S a))
    (x : ℕ → ℂ) :
    qf (elimination.packed_front.run_data M Lb I site k m).matrix (x ∘ ids)
      = (I.forms.map fun S => (runPart I.cx S (v S)).value x).sum := by
  have mono : ∀ S ∈ I.forms, ∀ a b : Fin S.m, b < a → S.place b < S.place a := by
    intro S hS a b ab
    obtain ⟨i, hi⟩ := mem S hS a
    obtain ⟨j, hj⟩ := mem S hS b
    rw [places S hS a, places S hS b, ← hi, ← hj, place_self sorted, place_self sorted]
    have : ids j < ids i := by rw [hi, hj]; exact increasing S hS ab
    exact Fin.lt_def.1 (sorted.lt_iff_lt.1 this)
  have lies : ∀ t ∈ I.forms.map (fun S => runPart I.cx S (v S)), Lies ids t := by
    intro t ht
    obtain ⟨S, hS, rfl⟩ := List.mem_map.1 ht
    exact ⟨(increasing S hS).injective, mem S hS⟩
  have h := qf_front sorted (I.e M) (I.forms.map fun S => runPart I.cx S (v S)) lies
    (fun i j : Fin (k + m) => NSOrbit.Rnd2aDefs.assembledExact I.cx
      (I.forms.map NSOrbit.Rnd2aDefs.FrontPart.form) (I.e M) i j)
    (fun i : Fin (k + m) => NSOrbit.Rnd2aDefs.pendingExact
      (I.forms.map NSOrbit.Rnd2aDefs.FrontPart.form) (I.e M) i)
    ?hZ ?hl x
  case hl =>
    intro i
    unfold NSOrbit.Rnd2aDefs.pendingExact
    rw [List.map_map, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun S hS => ?_)
    have pa : ∀ a : Fin S.m, (runPart I.cx S (v S)).pos ids a = S.place a := fun a => (places S hS a).symm
    change ∑ a ∈ Finset.range S.m, (if S.place a = (i : ℕ) then (S.sur a).val * (4 : ℝ) ^ (S.expo a - I.e M i) else 0)
      = ∑ a : Fin S.m, (if (runPart I.cx S (v S)).pos ids a = (i : ℕ) then
          (S.sur a).val * (4 : ℝ) ^ (S.expo a - I.e M i) else 0)
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [pa a]
  case hZ =>
    intro i j ji
    unfold NSOrbit.Rnd2aDefs.assembledExact
    rw [List.map_map, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun S hS => ?_)
    have pa : ∀ a : Fin S.m, (runPart I.cx S (v S)).pos ids a = S.place a := fun a => (places S hS a).symm
    change ∑ a ∈ Finset.range S.m, ∑ b ∈ Finset.range S.m,
        (if S.place a = (i : ℕ) ∧ S.place b = (j : ℕ) then
          NSOrbit.Rnd2aDefs.FrontPart.herm I.cx (NSOrbit.Rnd2aDefs.FrontPart.form S) a b
            * (((2 : ℝ) ^ (S.expo a - I.e M i) * (2 : ℝ) ^ (S.expo b - I.e M j) : ℝ) : ℂ) else 0)
      = ∑ a : Fin S.m, ∑ b : Fin S.m,
        (if b ≤ a ∧ max ((runPart I.cx S (v S)).pos ids a) ((runPart I.cx S (v S)).pos ids b) = (i : ℕ)
            ∧ min ((runPart I.cx S (v S)).pos ids a) ((runPart I.cx S (v S)).pos ids b) = (j : ℕ) then
          (if (runPart I.cx S (v S)).pos ids a < (runPart I.cx S (v S)).pos ids b
              then star ((runPart I.cx S (v S)).Z a b) else (runPart I.cx S (v S)).Z a b)
            * (2 : ℂ) ^ (S.expo a - I.e M ((runPart I.cx S (v S)).pos ids a))
            * (2 : ℂ) ^ (S.expo b - I.e M ((runPart I.cx S (v S)).pos ids b)) else 0)
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [pa a, pa b]
    have le : b ≤ a → S.place b ≤ S.place a := fun h => by
      rcases lt_or_eq_of_le h with h | h
      exacts [(mono S hS a b h).le, by rw [h]]
    by_cases c : S.place a = (i : ℕ) ∧ S.place b = (j : ℕ)
    · have ba : b ≤ a := by
        by_contra h
        have := mono S hS b a (not_le.1 h)
        have := Fin.le_def.1 ji
        omega
      have yes : b ≤ a ∧ max (S.place a) (S.place b) = (i : ℕ) ∧ min (S.place a) (S.place b) = (j : ℕ) := by
        have := le ba
        exact ⟨ba, by omega, by omega⟩
      have val : NSOrbit.Rnd2aDefs.FrontPart.herm I.cx (NSOrbit.Rnd2aDefs.FrontPart.form S) a b
          = (runPart I.cx S (v S)).Z a b := if_pos (Fin.le_def.1 ba)
      rw [if_pos c, if_pos yes, if_neg (not_lt.2 (le ba)), val, c.1, c.2, two_zpow_real, two_zpow_real,
        Complex.ofReal_mul]
      ring
    · have no : ¬ (b ≤ a ∧ max (S.place a) (S.place b) = (i : ℕ) ∧ min (S.place a) (S.place b) = (j : ℕ)) :=
        fun d => c (by have := le d.1; omega)
      rw [if_neg c, if_neg no]
  rw [List.map_map] at h
  exact h

/-- The hypotheses on a form can be met: a form of order 2 at the places 0 and 1 of a front on `3, 7`. -/
example : ∃ (S : NSOrbit.Rnd2aDefs.StoredForm) (v : Fin S.m → ℕ), StrictMono v ∧
    (∀ a, ∃ i, (![3, 7] : Fin 2 → ℕ) i = v a) ∧ ∀ a : Fin S.m, S.place a = place ![3, 7] (v a) := by
  have s : StrictMono (![3, 7] : Fin 2 → ℕ) := by unfold StrictMono; decide
  exact ⟨⟨2, id, fun _ _ _ => 1, fun _ => 0, fun _ => float64Zero, fun _ => float64Zero, fun _ => float64Zero⟩,
    ![3, 7], s, fun a => ⟨a, rfl⟩, fun a => (place_self s a).symm⟩

#print axioms packed_qf
#print axioms qf_front
#print axioms gathered_qf
#print axioms contract
#print axioms leafSource_exact
#print axioms childSource_exact
#print axioms form_increasing
#print axioms contract_any_order

end elimination.front_represents
