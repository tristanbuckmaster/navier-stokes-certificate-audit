import Audit.Common.FrontRepresentsWords

/-!
# The words that the gathering adds, for `Supplied`

The parts of a front as the program has them (`Plain`: a leaf as words; `Stored`: a stored form with its words), the
facts of the call on them (`CallFacts`), and what follows for the pairs of words that are added at one entry: how many
there are, that they are finite and at most `2^695`, that the imaginary ones are 0 on the diagonal, and how small the
low words are (`LowWords`; here the plain leaves must come before the stored forms). Used by
`Audit/Common/GapGatherSupplied.lean`. Nothing here is said about the row maxima or the sums.
-/

open NSOrbit NSOrbit.KitFloat Common
open scoped BigOperators Matrix

namespace elimination.gap_gather

open elimination.numeric
open elimination.front_represents (Part Source Lies Exact place adds forms gathered lossAt leafSource storedWords
  childSource childPart leafSource_exact childSource_exact gathered_qf pos_good)
open elimination.kernels.factor (add_lower lower_factor lower_sign lower_ok lower_top raised row_sum row_sum_spec
  unpack_rows unpack_read extend_add OnGrid onGrid_etaMin to_words)
open arith.kernels.residue_product (word_int)
open Cells (qf)

abbrev F := Float64Val

/-! ## The parts, as the program has them -/

/-- A plain leaf: unknowns and the words `x0 + y0` of its entries. -/
structure Plain (κ : Kind) where
  m : ℕ
  lids : Fin m → ℕ
  x0 : Fin m → Fin m → Fin (eliminate_fronts.parts κ) → F
  y0 : Fin m → Fin m → Fin (eliminate_fronts.parts κ) → F

/-- A stored form (of a child, or a leaf that is kept as a stored form) with its words. -/
structure Stored (κ : Kind) where
  s : eliminate_fronts.Left
  w : Fin s.m → Fin s.m → Fin (eliminate_fronts.parts κ) → ℕ → BitVec 32

noncomputable def plainSource (M : ArithModel) (κ : Kind) {n : ℕ} (ids : Fin n → ℕ) (p : ℕ → ℤ) (q : Plain κ) :
    Source κ := leafSource M κ ids p q.lids q.x0 q.y0

noncomputable def storedSource (M : ArithModel) (κ : Kind) {n : ℕ} (ids : Fin n → ℕ) (p : ℕ → ℤ) (q : Stored κ) :
    Source κ := childSource κ q.s (storedWords M κ ids p q.s q.w)

/-- The plain leaves, then the stored forms. -/
noncomputable def sources (M : ArithModel) (κ : Kind) {n : ℕ} (ids : Fin n → ℕ) (p : ℕ → ℤ) (P : List (Plain κ))
    (Q : List (Stored κ)) : List (Source κ) := P.map (plainSource M κ ids p) ++ Q.map (storedSource M κ ids p)

/-- The facts of the call. -/
structure CallFacts (M : ArithModel) {κ : Kind} {n : ℕ} (ids : Fin n → ℕ) (p : ℕ → ℤ) (P : List (Plain κ))
    (Q : List (Stored κ)) : Prop where
  sorted : StrictMono ids
  plain_lies : ∀ q ∈ P, Lies ids (plainSource M κ ids p q).toPart
  plain_good : ∀ q ∈ P, ∀ a b, b ≤ a → ¬ (add_lower M (-p (place ids (q.lids a)) - p (place ids (q.lids b)))
    (decide (place ids (q.lids a) < place ids (q.lids b))) (decide (a = b)) (q.x0 a b) (q.y0 a b)
    (fun _ => float64Zero) (fun _ => float64Zero) float64Zero float64Zero).bad
  stored_lies : ∀ q ∈ Q, Lies ids (childPart q.s)
  mono : ∀ q ∈ Q, Monotone q.s.form.ids
  holds : ∀ q ∈ Q, ∀ a b, b ≤ a → ∀ c : Fin (eliminate_fronts.parts κ),
    word_int 3 (q.w a b c) = if (c : ℕ) = 0 then (q.s.form.N a b).1 else (q.s.form.N a b).2
  realN : κ = .real → ∀ q ∈ Q, ∀ a b, b ≤ a → (q.s.form.N a b).2 = 0
  diagN : ∀ q ∈ Q, ∀ a, (q.s.form.N a a).2 = 0
  stored_good : ∀ q ∈ Q, ∀ a b, b ≤ a → ¬ (unpack_rows M (q.s.form.e a - p (place ids (q.s.form.ids a)) - 92
    + (q.s.form.e b - p (place ids (q.s.form.ids b)))) true false (q.w a b) (fun _ => float64Zero)
    (fun _ => float64Zero) float64Zero).bad
  losses : ∀ q ∈ Q, ∀ a, NonNegOrInf (q.s.form.loss a)
  NB : P.length + Q.length ≤ 2 ^ 21
  few : Q.length ≤ 2 ^ 20

/-- The words of all parts are exact. -/
theorem exact_sources (M : ArithModel) {κ : Kind} {n : ℕ} {ids : Fin n → ℕ} {p : ℕ → ℤ} {P : List (Plain κ)}
    {Q : List (Stored κ)} (f : CallFacts M ids p P Q) : ∀ t ∈ sources M κ ids p P Q, Exact ids p t := by
  intro t ht
  rcases List.mem_append.1 ht with h | h
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h
    exact leafSource_exact M κ ids p q.lids q.x0 q.y0 (f.plain_good q hq)
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h
    exact childSource_exact M κ ids p q.s q.w (f.mono q hq) (f.holds q hq) (fun r => f.realN r q hq)
      (f.stored_good q hq)

lemma lies_sources (M : ArithModel) {κ : Kind} {n : ℕ} {ids : Fin n → ℕ} {p : ℕ → ℤ} {P : List (Plain κ)}
    {Q : List (Stored κ)} (f : CallFacts M ids p P Q) : ∀ t ∈ sources M κ ids p P Q, Lies ids t.toPart := by
  intro t ht
  rcases List.mem_append.1 ht with h | h
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h
    exact f.plain_lies q hq
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h
    exact f.stored_lies q hq

/-! ## The words that are added at one entry -/

lemma mem_adds {κ : Kind} {n : ℕ} (ids : Fin n → ℕ) (S : List (Source κ)) (i k : ℕ)
    (x : Fin (eliminate_fronts.parts κ) → F × F) :
    x ∈ adds ids S i k ↔ ∃ t ∈ S, ∃ a b : Fin t.n, (b ≤ a ∧ max (t.toPart.pos ids a) (t.toPart.pos ids b) = i
      ∧ min (t.toPart.pos ids a) (t.toPart.pos ids b) = k) ∧
      t.words a b (decide (t.toPart.pos ids a < t.toPart.pos ids b)) = x := by
  unfold adds
  simp only [List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and, Option.ite_none_right_eq_some,
    Option.some.injEq]

lemma adds_append {κ : Kind} {n : ℕ} (ids : Fin n → ℕ) (S T : List (Source κ)) (i k : ℕ) :
    adds ids (S ++ T) i k = adds ids S i k ++ adds ids T i k := by
  unfold adds
  rw [List.flatMap_append]

private lemma length_filterMap_ite {α β : Type} (l : List α) (P : α → Prop) [DecidablePred P] (g : α → β) :
    (l.filterMap fun b => if P b then some (g b) else none).length = (l.map fun b => if P b then 1 else 0).sum := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.map_cons, List.sum_cons]
    by_cases h : P b
    · rw [List.filterMap_cons_some (by rw [if_pos h]), List.length_cons, ih, if_pos h, Nat.add_comm]
    · rw [List.filterMap_cons_none (by rw [if_neg h]), ih, if_neg h, Nat.zero_add]

/-- A part adds at most one pair of words to an entry. -/
private lemma one_each {κ : Kind} {n : ℕ} (ids : Fin n → ℕ) (t : Source κ)
    (inj : Function.Injective (t.toPart.pos ids)) (i k : ℕ) : (adds ids [t] i k).length ≤ 1 := by
  unfold adds
  rw [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_flatMap, ← Fin.sum_univ_def]
  have row : ∀ a : Fin t.n, ((List.finRange t.n).filterMap fun b =>
      if b ≤ a ∧ max (t.toPart.pos ids a) (t.toPart.pos ids b) = i
          ∧ min (t.toPart.pos ids a) (t.toPart.pos ids b) = k then
        some (t.words a b (decide (t.toPart.pos ids a < t.toPart.pos ids b)))
      else none).length = ∑ b : Fin t.n, if b ≤ a ∧ max (t.toPart.pos ids a) (t.toPart.pos ids b) = i
          ∧ min (t.toPart.pos ids a) (t.toPart.pos ids b) = k then 1 else 0 := by
    intro a
    rw [length_filterMap_ite, ← Fin.sum_univ_def]
  rw [Finset.sum_congr rfl fun a _ => row a, ← Fintype.sum_prod_type', ← Finset.card_filter]
  refine Finset.card_le_one.2 fun x hx y hy => ?_
  obtain ⟨-, x1, x2, x3⟩ := Finset.mem_filter.1 hx
  obtain ⟨-, y1, y2, y3⟩ := Finset.mem_filter.1 hy
  have cases : ∀ a b c d : ℕ, max a b = max c d → min a b = min c d → a = c ∧ b = d ∨ a = d ∧ b = c := by
    intro a b c d h1 h2
    omega
  rcases cases _ _ _ _ (x2.trans y2.symm) (x3.trans y3.symm) with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact Prod.ext (inj e1) (inj e2)
  · have a := inj e1
    have b := inj e2
    have h1 : x.1 ≤ x.2 := by rw [a, b]; exact y1
    have e : x.2 = x.1 := le_antisymm x1 h1
    exact Prod.ext (e.symm.trans b) (e.trans a)

lemma length_adds {κ : Kind} {n : ℕ} (ids : Fin n → ℕ) (S : List (Source κ))
    (inj : ∀ t ∈ S, Function.Injective (t.toPart.pos ids)) (i k : ℕ) : (adds ids S i k).length ≤ S.length := by
  induction S with
  | nil => simp [adds]
  | cons t S ih =>
    rw [← List.singleton_append, adds_append, List.length_append, List.length_append, List.length_singleton]
    exact Nat.add_le_add (one_each ids t (inj t List.mem_cons_self) i k)
      (ih fun s hs => inj s (List.mem_cons_of_mem _ hs))

/-! ## The words of a plain leaf -/

private lemma word_val_real (w : Fin (eliminate_fronts.parts .real) → F × F) :
    (eliminate_fronts.word w).val
      = ((w ⟨0, Nat.one_pos⟩).1.val : ℂ) + ((w ⟨0, Nat.one_pos⟩).2.val : ℂ) := rfl

private lemma word_val_complex (w : Fin (eliminate_fronts.parts .complex) → F × F) :
    (eliminate_fronts.word w).val
      = ⟨(w ⟨0, Nat.two_pos⟩).1.val + (w ⟨0, Nat.two_pos⟩).2.val,
          (w ⟨1, Nat.one_lt_two⟩).1.val + (w ⟨1, Nat.one_lt_two⟩).2.val⟩ := by
  apply Complex.ext <;> rfl

/-- The components of `(star)(word w) 2^e` are the signed components of `w`, times `2^e`. -/
private lemma word_parts {κ : Kind} (w v : Fin (eliminate_fronts.parts κ) → F × F) (e : ℤ) (mirrored : Bool)
    (h : (eliminate_fronts.word w).val
      = (if mirrored then star (eliminate_fronts.word v).val else (eliminate_fronts.word v).val) * (2 : ℂ) ^ e) :
    ∀ c, (w c).1.val + (w c).2.val = lower_sign mirrored c * ((v c).1.val + (v c).2.val) * (2 : ℝ) ^ e := by
  obtain ⟨r, er, two⟩ : ∃ r : ℝ, r = (2 : ℝ) ^ e ∧ (2 : ℂ) ^ e = (r : ℂ) :=
    ⟨(2 : ℝ) ^ e, rfl, by rw [Complex.ofReal_zpow, Complex.ofReal_ofNat]⟩
  rw [two] at h
  rw [← er]
  cases κ with
  | real =>
    intro c
    have c0 : c = ⟨0, Nat.one_pos⟩ := by
      have : (c : ℕ) < 1 := c.isLt
      exact Fin.ext (by change (c : ℕ) = 0; omega)
    have s : lower_sign mirrored (c : ℕ) = 1 := by
      rw [c0]; simp [lower_sign]
    rw [s, one_mul, c0]
    rw [word_val_real, word_val_real] at h
    have h' := congrArg Complex.re h
    cases mirrored <;> simpa using h'
  | complex =>
    intro c
    rw [word_val_complex, word_val_complex] at h
    have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    have hc : (c : ℕ) < 2 := c.isLt
    rcases (show (c : ℕ) = 0 ∨ (c : ℕ) = 1 by omega) with e0 | e1
    · have c0 : c = ⟨0, Nat.two_pos⟩ := Fin.ext e0
      have s : lower_sign mirrored (c : ℕ) = 1 := by simp [lower_sign, e0]
      rw [s, one_mul, c0]
      cases mirrored <;> simpa using hr
    · have c1 : c = ⟨1, Nat.one_lt_two⟩ := Fin.ext e1
      have s : lower_sign mirrored (c : ℕ) = if mirrored then -1 else 1 := by simp [lower_sign, e1]
      rw [s, c1]
      cases mirrored <;> simpa using hi

/-- **The words that `add_lower` forms**, if it does not report: finite, at most `2^695`, the low word small on the
grid of this entry, and both 0 in the imaginary part of a diagonal entry. -/
lemma plain_words (M : ArithModel) {κ : Kind} (x0 y0 : Fin (eliminate_fronts.parts κ) → F) (e : ℤ)
    (mirrored diag : Bool)
    (good : ¬ (add_lower M e mirrored diag x0 y0 (fun _ => float64Zero) (fun _ => float64Zero) float64Zero
      float64Zero).bad)
    (x : Fin (eliminate_fronts.parts κ) → F × F)
    (hx : x = fun c => (M.mul_rn (x0 c) (lower_factor e mirrored c), M.mul_rn (y0 c) (lower_factor e mirrored c))) :
    e ≤ 600 ∧ ∀ c, (x c).1.IsFin ∧ (x c).2.IsFin ∧ |(x c).1.val| ≤ 2 ^ (695 : ℤ) ∧
      |(x c).2.val| ≤ u * |(x c).1.val| + 2 ^ (max e 0 - 1074) ∧
      OnGrid (max e 0 - 1074) (x c).1.val ∧ OnGrid (max e 0 - 1074) (x c).2.val ∧
      (diag = true → (c : ℕ) = 1 → x c = (float64Zero, float64Zero)) := by
  have grid : ∀ g : ℤ, OnGrid g float64Zero.val := fun g => ⟨0, by simp [val_float64Zero]⟩
  have con := elimination.kernels.factor.add_lower.contract M e mirrored diag x0 y0 (fun _ => float64Zero)
    (fun _ => float64Zero) float64Zero float64Zero (fun _ _ => grid _) (fun _ _ => grid _)
    (fun _ _ => ⟨isFin_float64Zero, by simp [val_float64Zero]⟩)
  obtain ⟨⟨⟨lo, hi, fins, dg⟩, low, sizes, -⟩, -⟩ := con.imp (fun f => f good) id
  refine ⟨hi, fun c => ?_⟩
  have ok : ∀ c : Fin (eliminate_fronts.parts κ), lower_ok M (x0 c) (y0 c) (M.mul_rn (x0 c) (lower_factor e mirrored c))
      (M.mul_rn (y0 c) (lower_factor e mirrored c)) ((c : ℕ) = 1 ∧ diag = true) := by
    intro c
    by_contra hc
    exact good (Or.inr ⟨c, hc⟩)
  have p : (arith.kernels.residue_product.pow2i e).IsFin ∧
      (arith.kernels.residue_product.pow2i e).val = (2 : ℝ) ^ e :=
    arith.kernels.residue_product.pow2i_val (by omega) (by omega)
  have ff : ∀ c : ℕ, (lower_factor e mirrored c).IsFin ∧
      (lower_factor e mirrored c).val = lower_sign mirrored c * (2 : ℝ) ^ e := by
    intro c
    have r : ¬ (e < -600 ∨ 600 < e) := by omega
    by_cases h : c = 1 ∧ mirrored = true
    · simp only [lower_factor, lower_sign, if_neg r, if_pos h]
      refine ⟨isFin_neg_iff.2 p.1, ?_⟩
      rw [val_neg, p.2, neg_one_mul]
    · simp only [lower_factor, lower_sign, if_neg r, if_neg h, one_mul]
      exact p
  have s1 : ∀ c : ℕ, |lower_sign mirrored c| = 1 := fun c => by
    unfold lower_sign; split_ifs <;> simp
  have fin : ∀ (a : F) (c : ℕ), a.IsFin → |lower_sign mirrored c * a.val * (2 : ℝ) ^ e| ≤ (2 : ℝ) ^ (700 : ℤ) →
      (M.mul_rn a (lower_factor e mirrored c)).IsFin := by
    intro a c fa bound
    refine (mul_rn_isFin_iff M).2 ⟨fa, (ff c).1, ?_⟩
    have b : |a.val * (lower_factor e mirrored c).val| ≤ (2 : ℝ) ^ (700 : ℤ) := by
      rw [(ff c).2]
      refine le_of_eq_of_le (congrArg abs ?_) bound
      ring
    exact (abs_rn_le_of_abs_le M (isFloat64Unbounded_zpow (e := 700) (by norm_num)) b).trans
      (two_zpow_le_omegaMax (by norm_num))
  have big : (10 : ℝ) ^ 200 ≤ 2 ^ (695 : ℤ) := by
    have h : (10 : ℝ) ^ 200 ≤ 2 ^ 680 := by
      calc (10 : ℝ) ^ 200 = (10 ^ 10) ^ 20 := by rw [← pow_mul]
        _ ≤ (2 ^ 34) ^ 20 := pow_le_pow_left₀ (by positivity) (by norm_num) _
        _ = 2 ^ 680 := by rw [← pow_mul]
    refine h.trans (le_trans ?_ (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show (680 : ℤ) ≤ 695 by norm_num)))
    rw [show (680 : ℤ) = ((680 : ℕ) : ℤ) by norm_num, zpow_natCast]
  have zb : ∀ c : Fin (eliminate_fronts.parts κ),
      |lower_sign mirrored c * (x0 c).val * (2 : ℝ) ^ e| ≤ 2 ^ (695 : ℤ) := fun c => (sizes c).1.le.trans big
  have zlob : ∀ c : Fin (eliminate_fronts.parts κ),
      |lower_sign mirrored c * (y0 c).val * (2 : ℝ) ^ e| ≤ (2 : ℝ) ^ (700 : ℤ) := by
    intro c
    refine (low c).1.trans ?_
    have a : u * |lower_sign mirrored c * (x0 c).val * (2 : ℝ) ^ e| ≤ 2 ^ (695 : ℤ) :=
      (mul_le_of_le_one_left (abs_nonneg _) u_lt_one.le).trans (zb c)
    have b : (2 : ℝ) ^ (max e 0 - 1074) ≤ 2 ^ (695 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    refine (add_le_add a b).trans ?_
    have h5 : (2 : ℝ) ^ (5 : ℤ) = 32 := by norm_num
    rw [show (700 : ℤ) = 5 + 695 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) 5 695, h5]
    have : (0 : ℝ) ≤ 2 ^ (695 : ℤ) := by positivity
    generalize (2 : ℝ) ^ (695 : ℤ) = X at this ⊢
    linarith
  have f1 : ∀ c : Fin (eliminate_fronts.parts κ), (M.mul_rn (x0 c) (lower_factor e mirrored c)).IsFin := fun c =>
    fin _ _ (fins c).1 ((zb c).trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have f2 : ∀ c : Fin (eliminate_fronts.parts κ), (M.mul_rn (y0 c) (lower_factor e mirrored c)).IsFin := fun c =>
    fin _ _ (fins c).2 (zlob c)
  -- the values: the word of `x0 + 0` gives the high words, the word of `x0 + y0` the low ones
  have zero : ∀ c : ℕ, M.mul_rn float64Zero (lower_factor e mirrored c) = float64Zero := by
    intro c
    have f : (M.mul_rn float64Zero (lower_factor e mirrored c)).IsFin :=
      (mul_rn_isFin_iff M).2 ⟨isFin_float64Zero, (ff c).1, by
        rw [val_float64Zero, zero_mul, rn_zero, abs_zero]; exact omegaMax_nonneg⟩
    refine eq_of_isFin_val f isFin_float64Zero ?_
    rw [mul_rn_val M f, val_float64Zero, zero_mul, rn_zero]
  have good0 : ¬ (add_lower M e mirrored diag x0 (fun _ => float64Zero) (fun _ => float64Zero) (fun _ => float64Zero)
      float64Zero float64Zero).bad := by
    rintro (r | ⟨c, hc⟩)
    · exact good (Or.inl r)
    apply hc
    obtain ⟨t1, t2, -, -, t5⟩ := ok c
    refine ⟨t1, t2, fun h => h.1 rfl, ?_, t5⟩
    have fm : (M.mul_ru (x0 c).abs (arith.kernels.residue_product.pow2i (-53))).IsFin ∧
        0 ≤ (M.mul_ru (x0 c).abs (arith.kernels.residue_product.pow2i (-53))).val := by
      have q : (arith.kernels.residue_product.pow2i (-53)).IsFin ∧
          (arith.kernels.residue_product.pow2i (-53)).val = (2 : ℝ) ^ (-53 : ℤ) :=
        arith.kernels.residue_product.pow2i_val (by norm_num) (by norm_num)
      have xa : (x0 c).abs.IsFin := isFin_abs_iff.2 (fins c).1
      have prod : 0 ≤ (x0 c).abs.val * (arith.kernels.residue_product.pow2i (-53)).val := by
        rw [val_abs, q.2]; positivity
      have small : M.ru ((x0 c).abs.val * (arith.kernels.residue_product.pow2i (-53)).val) ≤ omegaMax := by
        have xv : |(x0 c).val| ≤ omegaMax := by
          obtain ⟨v, hv, ev⟩ := exists_finite_of_isFin (fins c).1
          rw [ev]; exact hv.2
        refine ru_le_of_le M isFloat64Unbounded_omegaMax ?_
        rw [val_abs, q.2]
        exact (mul_le_of_le_one_right (abs_nonneg _) (by norm_num)).trans xv
      have e' : M.mul_ru (x0 c).abs (arith.kernels.residue_product.pow2i (-53))
          = roundRUVal M.ru M.ru_mem ((x0 c).abs.val * (arith.kernels.residue_product.pow2i (-53)).val) := by
        obtain ⟨a, ha, ea⟩ := exists_finite_of_isFin xa
        obtain ⟨b, hb, eb⟩ := exists_finite_of_isFin q.1
        rw [ea, eb, M.mul_ru_eq]; rfl
      have r0 : 0 ≤ M.ru ((x0 c).abs.val * (arith.kernels.residue_product.pow2i (-53)).val) := ru_nonneg M prod
      rw [e']
      unfold roundRUVal
      rw [dif_pos (by rw [abs_of_nonneg r0]; exact small)]
      exact ⟨trivial, r0⟩
    obtain ⟨v, hv, ev⟩ := exists_finite_of_isFin fm.1
    have v0 : 0 ≤ v := by
      have h := fm.2
      rw [ev] at h
      exact h
    change Float64Val.le float64Zero.abs _
    rw [ev]
    change |(0 : ℝ)| ≤ v
    rw [abs_zero]
    exact v0
  have w1 := word_parts _ _ e mirrored (elimination.front_represents.leaf_word M x0 (fun _ => float64Zero)
    (fun _ => float64Zero) (fun _ => float64Zero) e mirrored diag float64Zero float64Zero good0) c
  have w2 := word_parts _ _ e mirrored (elimination.front_represents.leaf_word M x0 y0 (fun _ => float64Zero)
    (fun _ => float64Zero) e mirrored diag float64Zero float64Zero good) c
  dsimp only at w1 w2
  rw [zero, val_float64Zero, add_zero, add_zero] at w1
  have v2 : (M.mul_rn (y0 c) (lower_factor e mirrored c)).val
      = lower_sign mirrored c * (y0 c).val * (2 : ℝ) ^ e := by
    rw [w1] at w2
    linear_combination w2
  subst hx
  dsimp only
  refine ⟨f1 c, f2 c, ?_, ?_, ?_, ?_, fun d c1 => ?_⟩
  · rw [w1]; exact zb c
  · rw [w1, v2]; exact (low c).1
  · rw [w1]; exact (low c).2.1
  · rw [v2]; exact (low c).2.2
  · obtain ⟨z1, z2⟩ := dg d c c1
    rw [z1, z2, zero]

/-! ## The words of a stored form -/

private lemma stored_words (M : ArithModel) {κ : Kind} {n : ℕ} (ids : Fin n → ℕ) (p : ℕ → ℤ) (q : Stored κ)
    (a b : Fin q.s.m) (mirrored : Bool)
    (good : ¬ (unpack_rows M (q.s.form.e a - p (place ids (q.s.form.ids a)) - 92
      + (q.s.form.e b - p (place ids (q.s.form.ids b)))) true false (q.w a b) (fun _ => float64Zero)
      (fun _ => float64Zero) float64Zero).bad)
    (c : Fin (eliminate_fronts.parts κ)) :
    let x := storedWords M κ ids p q.s q.w a b mirrored c
    x.1.IsFin ∧ x.2.IsFin ∧ |x.1.val| ≤ 2 ^ (695 : ℤ) ∧ |x.2.val| ≤ u * |x.1.val| ∧
      (word_int 3 (q.w a b c) = 0 → x = (float64Zero, float64Zero)) := by
  intro x
  have con := (elimination.kernels.factor.unpack_rows.contract M (q.s.form.e a - p (place ids (q.s.form.ids a)) - 92
    + (q.s.form.e b - p (place ids (q.s.form.ids b)))) true false (q.w a b) (fun _ => float64Zero)
    (fun _ => float64Zero) float64Zero (by simp)).2.1 good
  obtain ⟨f1, f2, v, s, l, t⟩ := (con.1 rfl c).1 rfl
  refine ⟨f1, f2, t, l, fun z => ?_⟩
  have v0 : x.1.val = 0 := v.trans (by simp only [z, Int.cast_zero, rn_zero, zero_mul])
  have s0 : x.1.val + x.2.val = 0 := s.trans (by simp only [z, Int.cast_zero, zero_mul])
  refine Prod.ext (eq_of_isFin_val f1 isFin_float64Zero (by rw [val_float64Zero]; exact v0))
    (eq_of_isFin_val f2 isFin_float64Zero ?_)
  change x.2.val = float64Zero.val
  rw [val_float64Zero]
  linear_combination s0 - v0

/-! ## The words of all parts at one entry -/

/-- What holds of every added pair `x` at the entry `(i, k)`. -/
def Fine {κ : Kind} (x : Fin (eliminate_fronts.parts κ) → F × F) : Prop :=
  ∀ c, (x c).1.IsFin ∧ (x c).2.IsFin ∧ |(x c).1.val| ≤ 2 ^ (695 : ℤ)

section

variable (M : ArithModel) {κ : Kind} {n : ℕ} {ids : Fin n → ℕ} {p : ℕ → ℤ} {P : List (Plain κ)}
  {Q : List (Stored κ)} (f : CallFacts M ids p P Q)

include f

/-- A pair of a plain leaf at `(i, k)`: the scale is `2^(-p i - p k)`, for every plain leaf. -/
private lemma plain_at (i k : ℕ) (x : Fin (eliminate_fronts.parts κ) → F × F)
    (hx : x ∈ adds ids (P.map (plainSource M κ ids p)) i k) :
    Fine x ∧ -p i - p k ≤ 600 ∧ (∀ c, |(x c).2.val| ≤ u * |(x c).1.val| + 2 ^ (max (-p i - p k) 0 - 1074) ∧
      OnGrid (max (-p i - p k) 0 - 1074) (x c).1.val ∧ OnGrid (max (-p i - p k) 0 - 1074) (x c).2.val) ∧
      (i = k → ∀ c : Fin (eliminate_fronts.parts κ), (c : ℕ) ≠ 0 → x c = (float64Zero, float64Zero)) := by
  obtain ⟨t, ht, a, b, ⟨ba, mx, mn⟩, rfl⟩ := (mem_adds _ _ _ _ _).1 hx
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ht
  have inj := (pos_good f.sorted (f.plain_lies q hq)).1
  set Pa := (plainSource M κ ids p q).toPart.pos ids a with hPa
  set Pb := (plainSource M κ ids p q).toPart.pos ids b with hPb
  have ea : place ids (q.lids a) = Pa := rfl
  have eb : place ids (q.lids b) = Pb := rfl
  have scale : -p Pa - p Pb = -p i - p k := by
    rcases le_total Pa Pb with h | h
    · rw [max_eq_right h] at mx
      rw [min_eq_left h] at mn
      rw [mx, mn]; ring
    · rw [max_eq_left h] at mx
      rw [min_eq_right h] at mn
      rw [mx, mn]
  have good := f.plain_good q hq a b ba
  rw [ea, eb] at good
  obtain ⟨le600, w⟩ := plain_words M (q.x0 a b) (q.y0 a b) (-p Pa - p Pb) (decide (Pa < Pb)) (decide (a = b)) good
    ((plainSource M κ ids p q).words a b (decide (Pa < Pb))) rfl
  rw [scale] at le600 w
  refine ⟨fun c => ⟨(w c).1, (w c).2.1, (w c).2.2.1⟩, le600,
    fun c => ⟨(w c).2.2.2.1, (w c).2.2.2.2.1, (w c).2.2.2.2.2.1⟩, fun ik c c0 => ?_⟩
  have same : Pa = Pb := by
    rcases le_total Pa Pb with h | h
    · rw [max_eq_right h] at mx
      rw [min_eq_left h] at mn
      omega
    · rw [max_eq_left h] at mx
      rw [min_eq_right h] at mn
      omega
  have ab : a = b := inj same
  have c1 : (c : ℕ) = 1 := by
    have h : (c : ℕ) < eliminate_fronts.parts κ := c.isLt
    have : eliminate_fronts.parts κ ≤ 2 := by cases κ <;> decide
    omega
  exact (w c).2.2.2.2.2.2 (decide_eq_true ab) c1

/-- A pair of a stored form at `(i, k)`. -/
private lemma stored_at (i k : ℕ) (x : Fin (eliminate_fronts.parts κ) → F × F)
    (hx : x ∈ adds ids (Q.map (storedSource M κ ids p)) i k) :
    Fine x ∧ (∀ c, |(x c).2.val| ≤ u * |(x c).1.val|) ∧
      (i = k → ∀ c : Fin (eliminate_fronts.parts κ), (c : ℕ) ≠ 0 → x c = (float64Zero, float64Zero)) := by
  obtain ⟨t, ht, a, b, ⟨ba, mx, mn⟩, rfl⟩ := (mem_adds _ _ _ _ _).1 hx
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ht
  have inj := (pos_good (t := childPart q.s) f.sorted (f.stored_lies q hq)).1
  have w := stored_words M ids p q a b (decide ((storedSource M κ ids p q).toPart.pos ids a
    < (storedSource M κ ids p q).toPart.pos ids b)) (f.stored_good q hq a b ba)
  refine ⟨fun c => ⟨(w c).1, (w c).2.1, (w c).2.2.1⟩, fun c => (w c).2.2.2.1, fun ik c c0 => ?_⟩
  have same : (childPart q.s).pos ids a = (childPart q.s).pos ids b := by
    change max ((childPart q.s).pos ids a) ((childPart q.s).pos ids b) = i at mx
    change min ((childPart q.s).pos ids a) ((childPart q.s).pos ids b) = k at mn
    rcases le_total ((childPart q.s).pos ids a) ((childPart q.s).pos ids b) with h | h
    · rw [max_eq_right h] at mx
      rw [min_eq_left h] at mn
      omega
    · rw [max_eq_left h] at mx
      rw [min_eq_right h] at mn
      omega
  have ab : a = b := inj same
  refine (w c).2.2.2.2 ?_
  rw [f.holds q hq a b ba c, if_neg c0, ab]
  exact f.diagN q hq b

lemma fine_adds (i k : ℕ) : ∀ x ∈ adds ids (sources M κ ids p P Q) i k, Fine x := by
  intro x hx
  rw [sources, adds_append, List.mem_append] at hx
  rcases hx with h | h
  · exact (plain_at M f i k x h).1
  · exact (stored_at M f i k x h).1

lemma real_diag_adds (i : ℕ) : ∀ x ∈ adds ids (sources M κ ids p P Q) i i,
    ∀ c : Fin (eliminate_fronts.parts κ), (c : ℕ) ≠ 0 → x c = (float64Zero, float64Zero) := by
  intro x hx
  rw [sources, adds_append, List.mem_append] at hx
  rcases hx with h | h
  · exact (plain_at M f i i x h).2.2.2 rfl
  · exact (stored_at M f i i x h).2.2 rfl

/-- **The low words**: a stored pair is small by itself; up to a plain pair all pairs are plain and on one grid. -/
lemma low_adds (i k : ℕ) (pre : List (Fin (eliminate_fronts.parts κ) → F × F))
    (x : Fin (eliminate_fronts.parts κ) → F × F) (post : List (Fin (eliminate_fronts.parts κ) → F × F))
    (e : adds ids (sources M κ ids p P Q) i k = pre ++ x :: post) : LowWords pre x := by
  rw [sources, adds_append] at e
  have fromQ : x ∈ adds ids (Q.map (storedSource M κ ids p)) i k → LowWords pre x := fun h =>
    Or.inl fun c => ((stored_at M f i k x h).2.1 c).trans (le_add_of_nonneg_right (by positivity))
  rcases List.append_eq_append_iff.1 e with ⟨a', -, hb⟩ | ⟨c', ha, hb⟩
  · exact fromQ (by rw [hb]; exact List.mem_append_right _ List.mem_cons_self)
  cases c' with
  | nil =>
    rw [List.nil_append] at hb
    exact fromQ (by rw [← hb]; exact List.mem_cons_self)
  | cons y c' =>
    rw [List.cons_append, List.cons.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    have inA : ∀ z ∈ pre ++ [x], z ∈ adds ids (P.map (plainSource M κ ids p)) i k := by
      intro z hz
      rw [ha]
      rcases List.mem_append.1 hz with h | h
      · exact List.mem_append_left _ h
      · rw [List.mem_singleton.1 h]
        exact List.mem_append_right _ List.mem_cons_self
    have at_x := plain_at M f i k x (inA x (by simp))
    refine Or.inr ⟨max (-p i - p k) 0 - 1074, by omega, by have := at_x.2.1; omega, fun z hz c => ?_⟩
    have h := (plain_at M f i k z (inA z hz)).2.2.1 c
    exact ⟨h.2.1, h.2.2, h.1⟩

end

end elimination.gap_gather
