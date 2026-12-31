import Audit.Common.GapGatherWords

/-!
# `Supplied` for the gathered data of a front

`eliminate_fronts.contract` assumes, for a dense front and a front without pivots, two things of one and the same data:
that the gathered words are the sum of the parts (`represents`) and the facts `Supplied` on them. Here both are derived
together (`supplied`) for the data of the model of `Audit/Common/FrontRepresentsWords.lean`: the plain leaves as
`add_lower` adds them (`leafSource`), then the stored forms as `unpack_rows` adds them (`childSource`), in this order
(the order of the program; the facts on the low words need that no stored form comes before a plain leaf).

**The row maxima** (`RowMax`), a model written by hand: the number `a_i` is what the steps
`top = lower_top mirrored m seen (row_sum h x)` of `add_lower` (and `raised`, of `unpack_rows`) give, from 0, for the
additions of row `i`, in some order; `(h, x)` of each step are the target before the addition and the added words. The
kernels keep a maximum per block and raise the row once, which gives the same number. No Lean statement compares this
model with the program. `add_lower` compares a mirrored entry with a number `seen` that it reads from the row without
a lock; the card assumption `seen <= (1 + 2^-20) m` of `add_lower.contract` is `Reads` here. `rowMax_exists` shows
that such numbers exist. (`max_neg` of the program is a limit on negative pivots; it has no part in this.)

**What stays assumed** (`CallFacts`): no kernel reports (`plain_good`, `stored_good`; the program reads the fault word,
`Assumptions.md`, section 8, N27 (e)); the unknowns of each part lie in the front; the stored words are those of the form; a stored form
has a real diagonal and losses `>= 0` or `+inf`; at most `2^21` parts, of them at most `2^20` stored forms (no line of
the program tests this, `LIMITS.md`, row 24).

Derived, not assumed: the number of added words per entry, their sizes and low words, the common grid, the imaginary
words 0 on the diagonal, that a loss lies at most 304 units below the front or the kernel reports, and all facts on
`a_i`.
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

/-! ## The partial sums -/

/-- The partial sums are finite and bounded (from `extend_add.contract`; the same induction as in
`eliminate_fronts.assemble.contract`, without the error). -/
lemma partial_sums (M : ArithModel) {κ : ℕ} (adds : List (Fin κ → F × F)) (len : adds.length ≤ 2 ^ 21)
    (words : ∀ x ∈ adds, ∀ c, (x c).1.IsFin ∧ (x c).2.IsFin ∧ |(x c).1.val| ≤ 2 ^ (695 : ℤ))
    (low : ∀ pre x post, adds = pre ++ x :: post → LowWords pre x) :
    ∀ c, (entry_sum M adds c).1.IsFin ∧ (entry_sum M adds c).2.IsFin ∧
      |(entry_sum M adds c).2.val| ≤ u * |(entry_sum M adds c).1.val| ∧
      |(entry_sum M adds c).1.val| ≤ adds.length * 2 ^ (697 : ℤ) ∧
      (∀ g : ℤ, -1074 ≤ g → (∀ y ∈ adds, OnGrid g (y c).1.val ∧ OnGrid g (y c).2.val ∧
          |(y c).2.val| ≤ u * |(y c).1.val| + 2 ^ g) →
        OnGrid g (entry_sum M adds c).1.val ∧ OnGrid g (entry_sum M adds c).2.val) := by
  induction adds using List.reverseRecOn with
  | nil =>
    refine fun c => ⟨trivial, trivial, ?_, ?_, fun g _ _ => ?_⟩
    · simp [entry_sum, val_float64Zero]
    · simp [entry_sum, val_float64Zero]
    · have z : OnGrid g float64Zero.val := ⟨0, by simp [val_float64Zero]⟩
      exact ⟨z, z⟩
  | append_singleton pre x ih =>
    have lenp : pre.length ≤ 2 ^ 21 := le_trans (by simp) len
    have h1 := ih lenp (fun y hy => words y (List.mem_append_left _ hy))
      (fun q y r e => low q y (r ++ [x]) (by rw [e]; simp))
    intro c
    have new : entry_sum M (pre ++ [x]) c =
        extend_add M (entry_sum M pre c).1 (entry_sum M pre c).2 (x c).1 (x c).2 := by
      simp [entry_sum, add_step, List.foldl_append]
    obtain ⟨hf, lf, lowp, big, gridp⟩ := h1 c
    obtain ⟨xf, yf, xb⟩ := words x (by simp) c
    obtain ⟨k, k1, k0, gh, gl, gx, gy, ylow⟩ : ∃ k : ℤ, -1074 ≤ k ∧ k ≤ 0 ∧ OnGrid k (entry_sum M pre c).1.val ∧
        OnGrid k (entry_sum M pre c).2.val ∧ OnGrid k (x c).1.val ∧ OnGrid k (x c).2.val ∧
        |(x c).2.val| ≤ u * |(x c).1.val| + 2 ^ k := by
      rcases low pre x [] rfl with fine | ⟨g, g1, g0, all⟩
      · exact ⟨-1074, le_rfl, by norm_num, onGrid_etaMin hf, onGrid_etaMin lf, onGrid_etaMin xf,
          onGrid_etaMin yf, fine c⟩
      · obtain ⟨p1, p2⟩ := gridp g g1 fun y hy => all y (List.mem_append_left _ hy) c
        obtain ⟨x1, x2, x3⟩ := all x (by simp) c
        exact ⟨g, g1, g0, p1, p2, x1, x2, x3⟩
    have pair : extend_add M (entry_sum M pre c).1 (entry_sum M pre c).2 (x c).1 (x c).2 =
        ((entry_sum M (pre ++ [x]) c).1, (entry_sum M (pre ++ [x]) c).2) := by rw [new]
    obtain ⟨c1, c2, c3, c4, -, -⟩ := elimination.kernels.factor.extend_add.contract M pair k1
      (fun _ => gh) (fun _ => gl) (fun _ => gx) (fun _ => gy) (fun _ _ => lowp) (fun _ _ => ylow)
    have p695 : (pre.length : ℝ) * 2 ^ (697 : ℤ) ≤ 2 ^ (1000 : ℤ) := by
      have h : (pre.length : ℝ) ≤ (2 : ℝ) ^ (21 : ℤ) := by exact_mod_cast lenp
      refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have fin := c2 hf lf xf yf (big.trans p695) (xb.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
    have err := c3 fin
    have low' := (c4 fin).1
    refine ⟨(c1 fin).2.2.2.2, fin, low', ?_, ?_⟩
    · set h := (entry_sum M pre c).1.val with hh
      set l := (entry_sum M pre c).2.val with hl
      set h' := (entry_sum M (pre ++ [x]) c).1.val with hh'
      set l' := (entry_sum M (pre ++ [x]) c).2.val with hl'
      have B : (0 : ℝ) ≤ 2 ^ (695 : ℤ) := by positivity
      have e697 : (2 : ℝ) ^ (697 : ℤ) = 4 * 2 ^ (695 : ℤ) := by
        rw [show (697 : ℤ) = 2 + 695 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
      have g : (2 : ℝ) ^ k ≤ u * 2 ^ (695 : ℤ) := by
        have e : u * (2 : ℝ) ^ (695 : ℤ) = 2 ^ (642 : ℤ) := by
          unfold u; rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
        rw [e]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
      set X : ℝ := 2 ^ (695 : ℤ) with hX
      have yg : |(x c).2.val| ≤ u * |(x c).1.val| + 2 ^ k := ylow
      set k : ℝ := (pre.length : ℝ) with hk
      have k0 : 0 ≤ k := Nat.cast_nonneg _
      have kb : k ≤ 2 ^ 21 := by rw [hk]; exact_mod_cast lenp
      have hb : |h| ≤ k * (4 * X) := by rw [← e697]; exact big
      have xb' : |(x c).1.val| ≤ X := xb
      have lb : |l| ≤ u * (k * (4 * X)) := lowp.trans (mul_le_mul_of_nonneg_left hb u_nonneg)
      have yb : |(x c).2.val| ≤ u * X + u * X :=
        yg.trans (add_le_add (mul_le_mul_of_nonneg_left xb' u_nonneg) g)
      have s : |h + l + (x c).1.val + (x c).2.val| ≤ k * (4 * X) + u * (k * (4 * X)) + X + (u * X + u * X) := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ xb')) yb)
        exact (abs_add_le _ _).trans (add_le_add hb lb)
      have u4 : 3 * u ^ 2 * (1 + 4 * u) ≤ u := by unfold u; norm_num
      have err' : |h' + l' - (h + l + (x c).1.val + (x c).2.val)| ≤ u * (k * (4 * X) + X) :=
        err.trans (mul_le_mul u4 (add_le_add hb xb') (by positivity) u_nonneg)
      have s' : |h' + l'| ≤ (k * (4 * X) + u * (k * (4 * X)) + X + (u * X + u * X)) + u * (k * (4 * X) + X) := by
        have := abs_add_le (h' + l' - (h + l + (x c).1.val + (x c).2.val)) (h + l + (x c).1.val + (x c).2.val)
        rw [sub_add_cancel] at this
        linarith
      have h'l : (1 - u) * |h'| ≤ |h' + l'| := by
        have h1 := abs_sub_abs_le_abs_add h' l'
        linarith
      have key : (k * (4 * X) + u * (k * (4 * X)) + X + (u * X + u * X)) + u * (k * (4 * X) + X)
          ≤ (1 - u) * ((k + 1) * (4 * X)) := by
        have coef : 12 * u * k + 7 * u ≤ 3 := by
          have h1 := mul_le_mul_of_nonneg_left kb (show (0 : ℝ) ≤ 12 * u from mul_nonneg (by norm_num) u_nonneg)
          have h2 : 12 * u * 2 ^ 21 + 7 * u ≤ 3 := by unfold u; norm_num
          linarith
        have h3 := mul_le_mul_of_nonneg_right coef B
        have e : (1 - u) * ((k + 1) * (4 * X)) = k * (4 * X) + u * (k * (4 * X)) + X + (u * X + u * X)
            + u * (k * (4 * X) + X) + (3 * X - (12 * u * k + 7 * u) * X) := by ring
        rw [e]
        exact le_add_of_nonneg_right (sub_nonneg.2 h3)
      have final : |h'| ≤ (k + 1) * (4 * X) := by
        have u1 : (0 : ℝ) < 1 - u := by linarith [u_lt_one]
        exact le_of_mul_le_mul_left (h'l.trans (s'.trans key)) u1
      rw [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one, e697]
      exact final
    · intro g g1 all
      obtain ⟨p1, p2⟩ := gridp g g1 fun y hy => all y (List.mem_append_left _ hy)
      obtain ⟨x1, x2, x3⟩ := all x (by simp)
      obtain ⟨-, -, -, d4, -, -⟩ := elimination.kernels.factor.extend_add.contract M pair g1
        (fun _ => p1) (fun _ => p2) (fun _ => x1) (fun _ => x2) (fun _ _ => lowp) (fun _ _ => x3)
      exact ⟨(d4 fin).2.1, (d4 fin).2.2⟩

/-! ## The row maxima -/

/-- One addition, as the row maximum sees it: the target before it (high words), the added high words, whether the
entry is mirrored, and the number that line 366 reads. -/
structure Event (κ : Kind) where
  h : Fin (eliminate_fronts.parts κ) → F
  x : Fin (eliminate_fronts.parts κ) → F
  mirrored : Bool
  seen : F

/-- The step of the maximum (`add_lower`, lines 364-371; `unpack_rows` with `mirrored = false`). -/
noncomputable def step (M : ArithModel) {κ : Kind} (m : F) (e : Event κ) : F :=
  lower_top e.mirrored m e.seen (row_sum M e.h e.x)

/-- The step is the `top` of `add_lower`. -/
theorem step_add_lower (M : ArithModel) {κ : Kind} (e : ℤ) (mirrored diag : Bool)
    (x0 y0 h l : Fin (eliminate_fronts.parts κ) → F) (m seen : F) :
    (add_lower M e mirrored diag x0 y0 h l m seen).top
      = step M m ⟨h, fun c => M.mul_rn (x0 c) (lower_factor e mirrored c), mirrored, seen⟩ := rfl

/-- The step is the `top` of `unpack_rows` that adds a stored form. -/
theorem step_unpack_rows (M : ArithModel) {κ : Kind} {n : ℕ} (ids : Fin n → ℕ) (p : ℕ → ℤ)
    (s : eliminate_fronts.Left) (w : Fin s.m → Fin s.m → Fin (eliminate_fronts.parts κ) → ℕ → BitVec 32)
    (a b : Fin s.m) (mirrored : Bool) (h l : Fin (eliminate_fronts.parts κ) → F) (m seen : F) :
    (unpack_rows M (s.form.e a - p (place ids (s.form.ids a)) - 92 + (s.form.e b - p (place ids (s.form.ids b))))
      true true (w a b) h l m).top
      = step M m ⟨h, fun c => (storedWords M κ ids p s w a b mirrored c).1, false, seen⟩ := rfl

/-- The numbers that are read without a lock are not above the maximum by more than the card assumption allows. -/
def Reads (M : ArithModel) {κ : Kind} : F → List (Event κ) → Prop
  | _, [] => True
  | m, e :: es => (e.mirrored = true → m.IsFin → e.seen.IsFin ∧ e.seen.val ≤ (1 + (2 : ℝ) ^ (-20 : ℤ)) * m.val)
      ∧ Reads M (step M m e) es

/-- `e` is the addition of `x` after `pre`. -/
def Is (M : ArithModel) {κ : Kind} (e : Event κ) (pre : List (Fin (eliminate_fronts.parts κ) → F × F))
    (x : Fin (eliminate_fronts.parts κ) → F × F) : Prop :=
  e.h = (fun c => (entry_sum M pre c).1) ∧ e.x = fun c => (x c).1

/-- `a_i` is the maximum over the additions of row `i`. -/
def RowMax (M : ArithModel) {κ : Kind} (adds : ℕ → ℕ → List (Fin (eliminate_fronts.parts κ) → F × F))
    (amax : ℕ → F) : Prop :=
  ∀ i, ∃ es : List (Event κ),
    (∀ e ∈ es, ∃ j ≤ i, ∃ pre x post, adds i j = pre ++ x :: post ∧ Is M e pre x) ∧
    (∀ j ≤ i, ∀ pre x post, adds i j = pre ++ x :: post → ∃ e ∈ es, Is M e pre x) ∧
    Reads M float64Zero es ∧ amax i = es.foldl (step M) float64Zero

private def splits {α : Type} (l : List α) : List (List α × α) :=
  (List.finRange l.length).map fun t : Fin l.length => (l.take t.val, l[t.val]'t.isLt)

private lemma mem_splits {α : Type} (l : List α) (pre : List α) (x : α) :
    (pre, x) ∈ splits l ↔ ∃ post, l = pre ++ x :: post := by
  unfold splits
  simp only [List.mem_map, List.mem_finRange, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨t, rfl, rfl⟩
    refine ⟨l.drop (t + 1), ?_⟩
    change l = l.take t ++ l[(t : ℕ)] :: l.drop (t + 1)
    rw [← List.drop_eq_getElem_cons t.isLt, List.take_append_drop]
  · rintro ⟨post, rfl⟩
    refine ⟨⟨pre.length, by simp⟩, by simp, by simp⟩

/-- Such numbers exist. -/
theorem rowMax_exists (M : ArithModel) {κ : Kind}
    (adds : ℕ → ℕ → List (Fin (eliminate_fronts.parts κ) → F × F)) : ∃ amax, RowMax M adds amax := by
  set ev : ℕ → List (Event κ) := fun i => (List.range (i + 1)).flatMap fun j => (splits (adds i j)).map fun s =>
    ⟨fun c => (entry_sum M s.1 c).1, fun c => (s.2 c).1, false, float64Zero⟩ with hev
  refine ⟨fun i => (ev i).foldl (step M) float64Zero, fun i => ⟨ev i, fun e he => ?_, fun j ji pre x post h => ?_,
    ?_, rfl⟩⟩
  · obtain ⟨j, hj, h⟩ := List.mem_flatMap.1 he
    obtain ⟨⟨pre, x⟩, hs, rfl⟩ := List.mem_map.1 h
    obtain ⟨post, e⟩ := (mem_splits _ _ _).1 hs
    exact ⟨j, by have := List.mem_range.1 hj; omega, pre, x, post, e, rfl, rfl⟩
  · refine ⟨⟨fun c => (entry_sum M pre c).1, fun c => (x c).1, false, float64Zero⟩, ?_, rfl, rfl⟩
    exact List.mem_flatMap.2 ⟨j, List.mem_range.2 (by omega),
      List.mem_map.2 ⟨(pre, x), (mem_splits _ _ _).2 ⟨post, h⟩, rfl⟩⟩
  · have plain : ∀ es : List (Event κ), (∀ e ∈ es, e.mirrored = false) → ∀ m, Reads M m es := by
      intro es
      induction es with
      | nil => exact fun _ _ => trivial
      | cons e es ih =>
        intro h m
        exact ⟨fun t => by rw [h e List.mem_cons_self] at t; exact absurd t (by simp),
          ih (fun e' he => h e' (List.mem_cons_of_mem _ he)) _⟩
    refine plain _ (fun e he => ?_) _
    obtain ⟨j, -, h⟩ := List.mem_flatMap.1 he
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 h
    rfl

/-- A rounded-up sum of two numbers `>= 0` whose sum is at most `2^E`. -/
private lemma add_fin (M : ArithModel) {a b : F} (ha : a.IsFin ∧ 0 ≤ a.val) (hb : b.IsFin ∧ 0 ≤ b.val) {E : ℤ}
    (E0 : -1074 ≤ E) (E1 : E ≤ 1023) (le : a.val + b.val ≤ (2 : ℝ) ^ E) :
    (M.add_ru a b).IsFin ∧ 0 ≤ (M.add_ru a b).val ∧ (M.add_ru a b).val ≤ (2 : ℝ) ^ E := by
  have s0 : 0 ≤ a.val + b.val := add_nonneg ha.2 hb.2
  have r0 : 0 ≤ M.ru (a.val + b.val) := ru_nonneg M s0
  have r1 : M.ru (a.val + b.val) ≤ (2 : ℝ) ^ E := ru_le_of_le M (isFloat64Unbounded_zpow E0) le
  have q : |M.ru (a.val + b.val)| ≤ omegaMax := by
    rw [abs_of_nonneg r0]; exact r1.trans (two_zpow_le_omegaMax E1)
  rw [add_ru_finite M ha.1 hb.1]
  unfold roundRUVal
  rw [dif_pos q]
  exact ⟨trivial, r0, r1⟩

private lemma row_sum_bound (M : ArithModel) {κ : Kind} (h x : Fin (eliminate_fronts.parts κ) → F)
    (hh : ∀ c, (h c).IsFin ∧ |(h c).val| ≤ 2 ^ (718 : ℤ)) (hx : ∀ c, (x c).IsFin ∧ |(x c).val| ≤ 2 ^ (695 : ℤ)) :
    (row_sum M h x).IsFin ∧ 0 ≤ (row_sum M h x).val ∧ (row_sum M h x).val ≤ 2 ^ (720 : ℤ) := by
  have two : ∀ E : ℤ, (2 : ℝ) ^ E + 2 ^ E = 2 ^ (E + 1) := fun E => by
    rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
  have each : ∀ c, (M.add_ru (h c).abs (x c).abs).IsFin ∧ 0 ≤ (M.add_ru (h c).abs (x c).abs).val ∧
      (M.add_ru (h c).abs (x c).abs).val ≤ 2 ^ (719 : ℤ) := by
    intro c
    refine add_fin M ⟨isFin_abs_iff.2 (hh c).1, by rw [val_abs]; exact abs_nonneg _⟩
      ⟨isFin_abs_iff.2 (hx c).1, by rw [val_abs]; exact abs_nonneg _⟩ (by norm_num) (by norm_num) ?_
    rw [val_abs, val_abs, show (719 : ℤ) = 718 + 1 by norm_num, ← two]
    exact add_le_add (hh c).2 ((hx c).2.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have z : float64Zero.IsFin ∧ 0 ≤ float64Zero.val := ⟨isFin_float64Zero, val_float64Zero.symm.le⟩
  have first : ∀ a : F, a.IsFin ∧ 0 ≤ a.val ∧ a.val ≤ 2 ^ (719 : ℤ) →
      (M.add_ru float64Zero a).IsFin ∧ 0 ≤ (M.add_ru float64Zero a).val ∧
        (M.add_ru float64Zero a).val ≤ 2 ^ (719 : ℤ) := fun a ha =>
    add_fin M z ⟨ha.1, ha.2.1⟩ (by norm_num) (by norm_num) (by rw [val_float64Zero, zero_add]; exact ha.2.2)
  cases κ with
  | real =>
    have r : row_sum M h x = M.add_ru float64Zero
        (M.add_ru (h ⟨0, Nat.one_pos⟩).abs (x ⟨0, Nat.one_pos⟩).abs) := rfl
    rw [r]
    have a := first _ (each ⟨0, Nat.one_pos⟩)
    exact ⟨a.1, a.2.1, a.2.2.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))⟩
  | complex =>
    have r : row_sum M h x = M.add_ru (M.add_ru float64Zero
        (M.add_ru (h ⟨0, Nat.two_pos⟩).abs (x ⟨0, Nat.two_pos⟩).abs))
        (M.add_ru (h ⟨1, Nat.one_lt_two⟩).abs (x ⟨1, Nat.one_lt_two⟩).abs) := rfl
    rw [r]
    have a := first _ (each ⟨0, Nat.two_pos⟩)
    have b := each ⟨1, Nat.one_lt_two⟩
    refine add_fin M ⟨a.1, a.2.1⟩ ⟨b.1, b.2.1⟩ (by norm_num) (by norm_num) ?_
    rw [show (720 : ℤ) = 719 + 1 by norm_num, ← two]
    exact add_le_add a.2.2 b.2.2

private lemma raised_fin {m v : F} (hm : m.IsFin) (hv : v.IsFin) :
    (raised m v).IsFin ∧ (raised m v).val = max m.val v.val := by
  obtain ⟨a, ha, rfl⟩ := exists_finite_of_isFin hm
  obtain ⟨b, hb, rfl⟩ := exists_finite_of_isFin hv
  unfold raised
  split_ifs with c
  · have c' : a < b := c
    exact ⟨trivial, (max_eq_right c'.le).symm⟩
  · have c' : ¬ a < b := c
    exact ⟨trivial, (max_eq_left (not_lt.1 c')).symm⟩

private lemma step_fin (M : ArithModel) {κ : Kind} (m : F) (e : Event κ) (hm : m.IsFin ∧ 0 ≤ m.val)
    (v : (row_sum M e.h e.x).IsFin ∧ 0 ≤ (row_sum M e.h e.x).val) (B : ℝ) (mB : m.val ≤ B)
    (vB : (row_sum M e.h e.x).val ≤ B)
    (read : e.mirrored = true → m.IsFin → e.seen.IsFin ∧ e.seen.val ≤ (1 + (2 : ℝ) ^ (-20 : ℤ)) * m.val) :
    (step M m e).IsFin ∧ m.val ≤ (step M m e).val ∧ (step M m e).val ≤ B ∧
      (row_sum M e.h e.x).val ≤ (1 + (2 : ℝ) ^ (-20 : ℤ)) * (step M m e).val := by
  have one : (1 : ℝ) ≤ 1 + 2 ^ (-20 : ℤ) := le_add_of_nonneg_right (by positivity)
  have grow : ∀ a : ℝ, 0 ≤ a → a ≤ (1 + 2 ^ (-20 : ℤ)) * a := fun a h => le_mul_of_one_le_left h one
  have up : (raised m (row_sum M e.h e.x)).IsFin ∧ m.val ≤ (raised m (row_sum M e.h e.x)).val ∧
      (raised m (row_sum M e.h e.x)).val ≤ B ∧
      (row_sum M e.h e.x).val ≤ (1 + (2 : ℝ) ^ (-20 : ℤ)) * (raised m (row_sum M e.h e.x)).val := by
    obtain ⟨f, val⟩ := raised_fin hm.1 v.1
    refine ⟨f, ?_, ?_, ?_⟩
    · rw [val]; exact le_max_left _ _
    · rw [val]; exact max_le mB vB
    · rw [val]
      exact (le_max_right _ _).trans (grow _ (hm.2.trans (le_max_left _ _)))
  unfold step lower_top
  split_ifs with mir lt
  · exact up
  · obtain ⟨sf, sv⟩ := read mir hm.1
    obtain ⟨s, hs, es⟩ := exists_finite_of_isFin sf
    obtain ⟨b, hb, eb⟩ := exists_finite_of_isFin v.1
    have le : (row_sum M e.h e.x).val ≤ e.seen.val := by
      rw [es, eb] at lt ⊢
      exact not_lt.1 (show ¬ s < b from lt)
    exact ⟨hm.1, le_rfl, mB, le.trans sv⟩
  · exact up

private lemma fold_fin (M : ArithModel) {κ : Kind} (B : ℝ) (es : List (Event κ))
    (v : ∀ e ∈ es, (row_sum M e.h e.x).IsFin ∧ 0 ≤ (row_sum M e.h e.x).val ∧ (row_sum M e.h e.x).val ≤ B) :
    ∀ m : F, m.IsFin → 0 ≤ m.val → m.val ≤ B → Reads M m es →
      (es.foldl (step M) m).IsFin ∧ m.val ≤ (es.foldl (step M) m).val ∧ (es.foldl (step M) m).val ≤ B ∧
      ∀ e ∈ es, (row_sum M e.h e.x).val ≤ (1 + (2 : ℝ) ^ (-20 : ℤ)) * (es.foldl (step M) m).val := by
  induction es with
  | nil => exact fun m f _ mB _ => ⟨f, le_rfl, mB, fun _ h => absurd h List.not_mem_nil⟩
  | cons e es ih =>
    intro m f m0 mB reads
    obtain ⟨v1, v2, v3⟩ := v e List.mem_cons_self
    obtain ⟨s1, s2, s3, s4⟩ := step_fin M m e ⟨f, m0⟩ ⟨v1, v2⟩ B mB v3 reads.1
    obtain ⟨t1, t2, t3, t4⟩ := ih (fun e' h => v e' (List.mem_cons_of_mem _ h)) (step M m e) s1 (m0.trans s2) s3
      reads.2
    refine ⟨t1, s2.trans t2, t3, fun e' h => ?_⟩
    rcases List.mem_cons.1 h with rfl | h
    · exact s4.trans (mul_le_mul_of_nonneg_left t2 (add_nonneg zero_le_one (by positivity)))
    · exact t4 e' h

/-! ## Both together -/

/-- **`Supplied` and the sum of the parts, for the same data.** The front with unknowns `ids` and the proposal `p`,
the plain leaves `P` and then the stored forms `Q`, and row maxima `amax`. The first conclusion is the hypothesis
`Supplied` of `eliminate_fronts.contract`; the second is its `represents`. -/
theorem supplied (M : ArithModel) {κ : Kind} {n : ℕ} {ids : Fin n → ℕ} {p : ℕ → ℤ} {P : List (Plain κ)}
    {Q : List (Stored κ)} (f : CallFacts M ids p P Q) (amax : ℕ → F)
    (rows : RowMax M (adds ids (sources M κ ids p P Q)) amax) :
    eliminate_fronts.Supplied M n (gathered ids (sources M κ ids p P Q) p amax (P.length + Q.length)) ∧
    ∀ x : ℕ → ℂ,
      qf ((gathered ids (sources M κ ids p P Q) p amax (P.length + Q.length)).matrix n) (x ∘ ids)
        = (P.map fun q => (plainSource M κ ids p q).toPart.value x).sum + (Q.map fun q => q.s.value x).sum := by
  have lies := lies_sources M f
  have len : (sources M κ ids p P Q).length = P.length + Q.length := by simp [sources]
  constructor
  swap
  · intro x
    rw [gathered_qf f.sorted p _ lies (exact_sources M f) amax (P.length + Q.length) x, sources, List.map_append,
      List.sum_append, List.map_map, List.map_map]
    rfl
  have count : ∀ i k, (adds ids (sources M κ ids p P Q) i k).length ≤ P.length + Q.length := fun i k =>
    len ▸ length_adds ids _ (fun t ht => (pos_good f.sorted (lies t ht)).1) i k
  have sums : ∀ i k pre x post, adds ids (sources M κ ids p P Q) i k = pre ++ x :: post →
      (∀ c, (entry_sum M pre c).1.IsFin ∧ |(entry_sum M pre c).1.val| ≤ 2 ^ (718 : ℤ)) ∧
      (∀ c, (x c).1.IsFin ∧ |(x c).1.val| ≤ 2 ^ (695 : ℤ)) := by
    intro i k pre x post e
    have fine := fine_adds M f i k
    have lenp : pre.length ≤ 2 ^ 21 := by
      have h := count i k
      rw [e, List.length_append] at h
      exact le_trans (by omega) f.NB
    have part := partial_sums M pre lenp
      (fun y hy => fine y (by rw [e]; exact List.mem_append_left _ hy))
      (fun a y b h => low_adds M f i k a y (b ++ x :: post) (by rw [e, h]; simp))
    refine ⟨fun c => ⟨(part c).1, (part c).2.2.2.1.trans ?_⟩, fun c => ?_⟩
    · have h : (pre.length : ℝ) ≤ (2 : ℝ) ^ (21 : ℤ) := by exact_mod_cast lenp
      refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num
    · have h := fine x (by rw [e]; exact List.mem_append_right _ List.mem_cons_self) c
      exact ⟨h.1, h.2.2⟩
  have row : ∀ i, (amax i).IsFin ∧ 0 ≤ (amax i).val ∧ (amax i).val ≤ 2 ^ (720 : ℤ) ∧
      ∀ j ≤ i, ∀ pre x post, adds ids (sources M κ ids p P Q) i j = pre ++ x :: post →
        ∑ c, (|(entry_sum M pre c).1.val| + |(x c).1.val|) ≤ (1 + 2 ^ (-20 : ℤ)) * (amax i).val := by
    intro i
    obtain ⟨es, from_adds, all, reads, value⟩ := rows i
    have v : ∀ e ∈ es, (row_sum M e.h e.x).IsFin ∧ 0 ≤ (row_sum M e.h e.x).val ∧
        (row_sum M e.h e.x).val ≤ 2 ^ (720 : ℤ) := by
      intro e he
      obtain ⟨j, -, pre, x, post, h, eh, ex⟩ := from_adds e he
      obtain ⟨a, b⟩ := sums i j pre x post h
      rw [eh, ex]
      exact row_sum_bound M _ _ a b
    obtain ⟨t1, t2, t3, t4⟩ := fold_fin M _ es v float64Zero isFin_float64Zero val_float64Zero.symm.le
      (by rw [val_float64Zero]; positivity) reads
    rw [← value] at t1 t2 t3 t4
    rw [val_float64Zero] at t2
    refine ⟨t1, t2, t3, fun j ji pre x post h => ?_⟩
    obtain ⟨e, he, eh, ex⟩ := all j ji pre x post h
    have spec := (row_sum_spec M e.h e.x).2 (v e he).1
    have le := spec.trans (t4 e he)
    rw [eh, ex] at le
    exact le
  have formsEq : forms ids (sources M κ ids p P Q)
      = Q.map fun q => lossAt ((childPart q.s).pos ids) q.s.form.loss q.s.form.e := by
    unfold forms sources
    rw [List.filterMap_append, List.filterMap_map, List.filterMap_map]
    have a : P.filterMap ((fun t : Source κ => t.stored.map fun s => lossAt (t.toPart.pos ids) s t.e)
        ∘ plainSource M κ ids p) = [] := List.filterMap_eq_nil_iff.2 fun _ _ => rfl
    have b : ((fun t : Source κ => t.stored.map fun s => lossAt (t.toPart.pos ids) s t.e) ∘ storedSource M κ ids p)
        = fun q => some (lossAt ((childPart q.s).pos ids) q.s.form.loss q.s.form.e) := rfl
    have fm : ∀ (g : Stored κ → ℕ → Option (F × ℤ)) (l : List (Stored κ)),
        (l.filterMap fun q => some (g q)) = l.map g := by
      intro g l
      induction l with
      | nil => rfl
      | cons q l ih => simp [ih]
    rw [a, b, List.nil_append]
    exact fm _ Q
  have entry : ∀ i, ∀ S ∈ forms ids (sources M κ ids p P Q), ∀ t, S i = some t →
      ∃ q ∈ Q, ∃ a : Fin q.s.m, (childPart q.s).pos ids a = i ∧ t = (q.s.form.loss a, q.s.form.e a) := by
    intro i S hS t ht
    rw [formsEq] at hS
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hS
    unfold lossAt at ht
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 ht
    have h := List.find?_some ha
    exact ⟨q, hq, a, of_decide_eq_true h, rfl⟩
  refine ⟨f.NB, count, fun i k x hx => fine_adds M f i k x hx, fun i k pre x post h => low_adds M f i k pre x post h,
    fun i j ji pre x post h => (row i).2.2.2 j ji pre x post h, ?_, ?_, ?_,
    fun i => ⟨(row i).1, (row i).2.1, (row i).2.2.1⟩, fun i x hx => real_diag_adds M f i x hx⟩
  · change (forms ids (sources M κ ids p P Q)).length ≤ 2 ^ 20
    rw [formsEq, List.length_map]
    exact f.few
  · intro i S hS t ht
    obtain ⟨q, hq, a, -, rfl⟩ := entry i S hS t ht
    exact f.losses q hq a
  · intro i S hS t ht
    obtain ⟨q, hq, a, pa, rfl⟩ := entry i S hS t ht
    left
    have good := f.stored_good q hq a a le_rfl
    have pa' : place ids (q.s.form.ids a) = i := pa
    rw [pa'] at good
    change -304 ≤ q.s.form.e a - p i
    by_contra hc
    exact good ⟨Or.inr rfl, Or.inl (by omega)⟩

/-! ## The hypotheses can hold, with data that are not zero -/

/-- The complement `N = 1` (the value `2^-92`), exponent 0, loss 1, on the unknown 0. -/
noncomputable def oneForm : Stored .real where
  s := ⟨1, 0, 1, fun _ => 0, fun _ => 0, 0, Fin.elim0, ⟨fun _ => 0, fun _ _ => (1, 0), fun _ => 0,
    fun _ => float64One⟩⟩
  w := fun _ _ _ => to_words (BitVec.ofInt 128 1)

lemma oneForm_facts (M : ArithModel) :
    CallFacts M (κ := .real) (n := 1) (fun _ => 0) (fun _ => 0) [] [oneForm] := by
  have one : word_int 3 (to_words (BitVec.ofInt 128 1)) = 1 :=
    elimination.kernels.factor.word_int_to_words (by norm_num) (by norm_num)
  have sorted : StrictMono (fun _ : Fin 1 => (0 : ℕ)) := fun a b h => by omega
  refine ⟨sorted, by simp, by simp, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_, fun _ q hq => ?_,
    fun q hq => ?_, fun q hq => ?_, fun q hq => ?_, by simp, by simp⟩
  all_goals rw [List.mem_singleton] at hq; subst hq
  · exact ⟨fun (a b : Fin 1) _ => Subsingleton.elim a b, fun _ => ⟨0, rfl⟩⟩
  · exact fun _ _ _ => le_rfl
  · intro a b _ c
    have c0 : (c : ℕ) = 0 := by
      have : (c : ℕ) < 1 := c.isLt
      omega
    rw [if_pos c0]
    exact one
  · exact fun _ _ _ => rfl
  · exact fun _ => rfl
  · intro a b _ h
    have e : (place (fun _ : Fin 1 => (0 : ℕ)) 0) = 0 := by
      simp [elimination.front_represents.place]
    have r := h.2
    change (0 - 0 - 92 + (0 - 0) : ℤ) < -700 ∨ (600 : ℤ) < 0 - 0 - 92 + (0 - 0) at r
    omega
  · exact fun _ => nonNegOrInf_one

/-- `supplied` applies to it. -/
example (M : ArithModel) : ∃ amax : ℕ → F,
    eliminate_fronts.Supplied M 1 (gathered (κ := .real) (fun _ : Fin 1 => 0)
      (sources M .real (fun _ : Fin 1 => 0) (fun _ => 0) [] [oneForm]) (fun _ => 0) amax 1) ∧
    (oneForm.s.form.N (0 : Fin 1) (0 : Fin 1)).1 = 1 := by
  obtain ⟨amax, rows⟩ := rowMax_exists M
    (adds (fun _ : Fin 1 => 0) (sources M .real (fun _ : Fin 1 => 0) (fun _ => 0) [] [oneForm]))
  exact ⟨amax, (supplied M (oneForm_facts M) amax rows).1, rfl⟩

#print axioms supplied
#print axioms rowMax_exists

end elimination.gap_gather
