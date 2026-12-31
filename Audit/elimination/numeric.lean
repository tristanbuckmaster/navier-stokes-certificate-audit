import Audit.elimination.factor
import Audit.elimination.kernels.factor
import Audit.Common.Assumptions

/-!
# `elimination/numeric.py`

Page: `numeric.md`. `M` is the rounded arithmetic of the card.

`eliminate_fronts.assemble.contract`: the rounded operations of `assemble` itself. `eliminate_fronts.contract`: the
inequality (E) for the loop over the fronts, with its turns made of `assemble`, then either the losses of a front without
pivots, or `eliminate_front_dense`, or the end of the packed way (`PackedFront.conclude`), then `pack_form`.

**Not proved in this file:** anything about the calls of `eliminate_front_packed` on its tiles (`pivot_tiles`, `rows_of_x`,
`schur_complement`). For a packed front `eliminate_fronts.contract` assumes the inequality of its turn
(`eliminate_fronts.PackedTurn`). `Audit/Common/PackedSupply.lean` proves it for the data of a run of the model of the
old proof, under the hypotheses of `elimination.packed_front.Run`. `eliminate_fronts.turn_packed.spec` proves it from
`eliminate_fronts.PackedFacts`, and `Audit/Common/PackedFacts.lean` (`packed_facts`, `packed_turn`) derives these from
the contracts of the three calls, under the hypotheses of `elimination.packed_calls.FrontRun` (by hand, `factor.md`).
`assemble`, `dense`, `conclude`, `pack_form` and their kernels enter by their contracts; what these assume of the
functions that they call stays assumed.
-/

open NSOrbit NSOrbit.KitFloat Common
open scoped BigOperators Matrix

namespace elimination.numeric

open elimination.factor (pending_surplus abs_qf_le_rows qf_conj qf_diag qf_sub' abs1)
open elimination.kernels.factor (extend_add onGrid_etaMin)
open elimination.stored_forms (SUM_FACTOR)
open arith.kernels.front_kernels (diag_add_kernel)
open arith.kernels.balls (Memory)
open Cells (qf herm)

/-! ## `eliminate_fronts.assemble`, lines 197-250 -/

/-- One part is added to one entry with `κ` numbers: `extend_add`, number by number. `add c = (x, y)` are the two
words of number `c` of the part, already scaled. -/
noncomputable def add_step (M : ArithModel) {κ : ℕ} (T add : Fin κ → Float64Val × Float64Val) :
    Fin κ → Float64Val × Float64Val :=
  fun c => extend_add M (T c).1 (T c).2 (add c).1 (add c).2

/-- Lines 235-246 at one entry: the target starts at 0, then the parts are added one after the other, first the plain
leaves and then the stored forms. -/
noncomputable def entry_sum (M : ArithModel) {κ : ℕ} (adds : List (Fin κ → Float64Val × Float64Val)) :
    Fin κ → Float64Val × Float64Val :=
  adds.foldl (add_step M) (fun _ => (float64Zero, float64Zero))

/-- `eliminate_fronts.assemble`, ONE STEP (lines 241-250): the dense matrix of a front of order `n`. `adds i j` are the
scaled pairs of the parts that meet the entry `(i, j)`, in the order of the work; only `j ≤ i` is formed. `forms` are
the stored forms with their losses, `p` the exponents. Line 249 takes `pending_surplus` off the real part of the
diagonal, by `diag_add_kernel` (here with the diagonal gathered into one `Memory`), if there is a stored form. -/
noncomputable def eliminate_fronts.assemble (M : ArithModel) {κ : ℕ} (n : ℕ)
    (adds : ℕ → ℕ → List (Fin κ → Float64Val × Float64Val)) (forms : List (ℕ → Option (Float64Val × ℤ)))
    (p : ℕ → ℤ) : Prog (ℕ → ℕ → Fin κ → Float64Val × Float64Val) :=
  let T := fun i j => if j ≤ i then entry_sum M (adds i j) else fun _ => (float64Zero, float64Zero)
  if forms = [] then pure T
  else do
    let diag : ℕ → ℕ → Float64Val × Float64Val := fun i c =>
      if h : c < κ then T i i ⟨c, h⟩ else (float64Zero, float64Zero)
    let gathered : Memory := fun a =>
      if a.toNat < n then (diag a.toNat 0).1
      else if a.toNat < n + n then (diag (a.toNat - n) 0).2
      else pending_surplus M forms p (a.toNat - (n + n))
    let after ← diag_add_kernel M 0 (n : ℤ) 1 n (some ((n + n : ℕ) : ℤ)) float64Zero float64One.neg
      ((n + 127) / 128) gathered
    pure (fun i j c => if i = j ∧ i < n ∧ (c : ℕ) = 0 then (after (i : ℤ), after ((n + i : ℕ) : ℤ)) else T i j c)

theorem eliminate_fronts.assemble.exists_result (M : ArithModel) {κ : ℕ} (n : ℕ)
    (adds : ℕ → ℕ → List (Fin κ → Float64Val × Float64Val)) (forms : List (ℕ → Option (Float64Val × ℤ)))
    (p : ℕ → ℤ) : ∃ r, r ∈ eliminate_fronts.assemble M n adds forms p := by
  unfold eliminate_fronts.assemble
  dsimp only
  split
  · exact Prog.exists_pure _
  · exact Prog.exists_bind (arith.kernels.front_kernels.diag_add_kernel.exists_result ..) fun _ _ => Prog.exists_pure _

/-- What is known of the low word of the part `x` that is added after the parts `pre`: it is small on the finest grid (a
stored form, `unpack_rows`: `|y| ≤ u |x|`), or it and all parts before it are on one grid `2^g` and `|y| ≤ u |x| + 2^g`
(plain leaves, `add_lower`: they are scaled by the same power of two, and the test of line 359 gives no more than this;
page, `extend_add`, Assumes). -/
def LowWords {κ : ℕ} (pre : List (Fin κ → Float64Val × Float64Val)) (x : Fin κ → Float64Val × Float64Val) : Prop :=
  (∀ c, |(x c).2.val| ≤ u * |(x c).1.val| + 2 ^ (-1074 : ℤ)) ∨
  ∃ g : ℤ, -1074 ≤ g ∧ g ≤ 0 ∧ ∀ y ∈ pre ++ [x], ∀ c, elimination.kernels.factor.OnGrid g (y c).1.val ∧
    elimination.kernels.factor.OnGrid g (y c).2.val ∧ |(y c).2.val| ≤ u * |(y c).1.val| + 2 ^ g

/-- What `entry_sum` does at one entry, if the added words are bounded (no report) and `a` bounds the sizes. -/
private lemma entry_sum_spec (M : ArithModel) {κ : ℕ} (adds : List (Fin κ → Float64Val × Float64Val)) (a : ℝ)
    (a0 : 0 ≤ a) (len : adds.length ≤ 2 ^ 21)
    (words : ∀ x ∈ adds, ∀ c, (x c).1.IsFin ∧ (x c).2.IsFin ∧ |(x c).1.val| ≤ 2 ^ (695 : ℤ))
    (low : ∀ pre x post, adds = pre ++ x :: post → LowWords pre x)
    (top : ∀ pre x post, adds = pre ++ x :: post →
      ∑ c, (|(entry_sum M pre c).1.val| + |(x c).1.val|) ≤ (1 + 2 ^ (-20 : ℤ)) * a) :
    (∀ c, (entry_sum M adds c).1.IsFin ∧ (entry_sum M adds c).2.IsFin ∧
      |(entry_sum M adds c).2.val| ≤ u * |(entry_sum M adds c).1.val| ∧
      |(entry_sum M adds c).1.val| ≤ adds.length * 2 ^ (697 : ℤ) ∧
      ((∀ x ∈ adds, (x c).1 = float64Zero ∧ (x c).2 = float64Zero) →
        entry_sum M adds c = (float64Zero, float64Zero)) ∧
      (∀ g : ℤ, -1074 ≤ g → (∀ y ∈ adds, elimination.kernels.factor.OnGrid g (y c).1.val ∧
          elimination.kernels.factor.OnGrid g (y c).2.val ∧ |(y c).2.val| ≤ u * |(y c).1.val| + 2 ^ g) →
        elimination.kernels.factor.OnGrid g (entry_sum M adds c).1.val ∧
          elimination.kernels.factor.OnGrid g (entry_sum M adds c).2.val)) ∧
    ∑ c, |(entry_sum M adds c).1.val + (entry_sum M adds c).2.val
        - (adds.map fun x => (x c).1.val + (x c).2.val).sum| ≤ adds.length * (4 * u ^ 2 * a) := by
  induction adds using List.reverseRecOn with
  | nil =>
    refine ⟨fun c => ⟨trivial, trivial, ?_, ?_, fun _ => rfl, fun g _ _ => ?_⟩, ?_⟩
    · simp [entry_sum, val_float64Zero]
    · simp [entry_sum, val_float64Zero]
    · have z : elimination.kernels.factor.OnGrid g float64Zero.val := ⟨0, by simp [val_float64Zero]⟩
      exact ⟨z, z⟩
    · simp [entry_sum, val_float64Zero]
  | append_singleton pre x ih =>
    have lenp : pre.length ≤ 2 ^ 21 := le_trans (by simp) len
    obtain ⟨h1, h2⟩ := ih lenp (fun y hy => words y (List.mem_append_left _ hy))
      (fun q y r e => low q y (r ++ [x]) (by rw [e]; simp))
      (fun q y r e => top q y (r ++ [x]) (by rw [e]; simp))
    have T := top pre x [] rfl
    have new : ∀ c, entry_sum M (pre ++ [x]) c =
        extend_add M (entry_sum M pre c).1 (entry_sum M pre c).2 (x c).1 (x c).2 := by
      intro c
      simp [entry_sum, add_step, List.foldl_append]
    have one : ∀ c, (entry_sum M (pre ++ [x]) c).1.IsFin ∧ (entry_sum M (pre ++ [x]) c).2.IsFin ∧
        |(entry_sum M (pre ++ [x]) c).2.val| ≤ u * |(entry_sum M (pre ++ [x]) c).1.val| ∧
        |(entry_sum M (pre ++ [x]) c).1.val| ≤ (pre ++ [x]).length * 2 ^ (697 : ℤ) ∧
        ((∀ y ∈ pre ++ [x], (y c).1 = float64Zero ∧ (y c).2 = float64Zero) →
          entry_sum M (pre ++ [x]) c = (float64Zero, float64Zero)) ∧
        |(entry_sum M (pre ++ [x]) c).1.val + (entry_sum M (pre ++ [x]) c).2.val
          - ((entry_sum M pre c).1.val + (entry_sum M pre c).2.val + (x c).1.val + (x c).2.val)|
          ≤ 3 * u ^ 2 * (1 + 4 * u) * (|(entry_sum M pre c).1.val| + |(x c).1.val|) ∧
        (∀ g : ℤ, -1074 ≤ g → (∀ y ∈ pre ++ [x], elimination.kernels.factor.OnGrid g (y c).1.val ∧
            elimination.kernels.factor.OnGrid g (y c).2.val ∧ |(y c).2.val| ≤ u * |(y c).1.val| + 2 ^ g) →
          elimination.kernels.factor.OnGrid g (entry_sum M (pre ++ [x]) c).1.val ∧
            elimination.kernels.factor.OnGrid g (entry_sum M (pre ++ [x]) c).2.val) := by
      intro c
      obtain ⟨hf, lf, lowp, big, zz, gridp⟩ := h1 c
      obtain ⟨xf, yf, xb⟩ := words x (by simp) c
      -- the grid of this addition
      obtain ⟨k, k1, k0, gh, gl, gx, gy, ylow⟩ : ∃ k : ℤ, -1074 ≤ k ∧ k ≤ 0 ∧
          elimination.kernels.factor.OnGrid k (entry_sum M pre c).1.val ∧
          elimination.kernels.factor.OnGrid k (entry_sum M pre c).2.val ∧
          elimination.kernels.factor.OnGrid k (x c).1.val ∧ elimination.kernels.factor.OnGrid k (x c).2.val ∧
          |(x c).2.val| ≤ u * |(x c).1.val| + 2 ^ k := by
        rcases low pre x [] rfl with fine | ⟨g, g1, g0, all⟩
        · exact ⟨-1074, le_rfl, by norm_num, onGrid_etaMin hf, onGrid_etaMin lf, onGrid_etaMin xf,
            onGrid_etaMin yf, fine c⟩
        · obtain ⟨p1, p2⟩ := gridp g g1 fun y hy => all y (List.mem_append_left _ hy) c
          obtain ⟨x1, x2, x3⟩ := all x (by simp) c
          exact ⟨g, g1, g0, p1, p2, x1, x2, x3⟩
      have pair : extend_add M (entry_sum M pre c).1 (entry_sum M pre c).2 (x c).1 (x c).2 =
          ((entry_sum M (pre ++ [x]) c).1, (entry_sum M (pre ++ [x]) c).2) := by rw [new c]
      obtain ⟨c1, c2, c3, c4, c5, c6⟩ := elimination.kernels.factor.extend_add.contract M pair k1
        (fun _ => gh) (fun _ => gl) (fun _ => gx) (fun _ => gy) (fun _ _ => lowp) (fun _ _ => ylow)
      have p695 : (pre.length : ℝ) * 2 ^ (697 : ℤ) ≤ 2 ^ (1000 : ℤ) := by
        have h : (pre.length : ℝ) ≤ (2 : ℝ) ^ (21 : ℤ) := by exact_mod_cast lenp
        refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have fin := c2 hf lf xf yf (big.trans p695)
        (xb.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
      have err := c3 fin
      have low' := (c4 fin).1
      have grid' : ∀ g : ℤ, -1074 ≤ g → (∀ y ∈ pre ++ [x], elimination.kernels.factor.OnGrid g (y c).1.val ∧
            elimination.kernels.factor.OnGrid g (y c).2.val ∧ |(y c).2.val| ≤ u * |(y c).1.val| + 2 ^ g) →
          elimination.kernels.factor.OnGrid g (entry_sum M (pre ++ [x]) c).1.val ∧
            elimination.kernels.factor.OnGrid g (entry_sum M (pre ++ [x]) c).2.val := by
        intro g g1 all
        obtain ⟨p1, p2⟩ := gridp g g1 fun y hy => all y (List.mem_append_left _ hy)
        obtain ⟨x1, x2, x3⟩ := all x (by simp)
        obtain ⟨-, -, -, d4, -, -⟩ := elimination.kernels.factor.extend_add.contract M pair g1
          (fun _ => p1) (fun _ => p2) (fun _ => x1) (fun _ => x2) (fun _ _ => lowp) (fun _ _ => x3)
        exact ⟨(d4 fin).2.1, (d4 fin).2.2⟩
      refine ⟨(c1 fin).2.2.2.2, fin, low', ?_, ?_, err, grid'⟩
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
      · intro z
        have zp := zz (fun y hy => z y (List.mem_append_left _ hy))
        have zx := z x (by simp)
        have z1 : (entry_sum M pre c).1 = float64Zero := by rw [zp]
        have z2 : (entry_sum M pre c).2 = float64Zero := by rw [zp]
        obtain ⟨a1, a2⟩ := c6 z1 z2 zx.1 zx.2
        exact Prod.ext a1 a2
    refine ⟨fun c => ⟨(one c).1, (one c).2.1, (one c).2.2.1, (one c).2.2.2.1, (one c).2.2.2.2.1,
      (one c).2.2.2.2.2.2⟩, ?_⟩
    have step : ∑ c, |(entry_sum M (pre ++ [x]) c).1.val + (entry_sum M (pre ++ [x]) c).2.val
          - ((pre ++ [x]).map fun y => (y c).1.val + (y c).2.val).sum|
        ≤ ∑ c, |(entry_sum M pre c).1.val + (entry_sum M pre c).2.val - (pre.map fun y => (y c).1.val + (y c).2.val).sum|
          + 3 * u ^ 2 * (1 + 4 * u) * ∑ c, (|(entry_sum M pre c).1.val| + |(x c).1.val|) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun c _ => ?_
      have e := (one c).2.2.2.2.2.1
      rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      set h' := (entry_sum M (pre ++ [x]) c).1.val + (entry_sum M (pre ++ [x]) c).2.val
      set h := (entry_sum M pre c).1.val + (entry_sum M pre c).2.val with hh
      set S := (pre.map fun y => (y c).1.val + (y c).2.val).sum
      have split : h' - (S + ((x c).1.val + (x c).2.val)) =
          (h - S) + (h' - (h + (x c).1.val + (x c).2.val)) := by ring
      rw [split]
      exact (abs_add_le _ _).trans (add_le_add le_rfl e)
    refine step.trans ?_
    have c0 : (0 : ℝ) ≤ 3 * u ^ 2 * (1 + 4 * u) :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith [u_nonneg])
    have q : 3 * u ^ 2 * (1 + 4 * u) * (1 + 2 ^ (-20 : ℤ)) ≤ 4 * u ^ 2 := by unfold u; norm_num
    have h3 := mul_le_mul_of_nonneg_left T c0
    have h4 := mul_le_mul_of_nonneg_right q a0
    rw [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
    linarith

/-- The exact loss of the stored forms at the place `i`, in the scale of the front. -/
noncomputable def exact_loss (forms : List (ℕ → Option (Float64Val × ℤ))) (p : ℕ → ℤ) (i : ℕ) : ℝ :=
  ((forms.filterMap fun S => S i).map fun t => t.1.val * (4 : ℝ) ^ (t.2 - p i)).sum

/-- **`eliminate_fronts.assemble`** (lines 197-250; page), one step. `N` bounds the number of parts that meet an entry.
`(h, l)` below are the words of the result.

Hypotheses, each with its supplier:
* `words`: no report, so each added word is finite and at most `2^695` (`unpack_rows.contract`, `add_lower.contract`
  of `elimination/kernels/factor.lean`; page, conclusion 5);
* `low`: the size of each low word (`LowWords`). For a stored form: `unpack_rows.contract`. For a plain leaf: the
  grid `2^g` with `g = max e 0 - 1074`, `e = -p_i - p_j`, and `|y| ≤ u |x| + 2^g` from the test `lower_ok` of
  `add_lower` (`add_lower.contract`, conclusion 5);
* `top`: `a_i` is at least `(1 + 2^-20)^-1` times `|h| + |x|`, summed over the numbers of an entry, at every addition
  in row `i` (conclusion 4 of `unpack_rows.contract` and of `add_lower.contract`, and the maximum of line 250);
* `len`: at most `N ≤ 2^21` parts; `few`, `sur_nonneg`, `no_underflow`: as for `pending_surplus.contract`;
* `diagfin`: the diagonal of the result is finite (the page's condition; else the front is refused).

Concludes, for `j ≤ i < n`:
1. with numbers `δ_i ≥ 0`, the distance in `|.|_1` of `h + l` from the exact sum of the parts, **the losses taken
   off** on the diagonal (and `δ_i` more), is at most `2^-104 N a_i`. So `A' = A - diag δ ≤ A` is the Hermitian matrix
   of the page;
2. one part and no stored form: no error;
3. `|l| ≤ u |h|` in each number, and above the diagonal all is 0;
4. a number other than the first (the imaginary part) that is 0 in all parts at a diagonal place stays 0 there, so the
   diagonal is real if that of each part is.
The exponents `p` are an input here: they are a proposal (lines 197-233), and any whole numbers are right without a
report. -/
theorem eliminate_fronts.assemble.contract (M : ArithModel) {κ : ℕ} (n N : ℕ)
    (adds : ℕ → ℕ → List (Fin κ → Float64Val × Float64Val)) (forms : List (ℕ → Option (Float64Val × ℤ)))
    (p : ℕ → ℤ) (a : ℕ → ℝ) (a0 : ∀ i, 0 ≤ a i) (NB : N ≤ 2 ^ 21) (len : ∀ i j, (adds i j).length ≤ N)
    (words : ∀ i j, ∀ x ∈ adds i j, ∀ c, (x c).1.IsFin ∧ (x c).2.IsFin ∧ |(x c).1.val| ≤ 2 ^ (695 : ℤ))
    (low : ∀ i j, ∀ pre x post, adds i j = pre ++ x :: post → LowWords pre x)
    (top : ∀ i j, j ≤ i → ∀ pre x post, adds i j = pre ++ x :: post →
      ∑ c, (|(entry_sum M pre c).1.val| + |(x c).1.val|) ≤ (1 + 2 ^ (-20 : ℤ)) * a i)
    (few : forms.length ≤ 2 ^ 20)
    (sur_nonneg : ∀ i, ∀ S ∈ forms, ∀ t, S i = some t → NonNegOrInf t.1)
    (no_underflow : ∀ i, ∀ S ∈ forms, ∀ t, S i = some t → -304 ≤ t.2 - p i ∨ t.1.val ≤ 2 ^ (150 : ℤ))
    (T : ℕ → ℕ → Fin κ → Float64Val × Float64Val) (out : T ∈ eliminate_fronts.assemble M n adds forms p)
    (diagfin : ∀ i < n, ∀ c, (T i i c).2.IsFin) :
    (∃ δ : ℕ → ℝ, (∀ i, 0 ≤ δ i) ∧ ∀ i < n, ∀ j ≤ i,
      ∑ c : Fin κ, |(T i j c).1.val + (T i j c).2.val
          - (((adds i j).map fun x => (x c).1.val + (x c).2.val).sum
              - (if i = j ∧ (c : ℕ) = 0 then exact_loss forms p i + δ i else 0))|
        ≤ 2 ^ (-104 : ℤ) * N * a i) ∧
    (forms = [] → ∀ i j, j ≤ i → ∀ x, adds i j = [x] → ∀ c,
      (T i j c).1.val + (T i j c).2.val = (x c).1.val + (x c).2.val) ∧
    (∀ i < n, ∀ j ≤ i, ∀ c, |(T i j c).2.val| ≤ u * |(T i j c).1.val|) ∧
    (∀ i j c, i < j → T i j c = (float64Zero, float64Zero)) ∧
    (∀ i, ∀ c : Fin κ, (c : ℕ) ≠ 0 → (∀ x ∈ adds i i, (x c).1 = float64Zero ∧ (x c).2 = float64Zero) →
      T i i c = (float64Zero, float64Zero)) := by
  have spec : ∀ i j, j ≤ i → _ := fun i j h => entry_sum_spec M (adds i j) (a i) (a0 i)
    (le_trans (len i j) NB) (words i j) (low i j) (top i j h)
  set T0 := fun i j => if j ≤ i then entry_sum M (adds i j) else fun _ => (float64Zero, float64Zero) with hT0
  have err0 : ∀ i j, j ≤ i → ∑ c, |(entry_sum M (adds i j) c).1.val + (entry_sum M (adds i j) c).2.val
      - ((adds i j).map fun x => (x c).1.val + (x c).2.val).sum| ≤ 2 ^ (-104 : ℤ) * N * a i := by
    intro i j h
    refine (spec i j h).2.trans ?_
    have e : (2 : ℝ) ^ (-104 : ℤ) = 4 * u ^ 2 := by unfold u; norm_num
    have l : ((adds i j).length : ℝ) ≤ N := by exact_mod_cast len i j
    have w : 0 ≤ 4 * u ^ 2 * a i := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (a0 i)
    have := mul_le_mul_of_nonneg_right l w
    rw [e]; linarith
  have T0low : ∀ i j, j ≤ i → ∀ c, |(T0 i j c).2.val| ≤ u * |(T0 i j c).1.val| := by
    intro i j h c
    simp only [hT0, if_pos h]
    exact ((spec i j h).1 c).2.2.1
  have T0up : ∀ i j c, i < j → T0 i j c = (float64Zero, float64Zero) := by
    intro i j c h
    simp only [hT0, if_neg (not_le.2 h)]
  have exact1 : ∀ i j, j ≤ i → ∀ x, adds i j = [x] → ∀ c,
      (T0 i j c).1.val + (T0 i j c).2.val = (x c).1.val + (x c).2.val := by
    intro i j h x e c
    obtain ⟨xf, yf, xb⟩ := words i j x (by rw [e]; simp) c
    obtain ⟨k, k1, gx, gy, ylow⟩ : ∃ k : ℤ, -1074 ≤ k ∧ elimination.kernels.factor.OnGrid k (x c).1.val ∧
        elimination.kernels.factor.OnGrid k (x c).2.val ∧ |(x c).2.val| ≤ u * |(x c).1.val| + 2 ^ k := by
      rcases low i j [] x [] e with fine | ⟨g, g1, -, all⟩
      · exact ⟨-1074, le_rfl, onGrid_etaMin xf, onGrid_etaMin yf, fine c⟩
      · exact ⟨g, g1, all x (by simp) c⟩
    have z : elimination.kernels.factor.OnGrid k float64Zero.val := ⟨0, by simp [val_float64Zero]⟩
    have pair : extend_add M float64Zero float64Zero (x c).1 (x c).2 =
        ((T0 i j c).1, (T0 i j c).2) := by
      simp only [hT0, if_pos h, e, entry_sum, List.foldl_cons, List.foldl_nil, add_step]
    obtain ⟨-, -, -, -, c5, -⟩ := elimination.kernels.factor.extend_add.contract M pair k1
      (fun _ => z) (fun _ => z) (fun _ => gx) (fun _ => gy) (fun _ _ => by simp [val_float64Zero]) (fun _ _ => ylow)
    exact (c5 rfl rfl xf yf (xb.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))).2.2
  have T0im : ∀ i, ∀ c : Fin κ, (∀ x ∈ adds i i, (x c).1 = float64Zero ∧ (x c).2 = float64Zero) →
      T0 i i c = (float64Zero, float64Zero) := by
    intro i c z
    have h := ((spec i i le_rfl).1 c).2.2.2.2.1 z
    simpa only [hT0, if_pos (le_refl i)] using h
  unfold eliminate_fronts.assemble at out
  dsimp only at out
  by_cases empty : forms = []
  · rw [if_pos empty] at out
    obtain rfl : T = T0 := out
    refine ⟨⟨fun _ => 0, fun _ => le_rfl, fun i _ j h => ?_⟩, fun _ => exact1, fun i _ j h => T0low i j h, T0up,
      fun i c _ z => T0im i c z⟩
    have P : exact_loss forms p i = 0 := by simp [exact_loss, empty]
    refine le_of_eq_of_le (Finset.sum_congr rfl fun c _ => ?_) (err0 i j h)
    simp only [P, add_zero, ite_self, sub_zero, hT0, if_pos h]
  · rw [if_neg empty] at out
    obtain ⟨after, ker, e⟩ := out
    obtain rfl : T = _ := e
    have con := arith.kernels.front_kernels.diag_add_kernel.contract M 0 (n : ℤ) 1 n (some ((n + n : ℕ) : ℤ))
      float64Zero float64One.neg ((n + 127) / 128) _ after (by omega)
      (fun i _ j _ h => by simpa using h)
      (fun i hi j _ h => by
        have : (i : ℤ) = n + j := by simpa using h
        omega)
      (fun q hq i hi j hj => by
        obtain rfl := Option.some.inj hq
        constructor <;> intro h
        · have : ((n + n : ℕ) : ℤ) + i = j := by simpa using h
          omega
        · have : ((n + n : ℕ) : ℤ) + i = n + j := by simpa using h
          omega)
      (Or.inr rfl) ker
    obtain ⟨-, ent⟩ := con
    -- the real part of a diagonal entry after line 249
    have diag : ∀ i < n, ∀ c : Fin κ, (c : ℕ) = 0 → (after ((n + i : ℕ) : ℤ)).IsFin →
        (after (i : ℤ)).val + (after ((n + i : ℕ) : ℤ)).val
          ≤ (T0 i i c).1.val + (T0 i i c).2.val - exact_loss forms p i ∧
        |(after ((n + i : ℕ) : ℤ)).val| ≤ u * |(after (i : ℤ)).val| := by
      intro i hi c c0 fin
      have κ0 : 0 < κ := lt_of_le_of_lt (Nat.zero_le _) c.isLt
      have ce : c = ⟨0, κ0⟩ := Fin.ext c0
      have E := (ent i hi).1
      have b0 : (0 : ℤ) + (i : ℤ) * 1 = (i : ℤ) := by ring
      have b1 : (n : ℤ) + (i : ℤ) * 1 = ((n + i : ℕ) : ℤ) := by push_cast; ring
      have b2 : ((n + n : ℕ) : ℤ) + (i : ℤ) = ((n + n + i : ℕ) : ℤ) := by push_cast; ring
      have n1 : ¬ n + i < n := by omega
      have n2 : n + i < n + n := by omega
      have n3 : ¬ n + n + i < n := by omega
      have n4 : ¬ n + n + i < n + n := by omega
      simp only [Option.elim_some] at E
      rw [b0, b1, b2] at E
      simp only [Int.toNat_natCast, if_pos hi, if_neg n1, if_pos n2, if_neg n3, if_neg n4, Nat.add_sub_cancel_left,
        dif_pos κ0, ← ce] at E
      obtain ⟨-, -, vf, -, -, le, low, -⟩ := E fin
      have P := (elimination.factor.pending_surplus.contract M forms p i (sur_nonneg i) (no_underflow i) few vf).2.1
      have P0 : 0 ≤ exact_loss forms p i := by
        refine List.sum_nonneg fun y hy => ?_
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy
        obtain ⟨S, hS, h⟩ := List.mem_filterMap.1 ht
        have nn := sur_nonneg i S hS t h
        have fs := (elimination.factor.pending_surplus.contract M forms p i (sur_nonneg i) (no_underflow i)
          few vf).1 S hS t h
        exact mul_nonneg (nn.2 fs) (zpow_nonneg (by norm_num) _)
      have Pv : exact_loss forms p i ≤ (pending_surplus M forms p i).val :=
        le_trans (le_mul_of_one_le_left P0 (le_add_of_nonneg_right (by positivity))) P
      have m1 : (float64One.neg).val = -1 := by rw [val_neg]; rfl
      rw [m1] at le
      refine ⟨?_, low⟩
      have eT : T0 i i c = entry_sum M (adds i i) c := by simp [hT0]
      rw [eT]
      have eT' : (if i ≤ i then entry_sum M (adds i i) else fun _ => (float64Zero, float64Zero)) c
          = entry_sum M (adds i i) c := by simp
      rw [eT'] at le
      linarith
    refine ⟨?_, fun h => absurd h empty, fun i hi j h c => ?_, fun i j c h => ?_, fun i c c0 z => ?_⟩
    · refine ⟨fun i => max 0 (((if h : 0 < κ then
          ((adds i i).map fun x => (x ⟨0, h⟩).1.val + (x ⟨0, h⟩).2.val).sum else 0))
          - exact_loss forms p i - ((after (i : ℤ)).val + (after ((n + i : ℕ) : ℤ)).val)),
        fun _ => le_max_left _ _, fun i hi j h => ?_⟩
      refine le_trans (Finset.sum_le_sum fun c _ => ?_) (err0 i j h)
      by_cases at0 : i = j ∧ (c : ℕ) = 0
      · obtain ⟨rfl, c0⟩ := at0
        have κ0 : 0 < κ := lt_of_le_of_lt (Nat.zero_le _) c.isLt
        have ce : (⟨0, κ0⟩ : Fin κ) = c := Fin.ext c0.symm
        have cond : i = i ∧ i < n ∧ (c : ℕ) = 0 := ⟨rfl, hi, c0⟩
        have fin : (after ((n + i : ℕ) : ℤ)).IsFin := by
          have := diagfin i hi c
          dsimp only at this
          rwa [if_pos cond] at this
        obtain ⟨le, -⟩ := diag i hi c c0 fin
        have eT : T0 i i c = entry_sum M (adds i i) c := by simp [hT0]
        rw [eT] at le
        dsimp only
        rw [if_pos cond, if_pos (And.intro (rfl : i = i) c0), dif_pos κ0, ce]
        dsimp only
        set E := ((adds i i).map fun x => (x c).1.val + (x c).2.val).sum
        set H := (entry_sum M (adds i i) c).1.val + (entry_sum M (adds i i) c).2.val with hH
        set A := (after (i : ℤ)).val + (after ((n + i : ℕ) : ℤ)).val with hA
        set P := exact_loss forms p i
        rcases le_total A (E - P) with q | q
        · rw [max_eq_right (by linarith)]
          have : A - (E - (P + (E - P - A))) = 0 := by ring
          rw [this, abs_zero]
          exact abs_nonneg _
        · rw [max_eq_left (by linarith), add_zero, abs_of_nonneg (by linarith : 0 ≤ A - (E - P))]
          exact le_trans (by linarith) (le_abs_self (H - E))
      · have cond : ¬ (i = j ∧ i < n ∧ (c : ℕ) = 0) := fun q => at0 ⟨q.1, q.2.2⟩
        simp only [if_neg cond, if_neg at0, sub_zero, if_pos h, le_refl]
    · dsimp only
      by_cases cond : i = j ∧ i < n ∧ (c : ℕ) = 0
      · have fin : (after ((n + i : ℕ) : ℤ)).IsFin := by
          have := diagfin i hi c
          have cond' : i = i ∧ i < n ∧ (c : ℕ) = 0 := ⟨rfl, hi, cond.2.2⟩
          dsimp only at this
          rwa [if_pos cond'] at this
        rw [if_pos cond]
        exact (diag i hi c cond.2.2 fin).2
      · rw [if_neg cond]
        exact T0low i j h c
    · have cond : ¬ (i = j ∧ i < n ∧ (c : ℕ) = 0) := fun q => by omega
      simp only [if_neg cond]
      simp only [if_neg (not_le.2 h)]
    · have cond : ¬ (i = i ∧ i < n ∧ (c : ℕ) = 0) := fun q => c0 q.2.2
      dsimp only
      rw [if_neg cond]
      exact T0im i c z

/-- The assumptions of `eliminate_fronts.assemble.contract` can be met: no part at all. -/
example (M : ArithModel) : ∃ T, T ∈ eliminate_fronts.assemble M (κ := 1) 1 (fun _ _ => []) [] (fun _ => 0) ∧
    (∀ i < 1, ∀ c, (T i i c).2.IsFin) ∧ (∀ _i : ℕ, (0 : ℝ) ≤ 0) :=
  ⟨_, rfl, fun _ _ _ => by simp [entry_sum, float64Zero, Float64Val.IsFin], fun _ => le_rfl⟩

/-! ## `eliminate_fronts`, lines 103-378 -/

/-- Lines 329-336, a front without pivots: the loss of each row of the complement. `amax`: the second output of
`assemble`; `N`: the number of parts. `2^-104 N` is a product of the host. -/
noncomputable def eliminate_fronts.no_pivots (M : ArithModel) {n : ℕ} (amax : Fin n → Float64Val) (N : ℕ) :
    Prog (Fin n → Float64Val) := do
  let total ← Assume.torch.sum M amax
  pure fun i => M.mul_rn (M.mul_rn (lit M (2 ^ (-104 : ℤ) * N))
    (M.add_rn (M.mul_rn (amax i) (lit M n)) total)) SUM_FACTOR

theorem eliminate_fronts.no_pivots.exists_result (M : ArithModel) {n : ℕ} (amax : Fin n → Float64Val) (N : ℕ) :
    ∃ r, r ∈ eliminate_fronts.no_pivots M amax N :=
  Prog.exists_bind (Assume.torch.exists_sum M amax) fun _ _ => Prog.exists_pure _

private lemma lit_exact (M : ArithModel) {x : ℝ} (h : IsFloat64 x) : (lit M x).IsFin ∧ (lit M x).val = x := by
  have e : lit M x = .finite x h := roundRNVal_eq_self M h
  rw [e]; exact ⟨trivial, rfl⟩

private lemma dyadic (m : ℕ) (e : ℤ) (h : m < 2 ^ 53) (lo : -1074 ≤ e) (hi : e ≤ 971) :
    IsFloat64 ((m : ℝ) * (2 : ℝ) ^ e) := by
  have h' : |(m : ℤ)| ≤ 2 ^ 53 - 1 := by
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    have : (m : ℤ) < 2 ^ 53 := by exact_mod_cast h
    omega
  simpa using isFloat64_dyadic h' lo hi

/-- A number `≥ 0` on the grid of the smallest step is not rounded down by more than the factor `1 - u`: below `2^-1022`
it is a 64-bit number itself. -/
private lemma rn_ge_grid (M : ArithModel) {x : ℝ} (x0 : 0 ≤ x) (g : elimination.kernels.factor.OnGrid (-1074) x) :
    (1 - u) * x ≤ M.rn x := by
  by_cases h : (2 : ℝ) ^ (-1022 : ℤ) ≤ x
  · exact rn_ge_of_normal M h
  · obtain ⟨z, hz⟩ := g
    have e : (2 : ℝ) ^ (-1022 : ℤ) = 2 ^ 52 * (2 : ℝ) ^ (-1074 : ℤ) := by
      rw [show (-1022 : ℤ) = 52 + -1074 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    have zlt : (z : ℝ) < 2 ^ 52 := lt_of_mul_lt_mul_right (by rw [← hz, ← e]; exact not_le.1 h) (by positivity)
    have z0 : (0 : ℝ) ≤ z := by
      refine nonneg_of_mul_nonneg_left (b := (2 : ℝ) ^ (-1074 : ℤ)) ?_ (by positivity)
      rw [← hz]; exact x0
    have zb : |z| ≤ 2 ^ 53 - 1 := by
      have a : z < 2 ^ 52 := by exact_mod_cast zlt
      have b : 0 ≤ z := by exact_mod_cast z0
      rw [abs_of_nonneg b]; omega
    have rep : IsFloat64 x := by rw [hz]; exact isFloat64_dyadic zb le_rfl (by norm_num)
    rw [rn_of_isFloat64 M rep]
    exact mul_le_of_le_one_left x0 (by linarith [u_nonneg])

/-- **The loss of a front without pivots** (lines 329-336; page, `eliminate_fronts`, Why, "The case k = 0"). `a_i` are
the numbers of `assemble`. If the losses are finite:
1. the row sum `2^-104 N (n a_i + Σ_j a_j)` of the error of `assemble` is at most `λ_i + 2^-1073` (`pack_form` pays
   the last term: `_pack_form.contract`, `slack`);
2. so a Hermitian error `E` with `|E_ij| ≤ 2^-104 N a_i` for `j ≤ i` (conclusion 1 of `assemble`) satisfies
   `|y* E y| ≤ Σ (λ_i + 2^-1073) |y_i|^2`.
`nonneg`: `amax` is a maximum of sizes; `few`: `N` as in `assemble`, `n ≤ 2^22` (page: "for n up to about 2^23; the
memory limits n far below"). -/
theorem eliminate_fronts.no_pivots.contract (M : ArithModel) {n : ℕ} (amax : Fin n → Float64Val) (N : ℕ)
    (nonneg : ∀ i, NonNegOrInf (amax i)) (NB : N ≤ 2 ^ 21) (few : n ≤ 2 ^ 22)
    (lam : Fin n → Float64Val) (out : lam ∈ eliminate_fronts.no_pivots M amax N) (fin : ∀ i, (lam i).IsFin) :
    (∀ i, 2 ^ (-104 : ℤ) * N * (n * (amax i).val + ∑ j, (amax j).val) ≤ (lam i).val + 2 ^ (-1073 : ℤ)) ∧
    (∀ E : Matrix (Fin n) (Fin n) ℂ, E.IsHermitian →
      (∀ i j, j ≤ i → ‖E i j‖ ≤ 2 ^ (-104 : ℤ) * N * (amax i).val) →
      ∀ y, |qf E y| ≤ ∑ i, ((lam i).val + 2 ^ (-1073 : ℤ)) * ‖y i‖ ^ 2) := by
  obtain ⟨total, sum, e⟩ := out
  obtain rfl : lam = _ := e
  -- `η = etaMin / 2`: `linarith` must not see a division next to powers with negative exponents
  obtain ⟨η, hη⟩ : ∃ η : ℝ, etaMin = 2 * η := ⟨etaMin / 2, by ring⟩
  have ηh : etaMin / 2 = η := by rw [hη]; ring
  have eta0 : 0 ≤ η := by rw [← ηh]; unfold etaMin; positivity
  have rows : ∀ i, 2 ^ (-104 : ℤ) * N * (n * (amax i).val + ∑ j, (amax j).val)
      ≤ (M.mul_rn (M.mul_rn (lit M (2 ^ (-104 : ℤ) * N))
        (M.add_rn (M.mul_rn (amax i) (lit M n)) total)) SUM_FACTOR).val + 2 ^ (-1073 : ℤ) := by
    intro i
    have f := fin i
    have f1 := mul_rn_isFin_args M f
    have f2 := mul_rn_isFin_args M f1.1
    have f3 := add_rn_isFin_args M f2.2
    have f4 := mul_rn_isFin_args M f3.1
    set c : ℝ := 2 ^ (-104 : ℤ) * N with hc
    have cf : IsFloat64 c := by
      have h := dyadic N (-104) (by omega) (by norm_num) (by norm_num)
      rwa [mul_comm] at h
    have lc := lit_exact M cf
    have ln := lit_exact M (x := (n : ℝ)) (by simpa using dyadic n 0 (by omega) (by norm_num) (by norm_num))
    obtain ⟨tn, sl⟩ := Assume.torch.sum_lower M sum nonneg
    obtain ⟨afin, slow⟩ := sl f3.2
    have a0 : ∀ j, 0 ≤ (amax j).val := fun j => (nonneg j).2 (afin j)
    set a : ℝ := (amax i).val with ha
    set S : ℝ := ∑ j, (amax j).val with hS
    have S0 : 0 ≤ S := Finset.sum_nonneg fun j _ => a0 j
    have ai0 : 0 ≤ a := a0 i
    have c0 : 0 ≤ c := mul_nonneg (zpow_nonneg (by norm_num) _) (Nat.cast_nonneg _)
    have c1 : c ≤ 1 := by
      have h : (N : ℝ) ≤ (2 : ℝ) ^ (21 : ℤ) := by exact_mod_cast NB
      refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have u0 := one_sub_u_nonneg
    set t1 := M.mul_rn (amax i) (lit M n) with ht1
    have t1low : (1 - u) * (a * n) ≤ t1.val := by
      rw [ht1, mul_rn_val M f3.1, ln.2]
      refine rn_ge_grid M (mul_nonneg ai0 n0) ?_
      obtain ⟨z, hz⟩ := onGrid_etaMin (mul_rn_isFin_args M f3.1).1
      exact ⟨z * n, by rw [ha, hz]; push_cast; ring⟩
    have t10 : 0 ≤ t1.val := by
      rw [ht1, mul_rn_val M f3.1, ln.2]
      exact rn_nonneg M (mul_nonneg ai0 n0)
    have T0 : 0 ≤ total.val := tn.2 f3.2
    set t2 := M.add_rn t1 total with ht2
    have t2low : (1 - u) * (t1.val + total.val) ≤ t2.val := by
      rw [ht2, add_rn_val M f2.2]
      exact rn_add_ge M (isFloat64Unbounded_val f3.1) (isFloat64Unbounded_val f3.2) (add_nonneg t10 T0)
    have t20 : 0 ≤ t2.val := le_trans (mul_nonneg u0 (add_nonneg t10 T0)) t2low
    set t3 := M.mul_rn (lit M c) t2 with ht3
    have t3low : (1 - u) * (c * t2.val) - η ≤ t3.val := by
      rw [ht3, mul_rn_val M f1.1, lc.2, ← ηh]
      exact rn_ge M (mul_nonneg c0 t20)
    have t30 : 0 ≤ t3.val := by
      rw [ht3, mul_rn_val M f1.1, lc.2]
      exact rn_nonneg M (mul_nonneg c0 t20)
    have sf : SUM_FACTOR.val = 1 + 2 ^ (-30 : ℤ) := rfl
    have sf0 : (0 : ℝ) ≤ 1 + 2 ^ (-30 : ℤ) := by norm_num
    have l : (1 - u) * (t3.val * (1 + 2 ^ (-30 : ℤ))) - η ≤ (M.mul_rn t3 SUM_FACTOR).val := by
      rw [mul_rn_val M f, sf, ← ηh]
      exact rn_ge M (mul_nonneg t30 sf0)
    set σ : ℝ := 1 + 2 ^ (-30 : ℤ) with hσ
    have σ2 : σ ≤ 2 := by rw [hσ]; norm_num
    set w : ℝ := (1 - u) ^ (n - 1) with hw
    have w0 : 0 ≤ w := pow_nonneg u0 _
    have w1 : w ≤ 1 := pow_le_one₀ u0 (by linarith [u_nonneg])
    have wlow : 1 - (2 : ℝ) ^ (-31 : ℤ) ≤ w := by
      refine le_trans ?_ (bernoulli_one_sub_u (n - 1))
      have h1 : ((n - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 22 := by exact_mod_cast le_trans (Nat.sub_le _ _) few
      have h2 := mul_le_mul_of_nonneg_right h1 u_nonneg
      have h3 : (2 : ℝ) ^ 22 * u = (2 : ℝ) ^ (-31 : ℤ) := by unfold u; norm_num
      linarith
    have main : 1 ≤ (1 - u) * (1 - u) * (1 - u) * (1 - u) * σ * (1 - (2 : ℝ) ^ (-31 : ℤ)) := by
      rw [hσ]; unfold u; norm_num
    have mono : (1 - u) * (a * n) + w * S ≤ t1.val + total.val := add_le_add t1low slow
    have h2 : (1 - u) * ((1 - u) * (a * n) + w * S) ≤ t2.val :=
      (mul_le_mul_of_nonneg_left mono u0).trans t2low
    have h3 : (1 - u) * (c * ((1 - u) * ((1 - u) * (a * n) + w * S))) - η ≤ t3.val :=
      le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 c0) u0) _) t3low
    have h4 : (1 - u) * (((1 - u) * (c * ((1 - u) * ((1 - u) * (a * n) + w * S))) - η) * σ)
        - η ≤ (M.mul_rn t3 SUM_FACTOR).val :=
      le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 sf0) u0) _) l
    set q : ℝ := (1 - u) * (1 - u) * (1 - u) * (1 - u) * σ with hq
    have q0 : 0 ≤ q := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg u0 u0) u0) u0) sf0
    have qw : 1 ≤ q * w := le_trans main (mul_le_mul_of_nonneg_left wlow q0)
    have q1 : 1 ≤ q := le_trans qw (mul_le_of_le_one_right q0 w1)
    have expand : (1 - u) * (((1 - u) * (c * ((1 - u) * ((1 - u) * (a * n) + w * S))) - η) * σ) - η
        = c * (q * (a * n) + (1 - u) * (1 - u) * (1 - u) * σ * w * S)
          - ((1 - u) * σ * η + η) := by
      rw [hq]; ring
    have S1 : c * S ≤ c * ((1 - u) * (1 - u) * (1 - u) * σ * w * S) := by
      refine mul_le_mul_of_nonneg_left (le_mul_of_one_le_left S0 ?_) c0
      have main' : 1 ≤ (1 - u) * (1 - u) * (1 - u) * σ * (1 - (2 : ℝ) ^ (-31 : ℤ)) := by
        rw [hσ]; unfold u; norm_num
      exact le_trans main' (mul_le_mul_of_nonneg_left wlow (mul_nonneg (mul_nonneg (mul_nonneg u0 u0) u0) sf0))
    have A1 : c * (a * n) ≤ c * (q * (a * n)) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (mul_nonneg ai0 n0) q1) c0
    have small : (1 - u) * σ ≤ 2 := by rw [hσ]; unfold u; norm_num
    have e2 : (1 - u) * σ * η ≤ 2 * η := mul_le_mul_of_nonneg_right small eta0
    have e3 : 3 * η ≤ (2 : ℝ) ^ (-1073 : ℤ) := by
      have a : etaMin = (2 : ℝ) ^ (-1074 : ℤ) := rfl
      have b : (2 : ℝ) ^ (-1073 : ℤ) = 2 * (2 : ℝ) ^ (-1074 : ℤ) := by
        rw [show (-1073 : ℤ) = 1 + -1074 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
      linarith only [a, b, hη, eta0]
    have tot : c * (n * a + S) = c * (a * n) + c * S := by ring
    rw [tot]
    rw [expand] at h4
    linarith only [h4, S1, A1, e2, e3]
  refine ⟨rows, fun E herm bound y => ?_⟩
  have a0 : ∀ j, 0 ≤ (amax j).val := by
    intro j
    have f3 := add_rn_isFin_args M (mul_rn_isFin_args M (mul_rn_isFin_args M (fin j)).1).2
    exact (nonneg j).2 ((Assume.torch.sum_lower M sum nonneg).2 f3.2 |>.1 j)
  refine abs_qf_le_rows E herm _ (fun i => le_trans ?_ (rows i)) y
  have c0 : (0 : ℝ) ≤ 2 ^ (-104 : ℤ) * N := mul_nonneg (zpow_nonneg (by norm_num) _) (Nat.cast_nonneg _)
  have h : ∀ j ∈ Finset.univ, ‖E i j‖ ≤ 2 ^ (-104 : ℤ) * N * ((amax i).val + (amax j).val) := by
    intro j _
    have ai := mul_nonneg c0 (a0 i)
    have aj := mul_nonneg c0 (a0 j)
    rw [mul_add]
    rcases le_total j i with h | h
    · exact (bound i j h).trans (le_add_of_nonneg_right aj)
    · have e : ‖E i j‖ = ‖E j i‖ := by rw [← herm.apply i j, norm_star]
      rw [e]
      exact (bound j i h).trans (le_add_of_nonneg_left ai)
  refine (Finset.sum_le_sum h).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The assumptions of `eliminate_fronts.no_pivots.contract` can be met: the front of order 0. -/
example (M : ArithModel) : ∃ lam, lam ∈ eliminate_fronts.no_pivots M (fun i : Fin 0 => i.elim0) 1 ∧
    (∀ i, (lam i).IsFin) := by
  obtain ⟨lam, h⟩ := eliminate_fronts.no_pivots.exists_result M (fun i : Fin 0 => i.elim0) 1
  exact ⟨lam, h, fun i => i.elim0⟩

/-- The loop over the fronts (lines 275-366): front `f` gets the complements of its children from the earlier turns. -/
def eliminate_fronts {S : Type} (nF : ℕ) (children : ℕ → List ℕ) (front : ℕ → List S → Prog S) (none : S) :
    Prog (ℕ → S) :=
  (List.range nF).foldlM (fun done f => do
    let out ← front f ((children f).map done)
    pure (Function.update done f out)) (fun _ => none)

theorem eliminate_fronts.exists_result {S : Type} (nF : ℕ) (children : ℕ → List ℕ) (front : ℕ → List S → Prog S)
    (none : S) (h : ∀ f kids, ∃ o, o ∈ front f kids) : ∃ r, r ∈ eliminate_fronts nF children front none := by
  unfold eliminate_fronts
  generalize List.range nF = l
  generalize (fun _ => none : ℕ → S) = s
  induction l generalizing s with
  | nil => exact Prog.exists_pure _
  | cons f l ih =>
    rw [List.foldlM_cons]
    exact Prog.exists_bind (Prog.exists_bind (h _ _) fun _ _ => Prog.exists_pure _) fun a _ => ih a

/-- **The loop over the fronts**: front `f` is called once, with the results of its children as they are at the end
(they come before `f` and are not changed again). -/
theorem eliminate_fronts.each_turn {S : Type} (nF : ℕ) (children : ℕ → List ℕ) (front : ℕ → List S → Prog S)
    (none : S) (earlier : ∀ f < nF, ∀ g ∈ children f, g < f) (done : ℕ → S)
    (out : done ∈ eliminate_fronts nF children front none) : ∀ f < nF, done f ∈ front f ((children f).map done) := by
  have each : ∀ f ∈ List.range nF, done f ∈ front f ((children f).map done) := by
    refine Prog.foldlM_inv (fun l d => ∀ f ∈ l, d f ∈ front f ((children f).map d)) (List.range nF)
      (fun _ => none) done ?_ (fun f hf => absurd hf List.not_mem_nil) out
    intro l₁ x l₂ t t' split ih step
    obtain ⟨o, ho, e⟩ := step
    obtain rfl : t' = Function.update t x o := e
    have before : ∀ g ∈ l₁, g < x := fun g hg =>
      (List.pairwise_append.1 (split ▸ List.pairwise_lt_range)).2.2 g hg x List.mem_cons_self
    have xn : x < nF := List.mem_range.1 (split ▸ List.mem_append_right _ List.mem_cons_self)
    have same : ∀ g ≤ x, g < nF → (children g).map (Function.update t x o) = (children g).map t := by
      intro g hg gn
      refine List.map_congr_left fun c hc => ?_
      have := earlier g gn c hc
      rw [Function.update_of_ne (by omega)]
    intro g hg
    rcases List.mem_append.1 hg with h | h
    · have gx := before g h
      rw [same g gx.le (by omega), Function.update_of_ne (by omega)]
      exact ih g h
    · obtain rfl := List.mem_singleton.1 h
      rw [same g le_rfl xn, Function.update_self]
      exact ho
  exact fun f h => each f (List.mem_range.2 h)

/-- **The sum over all fronts**, for any turn: the complements cancel (page, Why, "All fronts together"), at one vector
`x`. `value s` is the value at `x` of a complement, `neg s` the sum of `|c_j(x)|^2` of the front that left `s`, `piv s`
the sum of `g_p |x_p|^2` over its pivots, `leaf f` the value of the leaves of front `f`. `once`: each front but the last
is a part of exactly one front. -/
theorem eliminate_fronts.telescope {S : Type} (nF : ℕ) (children : ℕ → List ℕ) (leaf : ℕ → ℝ) (value neg piv : S → ℝ)
    (some_front : 0 < nF) (once : ((List.range nF).flatMap children).Perm (List.range (nF - 1))) (done : ℕ → S)
    (one_front : ∀ f < nF, piv (done f) + value (done f)
      ≤ leaf f + ((children f).map fun g => value (done g)).sum + neg (done f)) :
    (∑ f ∈ Finset.range nF, piv (done f)) + value (done (nF - 1))
      ≤ (∑ f ∈ Finset.range nF, leaf f) + ∑ f ∈ Finset.range nF, neg (done f) := by
  have sum := Finset.sum_le_sum fun f (hf : f ∈ Finset.range nF) => one_front f (Finset.mem_range.1 hf)
  simp only [Finset.sum_add_distrib] at sum
  have list : ∀ (g : ℕ → ℝ) (m : ℕ), ∑ f ∈ Finset.range m, g f = ((List.range m).map g).sum := by
    intro g m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih]; simp
  have kids : ∑ f ∈ Finset.range nF, ((children f).map fun g => value (done g)).sum
      = ∑ g ∈ Finset.range (nF - 1), value (done g) := by
    rw [list, list (fun g => value (done g))]
    have h := (once.map (value ∘ done)).sum_eq
    rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map] at h
    exact h
  have last : ∑ f ∈ Finset.range nF, value (done f)
      = ∑ g ∈ Finset.range (nF - 1), value (done g) + value (done (nF - 1)) := by
    conv_lhs => rw [show nF = (nF - 1) + 1 by omega]
    rw [Finset.sum_range_succ]
  rw [kids, last] at sum
  linarith

/-- **`eliminate_fronts`: the inequality (E) for a part of a tree** (page, "A part of a tree"; `only`, `external`,
`finished`, lines 103-106, 130-131 and 252-260). `O` are the fronts that are done here. `done g` is the complement of
front `g`: made here if `g` is in `O`, else handed in by `external`. `once`: no complement is a part of two fronts of
`O` (`symbolic_fronts`). Concludes: (E) with the leaves of these fronts and the complements from outside on one side, and
the complements that no front of `O` takes (those given away by `finished`, or the root) on the other. -/
theorem eliminate_fronts.part {S : Type} (O : Finset ℕ) (children : ℕ → List ℕ) (leaf : ℕ → ℝ) (value neg piv : S → ℝ)
    (once : (O.toList.flatMap children).Nodup) (done : ℕ → S)
    (one_front : ∀ f ∈ O, piv (done f) + value (done f)
      ≤ leaf f + ((children f).map fun g => value (done g)).sum + neg (done f)) :
    (∑ f ∈ O, piv (done f)) + ∑ g ∈ O \ (O.toList.flatMap children).toFinset, value (done g)
      ≤ (∑ f ∈ O, leaf f) + (∑ g ∈ (O.toList.flatMap children).toFinset \ O, value (done g))
        + ∑ f ∈ O, neg (done f) := by
  set K := (O.toList.flatMap children).toFinset with hK
  have kids : ∑ f ∈ O, ((children f).map fun g => value (done g)).sum = ∑ g ∈ K, value (done g) := by
    rw [hK, List.sum_toFinset _ once, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map,
      ← Finset.sum_map_toList]
    rfl
  have sum := Finset.sum_le_sum one_front
  simp only [Finset.sum_add_distrib] at sum
  rw [kids] at sum
  have a := Finset.sum_inter_add_sum_sdiff O K fun g => value (done g)
  have b := Finset.sum_inter_add_sum_sdiff K O fun g => value (done g)
  rw [Finset.inter_comm] at b
  linarith

/-! ## One turn of the loop (lines 281-361)

A turn takes a front with `k` pivots and `m` further unknowns. Its matrix in the units of the input is
`A = D_p (herm Z - diag loss) D_p` (`frontMatrix`): `Z` the exact sum of its parts, `loss` their losses. A turn leaves a
`Left`: what the pivot terms and the negative columns contribute, and the stored form of the complement. -/

/-- What a turn leaves. `ids`: the unknowns of its front, the first `k` of them pivots. `weight i`: the factor of
`|x|^2` of unknown `ids i` in the pivot terms (0 on the unknowns that are kept). `vec c`: the functional of the `c`-th
column. `form`: the complement. `weight` and `vec` are exact numbers of the proof; the program keeps only `form`. -/
structure eliminate_fronts.Left where
  n : ℕ
  k : ℕ
  m : ℕ
  ids : Fin n → ℕ
  weight : Fin n → ℝ
  cnt : ℕ
  vec : Fin cnt → Fin n → ℂ
  form : Cells.StoredForm m

namespace eliminate_fronts.Left

/-- `x* S x` of the complement. -/
noncomputable def value (s : eliminate_fronts.Left) (x : ℕ → ℂ) : ℝ := qf s.form.value (x ∘ s.form.ids)

/-- The pivot terms. -/
noncomputable def piv (s : eliminate_fronts.Left) (x : ℕ → ℂ) : ℝ := ∑ i, s.weight i * ‖x (s.ids i)‖ ^ 2

/-- The squares of the negative functionals. -/
noncomputable def neg (s : eliminate_fronts.Left) (x : ℕ → ℂ) : ℝ := ∑ c, ‖star (s.vec c) ⬝ᵥ (x ∘ s.ids)‖ ^ 2

/-- Finite losses `> 0`, no negative weight, and a positive weight on every pivot. -/
def Good (s : eliminate_fronts.Left) : Prop :=
  (∀ i, (s.form.loss i).IsFin ∧ 0 < (s.form.loss i).val) ∧ (∀ i, 0 ≤ s.weight i) ∧
    ∀ i : Fin s.n, (i : ℕ) < s.k → 0 < s.weight i

/-- The empty complement. -/
def empty : eliminate_fronts.Left :=
  ⟨0, 0, 0, Fin.elim0, Fin.elim0, 0, Fin.elim0, ⟨Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0⟩⟩

end eliminate_fronts.Left

/-- `D_e = diag (2^(e_i))`. -/
noncomputable def units {n : ℕ} (e : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun i => (2 : ℂ) ^ e i

/-- The matrix of a front in the units of the input. -/
noncomputable def eliminate_fronts.frontMatrix {n : ℕ} (p : Fin n → ℤ) (Z : Fin n → Fin n → ℂ) (loss : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  units p * (herm Z - Matrix.diagonal fun i => (loss i : ℂ)) * units p

private lemma units_herm {n : ℕ} (e : Fin n → ℤ) : (units e)ᴴ = units e := by
  unfold units
  rw [Matrix.diagonal_conjTranspose]
  congr 1; funext i
  simp [Pi.star_apply]

private lemma units_mulVec {n : ℕ} (e : Fin n → ℤ) (z : Fin n → ℂ) :
    units e *ᵥ z = fun i => (2 : ℂ) ^ e i * z i := by
  funext i; exact Matrix.mulVec_diagonal _ _ i

private lemma qf_units {n : ℕ} (e : Fin n → ℤ) (A : Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ) :
    qf (units e * A * units e) z = qf A (fun i => (2 : ℂ) ^ e i * z i) := by
  have h := qf_conj A (units e) z
  rwa [units_herm, units_mulVec] at h

private lemma two_cancel (a : ℤ) (z : ℂ) : (2 : ℂ) ^ a * ((2 : ℂ) ^ (-a) * z) = z := by
  rw [← mul_assoc, ← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero, one_mul]

private lemma norm_two_zpow_sq (a : ℤ) (z : ℂ) : ‖(2 : ℂ) ^ a * z‖ ^ 2 = (4 : ℝ) ^ a * ‖z‖ ^ 2 := by
  rw [norm_mul, norm_zpow, Complex.norm_ofNat, mul_pow]
  congr 1
  rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_zpow, sq]

/-- **From the scale of the front to the units of the input.** `ElimIneq` for a matrix `Mx` in the scale `p`, below the
front matrix `A`, and a form `T` below the complement `S`. -/
private lemma close_turn {n m c : ℕ} (keep : Fin m → Fin n) (p : Fin n → ℤ) (A Mx : Matrix (Fin n) (Fin n) ℂ)
    (f : Fin c → Fin n → ℂ) (g : Fin n → ℝ) (S T : Matrix (Fin m) (Fin m) ℂ) (E : Cells.ElimIneq Mx f g keep S)
    (low : ∀ y, qf Mx y ≤ qf A (fun i => (2 : ℂ) ^ (-p i) * y i))
    (form : ∀ z, qf T z ≤ qf S (fun j => (2 : ℂ) ^ p (keep j) * z j)) (z : Fin n → ℂ) :
    ∑ i, (if i ∈ Finset.univ.image keep then 0 else g i * (4 : ℝ) ^ p i) * ‖z i‖ ^ 2 + qf T (z ∘ keep)
      ≤ qf A z + ∑ j, ‖star (fun i => f j i * (2 : ℂ) ^ p i) ⬝ᵥ z‖ ^ 2 := by
  set y : Fin n → ℂ := fun i => (2 : ℂ) ^ p i * z i with hy
  have h := E.2 y
  have a : qf Mx y ≤ qf A z := by
    refine (low y).trans_eq (congrArg (qf A) (funext fun i => ?_))
    change (2 : ℂ) ^ (-p i) * ((2 : ℂ) ^ p i * z i) = z i
    rw [← mul_assoc, ← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero, one_mul]
  have b : qf T (z ∘ keep) ≤ qf S (y ∘ keep) := form (z ∘ keep)
  have s : ∑ i, (if i ∈ Finset.univ.image keep then 0 else g i * (4 : ℝ) ^ p i) * ‖z i‖ ^ 2
      = ∑ i ∈ (Finset.univ.image keep)ᶜ, g i * ‖y i‖ ^ 2 := by
    rw [Finset.compl_eq_univ_sdiff, Finset.sdiff_eq_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases q : i ∈ Finset.univ.image keep
    · rw [if_pos q, if_neg (not_not.2 q), zero_mul]
    · rw [if_neg q, if_pos q, hy]
      dsimp only
      rw [norm_two_zpow_sq, mul_assoc]
  have v : ∀ j, star (fun i => f j i * (2 : ℂ) ^ p i) ⬝ᵥ z = star (f j) ⬝ᵥ y := by
    intro j
    refine Finset.sum_congr rfl fun i _ => ?_
    have r : star ((2 : ℂ) ^ p i) = (2 : ℂ) ^ p i := by simp
    simp only [Pi.star_apply, star_mul', r, hy]
    ring
  have vs : ∑ j, ‖star (fun i => f j i * (2 : ℂ) ^ p i) ⬝ᵥ z‖ ^ 2 = ∑ j, ‖star (f j) ⬝ᵥ y‖ ^ 2 :=
    Finset.sum_congr rfl fun j _ => by rw [v j]
  rw [s, vs]
  linarith

/-! ### Packing the complement -/

/-- Word `h`, word `l` of one part of an entry: the kernel `pack_rows` with 92 bits and no report. -/
noncomputable def eliminate_fronts.pack_word (M : ArithModel) (h l : Float64Val) : Prog ℤ := do
  let o := elimination.kernels.factor.pack_rows M 92 94 false true h l
  Prog.require (¬ o.bad)
  pure (arith.kernels.residue_product.word_int 3 o.words)

/-- The whole numbers of an entry: real and imaginary part. -/
noncomputable def eliminate_fronts.pack_pair (M : ArithModel) : {κ : Kind} → PairOf κ → Prog (ℤ × ℤ)
  | .real, ⟨h, l⟩ => do
    let re ← eliminate_fronts.pack_word M h l
    pure (re, 0)
  | .complex, ⟨h, l⟩ => do
    let re ← eliminate_fronts.pack_word M h.1 l.1
    let im ← eliminate_fronts.pack_word M h.2 l.2
    pure (re, im)

/-- `pack_form` of a complement (`stored_forms._pack_form`): a proposal `d ≥ 0` of further units and the scaled pair
(`rescale`: `_candidate_units`, `scale_pow2`), the whole numbers of the lower triangle, and the losses. -/
noncomputable def eliminate_fronts.pack (M : ArithModel) (cx : Bool) {κ : Kind} {m : ℕ}
    (rescale : PairMat κ m m → Prog ((Fin m → ℤ) × PairMat κ m m)) (ids : Fin m → ℕ) (e : Fin m → ℤ)
    (sur : Option (Fin m → Float64Val)) (H : PairMat κ m m) : Prog (Cells.StoredForm m) := do
  let r ← rescale H
  let N ← Prog.each fun i : Fin m => Prog.each fun j : Fin m =>
    if j ≤ i then eliminate_fronts.pack_pair M (r.2 i j) else pure (0, 0)
  pure ⟨ids, N, fun i => e i + r.1 i, fun i => elimination.stored_forms._pack_form M cx m
    (decide (∃ i, r.1 i ≠ 0)) (arith.residue_product.exact_pow2 (-2 * r.1 i)) (sur.map fun l => l i)⟩

/-- What is used of the proposal of units and of the scaling: the further units are `≥ 0`; if all are 0 the pair is not
touched; else `|2 d| ≤ 900`, and a scaled entry that is finite comes from a finite one, to `2^-1074`
(`_candidate_units` only raises; `scale_pow2_kernel.contract`). -/
def eliminate_fronts.Rescales {κ : Kind} {m : ℕ}
    (rescale : PairMat κ m m → Prog ((Fin m → ℤ) × PairMat κ m m)) : Prop :=
  ∀ H, ∀ r ∈ rescale H, (∀ i, 0 ≤ r.1 i) ∧ ((∀ i, r.1 i = 0) → r.2 = H) ∧
    ((∃ i, r.1 i ≠ 0) → (∀ i, |2 * r.1 i| ≤ 900) ∧ ∀ i j, j ≤ i → (r.2 i j).IsFin → (H i j).IsFin ∧
      |(r.2 i j).val.re - (H i j).val.re * 2 ^ (-r.1 i) * 2 ^ (-r.1 j)| ≤ 2 ^ (-1074 : ℤ) ∧
      |(r.2 i j).val.im - (H i j).val.im * 2 ^ (-r.1 i) * 2 ^ (-r.1 j)| ≤ 2 ^ (-1074 : ℤ))

/-- No further units satisfies `Rescales`. -/
example {κ : Kind} {m : ℕ} : eliminate_fronts.Rescales (κ := κ) (m := m) fun H => pure (fun _ => 0, H) := by
  intro H r h
  obtain rfl := Prog.mem_pure.1 h
  exact ⟨fun _ => le_rfl, fun _ => rfl, fun ⟨_, h⟩ => absurd rfl h⟩

private lemma pack_word_spec (M : ArithModel) {h l : Float64Val} {N : ℤ} (out : N ∈ eliminate_fronts.pack_word M h l) :
    h.IsFin ∧ l.IsFin ∧ |(N : ℝ) - (h.val + l.val) * 2 ^ (92 : ℤ)| ≤ 1 := by
  obtain ⟨_, good, e⟩ := out
  obtain rfl : N = _ := e
  have c := elimination.kernels.factor.pack_rows.contract M (s := 92) (bits := 94) (by norm_num) (by norm_num)
    (by norm_num) le_rfl false true h l
  obtain ⟨hf, lf, -, -, close, -⟩ := c.2 rfl good
  exact ⟨hf, lf, by rw [abs_sub_comm]; exact close⟩

private lemma pack_pair_spec (M : ArithModel) {κ : Kind} (w : PairOf κ) (N : ℤ × ℤ)
    (out : N ∈ eliminate_fronts.pack_pair M w) :
    w.IsFin ∧ |(N.1 : ℝ) - w.val.re * 2 ^ (92 : ℤ)| ≤ 1 ∧ |(N.2 : ℝ) - w.val.im * 2 ^ (92 : ℤ)| ≤ 1 ∧
      (κ = .real → N.2 = 0) := by
  cases κ with
  | real =>
    obtain ⟨h, l⟩ := w
    obtain ⟨a, ha, e⟩ := out
    obtain rfl : N = (a, 0) := e
    obtain ⟨hf, lf, c⟩ := pack_word_spec M ha
    have v : (PairOf.val (k := .real) ⟨h, l⟩) = ((Float64Val.val h : ℝ) : ℂ) + ((Float64Val.val l : ℝ) : ℂ) := rfl
    refine ⟨⟨hf, lf⟩, ?_, ?_, fun _ => rfl⟩
    · rw [v]; simpa using c
    · rw [v]; simp
  | complex =>
    obtain ⟨h, l⟩ := w
    obtain ⟨a, ha, b, hb, e⟩ := out
    obtain rfl : N = (a, b) := e
    obtain ⟨hf1, lf1, c1⟩ := pack_word_spec M ha
    obtain ⟨hf2, lf2, c2⟩ := pack_word_spec M hb
    refine ⟨⟨⟨hf1, hf2⟩, ⟨lf1, lf2⟩⟩, c1, c2, fun h => by cases h⟩

private lemma finite_le (M : ArithModel) {x : ℝ} {E : ℤ} (x0 : 0 ≤ x) (lo : -1074 ≤ E) (hi : E ≤ 1023)
    (h : x ≤ 2 ^ E) : |M.rn x| ≤ omegaMax ∧ 0 ≤ M.rn x ∧ M.rn x ≤ 2 ^ E := by
  have a := rn_le_of_le M (isFloat64Unbounded_zpow lo) h
  have b := rn_nonneg M x0
  exact ⟨by rw [abs_of_nonneg b]; exact a.trans (two_zpow_le_omegaMax hi), b, a⟩

private lemma mul_le (M : ArithModel) {a b : Float64Val} (fa : a.IsFin) (fb : b.IsFin) {A B : ℤ} (a0 : 0 ≤ a.val)
    (b0 : 0 ≤ b.val) (ha : a.val ≤ 2 ^ A) (hb : b.val ≤ 2 ^ B) (lo : -1074 ≤ A + B) (hi : A + B ≤ 1023) :
    (M.mul_rn a b).IsFin ∧ 0 ≤ (M.mul_rn a b).val ∧ (M.mul_rn a b).val ≤ 2 ^ (A + B) := by
  have le : a.val * b.val ≤ 2 ^ (A + B) := by
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; exact mul_le_mul ha hb b0 (by positivity)
  obtain ⟨h1, h2, h3⟩ := finite_le M (mul_nonneg a0 b0) lo hi le
  have fin : (M.mul_rn a b).IsFin := (mul_rn_isFin_iff M).2 ⟨fa, fb, h1⟩
  rw [mul_rn_val M fin]; exact ⟨fin, h2, h3⟩

private lemma add_le (M : ArithModel) {a b : Float64Val} (fa : a.IsFin) (fb : b.IsFin) {C : ℤ} (a0 : 0 ≤ a.val)
    (b0 : 0 ≤ b.val) (ha : a.val ≤ 2 ^ C) (hb : b.val ≤ 2 ^ C) (lo : -1074 ≤ C + 1) (hi : C + 1 ≤ 1023) :
    (M.add_rn a b).IsFin ∧ 0 ≤ (M.add_rn a b).val ∧ (M.add_rn a b).val ≤ 2 ^ (C + 1) := by
  have le : a.val + b.val ≤ 2 ^ (C + 1) := by
    rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; linarith
  obtain ⟨h1, h2, h3⟩ := finite_le M (add_nonneg a0 b0) lo hi le
  have fin : (M.add_rn a b).IsFin := (add_rn_isFin_iff M).2 ⟨fa, fb, h1⟩
  rw [add_rn_val M fin]; exact ⟨fin, h2, h3⟩

/-- The stored loss of a row is finite if the loss that goes in is at most `2^744`. -/
private lemma loss_finite (M : ArithModel) (cx : Bool) {m : ℕ} (small : m * (cx.toNat + 1) < 2 ^ 53)
    (scaled : Bool) (d : ℤ) (d0 : 0 ≤ d) (d9 : |2 * d| ≤ 900) (l : Float64Val) (lf : l.IsFin) (l0 : 0 ≤ l.val)
    (lb : l.val ≤ 2 ^ (744 : ℤ)) :
    (elimination.stored_forms._pack_form M cx m scaled (arith.residue_product.exact_pow2 (-2 * d))
      (some l)).IsFin := by
  have one0 : (0 : ℝ) ≤ float64One.val := by rw [val_float64One]; norm_num
  have onef : float64One.IsFin := by unfold float64One; trivial
  have one1 : float64One.val ≤ 2 ^ (0 : ℤ) := by rw [val_float64One, zpow_zero]
  have d900 := abs_le.1 d9
  obtain ⟨invf, invv⟩ := (arith.residue_product.exact_pow2.contract (-2 * d)).1 (by omega) (by omega)
  have inv0 : 0 ≤ (arith.residue_product.exact_pow2 (-2 * d)).val := by rw [invv]; positivity
  have inv1 : (arith.residue_product.exact_pow2 (-2 * d)).val ≤ 2 ^ (0 : ℤ) := by
    rw [invv]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have sff : SUM_FACTOR.IsFin := by unfold SUM_FACTOR; trivial
  have sfv : SUM_FACTOR.val = 1 + 2 ^ (-30 : ℤ) := rfl
  have sf0 : 0 ≤ SUM_FACTOR.val := by rw [sfv]; positivity
  have sf1 : SUM_FACTOR.val ≤ 2 ^ (1 : ℤ) := by rw [sfv]; norm_num
  have uff : elimination.stored_forms.UNDERFLOW_FLOOR.IsFin := by
    unfold elimination.stored_forms.UNDERFLOW_FLOOR; trivial
  have ufv : elimination.stored_forms.UNDERFLOW_FLOOR.val = 2 ^ (-900 : ℤ) := rfl
  set g := elimination.stored_forms.grid M cx m with hg
  have gr : IsFloat64 (((m * (cx.toNat + 1) : ℕ) : ℝ) * 2 ^ (-92 : ℤ)) :=
    dyadic _ (-92) small (by norm_num) (by norm_num)
  have gl := lit_exact M gr
  have gf : g.IsFin := gl.1
  have gv : g.val = ((m * (cx.toNat + 1) : ℕ) : ℝ) * 2 ^ (-92 : ℤ) := gl.2
  have g0 : 0 ≤ g.val := by rw [gv]; positivity
  have g1 : g.val ≤ 2 ^ (-39 : ℤ) := by
    have c : ((m * (cx.toNat + 1) : ℕ) : ℝ) ≤ 2 ^ (53 : ℤ) := by exact_mod_cast small.le
    rw [gv]
    refine (mul_le_mul_of_nonneg_right c (by positivity)).trans_eq ?_
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  obtain ⟨gmf, gm0, gm1⟩ := mul_le M gf onef g0 one0 g1 one1 (by norm_num) (by norm_num)
  have key : ∀ v : Float64Val, v.IsFin → 0 ≤ v.val → v.val ≤ 2 ^ (746 : ℤ) →
      (M.mul_rn (M.add_rn v (M.mul_rn g float64One)) SUM_FACTOR).IsFin := by
    intro v vf v0 v1
    obtain ⟨af, a0, a1⟩ := add_le M vf gmf v0 gm0 v1
      (gm1.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))) (by norm_num) (by norm_num)
    exact (mul_le M af sff a0 sf0 a1 sf1 (by norm_num) (by norm_num)).1
  unfold elimination.stored_forms._pack_form
  dsimp only
  rw [← hg]
  cases scaled with
  | false =>
    simp only [Bool.false_eq_true, if_false, Option.getD_some]
    exact key l lf l0 (lb.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  | true =>
    simp only [if_true, Option.map_some, Option.getD_some]
    obtain ⟨af, a0, a1⟩ := mul_le M lf invf l0 inv0 lb inv1 (by norm_num) (by norm_num)
    obtain ⟨bf, b0, b1⟩ := mul_le M af sff a0 sf0 a1 sf1 (by norm_num) (by norm_num)
    obtain ⟨cf, c0, c1⟩ := add_le (C := 745) M bf uff b0 (by rw [ufv]; positivity)
      (b1.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
      (by rw [ufv]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
    exact key _ cf c0 (c1.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))

/-- **What `pack` gives**: the lower triangle of the pair was finite, the losses are finite and positive, and the stored
form lies below `D_e (herm C' - diag (λ + 2^-1073)) D_e` (`_pack_form.contract`; `λ = 0` if no losses go in). -/
private lemma pack_spec (M : ArithModel) (cx : Bool) {κ : Kind} (cx_eq : cx = true ↔ κ = .complex) {m : ℕ}
    (rescale : PairMat κ m m → Prog ((Fin m → ℤ) × PairMat κ m m)) (rescales : eliminate_fronts.Rescales rescale)
    (ids : Fin m → ℕ) (e : Fin m → ℤ) (sur : Option (Fin m → Float64Val)) (H : PairMat κ m m)
    (small : m * (cx.toNat + 1) < 2 ^ 53)
    (lam_ok : ∀ l ∈ sur, ∀ i, (l i).IsFin ∧ 0 ≤ (l i).val ∧ (l i).val ≤ 2 ^ (744 : ℤ))
    (form : Cells.StoredForm m) (out : form ∈ eliminate_fronts.pack M cx rescale ids e sur H) :
    form.ids = ids ∧ (∀ i j, j ≤ i → (H i j).IsFin) ∧
    (∀ i, (form.loss i).IsFin ∧ 0 < (form.loss i).val) ∧
    ∀ z, qf form.value z ≤ qf (units e * (H.herm - Matrix.diagonal fun i =>
      (((match sur with | some l => (l i).val | none => 0) + 2 ^ (-1073 : ℤ) : ℝ) : ℂ)) * units e) z := by
  obtain ⟨⟨d, H'⟩, r, N, hN, ef⟩ := out
  obtain rfl : form = _ := ef
  dsimp only at hN ⊢
  obtain ⟨d0, same, moved⟩ := rescales H _ r
  dsimp only at d0 same moved
  have words : ∀ i j, j ≤ i → N i j ∈ eliminate_fronts.pack_pair M (H' i j) := by
    intro i j h
    have := hN i j
    dsimp only at this
    rwa [if_pos h] at this
  have spec := fun i j h => pack_pair_spec M (H' i j) (N i j) (words i j h)
  have zero : ¬ (∃ i, d i ≠ 0) → H' = H ∧ ∀ i, d i = 0 := fun h => by
    have z : ∀ i, d i = 0 := fun i => by_contra fun c => h ⟨i, c⟩
    exact ⟨same z, z⟩
  have Hfin : ∀ i j, j ≤ i → (H i j).IsFin := by
    intro i j h
    by_cases c : ∃ i, d i ≠ 0
    · exact ((moved c).2 i j h (spec i j h).1).1
    · rw [← (zero c).1]; exact (spec i j h).1
  have d9 : ∀ i, |2 * d i| ≤ 900 := by
    intro i
    by_cases c : ∃ i, d i ≠ 0
    · exact (moved c).1 i
    · rw [(zero c).2 i]; simp
  have con := elimination.stored_forms._pack_form.contract M κ cx cx_eq H ids (some e) d (decide (∃ i, d i ≠ 0))
    (by simp) H' (fun i => arith.residue_product.exact_pow2 (-2 * d i)) sur N small
    (fun l hl i _ => (lam_ok l hl i).2.1) (fun _ => d0) (fun h => (zero (of_decide_eq_false h)).1)
    (fun h => ⟨(moved (of_decide_eq_true h)).1, fun i j c => ((moved (of_decide_eq_true h)).2 i j c (spec i j c).1).2⟩)
    (fun _ i => by
      have h := abs_le.1 (d9 i)
      obtain ⟨f, v⟩ := (arith.residue_product.exact_pow2.contract (-2 * d i)).1 (by omega) (by omega)
      refine ⟨f, ?_⟩
      rw [v, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; ring)
    (fun i j h => (spec i j h).2)
  dsimp only at con
  obtain ⟨c1, c2⟩ := con
  have fins : ∀ i, (elimination.stored_forms._pack_form M cx m (decide (∃ i, d i ≠ 0))
      (arith.residue_product.exact_pow2 (-2 * d i)) (sur.map fun l => l i)).IsFin := by
    cases sur with
    | none => exact c1 rfl
    | some l =>
      intro i
      obtain ⟨lf, l0, lb⟩ := lam_ok l rfl i
      exact loss_finite M cx small _ (d i) (d0 i) (d9 i) (l i) lf l0 lb
  obtain ⟨psd, pos, above⟩ := c2 fins
  refine ⟨rfl, Hfin, fun i => ⟨fins i, ?_⟩, fun z => ?_⟩
  · cases hs : sur with
    | none =>
      have := (pos i hs).1
      rwa [hs] at this
    | some l =>
      have a := above i (by rw [hs]; rfl)
      rw [hs] at a
      obtain ⟨-, l0, -⟩ := lam_ok l hs i
      exact lt_of_le_of_lt (mul_nonneg l0 (by positivity)) a
  · have h := psd.re_dotProduct_nonneg z
    have F : (Matrix.diagonal fun i => (2 : ℂ) ^ e i) = units e := rfl
    rw [F] at h
    have q : ∀ B V : Matrix (Fin m) (Fin m) ℂ, 0 ≤ RCLike.re (star z ⬝ᵥ ((B - V) *ᵥ z)) → qf V z ≤ qf B z := by
      intro B V h
      have h' : 0 ≤ qf (B - V) z := h
      rw [qf_sub'] at h'
      linarith
    exact q _ _ h

/-! ### The data of a front -/

/-- The words of the numbers that are added: one part for a real run, two for a complex one. -/
def eliminate_fronts.parts : Kind → ℕ
  | .real => 1
  | .complex => 2

/-- A pair of words for each part, as a pair `(high, low)` of numbers. -/
def eliminate_fronts.word : {κ : Kind} → (Fin (eliminate_fronts.parts κ) → Float64Val × Float64Val) → PairOf κ
  | .real, t => ⟨(t ⟨0, Nat.one_pos⟩).1, (t ⟨0, Nat.one_pos⟩).2⟩
  | .complex, t => ⟨((t ⟨0, Nat.two_pos⟩).1, (t ⟨1, Nat.one_lt_two⟩).1),
      ((t ⟨0, Nat.two_pos⟩).2, (t ⟨1, Nat.one_lt_two⟩).2)⟩

/-- What is gathered for one front from its leaves and the complements of its children: for each place the numbers that
are added (`adds`), the losses of the stored forms (`forms`), the proposal `p`, the sizes `amax` and the number `N` of
parts that `assemble` finds. -/
structure eliminate_fronts.Gathered (κ : Kind) where
  adds : ℕ → ℕ → List (Fin (eliminate_fronts.parts κ) → Float64Val × Float64Val)
  forms : List (ℕ → Option (Float64Val × ℤ))
  p : ℕ → ℤ
  amax : ℕ → Float64Val
  N : ℕ

/-- The front matrix of gathered data, of order `n`. -/
noncomputable def eliminate_fronts.Gathered.matrix {κ : Kind} (g : eliminate_fronts.Gathered κ) (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ :=
  eliminate_fronts.frontMatrix (fun i : Fin n => g.p i)
    (fun i j : Fin n => ((g.adds i j).map fun x => (eliminate_fronts.word x).val).sum)
    (fun i : Fin n => exact_loss g.forms g.p i)

/-- **The facts about the gathered data**, each with its supplier. The first nine are the hypotheses of
`eliminate_fronts.assemble.contract` (see there). Further:
* `sizes`: `amax` is finite, `≥ 0` and at most `2^720` (the words that are added are at most `2^695`;
  `unpack_rows.contract`, `add_lower.contract`);
* `real_diag`: the imaginary words that are added on the diagonal are 0 (the diagonal of a leaf and of a stored form is
  real: page, `assemble`, Assumes). -/
structure eliminate_fronts.Supplied (M : ArithModel) {κ : Kind} (n : ℕ) (g : eliminate_fronts.Gathered κ) : Prop where
  NB : g.N ≤ 2 ^ 21
  len : ∀ i j, (g.adds i j).length ≤ g.N
  words : ∀ i j, ∀ x ∈ g.adds i j, ∀ c, (x c).1.IsFin ∧ (x c).2.IsFin ∧ |(x c).1.val| ≤ 2 ^ (695 : ℤ)
  low : ∀ i j, ∀ pre x post, g.adds i j = pre ++ x :: post → LowWords pre x
  top : ∀ i j, j ≤ i → ∀ pre x post, g.adds i j = pre ++ x :: post →
    ∑ c, (|(entry_sum M pre c).1.val| + |(x c).1.val|) ≤ (1 + 2 ^ (-20 : ℤ)) * (g.amax i).val
  few : g.forms.length ≤ 2 ^ 20
  sur_nonneg : ∀ i, ∀ S ∈ g.forms, ∀ t, S i = some t → NonNegOrInf t.1
  no_underflow : ∀ i, ∀ S ∈ g.forms, ∀ t, S i = some t → -304 ≤ t.2 - g.p i ∨ t.1.val ≤ 2 ^ (150 : ℤ)
  sizes : ∀ i, (g.amax i).IsFin ∧ 0 ≤ (g.amax i).val ∧ (g.amax i).val ≤ 2 ^ (720 : ℤ)
  real_diag : ∀ i, ∀ x ∈ g.adds i i, ∀ c : Fin (eliminate_fronts.parts κ), (c : ℕ) ≠ 0 →
    x c = (float64Zero, float64Zero)

/-- The facts can be met: a front to which nothing is added. -/
example (M : ArithModel) (κ : Kind) (n : ℕ) :
    eliminate_fronts.Supplied M n (κ := κ) ⟨fun _ _ => [], [], fun _ => 0, fun _ => float64Zero, 0⟩ := by
  refine ⟨Nat.zero_le _, fun _ _ => le_rfl, fun _ _ x h => absurd h List.not_mem_nil, fun _ _ pre x post h => ?_,
    fun _ _ _ pre x post h => ?_, Nat.zero_le _, fun _ S h => absurd h List.not_mem_nil,
    fun _ S h => absurd h List.not_mem_nil, fun _ => ⟨isFin_float64Zero, val_float64Zero.symm.le, ?_⟩,
    fun _ x h => absurd h List.not_mem_nil⟩
  · simp at h
  · simp at h
  · rw [val_float64Zero]; positivity

private lemma sum_ofReal {α : Type} (L : List α) (g : α → ℝ) :
    (L.map fun x => (g x : ℂ)).sum = ((L.map g).sum : ℂ) := by
  induction L with
  | nil => simp
  | cons x L ih => rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, Complex.ofReal_add]

private lemma sum_pairs {α : Type} (L : List α) (g h : α → ℝ) :
    (L.map fun x => (⟨g x, h x⟩ : ℂ)).sum = ⟨(L.map g).sum, (L.map h).sum⟩ := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [List.map_cons, List.sum_cons, ih]
    apply Complex.ext <;> simp

private lemma word_sum {κ : Kind} (T : Fin (eliminate_fronts.parts κ) → Float64Val × Float64Val)
    (L : List (Fin (eliminate_fronts.parts κ) → Float64Val × Float64Val)) (loss : ℝ) (q : Prop) [Decidable q] :
    abs1 ((L.map fun x => (eliminate_fronts.word x).val).sum - (if q then (loss : ℂ) else 0)
        - (eliminate_fronts.word T).val)
      ≤ ∑ c : Fin (eliminate_fronts.parts κ), |(T c).1.val + (T c).2.val
          - ((L.map fun x => (x c).1.val + (x c).2.val).sum - (if q ∧ (c : ℕ) = 0 then loss else 0))| := by
  cases κ with
  | real =>
    set c0 : Fin (eliminate_fronts.parts .real) := ⟨0, Nat.one_pos⟩ with hc0
    have v : (L.map fun x => (eliminate_fronts.word x).val)
        = L.map fun x => (((x c0).1.val + (x c0).2.val : ℝ) : ℂ) :=
      List.map_congr_left fun x _ => by rw [Complex.ofReal_add]; rfl
    have t : (eliminate_fronts.word T).val = (((T c0).1.val + (T c0).2.val : ℝ) : ℂ) := by
      rw [Complex.ofReal_add]; rfl
    have one : ∀ F : Fin (eliminate_fronts.parts .real) → ℝ, ∑ c, F c = F c0 := fun F => Fin.sum_univ_one F
    have i : (if q then (loss : ℂ) else 0) = ((if q then loss else 0 : ℝ) : ℂ) := by split <;> simp
    have c : (q ∧ (c0 : ℕ) = 0) ↔ q := by simp [hc0]
    rw [one, v, sum_ofReal L fun x => (x c0).1.val + (x c0).2.val, t]
    simp only [i, c, ← Complex.ofReal_sub, abs1, Complex.ofReal_re, Complex.ofReal_im, abs_zero, add_zero]
    exact (abs_sub_comm _ _).le
  | complex =>
    set c0 : Fin (eliminate_fronts.parts .complex) := ⟨0, Nat.two_pos⟩ with hc0
    set c1 : Fin (eliminate_fronts.parts .complex) := ⟨1, Nat.one_lt_two⟩ with hc1
    have v : (L.map fun x => (eliminate_fronts.word x).val)
        = L.map fun x => (⟨(x c0).1.val + (x c0).2.val, (x c1).1.val + (x c1).2.val⟩ : ℂ) :=
      List.map_congr_left fun x _ => by apply Complex.ext <;> rfl
    have t : (eliminate_fronts.word T).val
        = (⟨(T c0).1.val + (T c0).2.val, (T c1).1.val + (T c1).2.val⟩ : ℂ) := by apply Complex.ext <;> rfl
    have two : ∀ F : Fin (eliminate_fronts.parts .complex) → ℝ, ∑ c, F c = F c0 + F c1 := fun F => Fin.sum_univ_two F
    have q0 : (q ∧ (c0 : ℕ) = 0) ↔ q := by simp [hc0]
    have q1 : ¬ (q ∧ (c1 : ℕ) = 0) := by simp [hc1]
    rw [two, v, sum_pairs L (fun x => (x c0).1.val + (x c0).2.val) (fun x => (x c1).1.val + (x c1).2.val), t]
    simp only [q0, if_neg q1, sub_zero]
    have re : (if q then (loss : ℂ) else 0).re = if q then loss else 0 := by split <;> simp
    have im : (if q then (loss : ℂ) else 0).im = 0 := by split <;> simp
    simp only [abs1, Complex.sub_re, Complex.sub_im, re, im, sub_zero]
    exact add_le_add (abs_sub_comm _ _).le (abs_sub_comm _ _).le

private lemma word_imzero {κ : Kind} (T : Fin (eliminate_fronts.parts κ) → Float64Val × Float64Val)
    (h : ∀ c : Fin (eliminate_fronts.parts κ), (c : ℕ) ≠ 0 → T c = (float64Zero, float64Zero)) :
    elimination.factor.ImZero (eliminate_fronts.word T) ∧ (eliminate_fronts.word T).val.im = 0 := by
  cases κ with
  | real =>
    refine ⟨trivial, ?_⟩
    change (((T ⟨0, Nat.one_pos⟩).1.val : ℂ) + ((T ⟨0, Nat.one_pos⟩).2.val : ℂ)).im = 0
    simp
  | complex =>
    have h1 := h ⟨1, Nat.one_lt_two⟩ one_ne_zero
    have a : (T ⟨1, Nat.one_lt_two⟩).1 = float64Zero := by rw [h1]
    have b : (T ⟨1, Nat.one_lt_two⟩).2 = float64Zero := by rw [h1]
    refine ⟨⟨a, b⟩, ?_⟩
    change (T ⟨1, Nat.one_lt_two⟩).1.val + (T ⟨1, Nat.one_lt_two⟩).2.val = 0
    rw [a, b, val_float64Zero, add_zero]

private lemma word_fin {κ : Kind} (T : Fin (eliminate_fronts.parts κ) → Float64Val × Float64Val)
    (h : (eliminate_fronts.word T).IsFin) : ∀ c, (T c).2.IsFin := by
  cases κ with
  | real =>
    intro c
    have e : c = ⟨0, Nat.one_pos⟩ := Fin.ext (by
      have := c.isLt
      change c.val < 1 at this
      show c.val = 0
      omega)
    rw [e]; exact h.2
  | complex =>
    intro c
    have c2 : c.val < 2 := c.isLt
    rcases (show c.val = 0 ∨ c.val = 1 by omega) with q | q
    · have e : c = ⟨0, Nat.two_pos⟩ := Fin.ext q
      rw [e]; exact h.2.1
    · have e : c = ⟨1, Nat.one_lt_two⟩ := Fin.ext q
      rw [e]; exact h.2.2

/-- **The error of `assemble` against the front matrix.** If the diagonal of the result is finite, there is `δ ≥ 0` with
`Mx = herm Z - diag loss - diag δ` within `2^-104 N a_i` of the words `(h, l)`, `j ≤ i`, and the diagonal is real. -/
private lemma assemble_near (M : ArithModel) {κ : Kind} (n : ℕ) (g : eliminate_fronts.Gathered κ)
    (sup : eliminate_fronts.Supplied M n g) (T : ℕ → ℕ → Fin (eliminate_fronts.parts κ) → Float64Val × Float64Val)
    (out : T ∈ eliminate_fronts.assemble M n g.adds g.forms g.p)
    (diagfin : ∀ i < n, (eliminate_fronts.word (T i i)).IsFin) :
    ∃ δ : ℕ → ℝ, (∀ i, 0 ≤ δ i) ∧
      (∀ i j : Fin n, j ≤ i → abs1 ((herm (fun i j : Fin n => ((g.adds i j).map fun x =>
          (eliminate_fronts.word x).val).sum) - Matrix.diagonal (fun i : Fin n => (exact_loss g.forms g.p i : ℂ))
          - Matrix.diagonal (fun i : Fin n => (δ i : ℂ))) i j - (eliminate_fronts.word (T i j)).val)
        ≤ 2 ^ (-104 : ℤ) * g.N * (g.amax i).val) ∧
      (∀ i < n, elimination.factor.ImZero (eliminate_fronts.word (T i i)) ∧ (eliminate_fronts.word (T i i)).val.im = 0) := by
  obtain ⟨⟨δ, δ0, err⟩, -, -, -, im⟩ := eliminate_fronts.assemble.contract M n g.N g.adds g.forms g.p
    (fun i => (g.amax i).val) (fun i => (sup.sizes i).2.1) sup.NB sup.len sup.words sup.low sup.top sup.few
    sup.sur_nonneg sup.no_underflow T out (fun i hi c => word_fin _ (diagfin i hi) c)
  have zero : ∀ i, elimination.factor.ImZero (eliminate_fronts.word (T i i)) ∧
      (eliminate_fronts.word (T i i)).val.im = 0 := fun i =>
    word_imzero _ fun c c0 => im i c c0 fun x hx => by
      have h := sup.real_diag i x hx c c0
      exact ⟨by rw [h], by rw [h]⟩
  refine ⟨δ, δ0, fun i j h => ?_, fun i _ => zero i⟩
  have bound := err i i.isLt j h
  have w := word_sum (T i j) (g.adds i j) (exact_loss g.forms g.p i + δ i) ((i : ℕ) = j)
  refine le_trans (le_trans ?_ w) bound
  by_cases e : i = j
  · subst e
    rw [if_pos rfl]
    set Z := ((g.adds i i).map fun x => (eliminate_fronts.word x).val).sum with hZ
    set W := (eliminate_fronts.word (T i i)).val with hW
    have Wim : W.im = 0 := (zero i).2
    have lhs : (herm (fun i j : Fin n => ((g.adds i j).map fun x => (eliminate_fronts.word x).val).sum)
        - Matrix.diagonal (fun i : Fin n => (exact_loss g.forms g.p i : ℂ))
        - Matrix.diagonal (fun i : Fin n => (δ i : ℂ))) i i - W
        = ((Z.re - (exact_loss g.forms g.p i + δ i) - W.re : ℝ) : ℂ) := by
      have hd : herm (fun i j : Fin n => ((g.adds i j).map fun x => (eliminate_fronts.word x).val).sum) i i
          = ((Z.re : ℝ) : ℂ) := by
        simp [Cells.herm, hZ]
      rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, hd]
      apply Complex.ext
      · simp only [Complex.sub_re, Complex.ofReal_re]; ring
      · simp only [Complex.sub_im, Complex.ofReal_im, Wim, sub_zero]
    rw [lhs]
    unfold abs1
    rw [Complex.ofReal_re, Complex.ofReal_im, abs_zero, add_zero]
    have re : (Z - ((exact_loss g.forms g.p i + δ i : ℝ) : ℂ) - W).re
        = Z.re - (exact_loss g.forms g.p i + δ i) - W.re := by
      simp only [Complex.sub_re, Complex.ofReal_re]
    rw [← re]
    exact le_add_of_nonneg_right (abs_nonneg _)
  · have ne : ¬ (i : ℕ) = j := fun c => e (Fin.ext c)
    have lt : j < i := lt_of_le_of_ne h (Ne.symm e)
    rw [if_neg ne, sub_zero]
    have hd : herm (fun i j : Fin n => ((g.adds i j).map fun x => (eliminate_fronts.word x).val).sum) i j
        = ((g.adds i j).map fun x => (eliminate_fronts.word x).val).sum := by
      simp [Cells.herm, lt]
    rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.diagonal_apply_ne _ e, Matrix.diagonal_apply_ne _ e, hd, sub_zero,
      sub_zero]

private lemma below_front {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (δ : ℕ → ℝ) (δ0 : ∀ i, 0 ≤ δ i) (p : Fin n → ℤ)
    (y : Fin n → ℂ) :
    qf (B - Matrix.diagonal fun i : Fin n => (δ i : ℂ)) y
      ≤ qf (units p * B * units p) (fun i => (2 : ℂ) ^ (-p i) * y i) := by
  rw [qf_units, qf_sub', qf_diag]
  have e : (fun i => (2 : ℂ) ^ p i * ((2 : ℂ) ^ (-p i) * y i)) = y := funext fun i => two_cancel _ _
  rw [e]
  exact sub_le_self _ (Finset.sum_nonneg fun i _ => mul_nonneg (δ0 i) (sq_nonneg _))

/-! ### A front without pivots -/

/-- Lines 329-336 and 353-356: `assemble`, the losses `no_pivots`, `pack_form`. -/
noncomputable def eliminate_fronts.turn_none (M : ArithModel) (cx : Bool) {κ : Kind} {n : ℕ}
    (rescale : PairMat κ n n → Prog ((Fin n → ℤ) × PairMat κ n n)) (ids : Fin n → ℕ)
    (g : eliminate_fronts.Gathered κ) : Prog eliminate_fronts.Left := do
  let T ← eliminate_fronts.assemble M n g.adds g.forms g.p
  let lam ← eliminate_fronts.no_pivots M (fun i : Fin n => g.amax i) g.N
  let form ← eliminate_fronts.pack M cx rescale ids (fun i => g.p i) (some lam)
    (fun i j => eliminate_fronts.word (T i j))
  pure ⟨n, 0, n, ids, fun _ => 0, 0, Fin.elim0, form⟩

private lemma tree_upper (M : ArithModel) (B : ℤ) (lo : -1074 ≤ B) (hi : B ≤ 900) (T : NSOrbit.OutsideFactsV2.SumTree)
    (h : ∀ v ∈ T.leafVals, v.IsFin ∧ 0 ≤ v.val ∧ v.val ≤ 2 ^ B) (len : T.leafVals.length ≤ 2 ^ 23) :
    (T.evalRN M).IsFin ∧ 0 ≤ (T.evalRN M).val ∧ (T.evalRN M).val ≤ (T.leafVals.length : ℝ) * 2 ^ B := by
  induction T with
  | leaf v =>
    have := h v (by simp [NSOrbit.OutsideFactsV2.SumTree.leafVals])
    simpa [NSOrbit.OutsideFactsV2.SumTree.leafVals, NSOrbit.OutsideFactsV2.SumTree.evalRN] using this
  | add t1 t2 ih1 ih2 =>
    simp only [NSOrbit.OutsideFactsV2.SumTree.leafVals, List.length_append] at len
    obtain ⟨f1, a1, b1⟩ := ih1 (fun v hv => h v (by simp [NSOrbit.OutsideFactsV2.SumTree.leafVals, hv])) (by omega)
    obtain ⟨f2, a2, b2⟩ := ih2 (fun v hv => h v (by simp [NSOrbit.OutsideFactsV2.SumTree.leafVals, hv])) (by omega)
    set l := t1.leafVals.length + t2.leafVals.length with hl
    have le : (t1.evalRN M).val + (t2.evalRN M).val ≤ (l : ℝ) * 2 ^ B := by
      rw [hl, Nat.cast_add, add_mul]; exact add_le_add b1 b2
    have flt : IsFloat64 ((l : ℝ) * 2 ^ B) := dyadic l B (by omega) lo (by omega)
    have top : (l : ℝ) * 2 ^ B ≤ 2 ^ (923 : ℤ) := by
      have c : (l : ℝ) ≤ 2 ^ (23 : ℤ) := by exact_mod_cast len
      refine (mul_le_mul c (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hi) (by positivity)
        (by positivity)).trans_eq ?_
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    have r := rn_le_of_le M flt.1 le
    have r0 := rn_nonneg M (add_nonneg a1 a2)
    have fin : (M.add_rn (t1.evalRN M) (t2.evalRN M)).IsFin := (add_rn_isFin_iff M).2
      ⟨f1, f2, by rw [abs_of_nonneg r0]; exact r.trans (top.trans (two_zpow_le_omegaMax (by norm_num)))⟩
    have len' : (NSOrbit.OutsideFactsV2.SumTree.add t1 t2).leafVals.length = l := by
      simp [NSOrbit.OutsideFactsV2.SumTree.leafVals, hl]
    change (M.add_rn (t1.evalRN M) (t2.evalRN M)).IsFin ∧ _
    rw [len']
    change _ ∧ 0 ≤ (M.add_rn (t1.evalRN M) (t2.evalRN M)).val ∧ (M.add_rn (t1.evalRN M) (t2.evalRN M)).val ≤ _
    rw [add_rn_val M fin]
    exact ⟨fin, r0, r⟩

/-- The losses of a front without pivots are finite, `≥ 0` and at most `2^744`. -/
private lemma no_pivots_bounded (M : ArithModel) {n : ℕ} (amax : Fin n → Float64Val) (N : ℕ) (NB : N ≤ 2 ^ 21)
    (few : n ≤ 2 ^ 22) (sizes : ∀ i, (amax i).IsFin ∧ 0 ≤ (amax i).val ∧ (amax i).val ≤ 2 ^ (720 : ℤ))
    (lam : Fin n → Float64Val) (out : lam ∈ eliminate_fronts.no_pivots M amax N) :
    ∀ i, (lam i).IsFin ∧ 0 ≤ (lam i).val ∧ (lam i).val ≤ 2 ^ (744 : ℤ) := by
  obtain ⟨total, sum, e⟩ := out
  obtain rfl : lam = _ := e
  intro i
  have sum' : NSOrbit.OutsideFactsV3.IsSumTreeResult M amax total ∨ (n = 0 ∧ total = float64Zero) := sum
  rcases sum' with sum' | ⟨n0, -⟩
  swap
  · have := i.isLt; omega
  obtain ⟨T, hp, rfl⟩ := sum'
  have tlen : T.leafVals.length = n := by rw [hp.length_eq, List.length_ofFn]
  obtain ⟨tf, t0, t1⟩ := tree_upper M 720 (by norm_num) (by norm_num) T (fun v hv => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (hp.mem_iff.1 hv); exact sizes j) (by omega)
  have n22 : (n : ℝ) ≤ 2 ^ (22 : ℤ) := by exact_mod_cast few
  have tb : (T.evalRN M).val ≤ 2 ^ (742 : ℤ) := by
    refine t1.trans ?_
    rw [tlen]
    refine (mul_le_mul_of_nonneg_right n22 (by positivity)).trans_eq ?_
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  have ln := lit_exact M (x := (n : ℝ)) (by simpa using dyadic n 0 (by omega) (by norm_num) (by norm_num))
  have lc : IsFloat64 (2 ^ (-104 : ℤ) * (N : ℝ)) := by
    have h := dyadic N (-104) (by omega) (by norm_num) (by norm_num)
    rwa [mul_comm] at h
  have lc' := lit_exact M lc
  have c1 : 2 ^ (-104 : ℤ) * (N : ℝ) ≤ 2 ^ (0 : ℤ) := by
    have h : (N : ℝ) ≤ (2 : ℝ) ^ (21 : ℤ) := by exact_mod_cast NB
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨f1, a1, b1⟩ := mul_le M (A := 720) (B := 22) (sizes i).1 ln.1 (sizes i).2.1
    (by rw [ln.2]; positivity) (sizes i).2.2 (by rw [ln.2]; exact n22) (by norm_num) (by norm_num)
  obtain ⟨f2, a2, b2⟩ := add_le M (C := 742) f1 tf a1 t0 b1 tb (by norm_num) (by norm_num)
  obtain ⟨f3, a3, b3⟩ := mul_le M (A := 0) lc'.1 f2 (by rw [lc'.2]; positivity) a2
    (by rw [lc'.2]; exact c1) b2 (by norm_num) (by norm_num)
  have sff : SUM_FACTOR.IsFin := by unfold SUM_FACTOR; trivial
  have sfv : SUM_FACTOR.val = 1 + 2 ^ (-30 : ℤ) := rfl
  obtain ⟨f4, a4, b4⟩ := mul_le M (B := 1) f3 sff a3 (by rw [sfv]; positivity) b3 (by rw [sfv]; norm_num)
    (by norm_num) (by norm_num)
  exact ⟨f4, a4, b4.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))⟩

/-- **One turn for a front without pivots**: its complement is below the front matrix. The order is at most `2^22`;
`cx_eq`: the kind of the run. -/
theorem eliminate_fronts.turn_none.spec (M : ArithModel) (cx : Bool) {κ : Kind} (cx_eq : cx = true ↔ κ = .complex)
    {n : ℕ} (rescale : PairMat κ n n → Prog ((Fin n → ℤ) × PairMat κ n n))
    (rescales : eliminate_fronts.Rescales rescale) (ids : Fin n → ℕ) (g : eliminate_fronts.Gathered κ)
    (few : n ≤ 2 ^ 22) (sup : eliminate_fronts.Supplied M n g)
    (s : eliminate_fronts.Left) (out : s ∈ eliminate_fronts.turn_none M cx rescale ids g) :
    s.Good ∧ ∀ x : ℕ → ℂ, s.piv x + s.value x ≤ qf (g.matrix n) (x ∘ ids) + s.neg x := by
  obtain ⟨T, hT, lam, hlam, form, hform, e⟩ := out
  obtain rfl : s = _ := e
  have lb := no_pivots_bounded M _ g.N sup.NB few (fun i : Fin n => sup.sizes i) lam hlam
  have small : n * (cx.toNat + 1) < 2 ^ 53 := by
    have : cx.toNat ≤ 1 := by cases cx <;> simp
    have h := Nat.mul_le_mul few (show cx.toNat + 1 ≤ 2 by omega)
    omega
  obtain ⟨fids, Hfin, loss, value⟩ := pack_spec M cx cx_eq rescale rescales ids _ (some lam) _ small
    (fun l hl i => by obtain rfl := Option.some.inj hl; exact lb i) form hform
  have diagfin : ∀ i < n, (eliminate_fronts.word (T i i)).IsFin := fun i hi => Hfin ⟨i, hi⟩ ⟨i, hi⟩ le_rfl
  obtain ⟨δ, δ0, near, real⟩ := assemble_near M n g sup T hT diagfin
  refine ⟨⟨loss, fun _ => le_rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩, fun x => ?_⟩
  set H : PairMat κ n n := fun i j => eliminate_fronts.word (T i j) with hH
  set B : Matrix (Fin n) (Fin n) ℂ := herm (fun i j : Fin n => ((g.adds i j).map fun x =>
    (eliminate_fronts.word x).val).sum) - Matrix.diagonal (fun i : Fin n => (exact_loss g.forms g.p i : ℂ)) with hB
  set Mx := B - Matrix.diagonal (fun i : Fin n => (δ i : ℂ)) with hMx
  have Bh : B.IsHermitian := by
    refine (Cells.herm_isHermitian _).sub (Matrix.isHermitian_diagonal_of_self_adjoint _ ?_)
    funext i; simp
  have Mxh : Mx.IsHermitian := by
    refine Bh.sub (Matrix.isHermitian_diagonal_of_self_adjoint _ ?_)
    funext i; simp
  set E := H.herm - Mx with hE
  have Eh : E.IsHermitian := (PairMat.herm_isHermitian H).sub Mxh
  have Eb : ∀ i j : Fin n, j ≤ i → ‖E i j‖ ≤ 2 ^ (-104 : ℤ) * g.N * (g.amax i).val := by
    intro i j h
    have nb := near i j h
    have val : H.herm i j = (eliminate_fronts.word (T i j)).val := by
      rcases lt_or_eq_of_le h with lt | eq
      · change Cells.herm H.exact i j = _
        simp [Cells.herm, lt, PairMat.exact, hH]
      · subst eq
        change Cells.herm H.exact j j = _
        have im := (real j j.isLt).2
        have d : Cells.herm H.exact j j = (((eliminate_fronts.word (T j j)).val.re : ℝ) : ℂ) := by
          simp [Cells.herm, PairMat.exact, hH]
        rw [d]
        apply Complex.ext <;> simp [im]
    rw [hE, Matrix.sub_apply, val, norm_sub_rev]
    refine le_trans ?_ nb
    exact Complex.norm_le_abs_re_add_abs_im _
  obtain ⟨-, qE⟩ := eliminate_fronts.no_pivots.contract M _ g.N (fun i : Fin n => nonNegOrInf_of_fin
    (sup.sizes i).1 (sup.sizes i).2.1) sup.NB few lam hlam (fun i => (lb i).1)
  have err := qE E Eh Eb
  have low : ∀ y, qf (H.herm - Matrix.diagonal fun i => (((lam i).val + 2 ^ (-1073 : ℤ) : ℝ) : ℂ)) y ≤ qf Mx y := by
    intro y
    have h := (abs_le.1 (err y)).2
    rw [hE, qf_sub'] at h
    rw [qf_sub', qf_diag]
    linarith
  have v := value (x ∘ ids)
  dsimp only at v
  rw [qf_units] at v
  have a := (v.trans (low _)).trans (below_front B δ δ0 (fun i : Fin n => g.p i) _)
  have back : (fun i : Fin n => (2 : ℂ) ^ (-g.p i) * ((2 : ℂ) ^ g.p i * (x ∘ ids) i)) = x ∘ ids := by
    funext i
    rw [← mul_assoc, ← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero, one_mul]
  rw [back] at a
  unfold eliminate_fronts.Left.piv eliminate_fronts.Left.value eliminate_fronts.Left.neg
  dsimp only
  simp only [zero_mul, Finset.sum_const_zero, zero_add, Finset.univ_eq_empty, Finset.sum_empty, add_zero, fids]
  exact a

/-! ### A dense front with pivots -/

/-- The functions that `eliminate_front_dense` calls, and the block sizes. -/
structure eliminate_fronts.Calls (κ : Kind) where
  sub : ℂ → PairOf κ → Prog (PairOf κ)
  absSameP : ℕ → ℕ → (ℕ → ℕ → PairOf κ) → (ℕ → Float64Val) → Prog (ℕ → Float64Val)
  absRectP : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → PairOf κ) → (ℕ → Float64Val) → (ℕ → Float64Val) →
    Prog ((ℕ → Float64Val) × (ℕ → Float64Val))
  absSame : ℕ → ℕ → (ℕ → ℕ → NumOf κ) → (ℕ → Float64Val) → Prog (ℕ → Float64Val)
  absRect : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → NumOf κ) → (ℕ → Float64Val) → (ℕ → Float64Val) →
    Prog ((ℕ → Float64Val) × (ℕ → Float64Val))
  quant : ℕ → ℕ → ℕ → ℕ → Prog ((ℕ → ℕ → ℂ) × (ℕ → Float64Val))
  scale : (ℕ → ℤ) → ℕ → ℕ → (ℕ × ℕ → PairOf κ) → Prog (ℕ × ℕ → PairOf κ)
  shift : ℕ → ℕ → (ℕ → Float64Val) → (ℕ × ℕ → PairOf κ) → Prog (ℕ × ℕ → PairOf κ)
  block : ℕ
  nChan : ℕ

/-- The contracts of these functions, as `eliminate_front_dense.contract` assumes them. `good`: the grid of the factor. -/
structure eliminate_fronts.Calls.Meets {κ : Kind} (C : eliminate_fronts.Calls κ) (good : ℂ → Prop) : Prop where
  good0 : good 0
  hsub : elimination.factor.OneSub C.sub
  hreal : elimination.factor.OneSubReal C.sub
  hq : elimination.factor.Quantised good C.quant
  hsameP : elimination.factor.AbsSame elimination.factor.pairSize PairOf.IsFin C.absSameP
  hrectP : elimination.factor.AbsRect elimination.factor.pairSize PairOf.IsFin C.absRectP
  habs : elimination.factor.AbsSame NumOf.size NumOf.IsFin C.absSame
  habr : elimination.factor.AbsRect NumOf.size NumOf.IsFin C.absRect
  hscale : elimination.factor.Scales C.scale
  hshift : elimination.factor.Shifts C.shift
  block_pos : 0 < C.block

/-- The squares of the functionals of the columns with sign `-1` are those of all columns, with 0 for the others. -/
private lemma sum_negative {k n : ℕ} (P : Fin k → Prop) [DecidablePred P] (f : Fin k → Fin n → ℂ) (y : Fin n → ℂ) :
    ∑ j : Fin (Finset.univ.filter P).card, ‖star (f ((Finset.univ.filter P).equivFin.symm j)) ⬝ᵥ y‖ ^ 2
      = ∑ c : Fin k, ‖star (fun i => if P c then f c i else 0) ⬝ᵥ y‖ ^ 2 := by
  rw [Equiv.sum_comp (Finset.univ.filter P).equivFin.symm
      (fun c : (Finset.univ.filter P) => ‖star (f c) ⬝ᵥ y‖ ^ 2),
    Finset.sum_coe_sort (Finset.univ.filter P) (fun c => ‖star (f c) ⬝ᵥ y‖ ^ 2), Finset.sum_filter]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs
  · rfl
  · have z : star (fun _ : Fin n => (0 : ℂ)) = 0 := by funext; simp
    rw [z, zero_dotProduct, norm_zero]; ring

/-- Lines 312-327, 337-338 and 353-356: `assemble`, `eliminate_front_dense`, `pack_form` of `R × R` with the units
`p + expo`. The functionals that are left are those of the columns with sign `-1`, so `cnt` is `n_neg` of the front. -/
noncomputable def eliminate_fronts.turn_dense (M : ArithModel) (cx : Bool) {κ : Kind} (C : eliminate_fronts.Calls κ)
    (k m : ℕ) (rescale : PairMat κ m m → Prog ((Fin m → ℤ) × PairMat κ m m)) (ids : Fin (k + m) → ℕ)
    (δ : Float64Val) (g : eliminate_fronts.Gathered κ) : Prog eliminate_fronts.Left := do
  let T ← eliminate_fronts.assemble M (k + m) g.adds g.forms g.p
  let O ← elimination.factor.eliminate_front_dense M cx C.sub C.absSameP C.absRectP C.absSame C.absRect C.quant
    C.scale C.shift C.block C.nChan k (k + m) δ g.amax g.N (fun ij => eliminate_fronts.word (T ij.1 ij.2))
  let form ← eliminate_fronts.pack M cx rescale (fun i => ids (Fin.natAdd k i)) (fun i => g.p (k + i) + O.e (k + i))
    none (fun i j => O.pair (k + i, k + j))
  pure ⟨k + m, k, m, ids,
    fun i => if (i : ℕ) < k then (δ.val - (O.sur i).val) * (4 : ℝ) ^ O.e i * (4 : ℝ) ^ g.p i else 0,
    (Finset.univ.filter fun c : Fin k => O.neg c = true).card,
    fun j i => O.F i ((Finset.univ.filter fun c : Fin k => O.neg c = true).equivFin.symm j).1 * (2 : ℂ) ^ O.e i
      * (2 : ℂ) ^ g.p i, form⟩

private lemma mem_keep {k m : ℕ} (i : Fin (k + m)) : i ∈ Finset.univ.image (Fin.natAdd k : Fin m → Fin (k + m)) ↔
    ¬ (i : ℕ) < k := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨j, -, rfl⟩
    simp
  · intro h
    refine ⟨⟨(i : ℕ) - k, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
    simp only [Fin.val_natAdd]
    omega

/-- **One turn for a dense front with `0 < k ≤ 65536` pivots**, order below `2^22`, shift `δ` finite: the pivot terms
and the complement are below the front matrix plus the negative squares. -/
theorem eliminate_fronts.turn_dense.spec (M : ArithModel) (cx : Bool) {κ : Kind} (cx_eq : cx = true ↔ κ = .complex)
    (C : eliminate_fronts.Calls κ) (good : ℂ → Prop) (meets : C.Meets good) (k m : ℕ) (kpos : 0 < k)
    (k16 : k ≤ 65536) (n22 : k + m < 2 ^ 22)
    (rescale : PairMat κ m m → Prog ((Fin m → ℤ) × PairMat κ m m)) (rescales : eliminate_fronts.Rescales rescale)
    (ids : Fin (k + m) → ℕ) (δ : Float64Val) (δfin : δ.IsFin) (g : eliminate_fronts.Gathered κ)
    (sup : eliminate_fronts.Supplied M (k + m) g) (s : eliminate_fronts.Left)
    (out : s ∈ eliminate_fronts.turn_dense M cx C k m rescale ids δ g) :
    s.Good ∧ ∀ x : ℕ → ℂ, s.piv x + s.value x ≤ qf (g.matrix (k + m)) (x ∘ ids) + s.neg x := by
  obtain ⟨T, hT, O, hO, form, hform, e⟩ := out
  obtain rfl : s = _ := e
  have N53 : g.N < 2 ^ 53 := lt_of_le_of_lt sup.NB (by norm_num)
  have small : m * (cx.toNat + 1) < 2 ^ 53 := by
    have : cx.toNat ≤ 1 := by cases cx <;> simp
    have h := Nat.mul_le_mul (show m ≤ 2 ^ 22 by omega) (show cx.toNat + 1 ≤ 2 by omega)
    omega
  obtain ⟨fids, Hfin, loss, value⟩ := pack_spec M cx cx_eq rescale rescales _ _ none _ small
    (fun l hl => by simp at hl) form hform
  have diagfin : ∀ i < k + m, (eliminate_fronts.word (T i i)).IsFin :=
    elimination.factor.eliminate_front_dense.diag_fin M cx C.sub C.absSameP C.absRectP C.absSame C.absRect C.quant
      C.scale C.shift good meets.good0 meets.hsub meets.hreal meets.hq meets.hsameP meets.hrectP meets.habs meets.habr
      meets.hscale meets.hshift C.block C.nChan k m meets.block_pos kpos δ g.amax g.N _ O hO
  obtain ⟨d, d0, near, real⟩ := assemble_near M (k + m) g sup T hT diagfin
  have con := elimination.factor.eliminate_front_dense.contract M cx C.sub C.absSameP C.absRectP C.absSame C.absRect
    C.quant C.scale C.shift good meets.good0 meets.hsub meets.hreal meets.hq meets.hsameP meets.hrectP meets.habs
    meets.habr meets.hscale meets.hshift C.block C.nChan k m meets.block_pos kpos k16 n22 δ δfin g.amax
    (fun i => nonNegOrInf_of_fin (sup.sizes i).1 (sup.sizes i).2.1) g.N N53 _ (fun i hi => (real i hi).1) O hO
  obtain ⟨⟨surfin, below⟩, -, -, -, -, ineq⟩ := con
  set B : Matrix (Fin (k + m)) (Fin (k + m)) ℂ := herm (fun i j : Fin (k + m) => ((g.adds i j).map fun x =>
    (eliminate_fronts.word x).val).sum) - Matrix.diagonal (fun i : Fin (k + m) => (exact_loss g.forms g.p i : ℂ))
    with hB
  set Mx := B - Matrix.diagonal (fun i : Fin (k + m) => (d i : ℂ)) with hMx
  have Mxh : Mx.IsHermitian := by
    refine ((Cells.herm_isHermitian _).sub (Matrix.isHermitian_diagonal_of_self_adjoint _ ?_)).sub
      (Matrix.isHermitian_diagonal_of_self_adjoint _ ?_)
    · funext i; simp
    · funext i; simp
  have E := ineq Mx Mxh (fun i j h => by
      refine (near i j h).trans ?_
      have c0 : (0 : ℝ) ≤ 2 ^ (-104 : ℤ) * g.N := by positivity
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sup.sizes j).2.1) c0)
    (fun i j kj ji hi => by
      have h := Hfin ⟨i - k, by omega⟩ ⟨j - k, by omega⟩ (Fin.mk_le_mk.2 (by omega))
      have a : k + (i - k) = i := by omega
      have b : k + (j - k) = j := by omega
      simpa only [a, b] using h)
  have pos : ∀ i : Fin (k + m), (i : ℕ) < k →
      0 < (δ.val - (O.sur i).val) * (4 : ℝ) ^ O.e i * (4 : ℝ) ^ g.p i := fun i hi =>
    mul_pos (mul_pos (sub_pos.2 (below i hi)) (by positivity)) (by positivity)
  refine ⟨⟨loss, fun i => ?_, fun i hi => ?_⟩, fun x => ?_⟩
  · dsimp only
    split_ifs with h
    · exact (pos i h).le
    · exact le_rfl
  · change 0 < if (i : ℕ) < k then _ else (0 : ℝ)
    rw [if_pos hi]
    exact pos i hi
  have key := close_turn (Fin.natAdd k) (fun i : Fin (k + m) => g.p i) (g.matrix (k + m)) Mx _ _ _ form.value E
    (fun y => below_front B d d0 (fun i : Fin (k + m) => g.p i) y)
    (fun z => by
      have v := value z
      rw [qf_units] at v
      set H : PairMat κ m m := fun i j => O.pair (k + i, k + j) with hH
      have eH : herm (Matrix.of fun i j : Fin m => (O.pair (k + i, k + j)).val) = H.herm := rfl
      change qf form.value z ≤ qf (units (fun j : Fin m => O.e (k + j)) *
        herm (Matrix.of fun i j : Fin m => (O.pair (k + i, k + j)).val) * units (fun j : Fin m => O.e (k + j))) _
      rw [qf_units, eH]
      have a : (fun j : Fin m => (2 : ℂ) ^ O.e (k + j) * ((2 : ℂ) ^ g.p (Fin.natAdd k j : Fin (k + m)) * z j))
          = fun j : Fin m => (2 : ℂ) ^ (g.p (k + j) + O.e (k + j)) * z j := by
        funext j
        rw [← mul_assoc, ← zpow_add₀ two_ne_zero, Fin.val_natAdd, add_comm (O.e _)]
      rw [a]
      refine v.trans ?_
      rw [qf_sub', qf_diag]
      exact sub_le_self _ (Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (sq_nonneg _)))
    (x ∘ ids)
  unfold eliminate_fronts.Left.piv eliminate_fronts.Left.value eliminate_fronts.Left.neg
  dsimp only
  have w : ∀ i : Fin (k + m), (if i ∈ Finset.univ.image (Fin.natAdd k : Fin m → Fin (k + m)) then (0 : ℝ) else
        (δ.val - (O.sur i).val) * (4 : ℝ) ^ O.e i * (4 : ℝ) ^ g.p i) * ‖(x ∘ ids) i‖ ^ 2
      = (if (i : ℕ) < k then (δ.val - (O.sur i).val) * (4 : ℝ) ^ O.e i * (4 : ℝ) ^ g.p i else 0) * ‖x (ids i)‖ ^ 2 := by
    intro i
    by_cases h : (i : ℕ) < k
    · rw [if_neg (fun c => (mem_keep i).1 c h), if_pos h]; rfl
    · rw [if_pos ((mem_keep i).2 h), if_neg h]; rfl
  rw [Finset.sum_congr rfl fun i _ => w i] at key
  have f : (x ∘ form.ids) = (x ∘ ids) ∘ Fin.natAdd k := by rw [fids]; rfl
  rw [f]
  have negs := sum_negative (fun c : Fin k => O.neg c = true)
    (fun c (i : Fin (k + m)) => O.F i c * (2 : ℂ) ^ O.e i * (2 : ℂ) ^ g.p i) (x ∘ ids)
  simp only [ite_mul, zero_mul] at key ⊢
  rw [negs]
  exact key

/-! ### A packed front

`eliminate_front_packed` is not composed here from the calls on its tiles; only `conclude` is run. `PackedFacts` is
what `conclude_packed` asks of the whole front, and it gives the inequality of the turn (`turn_packed.spec`). The loop
does not ask for `PackedFacts`, only for that inequality (`PackedTurn`). -/

/-- The numbers of a packed front at the end. `T`, `r`, `q`, `amax`: what `conclude` gets; `Ns`: the whole numbers of
the form. The others are exact numbers of the proof: the factor `F` (one column for each pivot), its signs `σ`, the units `e`, the loaded entries
`x`, the errors `w` with their bounds `wh`, what is taken off the diagonal `v`, the losses of the parts `p`, the number
of parts `N` and of rounds. -/
structure eliminate_fronts.PackedData (k m : ℕ) where
  T : ℕ
  N : ℕ
  rounds : ℕ
  r : Fin (k + m) → Float64Val
  q : Fin (k + m) → Float64Val
  amax : Fin (k + m) → Float64Val
  F : Matrix (Fin (k + m)) (Fin k) ℂ
  σ : Fin k → ℝ
  e : Fin (k + m) → ℤ
  Ns : Fin m → Fin m → ℤ × ℤ
  x : Fin (k + m) → Fin (k + m) → ℂ
  w : Fin (k + m) → Fin (k + m) → ℂ
  wh : Fin (k + m) → Fin (k + m) → ℝ
  v : Fin (k + m) → ℝ
  p : Fin (k + m) → ℝ

/-- The front matrix of a packed front. -/
noncomputable def eliminate_fronts.PackedData.matrix {k m : ℕ} (W : eliminate_fronts.PackedData k m) :
    Matrix (Fin (k + m)) (Fin (k + m)) ℂ :=
  eliminate_fronts.frontMatrix W.e W.x W.p

/-- **What `PackedFront.conclude_packed` asks of a packed front**: its hypotheses (see there), and a real
diagonal of `x`. Their suppliers are `pivot_tiles`, `rows_of_x` and `schur_complement` (`places`, `small_loss`, `sums`,
`shifted`, `kept`) and `pack_rows` (`pack`). `elimination.packed_calls.packed_facts` (`Audit/Common/PackedFacts.lean`)
derives them from these calls, if the tests of `conclude` pass. That the program hands the calls the rows, columns and
loads that `FrontRun` lists there is by hand (`factor.md`). -/
structure eliminate_fronts.PackedFacts (M : ArithModel) (cx : Bool) (k m : ℕ) (δ : Float64Val)
    (W : eliminate_fronts.PackedData k m) : Prop where
  count : W.T = W.rounds + W.N + 1
  few : W.T ≤ 2 ^ 22
  small : k + m < 2 ^ 30
  signs : ∀ c, W.σ c = 1 ∨ W.σ c = -1
  wh0 : ∀ i j, 0 ≤ W.wh i j
  real_diag : ∀ i, (W.x i i).im = 0
  places : ∀ i j : Fin (k + m), j ≤ i → (i = j → (i : ℕ) < k → abs1 (W.w i j) ≤ 401 / 100) →
    abs1 (W.x i j - (W.F * Matrix.diagonal (fun c => (W.σ c : ℂ)) * W.Fᴴ) i j - (if i = j then (W.v i : ℂ) else 0)
      - W.w i j) ≤ (cx.toNat + 1 : ℕ) * u ^ 2 * (25 * W.N + 11 * W.rounds) + 2 ^ (-1073 : ℤ)
  wdiag : ∀ i, (W.w i i).im = 0
  small_loss : ∀ i j : Fin (k + m), j ≤ i → (j : ℕ) < k →
    abs1 (W.w i j) ≤ (1 + u) * W.wh i j ∧ (k ≤ (i : ℕ) → W.wh i j ≤ 19)
  sums : ∀ i : Fin (k + m), ∃ n a : ℕ, n ≤ 2 ^ 20 ∧ a ≤ 2 ^ 52 ∧
    elimination.factor.Low n 0
      (∑ j : Fin (k + m), if k ≤ (i : ℕ) ∧ k ≤ (j : ℕ) then 0 else W.wh (max i j) (min i j)) (W.r i) ∧
    elimination.factor.Up a
      (∑ j : Fin (k + m), if k ≤ (i : ℕ) ∧ k ≤ (j : ℕ) then 0 else W.wh (max i j) (min i j)) (W.r i)
  kpos : 0 < k
  deltafin : δ.IsFin
  dsmall : δ.val ≤ 1
  shifted : ∀ i : Fin (k + m), (i : ℕ) < k → ∃ pend : Float64Val, pend.IsFin ∧ (M.add_rn pend δ).IsFin ∧
    0 ≤ W.p i ∧ (1 + 2 ^ (-31 : ℤ)) * W.p i ≤ pend.val ∧ (M.add_rn pend δ).val ≤ W.v i
  kept : ∀ i : Fin m, W.p (Fin.natAdd k i) ≤ W.v (Fin.natAdd k i)
  pack : ∀ i j : Fin m, j ≤ i → abs1 (W.w (Fin.natAdd k i) (Fin.natAdd k j)
    - (2 : ℂ) ^ (-92 : ℤ) * ⟨(W.Ns i j).1, (W.Ns i j).2⟩) ≤ (cx.toNat + 1 : ℕ) * 2 ^ (-92 : ℤ)

/-- The facts can be met: one pivot and no other unknown, the entry 1, the shift 1, which is all taken off; no parts. -/
example (M : ArithModel) (cx : Bool) : ∃ (δ : Float64Val) (W : eliminate_fronts.PackedData 1 0),
    eliminate_fronts.PackedFacts M cx 1 0 δ W := by
  have one : M.add_rn float64Zero float64One = float64One :=
    elimination.factor.dense_ex_add M _ _ _ isFin_float64Zero trivial trivial (by rw [val_float64Zero, zero_add])
  refine ⟨float64One, ⟨1, 0, 0, fun _ => float64Zero, fun _ => float64Zero, fun _ => float64Zero, 0, fun _ => 1,
    fun _ => 0, fun i => i.elim0, fun _ _ => 1, 0, fun _ _ => 0, fun _ => 1, fun _ => 0⟩,
    ⟨rfl, by norm_num, by norm_num, fun _ => Or.inl rfl, fun _ _ => le_rfl, fun _ => Complex.one_im,
      fun i j _ _ => ?_, fun _ => Complex.zero_im, fun i j _ _ => ⟨?_, fun _ => by norm_num⟩,
      fun i => ⟨0, 0, Nat.zero_le _, Nat.zero_le _, ?_, ?_⟩, Nat.one_pos, trivial, le_refl (1 : ℝ),
      fun _ _ => ⟨float64Zero, isFin_float64Zero, by rw [one]; trivial, le_rfl, ?_, ?_⟩, fun i => i.elim0,
      fun i => i.elim0⟩⟩
  · have ij : i = j := Fin.ext (by omega)
    subst ij
    have z : abs1 (0 : ℂ) = 0 := by simp [abs1]
    simp only [Matrix.zero_mul, Matrix.zero_apply, sub_zero, if_true, Complex.ofReal_one, sub_self]
    have w0 : (0 : Fin (1 + 0) → Fin (1 + 0) → ℂ) i i = 0 := rfl
    rw [w0, sub_zero, z]
    have : (0 : ℝ) ≤ u := u_nonneg
    positivity
  · change abs1 (0 : ℂ) ≤ _
    simp [abs1]
  · simpa using elimination.factor.Low.zero
  · intro _
    simp [val_float64Zero]
  · simp [val_float64Zero]
  · rw [one]; exact le_refl (1 : ℝ)

/-- Lines 302-311 for a large front, from the end of `eliminate_front_packed`: `conclude` and the form it gives. -/
noncomputable def eliminate_fronts.turn_packed (M : ArithModel) (cx : Bool) (k m : ℕ) (ids : Fin (k + m) → ℕ)
    (δ : Float64Val) (W : eliminate_fronts.PackedData k m) : Prog eliminate_fronts.Left := do
  let o ← elimination.factor.PackedFront.conclude M cx (k + m) k W.T W.r W.q W.amax 90 δ
  pure ⟨k + m, k, m, ids,
    fun i => if (i : ℕ) < k then (W.v i - W.p i - (o.1 i).val) * (4 : ℝ) ^ W.e i else 0,
    (Finset.univ.filter fun c : Fin k => W.σ c < 0).card,
    fun j i => W.F i ((Finset.univ.filter fun c : Fin k => W.σ c < 0).equivFin.symm j).1 * (2 : ℂ) ^ W.e i,
    ⟨fun i => ids (Fin.natAdd k i), W.Ns, fun i => W.e (Fin.natAdd k i), fun i => o.2 (Fin.natAdd k i)⟩⟩

private lemma units_neg_cancel {n : ℕ} (e : Fin n → ℤ) (H : Matrix (Fin n) (Fin n) ℂ) :
    units (fun i => -e i) * (units e * H * units e) * units (fun i => -e i) = H := by
  have a : units (fun i => -e i) * units e = (1 : Matrix (Fin n) (Fin n) ℂ) := by
    unfold units
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i
    rw [← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero]
  have b : units e * units (fun i => -e i) = (1 : Matrix (Fin n) (Fin n) ℂ) := by
    unfold units
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i
    rw [← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero]
  rw [Matrix.mul_assoc (units e), ← Matrix.mul_assoc (units fun i => -e i), a, Matrix.one_mul, Matrix.mul_assoc, b,
    Matrix.mul_one]

/-- **The inequality of the turn of a packed front**, for the data `W`: every result of `turn_packed` is in order
(`Left.Good`), and the pivot terms and the complement are below `W.matrix` plus the negative squares.
`eliminate_fronts.contract` takes it as a hypothesis for each packed front. Two theorems supply it:
`elimination.packed_supply.Given.turn` (`Audit/Common/PackedSupply.lean`) when `W` is the data of a run that satisfies
`elimination.packed_front.Run`, and `eliminate_fronts.turn_packed.spec` from `PackedFacts`. `Audit/Common/PackedFacts.lean` derives
`PackedFacts` and `PackedTurn` from the calls (`packed_facts`, `packed_turn`), under `FrontRun`. -/
def eliminate_fronts.PackedTurn (M : ArithModel) (cx : Bool) (k m : ℕ) (ids : Fin (k + m) → ℕ) (δ : Float64Val)
    (W : eliminate_fronts.PackedData k m) : Prop :=
  ∀ s ∈ eliminate_fronts.turn_packed M cx k m ids δ W,
    s.Good ∧ ∀ x : ℕ → ℂ, s.piv x + s.value x ≤ qf W.matrix (x ∘ ids) + s.neg x

/-- **One turn for a packed front**, from what `conclude_packed` asks of the whole front (`PackedFacts`): it gives
`PackedTurn`. -/
theorem eliminate_fronts.turn_packed.spec (M : ArithModel) (cx : Bool) (k m : ℕ) (ids : Fin (k + m) → ℕ)
    (δ : Float64Val) (W : eliminate_fronts.PackedData k m) (facts : eliminate_fronts.PackedFacts M cx k m δ W)
    (s : eliminate_fronts.Left) (out : s ∈ eliminate_fronts.turn_packed M cx k m ids δ W) :
    s.Good ∧ ∀ x : ℕ → ℂ, s.piv x + s.value x ≤ qf W.matrix (x ∘ ids) + s.neg x := by
  obtain ⟨⟨sur, st⟩, ho, e⟩ := out
  obtain rfl : s = _ := e
  dsimp only
  set H : Matrix (Fin (k + m)) (Fin (k + m)) ℂ := herm W.x - Matrix.diagonal (fun i => (W.p i : ℂ)) with hH
  have Ah : W.matrix.IsHermitian := by
    have Hh : H.IsHermitian := by
      refine (Cells.herm_isHermitian _).sub (Matrix.isHermitian_diagonal_of_self_adjoint _ ?_)
      funext i; simp
    have h := Matrix.isHermitian_conjTranspose_mul_mul (units W.e) Hh
    rw [units_herm] at h
    exact h
  have con := elimination.factor.PackedFront.conclude_packed M cx (k := k) (m := m) (K := k) W.T W.N W.rounds
    facts.count facts.few facts.small W.r W.q W.amax δ facts.deltafin sur st ho W.matrix Ah W.F W.σ facts.signs W.e
    (fun i => ids (Fin.natAdd k i)) W.Ns W.x W.w W.wh W.v W.p facts.wh0 (fun i j h => by
      have a : W.matrix = units W.e * H * units W.e := rfl
      change (units (fun i => -W.e i) * W.matrix * units (fun i => -W.e i)) i j = _
      rw [a, units_neg_cancel, hH, Matrix.sub_apply]
      rcases lt_or_eq_of_le h with lt | eq
      · have ne : i ≠ j := fun c => by rw [c] at lt; exact lt_irrefl _ lt
        rw [Matrix.diagonal_apply_ne _ ne, if_neg ne]
        simp [Cells.herm, lt]
      · subst eq
        have d : herm W.x j j = W.x j j := by
          have r : herm W.x j j = (((W.x j j).re : ℝ) : ℂ) := by simp [Cells.herm]
          rw [r]; apply Complex.ext <;> simp [facts.real_diag j]
        rw [Matrix.diagonal_apply_eq, if_pos rfl, d])
    facts.places facts.wdiag facts.small_loss facts.sums facts.kpos facts.dsmall facts.shifted facts.kept facts.pack
  obtain ⟨losses, E⟩ := con
  have pos : ∀ i : Fin (k + m), (i : ℕ) < k → 0 < (W.v i - W.p i - (sur i).val) * (4 : ℝ) ^ W.e i :=
    fun i hi => E.1 i (fun c => (mem_keep i).1 c hi)
  refine ⟨⟨fun i => losses i, fun i => ?_, fun i hi => ?_⟩, fun x => ?_⟩
  · dsimp only
    split_ifs with h
    · exact (pos i h).le
    · exact le_rfl
  · change 0 < if (i : ℕ) < k then _ else (0 : ℝ)
    rw [if_pos hi]
    exact pos i hi
  have one : ∀ y : Fin (k + m) → ℂ, (fun i => (2 : ℂ) ^ (-(0 : ℤ)) * y i) = y := fun y => by
    funext i; simp
  have key := close_turn (Fin.natAdd k) (fun _ => (0 : ℤ)) W.matrix W.matrix _ _ _ _ E (fun y => by rw [one])
    (fun z => by
      refine le_of_eq (congrArg (qf _) (funext fun i => ?_))
      simp) (x ∘ ids)
  unfold eliminate_fronts.Left.piv eliminate_fronts.Left.value eliminate_fronts.Left.neg
  dsimp only
  have w : ∀ i : Fin (k + m), (if i ∈ Finset.univ.image (Fin.natAdd k : Fin m → Fin (k + m)) then (0 : ℝ) else
        (W.v i - W.p i - (sur i).val) * (4 : ℝ) ^ W.e i * (4 : ℝ) ^ (0 : ℤ)) * ‖(x ∘ ids) i‖ ^ 2
      = (if (i : ℕ) < k then (W.v i - W.p i - (sur i).val) * (4 : ℝ) ^ W.e i else 0) * ‖x (ids i)‖ ^ 2 := by
    intro i
    by_cases h : (i : ℕ) < k
    · rw [if_neg (fun c => (mem_keep i).1 c h), if_pos h, zpow_zero, mul_one]; rfl
    · rw [if_pos ((mem_keep i).2 h), if_neg h]; rfl
  rw [Finset.sum_congr rfl fun i _ => w i] at key
  simp only [zpow_zero, mul_one] at key ⊢
  have negs := sum_negative (fun c : Fin k => W.σ c < 0)
    (fun c (i : Fin (k + m)) => W.F i c * (2 : ℂ) ^ W.e i) (x ∘ ids)
  rw [negs]
  exact key

/-! ### The loop with its turns -/

/-- One front as the loop does it: without pivots, dense, or packed (the program takes the last for a large front with
pivots; any choice is right). `gather`: the parts of the front from the complements of its children. -/
inductive eliminate_fronts.Task (κ : Kind) : Type
  | none (n : ℕ) (rescale : PairMat κ n n → Prog ((Fin n → ℤ) × PairMat κ n n)) (ids : Fin n → ℕ)
      (gather : List eliminate_fronts.Left → eliminate_fronts.Gathered κ)
  | dense (k m : ℕ) (C : eliminate_fronts.Calls κ)
      (rescale : PairMat κ m m → Prog ((Fin m → ℤ) × PairMat κ m m)) (ids : Fin (k + m) → ℕ) (delta : Float64Val)
      (gather : List eliminate_fronts.Left → eliminate_fronts.Gathered κ)
  | packed (k m : ℕ) (ids : Fin (k + m) → ℕ) (delta : Float64Val)
      (gather : List eliminate_fronts.Left → eliminate_fronts.PackedData k m)

/-- One turn of the loop. -/
noncomputable def eliminate_fronts.turn (M : ArithModel) (cx : Bool) {κ : Kind} :
    eliminate_fronts.Task κ → List eliminate_fronts.Left → Prog eliminate_fronts.Left
  | .none _ rescale ids gather, kids => eliminate_fronts.turn_none M cx rescale ids (gather kids)
  | .dense k m C rescale ids δ gather, kids => eliminate_fronts.turn_dense M cx C k m rescale ids δ (gather kids)
  | .packed k m ids δ gather, kids => eliminate_fronts.turn_packed M cx k m ids δ (gather kids)

/-- **The facts about one front**, with the complements `kids` of its children. Without pivots: order at most `2^22`,
the units (`Rescales`), the gathered data (`Supplied`). Dense: further `0 < k ≤ 65536` (test of line 1189 of
`factor.py`), order below `2^22`, a finite shift, the called functions (`Calls.Meets`). Packed: the inequality of its
turn (`PackedTurn`). -/
def eliminate_fronts.Task.Facts (M : ArithModel) (cx : Bool) {κ : Kind} :
    eliminate_fronts.Task κ → List eliminate_fronts.Left → Prop
  | .none n rescale _ gather, kids =>
    n ≤ 2 ^ 22 ∧ eliminate_fronts.Rescales rescale ∧ eliminate_fronts.Supplied M n (gather kids)
  | .dense k m C rescale _ δ gather, kids =>
    0 < k ∧ k ≤ 65536 ∧ k + m < 2 ^ 22 ∧ δ.IsFin ∧ (∃ good, C.Meets good) ∧ eliminate_fronts.Rescales rescale ∧
      eliminate_fronts.Supplied M (k + m) (gather kids)
  | .packed k m ids δ gather, kids => eliminate_fronts.PackedTurn M cx k m ids δ (gather kids)

/-- `x* A x` of the front matrix `A` of one front. -/
noncomputable def eliminate_fronts.Task.energy {κ : Kind} :
    eliminate_fronts.Task κ → List eliminate_fronts.Left → (ℕ → ℂ) → ℝ
  | .none n _ ids gather, kids, x => qf ((gather kids).matrix n) (x ∘ ids)
  | .dense k m _ _ ids _ gather, kids, x => qf ((gather kids).matrix (k + m)) (x ∘ ids)
  | .packed _ _ ids _ gather, kids, x => qf (gather kids).matrix (x ∘ ids)

/-- **One turn**: what it leaves is in order, and the pivot terms and the complement are below the front matrix plus the
negative squares. -/
theorem eliminate_fronts.turn.spec (M : ArithModel) (cx : Bool) {κ : Kind} (cx_eq : cx = true ↔ κ = .complex)
    (t : eliminate_fronts.Task κ) (kids : List eliminate_fronts.Left) (facts : t.Facts M cx kids)
    (s : eliminate_fronts.Left) (out : s ∈ eliminate_fronts.turn M cx t kids) :
    s.Good ∧ ∀ x : ℕ → ℂ, s.piv x + s.value x ≤ t.energy kids x + s.neg x := by
  cases t with
  | none n rescale ids gather =>
    obtain ⟨few, res, sup⟩ := facts
    exact eliminate_fronts.turn_none.spec M cx cx_eq rescale res ids (gather kids) few sup s out
  | dense k m C rescale ids δ gather =>
    obtain ⟨kpos, k16, n22, δfin, ⟨good, meets⟩, res, sup⟩ := facts
    exact eliminate_fronts.turn_dense.spec M cx cx_eq C good meets k m kpos k16 n22 rescale res ids δ δfin
      (gather kids) sup s out
  | packed k m ids δ gather => exact facts s out

/-- **`eliminate_fronts`: the inequality (E)** (lines 103-378; page, conclusion 1), at one vector `x`, for the loop with
its turns. `done f` is what front `f` leaves.

Hypotheses:
* `cx_eq`: the kind of the run;
* `some_front`, `earlier`, `once`: the fronts are right (page, Assumes: `symbolic_fronts`): each front but the last is a
  part of exactly one front, which comes later;
* `facts`: for each front, with the complements of this run: `Task.Facts`. For a packed front this is the inequality
  of its turn itself (`PackedTurn`): for such a front the theorem proves nothing about the elimination, it only adds
  the front to the others. Supplied by `elimination.packed_supply.Given.turn` from a run
  (`Audit/Common/PackedSupply.lean`; `elimination.packed_supply.contract` there is this contract in that form), or by
  `turn_packed.spec` from `PackedFacts` (from the calls: `elimination.packed_calls.packed_turn`);
* `represents`: the front matrix of the gathered parts is the sum of the leaves of the front and of the complements of
  its children, at the places of their unknowns (page, Assumes, and `assemble`: each part is read once and put at the
  places of its unknowns). `Audit/Common/FrontRepresentsWords.lean` derives it for dense fronts and fronts without
  pivots (`elimination.front_represents.contract_any_order`, from the plan and a model of the gathering written by
  hand). `elimination.gap_mixed.contract` (`Audit/Common/GapMixed.lean`) states this contract without `represents`,
  `Supplied`, `Rescales` and `Calls.Meets`, from models written by hand.

Concludes:
1. every complement has finite losses `> 0` and every pivot a positive weight (`Good`);
2. **(E)**: summed over all fronts, the complements cancel except the last one.
The number of functionals of a front is not part of the statement. By `turn_dense` and `turn_packed` (their `cnt`) they
are those of the columns of `F` with sign `-1`. In `turn_dense` these are the signs of `eliminate_front_dense`, so their
number is `n_neg`. In `turn_packed` they are the signs `σ` of the data. `PackedFacts` does not tie them to the program.
With the data of a run (`elimination.packed_front.run_data`) they are the signs of the run: `σ c = -1` exactly for `c`
in `I.neg`, the model of the program's list `neg`. `elimination.packed_supply.count_eq` proves that their number is then
`n_neg`, if no block has more negative pivots than columns. -/
theorem eliminate_fronts.contract (M : ArithModel) (cx : Bool) {κ : Kind} (cx_eq : cx = true ↔ κ = .complex)
    (nF : ℕ) (children : ℕ → List ℕ) (task : ℕ → eliminate_fronts.Task κ) (some_front : 0 < nF)
    (earlier : ∀ f < nF, ∀ g ∈ children f, g < f)
    (once : ((List.range nF).flatMap children).Perm (List.range (nF - 1)))
    (x : ℕ → ℂ) (leaf : ℕ → ℝ) (done : ℕ → eliminate_fronts.Left)
    (out : done ∈ eliminate_fronts nF children (fun f kids => eliminate_fronts.turn M cx (task f) kids)
      eliminate_fronts.Left.empty)
    (facts : ∀ f < nF, (task f).Facts M cx ((children f).map done))
    (represents : ∀ f < nF, (task f).energy ((children f).map done) x
      = leaf f + ((children f).map fun g => (done g).value x).sum) :
    (∀ f < nF, (done f).Good) ∧
    (∑ f ∈ Finset.range nF, (done f).piv x) + (done (nF - 1)).value x
      ≤ (∑ f ∈ Finset.range nF, leaf f) + ∑ f ∈ Finset.range nF, (done f).neg x := by
  have each := eliminate_fronts.each_turn nF children _ _ earlier done out
  have turns := fun f h => eliminate_fronts.turn.spec M cx cx_eq (task f) _ (facts f h) (done f) (each f h)
  refine ⟨fun f h => (turns f h).1, ?_⟩
  refine eliminate_fronts.telescope nF children leaf (fun s => s.value x) (fun s => s.neg x) (fun s => s.piv x)
    some_front once done fun f h => ?_
  rw [← represents f h]
  exact (turns f h).2 x

/-- The assumptions of `eliminate_fronts.contract` can be met and the loop can return: one front of order 0. -/
example (M : ArithModel) : ∃ (task : ℕ → eliminate_fronts.Task .real) (done : ℕ → eliminate_fronts.Left),
    done ∈ eliminate_fronts 1 (fun _ => []) (fun f kids => eliminate_fronts.turn M false (task f) kids)
      eliminate_fronts.Left.empty ∧
    (∀ f < 1, (task f).Facts M false []) ∧ ∀ f < 1, ∀ x, (task f).energy [] x = 0 := by
  set g : eliminate_fronts.Gathered .real := ⟨fun _ _ => [], [], fun _ => 0, fun _ => float64Zero, 0⟩ with hg
  set t : eliminate_fronts.Task .real := .none 0 (fun H => pure (fun _ => 0, H)) Fin.elim0 (fun _ => g) with ht
  have sup : eliminate_fronts.Supplied M 0 g := by
    refine ⟨Nat.zero_le _, fun _ _ => le_rfl, fun _ _ x h => absurd h List.not_mem_nil, fun _ _ pre x post h => ?_,
      fun _ _ _ pre x post h => ?_, Nat.zero_le _, fun _ S h => absurd h List.not_mem_nil,
      fun _ S h => absurd h List.not_mem_nil, fun _ => ⟨isFin_float64Zero, val_float64Zero.symm.le, ?_⟩,
      fun _ x h => absurd h List.not_mem_nil⟩
    · simp [hg] at h
    · simp [hg] at h
    · change float64Zero.val ≤ _
      rw [val_float64Zero]; positivity
  have res : ∃ s, s ∈ eliminate_fronts.turn M false t [] := by
    change ∃ s, s ∈ eliminate_fronts.turn_none M false (κ := .real) (n := 0) (fun H => pure (fun _ => 0, H))
      Fin.elim0 g
    refine Prog.exists_bind (eliminate_fronts.assemble.exists_result M _ _ _ _) fun T _ => ?_
    refine Prog.exists_bind (eliminate_fronts.no_pivots.exists_result M _ _) fun lam _ => ?_
    refine Prog.exists_bind ?_ fun _ _ => Prog.exists_pure _
    refine Prog.exists_bind (Prog.exists_pure _) fun r _ => ?_
    exact Prog.exists_bind (Prog.exists_each fun i => i.elim0) fun _ _ => Prog.exists_pure _
  obtain ⟨s, hs⟩ := res
  refine ⟨fun _ => t, Function.update (fun _ => eliminate_fronts.Left.empty) 0 s, ?_, fun _ _ => ?_, fun _ _ x => ?_⟩
  · unfold eliminate_fronts
    exact ⟨_, ⟨s, hs, rfl⟩, rfl⟩
  · exact ⟨Nat.zero_le _, fun H r h => by
      obtain rfl := Prog.mem_pure.1 h
      exact ⟨fun _ => le_rfl, fun _ => rfl, fun ⟨_, h⟩ => absurd rfl h⟩, sup⟩
  · change qf (g.matrix 0) _ = 0
    simp [qf, dotProduct]

end elimination.numeric

