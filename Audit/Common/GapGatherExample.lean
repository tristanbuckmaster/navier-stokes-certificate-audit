import Audit.Common.GapGatherLoop

/-!
# An example with a part that is not zero

One front without pivots of order 1, with one plain leaf: the entry is `x0 = 1`, `y0 = 0`, the proposal is `p = 0`, and
no further units are proposed. All hypotheses of `front_represents.contract_any_order` hold (`any_order_example`) and
all of `contract_gathered` (`gathered_example`), the run returns, and the leaf has the value 1 at `x = 1`.
No dense front occurs in this example.
-/

open NSOrbit NSOrbit.KitFloat Common
open scoped BigOperators Matrix

namespace elimination.gap_gather

open elimination.numeric
open elimination.front_represents (Part Source Exact Lies place adds forms gathered Gathers contract_any_order)
open elimination.kernels.factor (add_lower lower_factor lower_ok pack_rows)
open arith.kernels.residue_product (pow2i pow2i_val nearest_int128 rintZ_abs_sub)
open Cells (qf herm)

/-- The leaf `(1)`. -/
noncomputable def oneLeaf : Plain .real := ⟨1, fun _ => 0, fun _ _ _ => float64One, fun _ _ _ => float64Zero⟩

private def at0 : Fin 1 → ℕ := fun _ => 0

private lemma place0 : place at0 0 = 0 := by simp [elimination.front_represents.place, at0]

private lemma sorted0 : StrictMono at0 := fun a b h => by omega

private lemma lies0 (M : ArithModel) : Lies at0 (plainSource M .real at0 (fun _ => 0) oneLeaf).toPart :=
  ⟨fun (a b : Fin 1) _ => Subsingleton.elim a b, fun _ => ⟨0, rfl⟩⟩

private lemma factor0 (c : ℕ) : (lower_factor 0 false c).IsFin ∧ (lower_factor 0 false c).val = 1 := by
  have e : lower_factor 0 false c = pow2i 0 := by
    simp [lower_factor]
  rw [e]
  have h : (pow2i 0).IsFin ∧ (pow2i 0).val = (2 : ℝ) ^ (0 : ℤ) := pow2i_val (by norm_num) (by norm_num)
  simpa using h

private lemma times (M : ArithModel) {a b : F} {v : ℝ} (af : a.IsFin) (bf : b.IsFin) (e : a.val * b.val = v)
    (fv : IsFloat64 v) : (M.mul_rn a b).IsFin ∧ (M.mul_rn a b).val = v := by
  have r : M.rn (a.val * b.val) = v := by rw [e]; exact rn_of_unbounded M fv.1
  have f : (M.mul_rn a b).IsFin := (mul_rn_isFin_iff M).2 ⟨af, bf, by rw [r]; exact fv.2⟩
  exact ⟨f, (mul_rn_val M f).trans r⟩

private lemma x_one (M : ArithModel) (c : ℕ) :
    (M.mul_rn float64One (lower_factor 0 false c)).IsFin ∧
      (M.mul_rn float64One (lower_factor 0 false c)).val = 1 :=
  times M trivial (factor0 c).1 (by rw [val_float64One, (factor0 c).2, one_mul]) isFloat64_one

private lemma y_zero (M : ArithModel) (c : ℕ) :
    (M.mul_rn float64Zero (lower_factor 0 false c)).IsFin ∧
      (M.mul_rn float64Zero (lower_factor 0 false c)).val = 0 :=
  times M isFin_float64Zero (factor0 c).1 (by rw [val_float64Zero, zero_mul]) isFloat64_zero

private lemma le_abs_fin {y L : F} (yf : y.IsFin) (Lf : L.IsFin) (h : |y.val| ≤ L.val) :
    Float64Val.le y.abs L := by
  obtain ⟨a, ha, rfl⟩ := exists_finite_of_isFin yf
  obtain ⟨b, hb, rfl⟩ := exists_finite_of_isFin Lf
  exact h

private lemma lt_fin {a b : F} (af : a.IsFin) (bf : b.IsFin) : Float64Val.lt a b ↔ a.val < b.val := by
  obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin af
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin bf
  exact Iff.rfl

/-- `add_lower` does not report on the entry 1 with the units 0. -/
private lemma good_one (M : ArithModel) : ¬ (add_lower M 0 false true (fun _ : Fin 1 => float64One)
    (fun _ => float64Zero) (fun _ => float64Zero) (fun _ => float64Zero) float64Zero float64Zero).bad := by
  rintro (r | ⟨c, hc⟩)
  · omega
  apply hc
  have x := x_one M c
  have big : |(10 : ℝ) ^ 200| ≤ omegaMax := by
    rw [abs_of_nonneg (by positivity)]
    have h : (10 : ℝ) ^ 200 ≤ 2 ^ 700 := by
      calc (10 : ℝ) ^ 200 = (10 ^ 2) ^ 100 := by rw [← pow_mul]
        _ ≤ (2 ^ 7) ^ 100 := pow_le_pow_left₀ (by positivity) (by norm_num) _
        _ = 2 ^ 700 := by rw [← pow_mul]
    refine h.trans (le_trans ?_ (two_zpow_le_omegaMax (e := 700) (by norm_num)))
    rw [show (700 : ℤ) = ((700 : ℕ) : ℤ) by norm_num, zpow_natCast]
  have small : |(1 : ℝ) / 10 ^ 280| ≤ omegaMax := by
    rw [abs_of_nonneg (by positivity)]
    exact le_trans (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)) one_le_omegaMax
  have xa : (M.mul_rn float64One (lower_factor 0 false c)).abs.IsFin := isFin_abs_iff.2 x.1
  have xv : (M.mul_rn float64One (lower_factor 0 false c)).abs.val = 1 := by
    rw [val_abs, x.2, abs_one]
  refine ⟨?_, fun h => ?_, fun h => h.1 rfl, ?_, fun h => ?_⟩
  · have l := Common.lit_val M big
    rw [lt_fin xa l.1, xv, l.2]
    refine lt_of_lt_of_le (show (1 : ℝ) < 2 by norm_num) (le_rn_of_le M ?_ ?_)
    · simpa using isFloat64Unbounded_zpow (e := 1) (by norm_num)
    · exact le_trans (by norm_num) (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : (200 : ℕ) ≠ 0))
  · have l := Common.lit_val M small
    have lt := h.2
    rw [lt_fin xa l.1, xv, l.2] at lt
    refine absurd lt (not_lt.2 (rn_le_of_le M isFloat64Unbounded_one ?_))
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num)
  · have q : (pow2i (-53)).IsFin ∧ (pow2i (-53)).val = (2 : ℝ) ^ (-53 : ℤ) := pow2i_val (by norm_num) (by norm_num)
    have oa : float64One.abs.IsFin := isFin_abs_iff.2 trivial
    have m : M.mul_ru float64One.abs (pow2i (-53))
        = roundRUVal M.ru M.ru_mem (float64One.abs.val * (pow2i (-53)).val) := by
      obtain ⟨a, ha, ea⟩ := exists_finite_of_isFin oa
      obtain ⟨b, hb, eb⟩ := exists_finite_of_isFin q.1
      rw [ea, eb, M.mul_ru_eq]; rfl
    have v : float64One.abs.val * (pow2i (-53)).val = (2 : ℝ) ^ (-53 : ℤ) := by
      rw [val_abs, val_float64One, abs_one, one_mul, q.2]
    have f53 : IsFloat64 ((2 : ℝ) ^ (-53 : ℤ)) := isFloat64_zpow (by norm_num) (by norm_num)
    rw [m, v, roundRUVal_eq_self M f53]
    refine le_abs_fin isFin_float64Zero trivial ?_
    rw [val_float64Zero, abs_zero]
    change (0 : ℝ) ≤ (2 : ℝ) ^ (-53 : ℤ)
    positivity
  · have h1 : (c : ℕ) < 1 := c.isLt
    omega

/-- `pack_rows` with 92 bits does not report on a pair with `|h| <= 2`, `|l| <= 1`. -/
private lemma pack_ok (M : ArithModel) {h l : F} (hf : h.IsFin) (lf : l.IsFin) (hb : |h.val| ≤ 2)
    (lb : |l.val| ≤ 1) : ¬ (pack_rows M 92 94 false true h l).bad := by
  have s : (pow2i 92).IsFin ∧ (pow2i 92).val = (2 : ℝ) ^ (92 : ℤ) := pow2i_val (by norm_num) (by norm_num)
  have b : (pow2i 94).IsFin ∧ (pow2i 94).val = (2 : ℝ) ^ (94 : ℤ) := pow2i_val (by norm_num) (by norm_num)
  have sa : |(pow2i 92).val| = (2 : ℝ) ^ (92 : ℤ) := by rw [s.2, abs_of_pos (by positivity)]
  have y : ∀ (x : F) (B : ℝ), x.IsFin → |x.val| ≤ B → B ≤ 2 →
      (nearest_int128 M x (pow2i 92)).2.2.IsFin ∧
        |(nearest_int128 M x (pow2i 92)).2.2.val| ≤ B * 2 ^ (92 : ℤ) + 1 / 2 := by
    intro x B xf xb B2
    obtain ⟨c1, c2, -⟩ := arith.kernels.residue_product.nearest_int128.contract M (x := x) (t := 92)
      (by norm_num) (by norm_num) s.1 sa rfl
    have prod : |x.val * (pow2i 92).val| ≤ B * 2 ^ (92 : ℤ) := by
      rw [abs_mul, sa]; exact mul_le_mul_of_nonneg_right xb (by positivity)
    have small : |x.val * (pow2i 92).val| ≤ 2 ^ 124 :=
      prod.trans ((mul_le_mul_of_nonneg_right B2 (by positivity)).trans (by norm_num))
    obtain ⟨yf, yb⟩ := c2 xf small
    have v := (c1 yf yb).2.1
    refine ⟨yf, ?_⟩
    rw [v]
    have d := rintZ_abs_sub (x.val * (pow2i 92).val)
    have t := abs_sub_abs_le_abs_sub ((arith.kernels.residue_product.rintZ (x.val * (pow2i 92).val) : ℤ) : ℝ)
      (x.val * (pow2i 92).val)
    rw [abs_sub_comm] at d
    linarith
  have half : (lit M (1 / 2)).IsFin ∧ (lit M (1 / 2)).val = 1 / 2 := by
    have big : |(1 : ℝ) / 2| ≤ omegaMax := by
      rw [abs_of_nonneg (by norm_num)]; exact le_trans (by norm_num) one_le_omegaMax
    have l := Common.lit_val M big
    refine ⟨l.1, l.2.trans (rn_of_unbounded M ?_)⟩
    rw [show (1 / 2 : ℝ) = 2 ^ (-1 : ℤ) by norm_num]
    exact isFloat64Unbounded_zpow (by norm_num)
  have lo : (M.mul_rn (pow2i 94) (lit M (1 / 2))).IsFin ∧
      (M.mul_rn (pow2i 94) (lit M (1 / 2))).val = (2 : ℝ) ^ (93 : ℤ) :=
    times M b.1 half.1 (by rw [b.2, half.2]; norm_num) (isFloat64_zpow (by norm_num) (by norm_num))
  rintro ⟨-, bad | ⟨c, -⟩⟩
  · apply bad
    obtain ⟨p1, p2⟩ := y h 2 hf hb le_rfl
    obtain ⟨q1, q2⟩ := y l 1 lf lb (by norm_num)
    exact ⟨le_abs_fin p1 b.1 (by rw [b.2]; exact p2.trans (by norm_num)),
      le_abs_fin q1 lo.1 (by rw [lo.2]; exact q2.trans (by norm_num))⟩
  · exact Bool.false_ne_true c

/-! ## The data of the front -/

private noncomputable def src (M : ArithModel) : List (Source .real) :=
  sources M .real at0 (fun _ => 0) [oneLeaf] []

private lemma call (M : ArithModel) : CallFacts M (κ := .real) at0 (fun _ => 0) [oneLeaf] [] := by
  refine ⟨sorted0, fun q hq => ?_, fun q hq => ?_, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
    by simp, by simp⟩
  · rw [List.mem_singleton] at hq
    subst hq
    exact lies0 M
  · rw [List.mem_singleton] at hq
    subst hq
    intro a b _
    have ab : a = b := Subsingleton.elim (α := Fin 1) a b
    have c : decide (a = b) = true := decide_eq_true ab
    have d : decide (place at0 (oneLeaf.lids a) < place at0 (oneLeaf.lids b)) = false := by
      refine decide_eq_false ?_
      change ¬ place at0 0 < place at0 0
      exact lt_irrefl _
    have e : (-(0 : ℤ) - 0) = 0 := by norm_num
    rw [c, d, e]
    exact good_one M

/-- The one pair that is added to the entry `(0, 0)`. -/
private noncomputable def pair (M : ArithModel) : Fin 1 → F × F := fun c =>
  (M.mul_rn float64One (lower_factor 0 false c), M.mul_rn float64Zero (lower_factor 0 false c))

private lemma added (M : ArithModel) : adds at0 (src M) 0 0 = [pair M] := by
  unfold src sources adds
  simp only [List.map_cons, List.map_nil, List.append_nil, List.flatMap_cons, List.flatMap_nil]
  change (List.finRange 1).flatMap (fun a => (List.finRange 1).filterMap fun b =>
    if b ≤ a ∧ max (place at0 0) (place at0 0) = 0 ∧ min (place at0 0) (place at0 0) = 0 then
      some fun c : Fin 1 =>
        (M.mul_rn float64One (lower_factor (-0 - 0) (decide (place at0 0 < place at0 0)) c),
          M.mul_rn float64Zero (lower_factor (-0 - 0) (decide (place at0 0 < place at0 0)) c))
    else none) = [pair M]
  have e : (-(0 : ℤ) - 0) = 0 := by norm_num
  have fr : List.finRange 1 = [0] := rfl
  rw [fr]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filterMap_cons, List.filterMap_nil]
  rw [if_pos ⟨le_rfl, by rw [place0, max_self], by rw [place0, min_self]⟩]
  dsimp only
  refine congrArg (fun z => [z]) (funext fun c => ?_)
  have c0 : c = 0 := Subsingleton.elim (α := Fin 1) _ _
  rw [c0]
  simp only [place0, e, pair]
  rfl

/-- The front entry is a pair near 1. -/
private lemma entry (M : ArithModel) (c : Fin 1) :
    (entry_sum M (adds at0 (src M) 0 0) c).1.IsFin ∧ (entry_sum M (adds at0 (src M) 0 0) c).2.IsFin ∧
      |(entry_sum M (adds at0 (src M) 0 0) c).1.val| ≤ 2 ∧ |(entry_sum M (adds at0 (src M) 0 0) c).2.val| ≤ 1 := by
  have x := x_one M c
  have y := y_zero M c
  have new : entry_sum M (adds at0 (src M) 0 0) c
      = elimination.kernels.factor.extend_add M float64Zero float64Zero (pair M c).1 (pair M c).2 := by
    rw [added]
    rfl
  have pr : elimination.kernels.factor.extend_add M float64Zero float64Zero (pair M c).1 (pair M c).2
      = ((entry_sum M (adds at0 (src M) 0 0) c).1, (entry_sum M (adds at0 (src M) 0 0) c).2) := by rw [new]
  have z : elimination.kernels.factor.OnGrid (-1074) float64Zero.val := ⟨0, by simp [val_float64Zero]⟩
  have gx := elimination.kernels.factor.onGrid_etaMin (x := (pair M c).1) x.1
  have gy := elimination.kernels.factor.onGrid_etaMin (x := (pair M c).2) y.1
  obtain ⟨-, c2, c3, c4, c5, -⟩ := elimination.kernels.factor.extend_add.contract M pr le_rfl (fun _ => z)
    (fun _ => z) (fun _ => gx) (fun _ => gy) (fun _ _ => by simp [val_float64Zero])
    (fun _ _ => by
      have v : (pair M c).2.val = 0 := y.2
      rw [v, abs_zero]
      have := u_nonneg
      positivity)
  have fin := c2 isFin_float64Zero isFin_float64Zero x.1 y.1 (by rw [val_float64Zero, abs_zero]; positivity)
    (by
      have v : (pair M c).1.val = 1 := x.2
      rw [v, abs_one]
      exact one_le_zpow₀ (by norm_num) (by norm_num))
  obtain ⟨hf, lf, total⟩ := c5 rfl rfl x.1 y.1 (by
    have v : (pair M c).1.val = 1 := x.2
    rw [v, abs_one]
    exact one_le_zpow₀ (by norm_num) (by norm_num))
  have sum : (entry_sum M (adds at0 (src M) 0 0) c).1.val + (entry_sum M (adds at0 (src M) 0 0) c).2.val = 1 := by
    have v : (pair M c).1.val = 1 := x.2
    have w : (pair M c).2.val = 0 := y.2
    rw [total, v, w, add_zero]
  have l := (c4 fin).1
  change |(entry_sum M (adds at0 (src M) 0 0) c).2.val| ≤ u * |(entry_sum M (adds at0 (src M) 0 0) c).1.val| at l
  have u2 : u ≤ 1 / 4 := by unfold u; norm_num
  set hi := (entry_sum M (adds at0 (src M) 0 0) c).1.val with hhi
  set lo := (entry_sum M (adds at0 (src M) 0 0) c).2.val with hlo
  have l' : |lo| ≤ 1 / 4 * |hi| := l.trans (mul_le_mul_of_nonneg_right u2 (abs_nonneg _))
  have t : |hi| - |lo| ≤ 1 := by
    have h := abs_sub_abs_le_abs_add hi lo
    rwa [sum, abs_one] at h
  exact ⟨hf, lf, by linarith, by linarith⟩

/-- The task: no pivots, no further units. -/
private noncomputable def theTask (M : ArithModel) (amax : ℕ → F) : eliminate_fronts.Task .real :=
  .none 1 (rescale M fun _ => pure fun _ _ => 0) at0 fun _ => gathered at0 (src M) (fun _ => 0) amax 1

private lemma no_units (M : ArithModel) (H : PairMat .real 1 1) :
    ((fun _ => 0), H) ∈ rescale M (fun _ => pure fun _ _ => 0) H ∧
      ∀ r ∈ rescale M (fun _ => pure fun _ _ => 0) H, r = ((fun _ => 0), H) := by
  set inc : Fin 8 → Fin 1 → Fin 1025 := fun _ _ => 0 with hinc
  have d0 : units_of inc = fun _ => 0 := by
    funext i; simp [units_of, hinc]
  have still : ¬ ∃ i, units_of inc i ≠ 0 := by simp [d0]
  have back : store .real 1 (load H) = H := by
    funext i j
    have i0 : i = 0 := Subsingleton.elim _ _
    have j0 : j = 0 := Subsingleton.elim _ _
    subst i0 j0
    have a : load H ((spot .real 1 0 0 0 : ℕ) : ℤ) = (H 0 0).hi := rfl
    have b : load H ((half .real 1 + spot .real 1 0 0 0 : ℕ) : ℤ) = (H 0 0).lo := rfl
    change (⟨load H ((spot .real 1 0 0 0 : ℕ) : ℤ), load H ((half .real 1 + spot .real 1 0 0 0 : ℕ) : ℤ)⟩
      : PairOf .real) = H 0 0
    rw [a, b]
  constructor
  · refine ⟨inc, rfl, load H, ?_, ?_⟩
    · rw [if_neg still]; rfl
    · change ((fun _ => 0), H) = (units_of inc, store .real 1 (load H))
      rw [back, d0]
  · intro r hr
    obtain ⟨i, hi, mem, hm, e⟩ := hr
    obtain rfl : i = inc := hi
    rw [if_neg still] at hm
    obtain rfl : mem = load H := hm
    obtain rfl : r = _ := e
    rw [back, d0]

/-- **The turn returns.** -/
private lemma turn_returns (M : ArithModel) (amax : ℕ → F) :
    ∃ s, s ∈ eliminate_fronts.turn M false (theTask M amax) [] := by
  have nof : forms at0 (src M) = [] := rfl
  set T0 : ℕ → ℕ → Fin 1 → F × F := fun i j =>
    if j ≤ i then entry_sum M (adds at0 (src M) i j) else fun _ => (float64Zero, float64Zero) with hT0
  have asm : T0 ∈ eliminate_fronts.assemble M 1 (adds at0 (src M)) (forms at0 (src M)) (fun _ => 0) := by
    unfold eliminate_fronts.assemble
    dsimp only
    rw [if_pos nof]
    exact rfl
  have only : ∀ T ∈ eliminate_fronts.assemble M 1 (adds at0 (src M)) (forms at0 (src M)) (fun _ => 0), T = T0 := by
    intro T hT
    unfold eliminate_fronts.assemble at hT
    dsimp only at hT
    rw [if_pos nof] at hT
    exact hT
  have e00 : T0 0 0 = entry_sum M (adds at0 (src M) 0 0) := if_pos le_rfl
  obtain ⟨hf, lf, hb, lb⟩ := entry M 0
  set H : PairMat .real 1 1 := fun i j => eliminate_fronts.word (κ := .real) (T0 i j) with hH
  have ok : ¬ (pack_rows M 92 94 false true (H 0 0).hi (H 0 0).lo).bad := by
    have a : (H 0 0).hi = (entry_sum M (adds at0 (src M) 0 0) (0 : Fin 1)).1 := by
      change (T0 0 0 _).1 = _
      rw [e00]; rfl
    have b : (H 0 0).lo = (entry_sum M (adds at0 (src M) 0 0) (0 : Fin 1)).2 := by
      change (T0 0 0 _).2 = _
      rw [e00]; rfl
    rw [a, b]
    exact pack_ok M hf lf hb lb
  have packs : ∀ (ids : Fin 1 → ℕ) (e : Fin 1 → ℤ) (sur : Option (Fin 1 → F)),
      ∃ form, form ∈ eliminate_fronts.pack M false (κ := .real) (rescale M fun _ => pure fun _ _ => 0) ids e sur H := by
    intro ids e sur
    unfold eliminate_fronts.pack
    refine Prog.exists_bind ⟨_, (no_units M H).1⟩ fun r hr => ?_
    obtain rfl := (no_units M H).2 r hr
    refine Prog.exists_bind (Prog.exists_each fun i => Prog.exists_each fun j => ?_) fun _ _ => Prog.exists_pure _
    have i0 : i = 0 := Subsingleton.elim _ _
    have j0 : j = 0 := Subsingleton.elim _ _
    subst i0 j0
    rw [if_pos le_rfl]
    exact ⟨_, _, ⟨(), ok, rfl⟩, rfl⟩
  change ∃ s, s ∈ eliminate_fronts.turn_none M false (κ := .real) (n := 1) (rescale M fun _ => pure fun _ _ => 0) at0
    (gathered at0 (src M) (fun _ => 0) amax 1)
  refine Prog.exists_bind ⟨T0, asm⟩ fun T hT => ?_
  obtain rfl := only T hT
  refine Prog.exists_bind (eliminate_fronts.no_pivots.exists_result M _ _) fun lam _ => ?_
  exact Prog.exists_bind (packs _ _ _) fun _ _ => Prog.exists_pure _

/-- The leaf has the value 1 at `x = 1`. -/
private lemma value_one (M : ArithModel) :
    (plainSource M .real at0 (fun _ => 0) oneLeaf).toPart.value (fun _ => 1) = 1 := by
  have v : (eliminate_fronts.word (κ := .real) (fun c => (oneLeaf.x0 (0 : Fin 1) (0 : Fin 1) c,
      oneLeaf.y0 (0 : Fin 1) (0 : Fin 1) c))).val = 1 := by
    change ((float64One.val : ℂ) + (float64Zero.val : ℂ)) = 1
    rw [val_float64One, val_float64Zero]
    simp
  change qf (units (fun _ : Fin 1 => (0 : ℤ)) *
    (herm (fun a b : Fin 1 => (eliminate_fronts.word (κ := .real) (fun c => (oneLeaf.x0 a b c, oneLeaf.y0 a b c))).val)
      - Matrix.diagonal (fun _ : Fin 1 => ((0 : ℝ) : ℂ))) * units (fun _ : Fin 1 => (0 : ℤ))) (fun _ : Fin 1 => 1) = 1
  have one : units (fun _ : Fin 1 => (0 : ℤ)) = 1 := by
    unfold units
    simp
  have zero : Matrix.diagonal (fun _ : Fin 1 => ((0 : ℝ) : ℂ)) = 0 := by simp
  rw [one, zero, sub_zero, Matrix.one_mul, Matrix.mul_one]
  have h : (herm (fun a b : Fin 1 => (eliminate_fronts.word (κ := .real)
      (fun c => (oneLeaf.x0 a b c, oneLeaf.y0 a b c))).val)) 0 0 = 1 := by
    have e : (eliminate_fronts.word (κ := .real) (fun c => (oneLeaf.x0 (0 : Fin 1) (0 : Fin 1) c,
        oneLeaf.y0 (0 : Fin 1) (0 : Fin 1) c))).val = 1 := v
    simp only [Cells.herm, lt_irrefl, if_false, e, Complex.one_re, Complex.ofReal_one]
  simp [Cells.qf, dotProduct, Matrix.mulVec, h]

/-- The run of one front, with what both contracts ask for. -/
private lemma run (M : ArithModel) : ∃ (amax : ℕ → F) (done : ℕ → eliminate_fronts.Left),
    done ∈ eliminate_fronts 1 (fun _ => []) (fun _ kids => eliminate_fronts.turn M false (theTask M amax) kids)
      eliminate_fronts.Left.empty ∧ RowMax M (adds at0 (src M)) amax ∧
    IsTask M (gathered at0 (src M) (fun _ => 0) amax 1) [] (theTask M amax) 1 0 at0 := by
  obtain ⟨amax, rows⟩ := rowMax_exists M (adds at0 (src M))
  obtain ⟨s, hs⟩ := turn_returns M amax
  refine ⟨amax, Function.update (fun _ => eliminate_fronts.Left.empty) 0 s, ?_, rows, ?_⟩
  · unfold eliminate_fronts
    exact ⟨_, ⟨s, hs, rfl⟩, rfl⟩
  · exact IsTask.none _ _ _ rfl (by norm_num)

/-- **All hypotheses of `contract_any_order` hold** for a run with one part that is not zero. -/
theorem any_order_example (M : ArithModel) : ∃ done : ℕ → eliminate_fronts.Left,
    (∀ f < 1, (done f).Good) ∧
    (∑ f ∈ Finset.range 1, (done f).piv fun _ => 1) + (done 0).value (fun _ => 1)
      ≤ 1 + ∑ f ∈ Finset.range 1, (done f).neg fun _ => 1 := by
  obtain ⟨amax, done, out, rows, shape⟩ := run M
  have sup := (supplied M (call M) amax rows).1
  have h := contract_any_order M false (κ := .real) (by simp) 1 (fun _ => []) (fun _ => theTask M amax) Nat.one_pos
    (fun _ _ g hg => absurd hg List.not_mem_nil) (by simp) (fun _ => 1) done out
    (fun _ _ => shape.facts false sup) (fun _ => 1) (fun _ => 0) (fun _ => at0) (fun _ _ => 0)
    (fun _ => [plainSource M .real at0 (fun _ => 0) oneLeaf]) (fun _ => src M) (fun _ _ => fun _ _ _ => fun _ =>
      (float64Zero, float64Zero))
    (fun _ _ => sorted0) (fun _ _ s hs => by rw [List.mem_singleton] at hs; subst hs; exact lies0 M)
    (fun _ _ g hg => absurd hg List.not_mem_nil) (fun _ _ => List.Perm.refl _)
    (fun _ _ => shape.gathers _ _ amax 1 rfl) (fun _ _ => exact_sources M (call M))
  have v : ∑ f ∈ Finset.range 1, ([plainSource M .real at0 (fun _ => 0) oneLeaf].map fun s =>
      s.toPart.value fun _ => 1).sum = 1 := by
    simp [value_one]
  rw [v] at h
  exact ⟨done, h⟩

/-- **All hypotheses of `contract_gathered` hold** for the same run. -/
theorem gathered_example (M : ArithModel) : ∃ done : ℕ → eliminate_fronts.Left,
    (∀ f < 1, (done f).Good) ∧
    (∑ f ∈ Finset.range 1, (done f).piv fun _ => 1) + (done 0).value (fun _ => 1)
      ≤ 1 + ∑ f ∈ Finset.range 1, (done f).neg fun _ => 1 := by
  obtain ⟨amax, done, out, rows, shape⟩ := run M
  have h := contract_gathered M false (κ := .real) (by simp) 1 (fun _ => []) (fun _ => theTask M amax) Nat.one_pos
    (fun _ _ g hg => absurd hg List.not_mem_nil) (by simp) (fun _ => 1) done out
    (fun _ => 1) (fun _ => 0) (fun _ => at0) (fun _ _ => 0) (fun _ => amax) (fun _ => [oneLeaf])
    (fun _ _ => fun _ _ _ => fun _ => 0) (fun _ => [])
    (fun _ _ => sorted0) (fun _ _ => (call M).plain_lies) (fun _ _ => (call M).plain_good)
    (fun _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩)
    (fun _ _ g hg => absurd hg List.not_mem_nil) (fun _ _ g hg => absurd hg List.not_mem_nil)
    (fun _ _ g hg => absurd hg List.not_mem_nil) (fun _ _ => by simp) (fun _ _ => by simp)
    (fun _ _ => rows) (fun _ _ => shape)
  have v : ∑ f ∈ Finset.range 1, (([oneLeaf].map fun q =>
        (plainSource M .real at0 (fun _ => 0) q).toPart.value fun _ => 1).sum
      + (([] : List (Stored .real)).map fun q => q.s.value fun _ => 1).sum) = 1 := by
    simp [value_one]
  rw [v] at h
  exact ⟨done, h⟩

#print axioms any_order_example
#print axioms gathered_example

end elimination.gap_gather
