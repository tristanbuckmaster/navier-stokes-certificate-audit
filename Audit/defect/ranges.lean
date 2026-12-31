import Audit.Common.Prog
import Audit.Common.Float
import Audit.arith.kernels.balls
import Mathlib.Tactic.Linarith

/-!
# `defect/ranges.py`

Page: `ranges.md`. In Lean: `smallest_accumulated_radius` and `factor_sizes`. The other functions of the file are not
part of this step.

`factor_sizes`: an array of balls is the list of its entries, so the shapes of the arrays are not modelled. The two
stops of the source on a bad argument are its `require_finite` calls (here) and an empty array or an empty set of keys
(no result). `check_factor_sizes`, which tests the returned numbers, is not part of this step; its tests stand as
hypotheses of conclusion 5.

Supporting theorems. RND-323 and RND-324, named for `smallest_accumulated_radius`, are about the lengths of `L2` and `L3`, not
about this function, and are not used.
-/

open NSOrbit NSOrbit.KitFloat Common
open arith.kernels.balls arith.kernels.exact_arith

namespace defect.ranges

variable {κ : Type} {ι : κ → Type}

/-! ### `smallest_accumulated_radius` -/

/-- Lines 99-101, one entry of one kind of pairing: the parts that have this kind, added in order, each addition
rounded. A part is the list of its matrices of radii, one for each kind that it has; the shapes agree between the parts
(page, third assumption). -/
def total (M : ArithModel) (parts : List (∀ k, Option (ι k → Float64Val))) (k : κ) (i : ι k) : Float64Val :=
  (parts.filterMap fun p => p k).foldl (fun s r => M.add_rn s (r i)) float64Zero

/-- The kind `k` stands in some part. -/
def Present (parts : List (∀ k, Option (ι k → Float64Val))) (k : κ) : Prop := ∃ p ∈ parts, (p k).isSome = true

/-- `smallest_accumulated_radius`, lines 96-106. The result is the smallest total. -/
noncomputable def smallest_accumulated_radius (M : ArithModel) (parts : List (∀ k, Option (ι k → Float64Val))) :
    Prog Float64Val := do
  Prog.require (∃ k : κ, Present parts k)
  -- line 103, and the minimum of line 104 stops on an empty matrix
  Prog.require (∀ k, Present parts k → Nonempty (ι k) ∧ ∀ i, (total M parts k i).IsFin)
  let s ← Prog.any fun s => (∃ k i, Present parts k ∧ s = total M parts k i) ∧
    ∀ k i, Present parts k → s.val ≤ (total M parts k i).val
  Prog.require ((lit M (1 / 10 ^ 30)).val ≤ s.val)
  pure s

/-- A result exists if some kind is present, no matrix is empty, the totals are finite and none of them is below the
limit. -/
theorem smallest_accumulated_radius.exists_result [Finite κ] [∀ k, Finite (ι k)] (M : ArithModel)
    (parts : List (∀ k, Option (ι k → Float64Val))) (some_kind : ∃ k : κ, Present parts k)
    (fin : ∀ k, Present parts k → Nonempty (ι k) ∧ ∀ i, (total M parts k i).IsFin)
    (big : ∀ k i, Present parts k → (lit M (1 / 10 ^ 30)).val ≤ (total M parts k i).val) :
    ∃ s, s ∈ smallest_accumulated_radius M parts := by
  obtain ⟨k₀, h₀⟩ := some_kind
  obtain ⟨i₀⟩ := (fin k₀ h₀).1
  have ne : Nonempty {p : Σ k, ι k // Present parts p.1} := ⟨⟨⟨k₀, i₀⟩, h₀⟩⟩
  obtain ⟨m, hm⟩ := Finite.exists_min fun p : {p : Σ k, ι k // Present parts p.1} =>
    (total M parts p.1.1 p.1.2).val
  refine Prog.exists_bind (Prog.exists_require ⟨k₀, h₀⟩) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_require fin) fun _ _ => ?_
  refine Prog.exists_bind ?_ fun s hs => ?_
  · exact ⟨total M parts m.1.1 m.1.2, ⟨m.1.1, m.1.2, m.2, rfl⟩, fun k i h => hm ⟨⟨k, i⟩, h⟩⟩
  obtain ⟨⟨k, i, h, rfl⟩, -⟩ := hs
  exact Prog.exists_bind (Prog.exists_require (big k i h)) fun _ _ => Prog.exists_pure _

/-- `smallest_accumulated_radius`. The result is the smallest rounded total, a finite double not below the double
`10⁻³⁰`; and for each kind that is present and each entry, the exact sum of the radii over the parts that have this
kind (a part without it counts as 0) is at least `10⁻³⁰ (1 − 9u)`. -/
theorem smallest_accumulated_radius.contract (M : ArithModel) (parts : List (∀ k, Option (ι k → Float64Val)))
    (eight : parts.length ≤ 8)
    (radii : ∀ p ∈ parts, ∀ k r, p k = some r → ∀ i, (r i).IsFin ∧ 0 ≤ (r i).val)
    (s : Float64Val) (out : s ∈ smallest_accumulated_radius M parts) :
    s.IsFin ∧ (lit M (1 / 10 ^ 30)).val ≤ s.val ∧
    (∃ k i, Present parts k ∧ s = total M parts k i) ∧
    ∀ k, Present parts k → ∀ i, s.val ≤ (total M parts k i).val ∧
      1 / 10 ^ 30 * (1 - 9 * u) ≤ ((parts.filterMap fun p => p k).map fun r => (r i).val).sum := by
  obtain ⟨_, _, out⟩ := Prog.mem_bind.1 out
  obtain ⟨_, fin, out⟩ := Prog.mem_bind.1 out
  obtain ⟨t, ⟨⟨k₀, i₀, h₀, e⟩, least⟩, out⟩ := Prog.mem_bind.1 out
  obtain ⟨_, big, out⟩ := Prog.mem_bind.1 out
  obtain rfl := Prog.mem_pure.1 out
  rw [Prog.mem_require] at fin big
  refine ⟨e ▸ (fin k₀ h₀).2 i₀, big, ⟨k₀, i₀, h₀, e⟩, fun k hk i => ⟨least k i hk, ?_⟩⟩
  have terms : ∀ r ∈ parts.filterMap fun p => p k, 0 ≤ (r i).val := by
    intro r hr
    obtain ⟨p, hp, h⟩ := List.mem_filterMap.1 hr
    exact (radii p hp k r h i).2
  have finite := (fin k hk).2 i
  unfold total at finite
  have up := (foldl_add_rn_bounds M (parts.filterMap fun p => p k) (fun r => r i) float64Zero finite
    (by rw [val_float64Zero]) terms).2
  rw [val_float64Zero, zero_add] at up
  have len : (parts.filterMap fun p => p k).length ≤ 8 := le_trans (List.length_filterMap_le _ _) eight
  have S0 : 0 ≤ ((parts.filterMap fun p => p k).map fun r => (r i).val).sum :=
    List.sum_nonneg fun x hx => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
      exact terms r hr
  set S := ((parts.filterMap fun p => p k).map fun r => (r i).val).sum
  have u0 := u_nonneg
  have h8 : (1 + u) ^ (parts.filterMap fun p => p k).length ≤ (1 + u) ^ 8 :=
    pow_le_pow_right₀ (by linarith) len
  have hn : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 10 ^ 30 :=
    (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-1022 : ℤ) ≤ -100)).trans (by norm_num)
  have lv : (1 - u) * (1 / 10 ^ 30) ≤ (lit M (1 / 10 ^ 30)).val := by
    rw [(lit_val M (x := 1 / 10 ^ 30) (by
      rw [abs_of_nonneg (by positivity)]
      exact le_trans (by norm_num) two_le_omegaMax)).2]
    exact rn_ge_of_normal M hn
  have chain : (1 - u) * (1 / 10 ^ 30) ≤ (1 + u) ^ 8 * S :=
    lv.trans (big.trans ((least k i hk).trans (up.trans (mul_le_mul_of_nonneg_right h8 S0))))
  have key : (1 - 9 * u) * (1 + u) ^ 8 ≤ 1 - u := by unfold u; norm_num
  have pos : (0 : ℝ) < (1 + u) ^ 8 := pow_pos (by linarith) 8
  refine le_of_mul_le_mul_left ?_ pos
  calc (1 + u) ^ 8 * (1 / 10 ^ 30 * (1 - 9 * u)) = ((1 - 9 * u) * (1 + u) ^ 8) * (1 / 10 ^ 30) := by ring
    _ ≤ (1 - u) * (1 / 10 ^ 30) := mul_le_mul_of_nonneg_right key (by positivity)
    _ ≤ (1 + u) ^ 8 * S := chain

/-- The assumptions of `smallest_accumulated_radius.contract` can hold: one part with one kind, a single radius 1. -/
example : ∃ (parts : List (∀ _ : Unit, Option (Unit → Float64Val))), parts.length ≤ 8 ∧
    ∀ p ∈ parts, ∀ k r, p k = some r → ∀ i, (r i).IsFin ∧ 0 ≤ (r i).val := by
  refine ⟨[fun _ => some fun _ => float64One], by simp, fun p hp k r h i => ?_⟩
  obtain rfl := List.mem_singleton.1 hp
  obtain rfl := Option.some.inj h
  exact ⟨trivial, by change (0 : ℝ) ≤ 1; norm_num⟩

/-! ### `factor_sizes`

The stage multiplies a radial and an angular weight ball on the card (`arith/kernels/balls.cuh`, `ball_mul`) and takes
`W' = (a₀ + |a₁| + a₂) · UP` (`adjoint/adjoint_defect.py:353-355`, `adjoint/norms.py:203-205`; `UP = FACTOR`). -/

/-- `FACTOR`, line 179: `1 + 1e-9`, a rounded sum. -/
noncomputable def FACTOR (M : ArithModel) : Float64Val := M.add_rn (lit M 1) (lit M (1 / 10 ^ 9))

/-- One entry of `lower`, line 192: `(h - |l|) - r`. -/
noncomputable def low_entry (M : ArithModel) (e : RealBall) : Float64Val := M.sub_rn (M.sub_rn e.hi e.lo.abs) e.rad

/-- One entry of `upper`, line 187: `(|h| + |l|) + r`. -/
noncomputable def up_entry (M : ArithModel) (e : RealBall) : Float64Val := M.add_rn (M.add_rn e.hi.abs e.lo.abs) e.rad

/-- A least element of an array, with infinities. An empty array gives no result. -/
def fmin (l : List Float64Val) : Prog Float64Val := Prog.any fun m => m ∈ l ∧ ∀ x ∈ l, m.le x

/-- A largest element of an array. An empty array gives no result. -/
def fmax (l : List Float64Val) : Prog Float64Val := Prog.any fun m => m ∈ l ∧ ∀ x ∈ l, x.le m

/-- `_low`, lines 196-197, for one array of balls. -/
noncomputable def _low (M : ArithModel) (ball : List RealBall) : Prog Float64Val := do
  let m ← fmin (ball.map (low_entry M))
  pure (M.div_rn m (FACTOR M))

/-- `_up`, lines 198-199. -/
noncomputable def _up (M : ArithModel) (ball : List RealBall) : Prog Float64Val := do
  let m ← fmax (ball.map (up_entry M))
  pure (M.mul_rn m (FACTOR M))

/-- The arguments of `factor_sizes`. An array of balls is the list of its entries. -/
structure SizeArgs (nr na nt : ℕ) where
  radial_weights : Fin nr → List RealBall
  angular_weights : Fin na → List RealBall
  tables : Fin nt → List RealBall
  radial_nodes : List Float64Val
  nodes_per_side : ℕ
  n_t_cells : ℕ
  n_x_cells : ℕ
  last_x_cell : Float64Val × Float64Val
  last_rule_node : Float64Val
  keys : List (ℤ × ℤ)
  coefficient_max : Float64Val
  n_fields : ℕ

/-- The dictionary that `factor_sizes` returns. -/
structure Sizes where
  weight_min_radial : Float64Val
  weight_min_angular : Float64Val
  weight_min : Float64Val
  cell_nodes : ℕ
  cells : ℕ
  weight : Float64Val
  table : Float64Val
  coefficient : Float64Val
  r_max : Float64Val
  r_inv : Float64Val
  inverse_q : Float64Val
  nodes : ℕ
  keys : ℕ
  key_max : ℕ
  fields : ℕ

/-- All parts of an array of balls are finite (`require_finite`, lines 209-210). -/
def finite_ball (l : List RealBall) : Prop := ∀ e ∈ l, e.hi.IsFin ∧ e.lo.IsFin ∧ e.rad.IsFin

open Classical in
/-- `factor_sizes`, lines 202-230. -/
noncomputable def factor_sizes {nr na nt : ℕ} (M : ArithModel) (A : SizeArgs nr na nt) : Prog Sizes := do
  let last := if A.last_x_cell.2.lt float64One then A.last_x_cell.2 else A.last_x_cell.1
  Prog.require ((∀ i, finite_ball (A.radial_weights i)) ∧ (∀ i, finite_ball (A.angular_weights i)) ∧
    (∀ i, finite_ball (A.tables i)) ∧ (∀ n ∈ A.radial_nodes, n.IsFin) ∧ A.coefficient_max.IsFin ∧
    A.last_rule_node.IsFin)
  let lt ← Prog.each fun i => _low M (A.radial_weights i)
  let radial_min ← fmin (List.ofFn lt)
  let lx ← Prog.each fun i => _low M (A.angular_weights i)
  let angular_min ← fmin (List.ofFn lx)
  let ut ← Prog.each fun i => _up M (A.radial_weights i)
  let max_t ← fmax (List.ofFn ut)
  let ux ← Prog.each fun i => _up M (A.angular_weights i)
  let max_x ← fmax (List.ofFn ux)
  let tb ← Prog.each fun i => _up M (A.tables i)
  let table ← fmax (List.ofFn tb)
  let n_max ← fmax A.radial_nodes
  let n_min ← fmin A.radial_nodes
  Prog.require (A.keys ≠ [])
  pure
    { weight_min_radial := radial_min
      weight_min_angular := angular_min
      weight_min := M.div_rn (M.mul_rn radial_min angular_min) (FACTOR M)
      cell_nodes := A.nodes_per_side * A.nodes_per_side
      cells := A.n_t_cells * A.n_x_cells
      weight := M.mul_rn (M.mul_rn max_t max_x) (FACTOR M)
      table := table
      coefficient := M.mul_rn A.coefficient_max (FACTOR M)
      r_max := M.mul_rn n_max (FACTOR M)
      r_inv := M.mul_rn (M.div_rn float64One n_min) (FACTOR M)
      inverse_q := M.mul_rn (M.div_rn float64One
        (M.mul_rn (M.sub_rn float64One last) (M.sub_rn float64One A.last_rule_node))) float64Two
      nodes := A.n_t_cells * A.n_x_cells * A.nodes_per_side * A.nodes_per_side
      keys := A.keys.length
      key_max := (A.keys.map fun k => max k.1.natAbs k.2.natAbs).foldr max 0
      fields := A.n_fields }

/-- The weight that the stages adjoint and norms use: the product ball of the card, then `(a₀ + |a₁| + a₂) · UP`. -/
noncomputable def stage_weight (M : ArithModel) (t x : RealBall) : Float64Val :=
  let a := ball_mul_RR M t x
  M.mul_rn (M.add_rn (M.add_rn a.hi a.lo.abs) a.rad) (FACTOR M)

/-! #### Numbers -/

private lemma normal_of {x : ℝ} (h : (1 : ℝ) / 10 ^ 33 ≤ x) : (2 : ℝ) ^ (-1022 : ℤ) ≤ x :=
  le_trans ((zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-1022 : ℤ) ≤ -110)).trans
    (by norm_num)) h

private lemma eta_tiny : etaMin ≤ 1 / 10 ^ 100 := by
  rw [etaMin_eq]
  refine (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-1074 : ℤ) ≤ -400)).trans ?_
  rw [zpow_neg, one_div]
  refine inv_anti₀ (by positivity) ?_
  have h : (10 : ℝ) ^ 100 ≤ (2 ^ 4) ^ 100 := pow_le_pow_left₀ (by norm_num) (by norm_num) 100
  rwa [← pow_mul] at h

private lemma eta_omega : etaMin * omegaMax ≤ (2 : ℝ) ^ (-50 : ℤ) := by
  rw [etaMin_eq, show (2 : ℝ) ^ (-50 : ℤ) = (2 : ℝ) ^ (-1074 : ℤ) * (2 : ℝ) ^ (1024 : ℤ) by
    rw [← zpow_add₀ (two_ne_zero' ℝ)]; norm_num]
  exact mul_le_mul_of_nonneg_left omegaMax_lt_two_zpow.le (zpow_nonneg zero_le_two _)

private lemma big_fin {x : ℝ} (h : |x| ≤ 10 ^ 90) : |x| ≤ omegaMax :=
  h.trans (le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) ten_pow_100_le_omegaMax)

private lemma fin_rn (M : ArithModel) {x : ℝ} (h : |x| ≤ 10 ^ 90) : (roundRNVal M.rn M.rn_mem x).IsFin :=
  (roundRNVal_isFin_iff M).2 (abs_rn_le_omegaMax M (big_fin h))

private lemma rn_size (M : ArithModel) (x : ℝ) : |M.rn x| ≤ 2 * |x| + etaMin := by
  have h := abs_rn_sub_le M x
  have h1 := abs_sub_abs_le_abs_sub (M.rn x) x
  have h2 : u * |x| ≤ 1 * |x| := mul_le_mul_of_nonneg_right (le_trans u_le (by norm_num)) (abs_nonneg _)
  have := etaMin_nonneg
  linarith

private lemma add_ok (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) (h : |a.val + b.val| ≤ 10 ^ 90) :
    (M.add_rn a b).IsFin ∧ (M.add_rn a b).val = M.rn (a.val + b.val) := by
  have f : (M.add_rn a b).IsFin := by rw [add_rn_finite M ha hb]; exact fin_rn M h
  exact ⟨f, add_rn_val M f⟩

private lemma mul_ok (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) (h : |a.val * b.val| ≤ 10 ^ 90) :
    (M.mul_rn a b).IsFin ∧ (M.mul_rn a b).val = M.rn (a.val * b.val) := by
  have f : (M.mul_rn a b).IsFin := by rw [mul_rn_finite M ha hb]; exact fin_rn M h
  exact ⟨f, mul_rn_val M f⟩

private lemma fma_ok (M : ArithModel) {a b c : Float64Val} (ha : a.IsFin) (hb : b.IsFin) (hc : c.IsFin)
    (h : |a.val * b.val + c.val| ≤ 10 ^ 90) :
    (M.fma_rn a b c).IsFin ∧ (M.fma_rn a b c).val = M.rn (a.val * b.val + c.val) := by
  have f : (M.fma_rn a b c).IsFin := by rw [fma_rn_finite M ha hb hc]; exact fin_rn M h
  refine ⟨f, ?_⟩
  rw [fma_rn_finite M ha hb hc] at f ⊢
  exact roundRNVal_val M f

/-- Rounding upwards costs a factor `1 + 2 u`, or `η` for a tiny number. -/
private lemma ru_le_eta (M : ArithModel) {x : ℝ} (hx : 0 ≤ x) : M.ru x ≤ (1 + 2 * u) * x + etaMin := by
  have hu := u_nonneg
  have h2u : 0 ≤ 2 * u * x := mul_nonneg (by linarith) hx
  by_cases h : (2 : ℝ) ^ (-1022 : ℤ) ≤ x
  · exact (ru_le_of_ge M h).trans (le_add_of_nonneg_right etaMin_nonneg)
  set n : ℤ := ⌈x / etaMin⌉ with hn
  have h1 : x ≤ (n : ℝ) * etaMin := by
    have := Int.le_ceil (x / etaMin)
    rwa [div_le_iff₀ etaMin_pos] at this
  have h2 : (n : ℝ) * etaMin ≤ x + etaMin := by
    have := mul_le_mul_of_nonneg_right (Int.ceil_lt_add_one (x / etaMin)).le etaMin_nonneg
    rwa [add_mul, div_mul_cancel₀ _ etaMin_pos.ne', one_mul] at this
  have n0 : 0 ≤ n := Int.ceil_nonneg (div_nonneg hx etaMin_nonneg)
  have n1 : n ≤ 2 ^ 52 := by
    refine Int.ceil_le.2 ((div_le_iff₀ etaMin_pos).2 (le_trans (not_le.1 h).le (le_of_eq ?_)))
    have e : (((2 : ℤ) ^ 52 : ℤ) : ℝ) = (2 : ℝ) ^ (52 : ℤ) := by norm_num
    rw [e, etaMin_eq, ← zpow_add₀ (two_ne_zero' ℝ)]
    norm_num
  have mem : IsFloat64Unbounded ((n : ℝ) * (2 : ℝ) ^ (-1074 : ℤ)) :=
    isFloat64Unbounded_dyadic (by rw [abs_of_nonneg n0]; omega) (by norm_num)
  have h3 := ru_le_of_le M mem (x := x) h1
  change M.ru x ≤ (n : ℝ) * etaMin at h3
  linarith

private lemma fru (M : ArithModel) {a b c : Float64Val} (ha : a.IsFin) (hb : b.IsFin) (hc : c.IsFin)
    (h0 : 0 ≤ a.val * b.val + c.val) (h1 : a.val * b.val + c.val ≤ omegaMax) :
    (M.fma_ru a b c).IsFin ∧ 0 ≤ (M.fma_ru a b c).val ∧
      (M.fma_ru a b c).val ≤ (1 + 2 * u) * (a.val * b.val + c.val) + etaMin := by
  have h2 : |M.ru (a.val * b.val + c.val)| ≤ omegaMax := by
    rw [abs_of_nonneg (ru_nonneg M h0)]
    exact ru_le_of_le M isFloat64Unbounded_omegaMax h1
  have h3 : (M.fma_ru a b c).IsFin ∧ (M.fma_ru a b c).val = M.ru (a.val * b.val + c.val) := by
    rw [fma_ru_finite M ha hb hc]
    unfold roundRUVal
    rw [dif_pos h2]
    exact ⟨trivial, rfl⟩
  rw [h3.2]
  exact ⟨h3.1, ru_nonneg M h0, ru_le_eta M h0⟩

private lemma aru (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin)
    (h0 : 0 ≤ a.val + b.val) (h1 : a.val + b.val ≤ omegaMax) :
    (M.add_ru a b).IsFin ∧ 0 ≤ (M.add_ru a b).val ∧ (M.add_ru a b).val ≤ (1 + 2 * u) * (a.val + b.val) + etaMin := by
  have h2 : |M.ru (a.val + b.val)| ≤ omegaMax := by
    rw [abs_of_nonneg (ru_nonneg M h0)]
    exact ru_le_of_le M isFloat64Unbounded_omegaMax h1
  have h3 : (M.add_ru a b).IsFin ∧ (M.add_ru a b).val = M.ru (a.val + b.val) := by
    rw [add_ru_finite M ha hb]
    unfold roundRUVal
    rw [dif_pos h2]
    exact ⟨trivial, rfl⟩
  rw [h3.2]
  exact ⟨h3.1, ru_nonneg M h0, ru_le_eta M h0⟩

private lemma FACTOR_bounds (M : ArithModel) :
    (FACTOR M).IsFin ∧ 1 + 999 / 10 ^ 12 ≤ (FACTOR M).val ∧ (FACTOR M).val ≤ 1 + 1001 / 10 ^ 12 := by
  have le_om : ∀ x : ℝ, 0 ≤ x → x ≤ 2 → |x| ≤ omegaMax := fun x h0 h => by
    rw [abs_of_nonneg h0]; exact h.trans two_le_omegaMax
  obtain ⟨f1, v1⟩ := lit_val M (x := 1) (le_om _ zero_le_one (by norm_num))
  obtain ⟨f9, v9⟩ := lit_val M (x := 1 / 10 ^ 9) (le_om _ (by norm_num) (by norm_num))
  rw [rn_one] at v1
  have n9 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 10 ^ 9 := normal_of (by norm_num)
  have g1 : (1 - u) * (1 / 10 ^ 9) ≤ (lit M (1 / 10 ^ 9)).val := v9 ▸ rn_ge_of_normal M n9
  have g2 : (lit M (1 / 10 ^ 9)).val ≤ (1 + u) * (1 / 10 ^ 9) := v9 ▸ rn_le_of_normal M n9
  have g0 : 0 ≤ (lit M (1 / 10 ^ 9)).val := v9 ▸ rn_nonneg M (by norm_num)
  have g3 : (lit M (1 / 10 ^ 9)).val ≤ 1 := g2.trans (by unfold u; norm_num)
  have s0 : 0 ≤ (lit M 1).val + (lit M (1 / 10 ^ 9)).val := by rw [v1]; linarith
  obtain ⟨fG, vG⟩ := add_ok M f1 f9 (by
    rw [abs_of_nonneg s0, v1]
    exact le_trans (by linarith : (1 : ℝ) + _ ≤ 2) (by norm_num))
  have lo := rn_add_ge M (isFloat64Unbounded_val f1) (isFloat64Unbounded_val f9) s0
  have hi := rn_add_le M (isFloat64Unbounded_val f1) (isFloat64Unbounded_val f9) s0
  rw [← vG, v1] at lo hi
  have hu := u_nonneg
  have hu1 : 0 ≤ 1 - u := one_sub_u_nonneg
  refine ⟨fG, ?_, ?_⟩
  · refine le_trans ?_ lo
    exact le_trans (show (1 : ℝ) + 999 / 10 ^ 12 ≤ (1 - u) * (1 + (1 - u) * (1 / 10 ^ 9)) by unfold u; norm_num)
      (mul_le_mul_of_nonneg_left (by linarith) hu1)
  · refine hi.trans ?_
    exact le_trans (mul_le_mul_of_nonneg_left (show 1 + (lit M (1 / 10 ^ 9)).val ≤ 1 + (1 + u) * (1 / 10 ^ 9) by linarith)
      (by linarith : (0 : ℝ) ≤ 1 + u)) (by unfold u; norm_num)

/-- A rounded number `x ≥ 0` is finite or `+∞`. -/
private lemma rnv_nonneg (M : ArithModel) {x : ℝ} (hx : 0 ≤ x) :
    ((roundRNVal M.rn M.rn_mem x).IsFin ∧ (roundRNVal M.rn M.rn_mem x).val = M.rn x) ∨
      roundRNVal M.rn M.rn_mem x = .posInf := by
  unfold roundRNVal
  split_ifs with h1 h2
  · exact Or.inl ⟨trivial, rfl⟩
  · exact Or.inr rfl
  · have h0 : x = 0 := le_antisymm (le_of_not_gt h2) hx
    rw [h0, rn_zero, abs_zero] at h1
    exact absurd omegaMax_nonneg h1

/-- A rounded number `x ≤ Ω` is finite or `−∞`. -/
private lemma rnv_le (M : ArithModel) {x : ℝ} (hx : x ≤ omegaMax) :
    ((roundRNVal M.rn M.rn_mem x).IsFin ∧ (roundRNVal M.rn M.rn_mem x).val = M.rn x) ∨
      roundRNVal M.rn M.rn_mem x = .negInf := by
  unfold roundRNVal
  split_ifs with h1 h2
  · exact Or.inl ⟨trivial, rfl⟩
  · exact absurd (abs_rn_le_omegaMax M (by rwa [abs_of_pos h2])) h1
  · exact Or.inr rfl

private lemma rnv_ne_nan (M : ArithModel) (x : ℝ) : roundRNVal M.rn M.rn_mem x ≠ .nan := by
  unfold roundRNVal
  split_ifs <;> simp

/-! #### One entry of the weights -/

/-- From a positive least value back to one entry: it is not above the high word, and the radius is not above it. -/
private lemma low_chain (M : ArithModel) {ball : List RealBall} {m mn : Float64Val}
    (hm : m ∈ fmin (ball.map (low_entry M))) {e : RealBall} (he : e ∈ ball) (fh : e.hi.IsFin) (fl : e.lo.IsFin)
    (fr : e.rad.IsFin) (r0 : 0 ≤ e.rad.val) (fmn : mn.IsFin) (pos : 0 < mn.val)
    (hle : mn.le (M.div_rn m (FACTOR M))) :
    mn.val ≤ e.hi.val ∧ 0 < e.hi.val ∧ e.rad.val ≤ e.hi.val := by
  obtain ⟨-, least⟩ := hm
  have hy := least (low_entry M e) (List.mem_map_of_mem he)
  have fa : e.lo.abs.IsFin := isFin_abs_iff.2 fl
  have hv := le_of_abs_le (abs_val_le_omegaMax fh)
  have z0 : e.hi.val - e.lo.abs.val ≤ e.hi.val := by rw [val_abs]; exact sub_le_self _ (abs_nonneg _)
  have cases_y : ((low_entry M e).IsFin ∧ (low_entry M e).val ≤ e.hi.val ∧
      (0 < (low_entry M e).val → e.rad.val ≤ e.hi.val)) ∨ low_entry M e = .negInf := by
    unfold low_entry
    have hz := rnv_le M (z0.trans hv)
    rw [← sub_rn_finite M fh fa] at hz
    rcases hz with ⟨fz, vz⟩ | hz
    swap
    · refine Or.inr ?_
      rw [hz, M.sub_rn_eq]
      obtain ⟨rv, hrv, hr⟩ := exists_finite_of_isFin fr
      rw [hr]; rfl
    have zh : (M.sub_rn e.hi e.lo.abs).val ≤ e.hi.val := vz ▸ rn_le_of_le M (isFloat64Unbounded_val fh) z0
    have w0 : (M.sub_rn e.hi e.lo.abs).val - e.rad.val ≤ (M.sub_rn e.hi e.lo.abs).val := sub_le_self _ r0
    have hw := rnv_le M (w0.trans (zh.trans hv))
    rw [← sub_rn_finite M fz fr] at hw
    rcases hw with ⟨fw, vw⟩ | hw
    swap
    · exact Or.inr hw
    refine Or.inl ⟨fw, ?_, fun p => ?_⟩
    · exact (vw ▸ rn_le_of_le M (isFloat64Unbounded_val fz) w0).trans zh
    · rw [vw] at p
      have : ¬ (M.sub_rn e.hi e.lo.abs).val - e.rad.val ≤ 0 := fun c => absurd (rn_nonpos M c) (not_le.2 p)
      linarith
  obtain ⟨gv, hgv, hG⟩ := exists_finite_of_isFin (FACTOR_bounds M).1
  have g1 : 1 ≤ gv := by
    have := (FACTOR_bounds M).2.1
    rw [hG] at this
    exact le_trans (by norm_num) this
  obtain ⟨nv, hnv, rfl⟩ := exists_finite_of_isFin fmn
  change 0 < nv at pos
  rcases m with ⟨mv, hmv⟩ | _ | _ | _
  · have fm : (Float64Val.finite mv hmv).IsFin := trivial
    have mg : |mv / gv| ≤ omegaMax := by
      rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < gv)]
      exact (div_le_self (abs_nonneg _) g1).trans hmv.2
    have dv : M.div_rn (.finite mv hmv) (FACTOR M) = .finite (M.rn (mv / gv)) ⟨M.rn_mem _, abs_rn_le_omegaMax M mg⟩ := by
      rw [hG, M.div_rn_fin mv hmv gv hgv (by linarith : gv ≠ 0)]
      exact roundRNVal_eq_finite_of_le M (abs_rn_le_omegaMax M mg)
    rw [dv] at hle
    change nv ≤ M.rn (mv / gv) at hle
    have mpos : 0 < mv := by
      by_contra c
      have : mv / gv ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_lt.1 c) (by linarith)
      linarith [rn_nonpos M this]
    have h1 : M.rn (mv / gv) ≤ mv := rn_le_of_le M hmv.1 (div_le_self mpos.le g1)
    rcases cases_y with ⟨fy, yh, yr⟩ | hy'
    swap
    · rw [hy'] at hy; exact absurd hy (by simp [Float64Val.le])
    obtain ⟨yv, hyv, hy'⟩ := exists_finite_of_isFin fy
    rw [hy'] at hy yh yr
    change mv ≤ yv at hy
    change yv ≤ e.hi.val at yh
    change 0 < yv → e.rad.val ≤ e.hi.val at yr
    exact ⟨show nv ≤ e.hi.val by linarith, by linarith, yr (by linarith)⟩
  · rcases cases_y with ⟨fy, -, -⟩ | hy'
    · obtain ⟨yv, hyv, hy'⟩ := exists_finite_of_isFin fy
      rw [hy'] at hy
      exact absurd hy (by simp [Float64Val.le])
    · rw [hy'] at hy; exact absurd hy (by simp [Float64Val.le])
  · rw [hG, M.div_rn_negInf_fin_ne gv hgv (by linarith : gv ≠ 0), if_pos (by linarith : (0 : ℝ) < gv)] at hle
    exact absurd hle (by simp [Float64Val.le])
  · exact absurd hy (by simp [Float64Val.le])

/-- From a finite upper value back to one entry. `S = |h| + |l| + r`. -/
private lemma up_chain (M : ArithModel) {ball : List RealBall} {m T : Float64Val}
    (hm : m ∈ fmax (ball.map (up_entry M))) {e : RealBall} (he : e ∈ ball) (fh : e.hi.IsFin) (fl : e.lo.IsFin)
    (fr : e.rad.IsFin) (r0 : 0 ≤ e.rad.val) (fT : T.IsFin) (hle : (M.mul_rn m (FACTOR M)).le T) :
    m.IsFin ∧ (1 - u) ^ 2 * (|e.hi.val| + |e.lo.val| + e.rad.val) ≤ m.val ∧
    (|e.hi.val| + |e.lo.val| + e.rad.val < (2 : ℝ) ^ (-1022 : ℤ) → |e.hi.val| + |e.lo.val| + e.rad.val ≤ m.val) ∧
    ((2 : ℝ) ^ (-1022 : ℤ) ≤ |e.hi.val| + |e.lo.val| + e.rad.val → (2 : ℝ) ^ (-1022 : ℤ) ≤ m.val) ∧
    M.rn (m.val * (FACTOR M).val) ≤ T.val ∧ m.val ≤ T.val := by
  obtain ⟨-, most⟩ := hm
  have hq := most (up_entry M e) (List.mem_map_of_mem he)
  have fa : e.hi.abs.IsFin := isFin_abs_iff.2 fh
  have fb : e.lo.abs.IsFin := isFin_abs_iff.2 fl
  have va : e.hi.abs.val = |e.hi.val| := val_abs _
  have vb : e.lo.abs.val = |e.lo.val| := val_abs _
  have a0 : 0 ≤ |e.hi.val| := abs_nonneg _
  have b0 : 0 ≤ |e.lo.val| := abs_nonneg _
  have ua : IsFloat64Unbounded |e.hi.val| := va ▸ isFloat64Unbounded_val fa
  have ub : IsFloat64Unbounded |e.lo.val| := vb ▸ isFloat64Unbounded_val fb
  have ur := isFloat64Unbounded_val fr
  have cases_q : ((up_entry M e).IsFin ∧ (up_entry M e).val = M.rn (M.rn (|e.hi.val| + |e.lo.val|) + e.rad.val)) ∨
      up_entry M e = .posInf := by
    unfold up_entry
    have hs := rnv_nonneg M (show 0 ≤ e.hi.abs.val + e.lo.abs.val by rw [va, vb]; linarith)
    rw [← add_rn_finite M fa fb] at hs
    rcases hs with ⟨fs, vs⟩ | hs
    swap
    · refine Or.inr ?_
      rw [hs, M.add_rn_eq]
      obtain ⟨rv, hrv, hr⟩ := exists_finite_of_isFin fr
      rw [hr]; rfl
    rw [va, vb] at vs
    have s0 : 0 ≤ (M.add_rn e.hi.abs e.lo.abs).val := vs ▸ rn_nonneg M (by linarith)
    have hq := rnv_nonneg M (add_nonneg s0 r0)
    rw [← add_rn_finite M fs fr] at hq
    rcases hq with ⟨fq, vq⟩ | hq
    · exact Or.inl ⟨fq, by rw [vq, vs]⟩
    · exact Or.inr hq
  obtain ⟨gv, hgv, hG⟩ := exists_finite_of_isFin (FACTOR_bounds M).1
  have g1 : 1 ≤ gv := by
    have := (FACTOR_bounds M).2.1
    rw [hG] at this
    exact le_trans (by norm_num) this
  have gval : (FACTOR M).val = gv := by rw [hG]; rfl
  obtain ⟨tv, htv, rfl⟩ := exists_finite_of_isFin fT
  -- an infinite largest entry gives an infinite product, which is above every finite number
  have inf : m ≠ .posInf := by
    rintro rfl
    rw [hG, M.mul_rn_eq] at hle
    have e1 : ieeeMul (roundRNVal M.rn M.rn_mem) .posInf (.finite gv hgv) = .posInf := by
      simp [ieeeMul, show gv ≠ 0 by linarith, show (0 : ℝ) < gv by linarith]
    rw [e1] at hle
    exact absurd hle (by simp [Float64Val.le])
  rcases cases_q with ⟨fq, vq⟩ | hq'
  swap
  · rw [hq'] at hq
    exact absurd (show m = .posInf by rcases m with _ | _ | _ | _ <;> simp [Float64Val.le] at hq ⊢) inf
  obtain ⟨qv, hqv, hq'⟩ := exists_finite_of_isFin fq
  rw [hq'] at hq vq
  change qv = _ at vq
  have fm : m.IsFin := by
    rcases m with _ | _ | _ | _
    · trivial
    · exact absurd rfl inf
    · exact absurd hq (by simp [Float64Val.le])
    · exact absurd hq (by simp [Float64Val.le])
  obtain ⟨mv, hmv, rfl⟩ := exists_finite_of_isFin fm
  change qv ≤ mv at hq
  have hu := u_nonneg
  have hu1 : 0 ≤ 1 - u := one_sub_u_nonneg
  have s1 := rn_add_ge M ua ub (by linarith : 0 ≤ |e.hi.val| + |e.lo.val|)
  have s0 : 0 ≤ M.rn (|e.hi.val| + |e.lo.val|) := rn_nonneg M (by linarith)
  have q1 := rn_add_ge M (M.rn_mem (|e.hi.val| + |e.lo.val|)) ur (add_nonneg s0 r0)
  have low : (1 - u) ^ 2 * (|e.hi.val| + |e.lo.val| + e.rad.val) ≤ qv := by
    rw [vq]
    refine le_trans ?_ q1
    rw [pow_two, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hu1
    have h1 : (1 - u) * e.rad.val ≤ e.rad.val := mul_le_of_le_one_left r0 one_sub_u_le_one
    linarith
  have q0 : 0 ≤ qv := le_trans (mul_nonneg (sq_nonneg _) (by linarith)) low
  have m0 : 0 ≤ mv := q0.trans hq
  have fmv : (Float64Val.finite mv hmv).IsFin := trivial
  have hp := rnv_nonneg M (mul_nonneg m0 (by linarith : (0 : ℝ) ≤ gv))
  have ep : M.mul_rn (.finite mv hmv) (FACTOR M) = roundRNVal M.rn M.rn_mem (mv * gv) := by
    rw [hG]; exact mul_rn_finite M fmv trivial
  rw [← ep] at hp
  rcases hp with ⟨fp, vp⟩ | hp
  swap
  · rw [hp] at hle; exact absurd hle (by simp [Float64Val.le])
  obtain ⟨pv, hpv, hp'⟩ := exists_finite_of_isFin fp
  rw [hp'] at hle vp
  change pv ≤ tv at hle
  change pv = _ at vp
  have mg : mv ≤ M.rn (mv * gv) := le_rn_of_le M hmv.1 (le_mul_of_one_le_right m0 g1)
  refine ⟨trivial, low.trans hq, fun small => ?_, fun normal => ?_, ?_, ?_⟩
  · change _ ≤ mv
    have h1 : |e.hi.val| + |e.lo.val| < (2 : ℝ) ^ (-1022 : ℤ) := by linarith
    have u1 : IsFloat64Unbounded (|e.hi.val| + |e.lo.val|) :=
      isFloat64Unbounded_add_of_small ua ub (by rwa [abs_of_nonneg (by linarith)])
    have u2 : IsFloat64Unbounded (|e.hi.val| + |e.lo.val| + e.rad.val) :=
      isFloat64Unbounded_add_of_small u1 ur (by rwa [abs_of_nonneg (by linarith)])
    rw [rn_of_unbounded M u1, rn_of_unbounded M u2] at vq
    linarith
  · change _ ≤ mv
    have big : IsFloat64Unbounded ((2 : ℝ) ^ (-1022 : ℤ)) := isFloat64Unbounded_zpow (by norm_num)
    have h2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ M.rn (|e.hi.val| + |e.lo.val|) + e.rad.val := by
      by_cases h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |e.hi.val| + |e.lo.val|
      · exact le_trans (le_rn_of_le M big h1) (le_add_of_nonneg_right r0)
      · have u1 : IsFloat64Unbounded (|e.hi.val| + |e.lo.val|) :=
          isFloat64Unbounded_add_of_small ua ub (by rw [abs_of_nonneg (by linarith)]; exact not_le.1 h1)
        rw [rn_of_unbounded M u1]; exact normal
    exact (vq ▸ le_rn_of_le M big h2).trans hq
  · rw [gval]
    exact vp ▸ hle
  · change mv ≤ tv
    exact mg.trans (vp ▸ hle)

/-! #### The product of two weights -/

private lemma below_omega {x : ℝ} (h : x ≤ omegaMax * (1 - 9 / 10 ^ 10)) : x ≤ omegaMax :=
  h.trans (mul_le_of_le_one_right omegaMax_nonneg (by norm_num))

/-- The midpoint of the product of two weights. `H, K` are the high words. -/
private lemma product_mid (M : ArithModel) (t s : RealBall) (ft : t.hi.IsFin ∧ t.lo.IsFin ∧ t.rad.IsFin)
    (fs : s.hi.IsFin ∧ s.lo.IsFin ∧ s.rad.IsFin) (tl : |t.lo.val| ≤ M.rn (u * |t.hi.val|))
    (sl : |s.lo.val| ≤ M.rn (u * |s.hi.val|)) (Hpos : 0 < t.hi.val) (Kpos : 0 < s.hi.val)
    (big : 9 / 10 ^ 31 ≤ t.hi.val * s.hi.val) (HK2 : t.hi.val * s.hi.val ≤ 2 * 10 ^ 60) :
    (ball_mul_RR M t s).hi.IsFin ∧ (ball_mul_RR M t s).lo.IsFin ∧ 0 < (ball_mul_RR M t s).hi.val ∧
      (1 - 5 * u) * (t.hi.val * s.hi.val) ≤ (ball_mul_RR M t s).hi.val + |(ball_mul_RR M t s).lo.val| ∧
      (ball_mul_RR M t s).hi.val + |(ball_mul_RR M t s).lo.val| ≤ (1 + 9 * u) * (t.hi.val * s.hi.val) := by
  obtain ⟨fth, ftl, ftr⟩ := ft
  obtain ⟨fsh, fsl, fsr⟩ := fs
  set H := t.hi.val with hH
  set K := s.hi.val with hK
  set rt := t.rad.val with hrt
  set rx := s.rad.val with hrx
  have hu := u_nonneg
  have hu' := u_le
  have hu1 : 0 ≤ 1 - u := one_sub_u_nonneg
  have η0 := etaMin_nonneg
  have η1 := eta_tiny
  have Om := ten_pow_100_le_omegaMax
  have HK0 : 0 ≤ H * K := mul_nonneg Hpos.le Kpos.le
  have small : ∀ {h l : ℝ}, 0 < h → |l| ≤ M.rn (u * |h|) → |l| ≤ 2 * u * h := by
    intro h l h0 hl
    rw [abs_of_pos h0] at hl
    have x0 : 0 ≤ u * h := mul_nonneg hu h0.le
    have near := M.rn_nearest (u * h) 0 isFloat64Unbounded_zero
    rw [zero_sub, abs_neg, abs_of_nonneg x0] at near
    linarith [(abs_le.1 near).2]
  have lt2 : |t.lo.val| ≤ 2 * u * H := small Hpos tl
  have ls2 : |s.lo.val| ≤ 2 * u * K := small Kpos sl
  have u2 : 2 * u ≤ 1 := le_trans (by linarith : 2 * u ≤ 2 * (1 / 10 ^ 15)) (by norm_num)
  have ltH : |t.lo.val| ≤ H := lt2.trans (mul_le_of_le_one_left Hpos.le u2)
  have lsK : |s.lo.val| ≤ K := ls2.trans (mul_le_of_le_one_left Kpos.le u2)
  -- the high word of the product is finite
  obtain ⟨ftop, vtop⟩ := mul_ok M fth fsh (by
    rw [← hH, ← hK, abs_of_nonneg HK0]; exact HK2.trans (by norm_num))
  rw [← hH, ← hK] at vtop
  set top := M.mul_rn t.hi s.hi with htop
  have btop : |top.val| ≤ 5 * 10 ^ 60 := by
    rw [vtop]
    refine (rn_size M _).trans ?_
    rw [abs_of_nonneg HK0]
    linarith
  have ftn : top.neg.IsFin := isFin_neg_iff.2 ftop
  have x1 : |H * K + top.neg.val| ≤ 10 ^ 61 := by
    rw [val_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_of_nonneg HK0]
    linarith
  obtain ⟨ferr, verr⟩ := fma_ok M fth fsh ftn (by rw [← hH, ← hK]; exact x1.trans (by norm_num))
  rw [← hH, ← hK] at verr
  set err := M.fma_rn t.hi s.hi top.neg with herr
  have berr : |err.val| ≤ 3 * 10 ^ 61 := by
    rw [verr]; exact (rn_size M _).trans (by linarith)
  have x2 : |t.lo.val * K + err.val| ≤ 4 * 10 ^ 61 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos Kpos]
    have := mul_le_mul_of_nonneg_right ltH Kpos.le
    linarith
  obtain ⟨fcr, vcr⟩ := fma_ok M ftl fsh ferr (by rw [← hK]; exact x2.trans (by norm_num))
  rw [← hK] at vcr
  set cr := M.fma_rn t.lo s.hi err with hcr
  have bcr : |cr.val| ≤ 9 * 10 ^ 61 := by
    rw [vcr]; exact (rn_size M _).trans (by linarith)
  have x3 : |H * s.lo.val + cr.val| ≤ 10 ^ 62 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos Hpos]
    have := mul_le_mul_of_nonneg_left lsK Hpos.le
    linarith
  obtain ⟨fe, ve⟩ := fma_ok M fth fsl fcr (by rw [← hH]; exact x3.trans (by norm_num))
  rw [← hH] at ve
  set e := M.fma_rn t.hi s.lo cr with he
  have be : |e.val| ≤ 3 * 10 ^ 62 := by
    rw [ve]; exact (rn_size M _).trans (by linarith)
  have hP : pair_prod M t.hi t.lo s.hi s.lo = (top, e) := by rw [pair_prod_def]
  have out : sum_exact_ordered M top e = ((ball_mul_RR M t s).hi, (ball_mul_RR M t s).lo) := by
    rw [ball_mul_RR_def, hP]
  have fhi : (ball_mul_RR M t s).hi.IsFin := by
    rw [(sum_exact_ordered.contract M out).1]
    exact (add_ok M ftop fe (le_trans (abs_add_le _ _) (by
      refine le_trans (add_le_add btop be) (by norm_num)))).1
  have st : SmallLow t.hi t.lo := fun _ => ⟨ftl, by rw [← hH, abs_of_pos Hpos]; exact lt2⟩
  have ss : SmallLow s.hi s.lo := fun _ => ⟨fsl, by rw [← hK, abs_of_pos Kpos]; exact ls2⟩
  obtain ⟨-, -, flo, lohi, mid⟩ := (ball_mul_RR.contract M t s).2.2.2.1 st ss fhi
  rw [← hH, ← hK, abs_of_nonneg HK0] at mid
  set a0 := (ball_mul_RR M t s).hi.val with ha0
  set a1 := (ball_mul_RR M t s).lo.val with ha1
  -- the midpoint
  have uHK : 2 * etaMin ≤ u ^ 2 * (H * K) := by
    have h1 : (1 : ℝ) / 10 ^ 80 ≤ u ^ 2 * (H * K) :=
      le_trans (show (1 : ℝ) / 10 ^ 80 ≤ u ^ 2 * (9 / 10 ^ 31) by unfold u; norm_num)
        (mul_le_mul_of_nonneg_left big (sq_nonneg _))
    have h2 : (2 : ℝ) * (1 / 10 ^ 100) ≤ 1 / 10 ^ 80 := by norm_num
    linarith
  have exact_mid : |(H + t.lo.val) * (K + s.lo.val) - H * K| ≤ (4 * u + 4 * u ^ 2) * (H * K) := by
    rw [show (H + t.lo.val) * (K + s.lo.val) - H * K = H * s.lo.val + t.lo.val * K + t.lo.val * s.lo.val by ring]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos Hpos, abs_of_pos Kpos]
    have h1 := mul_le_mul_of_nonneg_left ls2 Hpos.le
    have h2 := mul_le_mul_of_nonneg_right lt2 Kpos.le
    have h3 := mul_le_mul lt2 ls2 (abs_nonneg _) (mul_nonneg (by linarith) Hpos.le)
    nlinarith
  have dist : |a0 + a1 - H * K| ≤ (4 * u + 18 * u ^ 2) * (H * K) := by
    have h1 := abs_sub_le (a0 + a1) ((H + t.lo.val) * (K + s.lo.val)) (H * K)
    have h2 : 0 ≤ u ^ 2 * (H * K) := mul_nonneg (sq_nonneg _) HK0
    linarith
  have c5 : 4 * u + 18 * u ^ 2 ≤ 5 * u := by
    have : 18 * u ^ 2 ≤ u := by unfold u; norm_num
    linarith
  have m5 : |a0 + a1 - H * K| ≤ 5 * u * (H * K) := dist.trans (mul_le_mul_of_nonneg_right c5 HK0)
  have mlo : (1 - 5 * u) * (H * K) ≤ a0 + a1 := by linarith [(abs_le.1 m5).1]
  have mhi : a0 + a1 ≤ (1 + 5 * u) * (H * K) := by linarith [(abs_le.1 m5).2]
  have HKpos : 0 < H * K := mul_pos Hpos Kpos
  have mpos : 0 < a0 + a1 := lt_of_lt_of_le (mul_pos (by unfold u; norm_num) HKpos) mlo
  have a0pos : 0 < a0 := by
    by_contra c
    have c' := not_lt.1 c
    rw [abs_of_nonpos c'] at lohi
    have h1 : u * (-a0) ≤ 1 * (-a0) := mul_le_mul_of_nonneg_right (le_trans hu' (by norm_num)) (by linarith)
    linarith [le_abs_self a1]
  rw [abs_of_pos a0pos] at lohi
  have S0le : a0 + |a1| ≤ (1 + 9 * u) * (H * K) := by
    have h1 : a0 + |a1| ≤ (1 + u) * a0 := by linarith
    have h2 : (1 - u) * a0 ≤ a0 + a1 := by linarith [(abs_le.1 lohi).1]
    have key : (1 + u) * (1 + 5 * u) ≤ (1 + 9 * u) * (1 - u) := by unfold u; norm_num
    have h3 : (1 - u) * (a0 + |a1|) ≤ (1 - u) * ((1 + 9 * u) * (H * K)) := by
      have h4 := mul_le_mul_of_nonneg_left h1 hu1
      have h5 := mul_le_mul_of_nonneg_left (h2.trans mhi) (by linarith : (0 : ℝ) ≤ 1 + u)
      have h6 := mul_le_mul_of_nonneg_right key HK0
      linarith
    exact le_of_mul_le_mul_left h3 (by unfold u; norm_num)
  have S0ge : (1 - 5 * u) * (H * K) ≤ a0 + |a1| := mlo.trans (by linarith [le_abs_self a1])
  exact ⟨fhi, flo, a0pos, S0ge, S0le⟩

/-- The radius of the product of two weights. -/
private lemma product_rad (M : ArithModel) (t s : RealBall) (ft : t.hi.IsFin ∧ t.lo.IsFin ∧ t.rad.IsFin)
    (fs : s.hi.IsFin ∧ s.lo.IsFin ∧ s.rad.IsFin) (t0 : 0 ≤ t.rad.val) (s0 : 0 ≤ s.rad.val)
    (Hpos : 0 < t.hi.val) (Kpos : 0 < s.hi.val)
    (P_le : (t.hi.val + t.rad.val) * (s.hi.val + s.rad.val) ≤ 2 * 10 ^ 60)
    (tOm : t.hi.val + t.rad.val ≤ omegaMax * (1 - 9 / 10 ^ 10))
    (sOm : s.hi.val + s.rad.val ≤ omegaMax * (1 - 9 / 10 ^ 10)) :
    (ball_mul_RR M t s).rad.IsFin ∧ 0 ≤ (ball_mul_RR M t s).rad.val ∧
      (ball_mul_RR M t s).rad.val ≤ (1 + 17 * u) * (t.hi.val * s.rad.val + (s.hi.val + s.rad.val) * t.rad.val +
        8 * u ^ 2 * (t.hi.val * s.hi.val)) + (2 : ℝ) ^ (-45 : ℤ) := by
  obtain ⟨fth, ftl, ftr⟩ := ft
  obtain ⟨fsh, fsl, fsr⟩ := fs
  set H := t.hi.val with hH
  set K := s.hi.val with hK
  set rt := t.rad.val with hrt
  set rx := s.rad.val with hrx
  have hu := u_nonneg
  have hu' := u_le
  have hu1 : 0 ≤ 1 - u := one_sub_u_nonneg
  have η0 := etaMin_nonneg
  have η1 := eta_tiny
  have Om := ten_pow_100_le_omegaMax
  have HK0 : 0 ≤ H * K := mul_nonneg Hpos.le Kpos.le
  have HKP : H * K ≤ (H + rt) * (K + rx) :=
    mul_le_mul (le_add_of_nonneg_right t0) (le_add_of_nonneg_right s0) Kpos.le (by linarith)
  have HK2 : H * K ≤ 2 * 10 ^ 60 := HKP.trans P_le
  -- the radius
  have mag_t : mag_R t = t.hi.abs := by rw [mag_R_def]
  have mag_s : mag_R s = s.hi.abs := by rw [mag_R_def]
  have vth : t.hi.abs.val = H := by rw [val_abs, ← hH, abs_of_pos Hpos]
  have vsh : s.hi.abs.val = K := by rw [val_abs, ← hK, abs_of_pos Kpos]
  have two52 : float64Pow2Neg52.val = 2 * u := by rw [u_eq]; simp only [float64Pow2Neg52, Float64Val.val]; norm_num
  have mid_ok : ∀ (m : Float64Val) (v r : ℝ), m.IsFin → m.val = v → 0 < v → 0 ≤ r →
      v + r ≤ omegaMax * (1 - 9 / 10 ^ 10) →
      (mid_bound M m).IsFin ∧ 0 ≤ (mid_bound M m).val ∧ (mid_bound M m).val ≤ (1 + 5 * u) * v + etaMin := by
    intro m v r fm vm v0 r0 vr
    rw [mid_bound_def]
    have ex : m.val * float64Pow2Neg52.val + m.val = v * (1 + 2 * u) := by rw [vm, two52]; ring
    have x0 : 0 ≤ v * (1 + 2 * u) := mul_nonneg v0.le (by linarith)
    have x1 : v * (1 + 2 * u) ≤ omegaMax := by
      have h1 : v * (1 + 2 * u) ≤ omegaMax * (1 - 9 / 10 ^ 10) * (1 + 2 * u) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have h2 : (1 - 9 / 10 ^ 10) * (1 + 2 * u) ≤ (1 : ℝ) := by unfold u; norm_num
      have h3 := mul_le_mul_of_nonneg_left h2 omegaMax_nonneg
      linarith
    have := fru M fm (show float64Pow2Neg52.IsFin from trivial) fm (ex ▸ x0) (ex ▸ x1)
    rw [ex] at this
    refine ⟨this.1, this.2.1, this.2.2.trans ?_⟩
    have key : (1 + 2 * u) * (1 + 2 * u) ≤ 1 + 5 * u := by unfold u; norm_num
    have := mul_le_mul_of_nonneg_left key v0.le
    linarith
  obtain ⟨fA, A0, A1⟩ := mid_ok t.hi.abs H rt (isFin_abs_iff.2 fth) vth Hpos t0 tOm
  obtain ⟨fB, B0, B1⟩ := mid_ok s.hi.abs K rx (isFin_abs_iff.2 fsh) vsh Kpos s0 sOm
  set A := mid_bound M t.hi.abs with hAdef
  set B := mid_bound M s.hi.abs with hBdef
  have cval : float64Pow2Neg103.val = 8 * u ^ 2 := by
    rw [u_eq]; simp only [float64Pow2Neg103, Float64Val.val]; norm_num
  have pval : float64Pow2Neg1000.val = (2 : ℝ) ^ (-1000 : ℤ) := by
    simp only [float64Pow2Neg1000, Float64Val.val]
  have c0 : (0 : ℝ) ≤ 8 * u ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
  have c1 : 8 * u ^ 2 ≤ (1 : ℝ) := by unfold u; norm_num
  have KOm : K + rx ≤ omegaMax := below_omega sOm
  have rtOm : rt ≤ omegaMax := by
    have := below_omega tOm
    linarith
  have Om9 : (2 : ℝ) ≤ omegaMax * (9 / 10 ^ 10) - omegaMax * (1 / 10 ^ 12) := by
    have h1 : (2 : ℝ) ≤ 10 ^ 100 * (9 / 10 ^ 10 - 1 / 10 ^ 12) := by norm_num
    have h2 := mul_le_mul_of_nonneg_right Om (show (0 : ℝ) ≤ 9 / 10 ^ 10 - 1 / 10 ^ 12 by norm_num)
    linarith
  -- first inner sum
  have x1l : B.val * (8 * u ^ 2) ≤ 8 * u ^ 2 * ((1 + 5 * u) * K) + etaMin := by
    have h1 := mul_le_mul_of_nonneg_right B1 c0
    have h2 := mul_le_mul_of_nonneg_left c1 η0
    linarith
  have x1K : 8 * u ^ 2 * ((1 + 5 * u) * K) ≤ K := by
    have h1 : 8 * u ^ 2 * (1 + 5 * u) ≤ 1 := by unfold u; norm_num
    have := mul_le_mul_of_nonneg_right h1 Kpos.le
    linarith
  have i1x0 : 0 ≤ B.val * float64Pow2Neg103.val + s.rad.val := by
    rw [cval, ← hrx]; exact add_nonneg (mul_nonneg B0 c0) s0
  have i1x1 : B.val * float64Pow2Neg103.val + s.rad.val ≤ omegaMax := by
    rw [cval, ← hrx]
    have h3 : (0 : ℝ) ≤ omegaMax * (1 / 10 ^ 12) := mul_nonneg omegaMax_nonneg (by norm_num)
    linarith
  obtain ⟨fi1, i10, i1le⟩ := fru M fB (show float64Pow2Neg103.IsFin from trivial) fsr i1x0 i1x1
  set i1 := M.fma_ru B float64Pow2Neg103 s.rad with hi1
  have i1b : i1.val ≤ (1 + 8 * u) * (8 * u ^ 2 * K + rx) + 3 * etaMin := by
    rw [cval, ← hrx] at i1le
    have h1 : B.val * (8 * u ^ 2) + rx ≤ (1 + 5 * u) * (8 * u ^ 2 * K + rx) + etaMin := by
      have h2 : 0 ≤ 5 * u * rx := mul_nonneg (by linarith) s0
      linarith
    have h3 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 + 2 * u by linarith)
    have key : (1 + 2 * u) * (1 + 5 * u) ≤ 1 + 8 * u := by unfold u; norm_num
    have X0 : 0 ≤ 8 * u ^ 2 * K + rx := add_nonneg (mul_nonneg c0 Kpos.le) s0
    have h4 := mul_le_mul_of_nonneg_right key X0
    have h5 : (1 + 2 * u) * etaMin ≤ 2 * etaMin := mul_le_mul_of_nonneg_right (by linarith) η0
    linarith
  -- the sum inside the second inner one
  have m2x0 : 0 ≤ B.val + s.rad.val := add_nonneg B0 s0
  have m2x : B.val + s.rad.val ≤ (1 + 5 * u) * (K + rx) + etaMin := by
    rw [← hrx]
    have : 0 ≤ 5 * u * rx := mul_nonneg (by linarith) s0
    linarith
  have m2x1 : B.val + s.rad.val ≤ omegaMax := by
    refine m2x.trans ?_
    have h1 := mul_le_mul_of_nonneg_left sOm (show (0 : ℝ) ≤ 1 + 5 * u by linarith)
    have h2 : (1 + 5 * u) * (1 - 9 / 10 ^ 10) ≤ (1 : ℝ) - 1 / 10 ^ 12 := by unfold u; norm_num
    have h3 := mul_le_mul_of_nonneg_left h2 omegaMax_nonneg
    have h4 : (1 : ℝ) ≤ omegaMax * (1 / 10 ^ 12) := by
      have h5 : (1 : ℝ) ≤ 10 ^ 100 * (1 / 10 ^ 12) := by norm_num
      exact h5.trans (mul_le_mul_of_nonneg_right Om (by norm_num))
    linarith
  obtain ⟨fm2, m20, m2le⟩ := aru M fB fsr m2x0 m2x1
  set m2 := M.add_ru B s.rad with hm2
  have m2b : m2.val ≤ (1 + 8 * u) * (K + rx) + 3 * etaMin := by
    have h3 := mul_le_mul_of_nonneg_left m2x (show (0 : ℝ) ≤ 1 + 2 * u by linarith)
    have key : (1 + 2 * u) * (1 + 5 * u) ≤ 1 + 8 * u := by unfold u; norm_num
    have h4 := mul_le_mul_of_nonneg_right key (show 0 ≤ K + rx by linarith)
    have h5 : (1 + 2 * u) * etaMin ≤ 2 * etaMin := mul_le_mul_of_nonneg_right (by linarith) η0
    linarith
  -- second inner sum
  have Qr : (K + rx) * rt ≤ (H + rt) * (K + rx) := by
    rw [mul_comm (H + rt)]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have ηrt : etaMin * rt ≤ (2 : ℝ) ^ (-50 : ℤ) := (mul_le_mul_of_nonneg_left rtOm η0).trans eta_omega
  have p1000 : (2 : ℝ) ^ (-1000 : ℤ) ≤ (2 : ℝ) ^ (-50 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have p10000 : (0 : ℝ) ≤ (2 : ℝ) ^ (-1000 : ℤ) := zpow_nonneg zero_le_two _
  have η50 : etaMin ≤ (2 : ℝ) ^ (-50 : ℤ) := by
    rw [etaMin_eq]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have p50 : (2 : ℝ) ^ (-50 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have rt0' : (0 : ℝ) ≤ rt := t0
  have m2rt : m2.val * rt ≤ (1 + 8 * u) * ((K + rx) * rt) + 3 * (etaMin * rt) := by
    have := mul_le_mul_of_nonneg_right m2b rt0'
    linarith
  have i2x0 : 0 ≤ m2.val * t.rad.val + float64Pow2Neg1000.val := by
    rw [pval, ← hrt]; exact add_nonneg (mul_nonneg m20 rt0') p10000
  have i2x : m2.val * t.rad.val + float64Pow2Neg1000.val ≤ 5 * 10 ^ 60 := by
    rw [pval, ← hrt]
    have h1 : (1 + 8 * u) * ((K + rx) * rt) ≤ 2 * (2 * 10 ^ 60) :=
      mul_le_mul (by linarith) (Qr.trans P_le) (mul_nonneg (by linarith) rt0') (by norm_num)
    linarith
  have i2x1 : m2.val * t.rad.val + float64Pow2Neg1000.val ≤ omegaMax :=
    i2x.trans (le_trans (by norm_num) Om)
  obtain ⟨fi2, i20, i2le⟩ := fru M fm2 ftr (show float64Pow2Neg1000.IsFin from trivial) i2x0 i2x1
  set i2 := M.fma_ru m2 t.rad float64Pow2Neg1000 with hi2
  have i2b : i2.val ≤ (1 + 11 * u) * ((K + rx) * rt) + 7 * (2 : ℝ) ^ (-50 : ℤ) := by
    rw [pval, ← hrt] at i2le
    have h1 : m2.val * rt + (2 : ℝ) ^ (-1000 : ℤ)
        ≤ (1 + 8 * u) * ((K + rx) * rt) + 3 * (etaMin * rt) + (2 : ℝ) ^ (-1000 : ℤ) := by linarith
    have h3 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 + 2 * u by linarith)
    have key : (1 + 2 * u) * (1 + 8 * u) ≤ 1 + 11 * u := by unfold u; norm_num
    have Q0 : 0 ≤ (K + rx) * rt := mul_nonneg (by linarith) rt0'
    have h4 := mul_le_mul_of_nonneg_right key Q0
    have h5 : (1 + 2 * u) * (3 * (etaMin * rt) + (2 : ℝ) ^ (-1000 : ℤ))
        ≤ (4 / 3) * (3 * (etaMin * rt) + (2 : ℝ) ^ (-1000 : ℤ)) :=
      mul_le_mul_of_nonneg_right (le_trans (by linarith : 1 + 2 * u ≤ 1 + 2 * (1 / 10 ^ 15)) (by norm_num))
        (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg η0 rt0')) p10000)
    linarith
  -- the outer sum
  have Kx0 : 0 ≤ 8 * u ^ 2 * K + rx := add_nonneg (mul_nonneg c0 Kpos.le) s0
  have Kx1 : 8 * u ^ 2 * K + rx ≤ omegaMax := by
    have := mul_le_mul_of_nonneg_right c1 Kpos.le
    linarith
  have Ai1 : A.val * i1.val ≤ (1 + 14 * u) * (H * (8 * u ^ 2 * K + rx)) + 10 * (2 : ℝ) ^ (-50 : ℤ) := by
    have h1 : A.val * i1.val ≤ ((1 + 5 * u) * H + etaMin) * ((1 + 8 * u) * (8 * u ^ 2 * K + rx) + 3 * etaMin) :=
      mul_le_mul A1 i1b i10 (add_nonneg (mul_nonneg (by linarith) Hpos.le) η0)
    have key : (1 + 5 * u) * (1 + 8 * u) ≤ 1 + 14 * u := by unfold u; norm_num
    have h2 := mul_le_mul_of_nonneg_right key (mul_nonneg Hpos.le Kx0)
    have HOm : H ≤ omegaMax := by
      have := below_omega tOm
      linarith
    have ηH : etaMin * H ≤ (2 : ℝ) ^ (-50 : ℤ) := (mul_le_mul_of_nonneg_left HOm η0).trans eta_omega
    have ηK : etaMin * (8 * u ^ 2 * K + rx) ≤ (2 : ℝ) ^ (-50 : ℤ) := (mul_le_mul_of_nonneg_left Kx1 η0).trans eta_omega
    have h3 : (1 + 5 * u) * (etaMin * H) ≤ (4 / 3) * (etaMin * H) :=
      mul_le_mul_of_nonneg_right (le_trans (by linarith : 1 + 5 * u ≤ 1 + 5 * (1 / 10 ^ 15)) (by norm_num))
        (mul_nonneg η0 Hpos.le)
    have h4 : (1 + 8 * u) * (etaMin * (8 * u ^ 2 * K + rx)) ≤ 2 * (etaMin * (8 * u ^ 2 * K + rx)) :=
      mul_le_mul_of_nonneg_right (le_trans (by linarith : 1 + 8 * u ≤ 1 + 8 * (1 / 10 ^ 15)) (by norm_num))
        (mul_nonneg η0 Kx0)
    have h5 : etaMin * etaMin ≤ etaMin * 1 :=
      mul_le_mul_of_nonneg_left (η1.trans (by norm_num)) η0
    linarith
  set Q := H * rx + (K + rx) * rt with hQ
  have Q0 : 0 ≤ Q := add_nonneg (mul_nonneg Hpos.le s0) (mul_nonneg (by linarith) rt0')
  have HKQ : H * K + Q = (H + rt) * (K + rx) := by rw [hQ]; ring
  have ox0 : 0 ≤ A.val * i1.val + i2.val := add_nonneg (mul_nonneg A0 i10) i20
  have ox : A.val * i1.val + i2.val ≤ (1 + 14 * u) * (Q + 8 * u ^ 2 * (H * K)) + 17 * (2 : ℝ) ^ (-50 : ℤ) := by
    have h1 : (1 + 11 * u) * ((K + rx) * rt) ≤ (1 + 14 * u) * ((K + rx) * rt) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by linarith) rt0')
    have e1 : (1 + 14 * u) * (Q + 8 * u ^ 2 * (H * K))
        = (1 + 14 * u) * (H * (8 * u ^ 2 * K + rx)) + (1 + 14 * u) * ((K + rx) * rt) := by rw [hQ]; ring
    linarith
  have cHK : 8 * u ^ 2 * (H * K) ≤ H * K := mul_le_of_le_one_left HK0 c1
  have QHK : Q + 8 * u ^ 2 * (H * K) ≤ 2 * 10 ^ 60 := by linarith
  have ox1 : A.val * i1.val + i2.val ≤ omegaMax := by
    refine ox.trans (le_trans ?_ (le_trans (show (5 * 10 ^ 60 : ℝ) ≤ 10 ^ 100 by norm_num) Om))
    have h1 : (1 + 14 * u) * (Q + 8 * u ^ 2 * (H * K)) ≤ 2 * (2 * 10 ^ 60) :=
      mul_le_mul (by linarith) QHK (add_nonneg Q0 (mul_nonneg c0 HK0)) (by norm_num)
    linarith
  obtain ⟨frad, rad0, radle⟩ := fru M fA fi1 fi2 ox0 ox1
  have erad : (ball_mul_RR M t s).rad = M.fma_ru A i1 i2 := by
    rw [show (ball_mul_RR M t s).rad = product_radius M (mag_R t) t.rad (mag_R s) s.rad float64Pow2Neg103 by
      rw [ball_mul_RR_def], mag_t, mag_s, product_radius_def]
  rw [← erad] at frad rad0 radle
  set rad := (ball_mul_RR M t s).rad with hrad
  have radb : rad.val ≤ (1 + 17 * u) * (Q + 8 * u ^ 2 * (H * K)) + (2 : ℝ) ^ (-45 : ℤ) := by
    have h3 := mul_le_mul_of_nonneg_left ox (show (0 : ℝ) ≤ 1 + 2 * u by linarith)
    have key : (1 + 2 * u) * (1 + 14 * u) ≤ 1 + 17 * u := by unfold u; norm_num
    have h4 := mul_le_mul_of_nonneg_right key (add_nonneg Q0 (mul_nonneg c0 HK0))
    have h5 : (1 + 2 * u) * (17 * (2 : ℝ) ^ (-50 : ℤ)) ≤ (3 / 2) * (17 * (2 : ℝ) ^ (-50 : ℤ)) :=
      mul_le_mul_of_nonneg_right (le_trans (by linarith : 1 + 2 * u ≤ 1 + 2 * (1 / 10 ^ 15)) (by norm_num))
        (mul_nonneg (by norm_num) (zpow_nonneg zero_le_two _))
    have h6 : (2 : ℝ) ^ (-45 : ℤ) = 32 * (2 : ℝ) ^ (-50 : ℤ) := by norm_num
    have h7 : (0 : ℝ) ≤ (2 : ℝ) ^ (-50 : ℤ) := zpow_nonneg zero_le_two _
    rw [h6]
    generalize (2 : ℝ) ^ (-50 : ℤ) = c at h3 h5 h7 η50 ⊢
    linarith only [radle, h3, h4, h5, h7, η50]
  exact ⟨frad, rad0, radb⟩

/-- The weight `W'` of one pair of balls. `H, K` are the high words, `(H + r)(K + r')` is the product of the upper
ends. -/
private lemma product_weight (M : ArithModel) (t s : RealBall) (ft : t.hi.IsFin ∧ t.lo.IsFin ∧ t.rad.IsFin)
    (fs : s.hi.IsFin ∧ s.lo.IsFin ∧ s.rad.IsFin) (t0 : 0 ≤ t.rad.val) (s0 : 0 ≤ s.rad.val)
    (tl : |t.lo.val| ≤ M.rn (u * |t.hi.val|)) (sl : |s.lo.val| ≤ M.rn (u * |s.hi.val|))
    (Hpos : 0 < t.hi.val) (Kpos : 0 < s.hi.val) (big : 9 / 10 ^ 31 ≤ t.hi.val * s.hi.val)
    (P_le : (t.hi.val + t.rad.val) * (s.hi.val + s.rad.val) ≤ 2 * 10 ^ 60)
    (tOm : t.hi.val + t.rad.val ≤ omegaMax * (1 - 9 / 10 ^ 10))
    (sOm : s.hi.val + s.rad.val ≤ omegaMax * (1 - 9 / 10 ^ 10)) :
    (stage_weight M t s).IsFin ∧ t.hi.val * s.hi.val * (1 + 9 / 10 ^ 10) ≤ (stage_weight M t s).val ∧
      (stage_weight M t s).val ≤
        (1 + 22 * u) * ((FACTOR M).val * ((t.hi.val + t.rad.val) * (s.hi.val + s.rad.val))) + (2 : ℝ) ^ (-43 : ℤ) := by
  obtain ⟨fth, ftl, ftr⟩ := ft
  obtain ⟨fsh, fsl, fsr⟩ := fs
  set H := t.hi.val with hH
  set K := s.hi.val with hK
  set rt := t.rad.val with hrt
  set rx := s.rad.val with hrx
  have hu := u_nonneg
  have hu' := u_le
  have hu1 : 0 ≤ 1 - u := one_sub_u_nonneg
  have η0 := etaMin_nonneg
  have η1 := eta_tiny
  have Om := ten_pow_100_le_omegaMax
  have HK0 : 0 ≤ H * K := mul_nonneg Hpos.le Kpos.le
  have HKP : H * K ≤ (H + rt) * (K + rx) :=
    mul_le_mul (le_add_of_nonneg_right t0) (le_add_of_nonneg_right s0) Kpos.le (by linarith)
  have HK2 : H * K ≤ 2 * 10 ^ 60 := HKP.trans P_le
  obtain ⟨fhi, flo, a0pos, S0ge, S0le⟩ :=
    product_mid M t s ⟨fth, ftl, ftr⟩ ⟨fsh, fsl, fsr⟩ tl sl Hpos Kpos big (HKP.trans P_le)
  obtain ⟨frad, rad0, radb⟩ := product_rad M t s ⟨fth, ftl, ftr⟩ ⟨fsh, fsl, fsr⟩ t0 s0 Hpos Kpos P_le tOm sOm
  rw [← hH, ← hK] at S0ge S0le
  rw [← hH, ← hK, ← hrt, ← hrx] at radb
  set a0 := (ball_mul_RR M t s).hi.val with ha0
  set a1 := (ball_mul_RR M t s).lo.val with ha1
  set rad := (ball_mul_RR M t s).rad with hrad
  set Q := H * rx + (K + rx) * rt with hQ
  have Q0 : 0 ≤ Q := add_nonneg (mul_nonneg Hpos.le s0) (mul_nonneg (by linarith) t0)
  have HKQ : H * K + Q = (H + rt) * (K + rx) := by rw [hQ]; ring
  have p45 : (2 : ℝ) ^ (-45 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have p450 : (0 : ℝ) ≤ (2 : ℝ) ^ (-45 : ℤ) := zpow_nonneg zero_le_two _
  -- the three operations of the stage
  have total : a0 + |a1| + rad.val ≤ (1 + 18 * u) * ((H + rt) * (K + rx)) + (2 : ℝ) ^ (-45 : ℤ) := by
    have h1 : (1 + 17 * u) * (8 * u ^ 2) ≤ 9 * u := by unfold u; norm_num
    have h2 := mul_le_mul_of_nonneg_right h1 HK0
    have h3 : (1 + 17 * u) * Q ≤ (1 + 18 * u) * Q := mul_le_mul_of_nonneg_right (by linarith) Q0
    rw [← HKQ]
    linarith
  have P0 : 0 ≤ (H + rt) * (K + rx) := le_trans HK0 HKP
  have total2 : a0 + |a1| + rad.val ≤ 5 * 10 ^ 60 := by
    have h1 : (1 + 18 * u) * ((H + rt) * (K + rx)) ≤ 2 * (2 * 10 ^ 60) :=
      mul_le_mul (by linarith) P_le P0 (by norm_num)
    linarith
  have S00 : 0 ≤ a0 + |a1| := add_nonneg a0pos.le (abs_nonneg _)
  have flo' : (ball_mul_RR M t s).lo.abs.IsFin := isFin_abs_iff.2 flo
  have vlo : (ball_mul_RR M t s).lo.abs.val = |a1| := val_abs _
  obtain ⟨f1, v1⟩ := add_ok M fhi flo' (by
    rw [← ha0, vlo, abs_of_nonneg S00]
    exact le_trans (le_add_of_nonneg_right rad0) (total2.trans (by norm_num)))
  rw [← ha0, vlo] at v1
  set s1 := M.add_rn (ball_mul_RR M t s).hi (ball_mul_RR M t s).lo.abs with hs1
  have ua1 : IsFloat64Unbounded |a1| := vlo ▸ isFloat64Unbounded_val flo'
  have s1lo := rn_add_ge M (isFloat64Unbounded_val fhi) ua1 S00
  have s1hi := rn_add_le M (isFloat64Unbounded_val fhi) ua1 S00
  rw [← ha0, ← v1] at s1lo s1hi
  have s10 : 0 ≤ s1.val := v1 ▸ rn_nonneg M S00
  have s1b : s1.val + rad.val ≤ 2 * (5 * 10 ^ 60) := by
    have h1 : (1 + u) * (a0 + |a1|) ≤ 2 * (a0 + |a1|) := mul_le_mul_of_nonneg_right (by linarith) S00
    linarith
  obtain ⟨f2, v2⟩ := add_ok M f1 frad (by
    rw [abs_of_nonneg (add_nonneg s10 rad0)]
    exact s1b.trans (by norm_num))
  set s2 := M.add_rn s1 rad with hs2
  have s2lo := rn_add_ge M (isFloat64Unbounded_val f1) (isFloat64Unbounded_val frad) (add_nonneg s10 rad0)
  have s2hi := rn_add_le M (isFloat64Unbounded_val f1) (isFloat64Unbounded_val frad) (add_nonneg s10 rad0)
  rw [← v2] at s2lo s2hi
  have s20 : 0 ≤ s2.val := v2 ▸ rn_nonneg M (add_nonneg s10 rad0)
  obtain ⟨fG, G1, G2⟩ := FACTOR_bounds M
  set G := (FACTOR M).val with hG
  have G0 : 0 ≤ G := le_trans (by norm_num) G1
  have G3 : G ≤ 1001 / 1000 := G2.trans (by norm_num)
  have s2b : s2.val ≤ 2 * (2 * (5 * 10 ^ 60)) :=
    s2hi.trans (mul_le_mul (by linarith) s1b (add_nonneg s10 rad0) (by norm_num))
  obtain ⟨fW, vW⟩ := mul_ok M f2 fG (by
    rw [← hG, abs_of_nonneg (mul_nonneg s20 G0)]
    exact le_trans (mul_le_mul s2b G3 G0 (by norm_num)) (by norm_num))
  rw [← hG] at vW
  have eW : stage_weight M t s = M.mul_rn s2 (FACTOR M) := rfl
  rw [eW]
  have s2ge : (1 - u) ^ 2 * (a0 + |a1|) ≤ s2.val := by
    refine le_trans ?_ s2lo
    rw [pow_two, mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_trans s1lo (le_add_of_nonneg_right rad0)) hu1
  have s2HK : (1 - u) ^ 2 * ((1 - 5 * u) * (H * K)) ≤ s2.val :=
    le_trans (mul_le_mul_of_nonneg_left S0ge (sq_nonneg _)) s2ge
  have low : H * K * (1 + 9 / 10 ^ 10) ≤ (1 - u) * (s2.val * G) := by
    have key : (1 : ℝ) + 9 / 10 ^ 10 ≤ (1 - u) * ((1 - u) ^ 2 * (1 - 5 * u) * (1 + 999 / 10 ^ 12)) := by
      unfold u; norm_num
    have h1 : (1 - u) ^ 2 * ((1 - 5 * u) * (H * K)) * (1 + 999 / 10 ^ 12) ≤ s2.val * G :=
      mul_le_mul s2HK G1 (by norm_num) s20
    have h2 := mul_le_mul_of_nonneg_left h1 hu1
    have h3 := mul_le_mul_of_nonneg_left key HK0
    linarith
  have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ s2.val * G := by
    refine normal_of ?_
    have h1 : (1 : ℝ) / 10 ^ 33 ≤ H * K * (1 + 9 / 10 ^ 10) :=
      le_trans (show (1 : ℝ) / 10 ^ 33 ≤ 9 / 10 ^ 31 by norm_num)
        (big.trans (le_mul_of_one_le_right HK0 (by norm_num)))
    have h2 : (1 - u) * (s2.val * G) ≤ 1 * (s2.val * G) :=
      mul_le_mul_of_nonneg_right one_sub_u_le_one (mul_nonneg s20 G0)
    linarith
  refine ⟨fW, ?_, ?_⟩
  · rw [vW]; exact low.trans (rn_ge_of_normal M normal)
  · rw [vW]
    refine (rn_le M (mul_nonneg s20 G0)).trans ?_
    have h1 : s2.val ≤ (1 + u) ^ 2 * (a0 + |a1| + rad.val) := by
      refine s2hi.trans ?_
      rw [pow_two, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      have h2 : rad.val ≤ (1 + u) * rad.val := le_mul_of_one_le_left rad0 (by linarith)
      linarith
    have h2 : s2.val ≤ (1 + u) ^ 2 * ((1 + 18 * u) * ((H + rt) * (K + rx)) + (2 : ℝ) ^ (-45 : ℤ)) :=
      h1.trans (mul_le_mul_of_nonneg_left total (sq_nonneg _))
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 G0) (show (0 : ℝ) ≤ 1 + u by linarith)
    have key : (1 + u) ^ 3 * (1 + 18 * u) ≤ 1 + 22 * u := by unfold u; norm_num
    have h4 := mul_le_mul_of_nonneg_right key (mul_nonneg G0 P0)
    have h5 : (1 + u) ^ 3 * G ≤ 2 := by
      have h6 : (1 + u) ^ 3 ≤ 3 / 2 := by unfold u; norm_num
      exact le_trans (mul_le_mul h6 G3 G0 (by norm_num)) (by norm_num)
    have h7 := mul_le_mul_of_nonneg_right h5 p450
    have h8 : (2 : ℝ) ^ (-43 : ℤ) = 4 * (2 : ℝ) ^ (-45 : ℤ) := by
      rw [show (-43 : ℤ) = 2 + -45 by norm_num, zpow_add₀ (two_ne_zero' ℝ)]; norm_num
    have h9 : etaMin ≤ (2 : ℝ) ^ (-45 : ℤ) := by
      rw [etaMin_eq]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h10 : (1 + u) * (s2.val * G) ≤ (1 + u) ^ 3 * (1 + 18 * u) * (G * ((H + rt) * (K + rx))) +
        (1 + u) ^ 3 * G * (2 : ℝ) ^ (-45 : ℤ) := h3.trans (le_of_eq (by ring))
    rw [h8]
    generalize (2 : ℝ) ^ (-45 : ℤ) = c at h10 h7 h9 p450 ⊢
    linarith only [h10, h4, h7, h9, p450]

/-! #### The tests of `check_factor_sizes`

The four tests on the weights are comparisons of IEEE 754 (`defect/ranges.py:234-237`), which `+∞` can pass alone.
Together they give finite numbers. -/

private lemma FACTOR_val (M : ArithModel) :
    ∃ (g : ℝ) (h : IsFloat64 g), FACTOR M = .finite g h ∧ 1 ≤ g ∧ g ≤ 11 / 10 := by
  obtain ⟨g, hg, hG⟩ := exists_finite_of_isFin (FACTOR_bounds M).1
  have lo := (FACTOR_bounds M).2.1
  have hi := (FACTOR_bounds M).2.2
  rw [hG] at lo hi
  change 1 + 999 / 10 ^ 12 ≤ g at lo
  change g ≤ 1 + 1001 / 10 ^ 12 at hi
  exact ⟨g, hg, hG, le_trans (by norm_num) lo, hi.trans (by norm_num)⟩

/-- A finite number divided by `FACTOR` is finite. -/
private lemma div_FACTOR_fin (M : ArithModel) {a : Float64Val} (ha : a.IsFin) : (M.div_rn a (FACTOR M)).IsFin := by
  obtain ⟨g, hg, hG, g1, -⟩ := FACTOR_val M
  obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin ha
  have mg : |x / g| ≤ omegaMax := by
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < g)]
    exact (div_le_self (abs_nonneg _) g1).trans hx.2
  rw [hG, M.div_rn_fin x hx g hg (by linarith : g ≠ 0), roundRNVal_eq_finite_of_le M (abs_rn_le_omegaMax M mg)]
  trivial

private lemma low_entry_ne_posInf (M : ArithModel) {e : RealBall} (fh : e.hi.IsFin) (fl : e.lo.IsFin)
    (fr : e.rad.IsFin) (r0 : 0 ≤ e.rad.val) : low_entry M e ≠ .posInf := by
  have fa : e.lo.abs.IsFin := isFin_abs_iff.2 fl
  have z0 : e.hi.val - e.lo.abs.val ≤ e.hi.val := by rw [val_abs]; exact sub_le_self _ (abs_nonneg _)
  have hv := le_of_abs_le (abs_val_le_omegaMax fh)
  unfold low_entry
  have hz := rnv_le M (z0.trans hv)
  rw [← sub_rn_finite M fh fa] at hz
  rcases hz with ⟨fz, vz⟩ | hz
  · have zh : (M.sub_rn e.hi e.lo.abs).val ≤ e.hi.val := vz ▸ rn_le_of_le M (isFloat64Unbounded_val fh) z0
    have hw := rnv_le M (((sub_le_self _ r0).trans zh).trans hv)
    rw [← sub_rn_finite M fz fr] at hw
    rcases hw with ⟨fw, -⟩ | hw
    · intro h; rw [h] at fw; exact fw
    · rw [hw]; simp
  · rw [hz, M.sub_rn_eq]
    obtain ⟨rv, hrv, hr⟩ := exists_finite_of_isFin fr
    rw [hr]
    change (Float64Val.negInf : Float64Val) ≠ .posInf
    simp

/-- The test `weight_min > 0` of one kind of weights gives a finite positive number: the least value is not `+∞`,
since it is not above the lower value of any entry. -/
private lemma least_pos (M : ArithModel) {n : ℕ} (balls : Fin n → List RealBall) (low : Fin n → Float64Val)
    (mn : Float64Val) (fin : ∀ i, finite_ball (balls i)) (hlow : ∀ i, low i ∈ _low M (balls i))
    (hmn : mn ∈ fmin (List.ofFn low)) (pos : (lit M 0).lt mn) (i : Fin n) (e : RealBall) (he : e ∈ balls i)
    (r0 : 0 ≤ e.rad.val) : mn.IsFin ∧ 0 < mn.val := by
  obtain ⟨m, hm, hp⟩ := Prog.mem_bind.1 (hlow i)
  have hp := Prog.mem_pure.1 hp
  have h1 := hmn.2 (low i) (List.mem_ofFn.2 ⟨i, rfl⟩)
  have h2 := hm.2 (low_entry M e) (List.mem_map_of_mem he)
  have no : low i ≠ .posInf := by
    rw [hp]
    obtain ⟨g, hg, hG, g1, -⟩ := FACTOR_val M
    have g0 : g ≠ 0 := by linarith
    rcases m with ⟨mv, hmv⟩ | _ | _ | _
    · have f := div_FACTOR_fin M (a := .finite mv hmv) trivial
      intro c; rw [c] at f; exact f
    · have ne := low_entry_ne_posInf M (fin i e he).1 (fin i e he).2.1 (fin i e he).2.2 r0
      revert h2 ne; cases low_entry M e <;> simp [Float64Val.le]
    · rw [hG, M.div_rn_negInf_fin_ne g hg g0, if_pos (by linarith : (0 : ℝ) < g)]; simp
    · revert h2; cases low_entry M e <;> simp [Float64Val.le]
  have z := lit_val M (x := 0) (by rw [abs_zero]; exact omegaMax_nonneg)
  rw [rn_zero] at z
  obtain ⟨v, hv, el⟩ := exists_finite_of_isFin z.1
  have v0 : v = 0 := by have := z.2; rw [el] at this; exact this
  rw [el] at pos
  rcases mn with ⟨x, hx⟩ | _ | _ | _
  · change v < x at pos
    exact ⟨trivial, show 0 < x by rwa [v0] at pos⟩
  · exact absurd (show low i = .posInf by revert h1; cases low i <;> simp [Float64Val.le]) no
  · exact pos.elim
  · exact pos.elim

/-- A number that is not below one that is never below 0 is never below 0. -/
private lemma nni_le {a b : Float64Val} (ha : NonNegOrInf a) (h : a.le b) : NonNegOrInf b := by
  rcases a with ⟨x, hx⟩ | _ | _ | _
  · rcases b with ⟨y, hy⟩ | _ | _ | _
    · exact nonNegOrInf_of_fin trivial ((ha.2 trivial).trans h)
    · exact ⟨by simp, fun c => c.elim⟩
    · exact h.elim
    · exact h.elim
  · rcases b with ⟨y, hy⟩ | _ | _ | _
    · exact h.elim
    · exact ha
    · exact h.elim
    · exact h.elim
  · exact absurd rfl ha.1
  · cases b <;> exact h.elim

/-- A largest upper value is never below 0, if one of its entries has a radius that is not below 0. -/
private lemma largest_nni (M : ArithModel) {n : ℕ} (balls : Fin n → List RealBall) (up : Fin n → Float64Val)
    (mx : Float64Val) (fin : ∀ i, finite_ball (balls i)) (hup : ∀ i, up i ∈ _up M (balls i))
    (hmx : mx ∈ fmax (List.ofFn up)) (i : Fin n) (e : RealBall) (he : e ∈ balls i) (r0 : 0 ≤ e.rad.val) :
    NonNegOrInf mx := by
  obtain ⟨m, hm, hp⟩ := Prog.mem_bind.1 (hup i)
  have hp := Prog.mem_pure.1 hp
  obtain ⟨g, hg, hG, g1, -⟩ := FACTOR_val M
  have ent : NonNegOrInf (up_entry M e) :=
    nonNegOrInf_add_rn M (nonNegOrInf_add_rn M (nonNegOrInf_abs _) (nonNegOrInf_abs _))
      (nonNegOrInf_of_fin (fin i e he).2.2 r0)
  have mn : NonNegOrInf m := nni_le ent (hm.2 _ (List.mem_map_of_mem he))
  have Gn : NonNegOrInf (FACTOR M) := by
    rw [hG]; exact nonNegOrInf_of_fin trivial (show 0 ≤ g by linarith)
  have un : NonNegOrInf (up i) := hp ▸ nonNegOrInf_mul_rn M mn Gn
  exact nni_le un (hmx.2 (up i) (List.mem_ofFn.2 ⟨i, rfl⟩))

/-- With positive least weights, the test `weight <= 1e60` makes `weight` and `weight_min` finite. -/
private lemma tests_fin (M : ArithModel) (rmin amin maxt maxx : Float64Val) (t s : RealBall)
    (t0 : 0 ≤ t.rad.val) (s0 : 0 ≤ s.rad.val) (frm : rmin.IsFin) (fam : amin.IsFin) (rpos : 0 < rmin.val)
    (apos : 0 < amin.val) (rt : rmin.val ≤ t.hi.val) (as : amin.val ≤ s.hi.val)
    (up_t : maxt.IsFin → ∃ m : Float64Val, m.IsFin ∧
      (1 - u) ^ 2 * (|t.hi.val| + |t.lo.val| + t.rad.val) ≤ m.val ∧
      M.rn (m.val * (FACTOR M).val) ≤ maxt.val ∧ m.val ≤ maxt.val)
    (up_s : maxx.IsFin → ∃ m : Float64Val, m.IsFin ∧
      (1 - u) ^ 2 * (|s.hi.val| + |s.lo.val| + s.rad.val) ≤ m.val ∧
      M.rn (m.val * (FACTOR M).val) ≤ maxx.val ∧ m.val ≤ maxx.val)
    (nt : NonNegOrInf maxt) (nx : NonNegOrInf maxx)
    (w60 : (M.mul_rn (M.mul_rn maxt maxx) (FACTOR M)).le (lit M (10 ^ 60))) :
    (M.mul_rn (M.mul_rn maxt maxx) (FACTOR M)).IsFin ∧
    (M.mul_rn (M.mul_rn maxt maxx) (FACTOR M)).val ≤ (lit M (10 ^ 60)).val ∧
    (M.div_rn (M.mul_rn rmin amin) (FACTOR M)).IsFin := by
  obtain ⟨g, hg, hG, g1, -⟩ := FACTOR_val M
  have c60 := lit_val M (x := 10 ^ 60) (big_fin (by
    rw [abs_of_nonneg (by positivity)]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have Gn : NonNegOrInf (FACTOR M) := by
    rw [hG]; exact nonNegOrInf_of_fin trivial (show 0 ≤ g by linarith)
  have nW := nonNegOrInf_mul_rn M (nonNegOrInf_mul_rn M nt nx) Gn
  obtain ⟨c, hc, el⟩ := exists_finite_of_isFin c60.1
  have fw : (M.mul_rn (M.mul_rn maxt maxx) (FACTOR M)).IsFin := by
    rw [el] at w60
    revert w60 nW
    cases M.mul_rn (M.mul_rn maxt maxx) (FACTOR M) <;> simp [Float64Val.le, NonNegOrInf, Float64Val.IsFin]
  have wv : (M.mul_rn (M.mul_rn maxt maxx) (FACTOR M)).val ≤ (lit M (10 ^ 60)).val := by
    obtain ⟨y, hy, ey⟩ := exists_finite_of_isFin fw
    rw [ey, el] at w60 ⊢; exact w60
  refine ⟨fw, wv, div_FACTOR_fin M ?_⟩
  have pm := (mul_rn_isFin_args M fw).1
  obtain ⟨fmt, fmx⟩ := mul_rn_isFin_args M pm
  have T0 : 0 ≤ maxt.val := nt.2 fmt
  have X0 : 0 ≤ maxx.val := nx.2 fmx
  have hu := u_nonneg
  have η0 := etaMin_nonneg
  have η1 := eta_tiny
  have P0 : 0 ≤ (M.mul_rn maxt maxx).val := by
    rw [mul_rn_val M pm]; exact rn_nonneg M (mul_nonneg T0 X0)
  have P2 : (M.mul_rn maxt maxx).val ≤ 2 * 10 ^ 60 := by
    have h1 : (1 - u) * ((M.mul_rn maxt maxx).val * g) - etaMin / 2 ≤ (lit M (10 ^ 60)).val := by
      refine le_trans ?_ wv
      rw [mul_rn_val M fw, hG]
      exact rn_ge M (mul_nonneg P0 (by linarith))
    have h2 : (lit M (10 ^ 60)).val ≤ (1 + u) * 10 ^ 60 + etaMin / 2 := by
      rw [c60.2]; exact rn_le M (by positivity)
    have h3 := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right P0 g1) (one_sub_u_nonneg)
    have k : (1 + u) * 10 ^ 60 + 1 / 10 ^ 100 ≤ (1 - u) * (2 * 10 ^ 60) := by unfold u; norm_num
    exact le_of_mul_le_mul_left (by linarith) (show (0 : ℝ) < 1 - u by unfold u; norm_num)
  have TX : maxt.val * maxx.val ≤ 5 * 10 ^ 60 := by
    have h1 : (1 - u) * (maxt.val * maxx.val) - etaMin / 2 ≤ (M.mul_rn maxt maxx).val := by
      rw [mul_rn_val M pm]; exact rn_ge M (mul_nonneg T0 X0)
    have k : 2 * 10 ^ 60 + 1 / 10 ^ 100 ≤ (1 - u) * (5 * 10 ^ 60) := by unfold u; norm_num
    exact le_of_mul_le_mul_left (by linarith) (show (0 : ℝ) < 1 - u by unfold u; norm_num)
  have twice : ∀ (e : RealBall) (T : ℝ), 0 ≤ e.rad.val → 0 ≤ T →
      (1 - u) ^ 2 * (|e.hi.val| + |e.lo.val| + e.rad.val) ≤ T → e.hi.val ≤ 2 * T := by
    intro e T r0 T0 h
    have k : (1 : ℝ) / 2 ≤ (1 - u) ^ 2 := by unfold u; norm_num
    have S0 : 0 ≤ |e.hi.val| + |e.lo.val| + e.rad.val := by positivity
    have h1 := mul_le_mul_of_nonneg_right k S0
    have h2 := le_abs_self e.hi.val
    have h3 := abs_nonneg e.lo.val
    linarith
  obtain ⟨mt, -, lo1, -, mT1⟩ := up_t fmt
  obtain ⟨mx, -, lo2, -, mT2⟩ := up_s fmx
  have r2 : rmin.val ≤ 2 * maxt.val := rt.trans (twice t _ t0 T0 (lo1.trans mT1))
  have a2 : amin.val ≤ 2 * maxx.val := as.trans (twice s _ s0 X0 (lo2.trans mT2))
  have big : |rmin.val * amin.val| ≤ 10 ^ 90 := by
    rw [abs_of_nonneg (mul_nonneg rpos.le apos.le)]
    have h := mul_le_mul r2 a2 apos.le (by linarith)
    have k : (4 : ℝ) * (5 * 10 ^ 60) ≤ 10 ^ 90 := by norm_num
    linarith
  exact (mul_ok M frm fam big).1

/-! #### The contract -/

private lemma le_foldr_max : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ≤ l.foldr max 0 := by
  intro l
  induction l with
  | nil => simp
  | cons a t ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | h
    · exact le_max_left _ _
    · exact (ih x h).trans (le_max_right _ _)

/-- A finite quotient by `FACTOR` has a finite numerator. -/
private lemma of_div_FACTOR (M : ArithModel) {a : Float64Val} (h : (M.div_rn a (FACTOR M)).IsFin) : a.IsFin := by
  obtain ⟨gv, hgv, hG⟩ := exists_finite_of_isFin (FACTOR_bounds M).1
  have g1 : 1 ≤ gv := by
    have := (FACTOR_bounds M).2.1
    rw [hG] at this
    exact le_trans (by norm_num) this
  have g0 : gv ≠ 0 := by linarith
  have gp : (0 : ℝ) < gv := by linarith
  rcases a with _ | _ | _ | _
  · trivial
  · rw [hG, M.div_rn_posInf_fin_ne gv hgv g0, if_pos gp] at h; exact h.elim
  · rw [hG, M.div_rn_negInf_fin_ne gv hgv g0, if_pos gp] at h; exact h.elim
  · rw [M.div_rn_nan_left] at h; exact h.elim

/-- A double in `[0, 1)` is at most `1 - 2 u`, so also at most `1 - u`. -/
private lemma one_sub_double {a : ℝ} (ha : IsFloat64Unbounded a) (a0 : 0 ≤ a) (a1 : a < 1) :
    (2 : ℝ) ^ (-53 : ℤ) ≤ 1 - a := by
  obtain ⟨m, e, hm, -, rfl⟩ := ha
  have pe : (0 : ℝ) < (2 : ℝ) ^ e := zpow_pos two_pos _
  have m0 : (0 : ℝ) ≤ m := by
    by_contra c
    have := mul_neg_of_neg_of_pos (not_le.1 c) pe
    linarith
  by_cases he : e ≤ -53
  · have h1 : (m : ℝ) ≤ 2 ^ 53 - 1 := by exact_mod_cast (le_abs_self m).trans hm
    have h2 : (2 : ℝ) ^ e ≤ (2 : ℝ) ^ (-53 : ℤ) := zpow_le_zpow_right₀ (by norm_num) he
    have h3 := mul_le_mul h1 h2 pe.le (by norm_num)
    have h4 : ((2 : ℝ) ^ 53 - 1) * (2 : ℝ) ^ (-53 : ℤ) = 1 - (2 : ℝ) ^ (-53 : ℤ) := by norm_num
    linarith
  · obtain ⟨k, hk⟩ := Int.le.dest (show -52 ≤ e by omega)
    have h1 : (m : ℝ) * (2 : ℝ) ^ e = ((m * 2 ^ k : ℤ) : ℝ) * (2 : ℝ) ^ (-52 : ℤ) := by
      rw [← hk, zpow_add₀ (two_ne_zero' ℝ), zpow_natCast]
      push_cast; ring
    rw [h1] at a1 ⊢
    have h2 : ((m * 2 ^ k : ℤ) : ℝ) < ((2 ^ 52 : ℤ) : ℝ) := by
      refine lt_of_mul_lt_mul_right (lt_of_lt_of_le a1 (le_of_eq ?_)) (zpow_nonneg zero_le_two (-52))
      norm_num
    have h3 : m * 2 ^ k ≤ 2 ^ 52 - 1 := by
      have : m * 2 ^ k < 2 ^ 52 := by exact_mod_cast h2
      omega
    have h4 : ((m * 2 ^ k : ℤ) : ℝ) ≤ 2 ^ 52 - 1 := by exact_mod_cast h3
    have h5 := mul_le_mul_of_nonneg_right h4 (zpow_nonneg (zero_le_two (α := ℝ)) (-52))
    have h6 : ((2 : ℝ) ^ 52 - 1) * (2 : ℝ) ^ (-52 : ℤ) = 1 - (2 : ℝ) ^ (-52 : ℤ) := by norm_num
    have h7 : (2 : ℝ) ^ (-53 : ℤ) ≤ (2 : ℝ) ^ (-52 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith

/-- From the least weight back to each entry. -/
private lemma lows_of (M : ArithModel) {n : ℕ} (balls : Fin n → List RealBall) (low : Fin n → Float64Val) (mn : Float64Val) :
      (∀ i, finite_ball (balls i)) → (∀ i, low i ∈ _low M (balls i)) → mn ∈ fmin (List.ofFn low) → mn.IsFin →
      0 < mn.val → ∀ i, ∀ e ∈ balls i, 0 ≤ e.rad.val →
      mn.val ≤ e.hi.val ∧ 0 < e.hi.val ∧ e.rad.val ≤ e.hi.val := by
  intro fin hlow hmn fmn pos i e he r0
  obtain ⟨m, hm, hp⟩ := Prog.mem_bind.1 (hlow i)
  have hp := Prog.mem_pure.1 hp
  have h1 := hmn.2 (low i) (List.mem_ofFn.2 ⟨i, rfl⟩)
  rw [hp] at h1
  exact low_chain M hm he (fin i e he).1 (fin i e he).2.1 (fin i e he).2.2 r0 fmn pos h1

/-- From a largest value back to each entry. -/
private lemma ups_of (M : ArithModel) {n : ℕ} (balls : Fin n → List RealBall) (up : Fin n → Float64Val) (mx : Float64Val) :
      (∀ i, finite_ball (balls i)) → (∀ i, up i ∈ _up M (balls i)) → mx ∈ fmax (List.ofFn up) → mx.IsFin →
      ∀ i, ∀ e ∈ balls i, 0 ≤ e.rad.val → ∃ m : Float64Val, m.IsFin ∧
        (1 - u) ^ 2 * (|e.hi.val| + |e.lo.val| + e.rad.val) ≤ m.val ∧
        (|e.hi.val| + |e.lo.val| + e.rad.val < (2 : ℝ) ^ (-1022 : ℤ) → |e.hi.val| + |e.lo.val| + e.rad.val ≤ m.val) ∧
        ((2 : ℝ) ^ (-1022 : ℤ) ≤ |e.hi.val| + |e.lo.val| + e.rad.val → (2 : ℝ) ^ (-1022 : ℤ) ≤ m.val) ∧
        M.rn (m.val * (FACTOR M).val) ≤ mx.val ∧ m.val ≤ mx.val := by
  intro fin hup hmx fmx i e he r0
  obtain ⟨m, hm, hp⟩ := Prog.mem_bind.1 (hup i)
  have hp := Prog.mem_pure.1 hp
  have h1 := hmx.2 (up i) (List.mem_ofFn.2 ⟨i, rfl⟩)
  rw [hp] at h1
  exact ⟨m, up_chain M hm he (fin i e he).1 (fin i e he).2.1 (fin i e he).2.2 r0 fmx h1⟩

private lemma table_part (M : ArithModel) {nt : ℕ} (tables : Fin nt → List RealBall) (tb : Fin nt → Float64Val)
    (tab : Float64Val) (ftb : ∀ i, finite_ball (tables i)) (htb : ∀ i, tb i ∈ _up M (tables i))
    (htab : tab ∈ fmax (List.ofFn tb)) :
    tab.IsFin → ∀ i, ∀ e ∈ tables i, 0 ≤ e.rad.val → |e.hi.val| + |e.lo.val| + e.rad.val ≤ tab.val := by
  have hu := u_nonneg
  have hu' := u_le
  have hu1 : 0 ≤ 1 - u := one_sub_u_nonneg
  have η0 := etaMin_nonneg
  have η1 := eta_tiny
  obtain ⟨fG, G1, G2⟩ := FACTOR_bounds M
  have G0 : 0 ≤ (FACTOR M).val := le_trans (by norm_num) G1
  have Gone : 1 ≤ (FACTOR M).val := le_trans (by norm_num) G1
  intro ftab i e he r0
  obtain ⟨m, fm, low, small, normal, mg, mT⟩ := ups_of M tables tb tab ftb htb htab ftab i e he r0
  by_cases h : |e.hi.val| + |e.lo.val| + e.rad.val < (2 : ℝ) ^ (-1022 : ℤ)
  · exact (small h).trans mT
  have S0 : 0 ≤ |e.hi.val| + |e.lo.val| + e.rad.val := add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) r0
  have mn := normal (not_lt.1 h)
  have m0 : 0 ≤ m.val := le_trans (zpow_nonneg zero_le_two _) mn
  have h1 := rn_ge_of_normal M (mn.trans (le_mul_of_one_le_right m0 Gone))
  refine le_trans ?_ (h1.trans mg)
  have key : (1 : ℝ) ≤ (1 - u) * ((1 - u) ^ 2 * (1 + 999 / 10 ^ 12)) := by unfold u; norm_num
  have h2 := mul_le_mul low G1 (by norm_num) m0
  have h3 := mul_le_mul_of_nonneg_left h2 hu1
  have h4 := mul_le_mul_of_nonneg_right key S0
  linarith

private lemma coefficient_part (M : ArithModel) (cm : Float64Val) :
    (M.mul_rn cm (FACTOR M)).IsFin → ∀ c : ℝ, (1 - 9 / 10 ^ 10) * |c| ≤ cm.val →
      ((2 : ℝ) ^ (-1022 : ℤ) ≤ cm.val → |c| ≤ (M.mul_rn cm (FACTOR M)).val) ∧
      (cm.val < (2 : ℝ) ^ (-1022 : ℤ) → |c| ≤ (2 : ℝ) ^ (-1021 : ℤ)) := by
  have hu := u_nonneg
  have hu' := u_le
  have hu1 : 0 ≤ 1 - u := one_sub_u_nonneg
  have η0 := etaMin_nonneg
  have η1 := eta_tiny
  obtain ⟨fG, G1, G2⟩ := FACTOR_bounds M
  have G0 : 0 ≤ (FACTOR M).val := le_trans (by norm_num) G1
  have Gone : 1 ≤ (FACTOR M).val := le_trans (by norm_num) G1
  intro fc c hc
  have v := mul_rn_val M fc
  have cm0 : 0 ≤ cm.val := le_trans (mul_nonneg (by norm_num) (abs_nonneg _)) hc
  refine ⟨fun normal => ?_, fun tiny => ?_⟩
  · rw [v]
    have h1 := rn_ge_of_normal M (normal.trans (le_mul_of_one_le_right cm0 Gone))
    refine le_trans ?_ h1
    have key : (1 : ℝ) ≤ (1 - u) * ((1 - 9 / 10 ^ 10) * (1 + 999 / 10 ^ 12)) := by unfold u; norm_num
    have h2 := mul_le_mul hc G1 (by norm_num) cm0
    have h3 := mul_le_mul_of_nonneg_left h2 hu1
    have h4 := mul_le_mul_of_nonneg_right key (abs_nonneg c)
    linarith
  · have e : (2 : ℝ) ^ (-1021 : ℤ) = 2 * (2 : ℝ) ^ (-1022 : ℤ) := by
      rw [show (-1021 : ℤ) = 1 + -1022 by norm_num, zpow_add₀ (two_ne_zero' ℝ), zpow_one]
    have h1 : (1 / 2 : ℝ) * |c| ≤ (1 - 9 / 10 ^ 10) * |c| :=
      mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
    rw [e]
    linarith

private lemma radius_part (M : ArithModel) (nodes : List Float64Val) (fnodes : ∀ n ∈ nodes, n.IsFin)
    (nmax nmin : Float64Val) (hnmax : nmax ∈ fmax nodes) (hnmin : nmin ∈ fmin nodes) :
    ∀ n ∈ nodes, ∀ R : ℝ, |n.val - R| ≤ 2 * u * R → (2 : ℝ) ^ (-1000 : ℤ) ≤ R → R ≤ (2 : ℝ) ^ (1000 : ℤ) →
      ((M.mul_rn nmax (FACTOR M)).IsFin → R ≤ (M.mul_rn nmax (FACTOR M)).val) ∧
      ((∀ m ∈ nodes, 0 < m.val) → (M.mul_rn (M.div_rn float64One nmin) (FACTOR M)).IsFin →
        1 / R ≤ (M.mul_rn (M.div_rn float64One nmin) (FACTOR M)).val) := by
  have hu := u_nonneg
  have hu' := u_le
  have hu1 : 0 ≤ 1 - u := one_sub_u_nonneg
  have η0 := etaMin_nonneg
  have η1 := eta_tiny
  obtain ⟨fG, G1, G2⟩ := FACTOR_bounds M
  have G0 : 0 ≤ (FACTOR M).val := le_trans (by norm_num) G1
  have Gone : 1 ≤ (FACTOR M).val := le_trans (by norm_num) G1
  intro n hn R near Rlo Rhi
  have R0 : 0 < R := lt_of_lt_of_le (zpow_pos two_pos _) Rlo
  have fn := fnodes n hn
  have nlo : (1 - 2 * u) * R ≤ n.val := by linarith [(abs_le.1 near).1]
  have nhi : n.val ≤ (1 + 2 * u) * R := by linarith [(abs_le.1 near).2]
  have half : (1 / 2 : ℝ) ≤ 1 - 2 * u := by unfold u; norm_num
  have nR : (1 / 2) * R ≤ n.val := (mul_le_mul_of_nonneg_right half R0.le).trans nlo
  have n0 : 0 < n.val := lt_of_lt_of_le (by linarith) nR
  have e1000 : (2 : ℝ) ^ (-1000 : ℤ) = 2 ^ 22 * (2 : ℝ) ^ (-1022 : ℤ) := by
    rw [show (-1000 : ℤ) = 22 + -1022 by norm_num, zpow_add₀ (two_ne_zero' ℝ)]
    norm_num
  have t0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-1022 : ℤ) := zpow_nonneg zero_le_two _
  have nn : (2 : ℝ) ^ (-1022 : ℤ) ≤ n.val := by
    rw [e1000] at Rlo
    linarith
  refine ⟨fun f => ?_, fun allpos f => ?_⟩
  · have args := mul_rn_isFin_args M f
    have le := hnmax.2 n hn
    obtain ⟨a, ha, ea⟩ := exists_finite_of_isFin fn
    obtain ⟨b, hb, eb⟩ := exists_finite_of_isFin args.1
    rw [ea, eb] at le
    change a ≤ b at le
    have nle : n.val ≤ nmax.val := by rw [ea, eb]; exact le
    rw [mul_rn_val M f]
    refine le_trans ?_ (rn_mono M (mul_le_mul_of_nonneg_right nle G0))
    have h1 := rn_ge_of_normal M (nn.trans (le_mul_of_one_le_right n0.le Gone))
    refine le_trans ?_ h1
    have key : (1 : ℝ) ≤ (1 - u) * ((1 - 2 * u) * (1 + 999 / 10 ^ 12)) := by unfold u; norm_num
    have h2 := mul_le_mul nlo G1 (by norm_num) n0.le
    have h3 := mul_le_mul_of_nonneg_left h2 hu1
    have h4 := mul_le_mul_of_nonneg_right key R0.le
    linarith
  · have args := mul_rn_isFin_args M f
    have fm := fnodes nmin hnmin.1
    have mpos := allpos nmin hnmin.1
    have le := hnmin.2 n hn
    obtain ⟨a, ha, ea⟩ := exists_finite_of_isFin fn
    obtain ⟨b, hb, eb⟩ := exists_finite_of_isFin fm
    rw [ea, eb] at le
    change b ≤ a at le
    have mle : nmin.val ≤ n.val := by rw [ea, eb]; exact le
    have one : float64One.IsFin := trivial
    have dv := div_rn_val M one fm args.1
    rw [val_float64One] at dv
    have inv : 1 / ((1 + 2 * u) * R) ≤ 1 / nmin.val := one_div_le_one_div_of_le mpos (mle.trans nhi)
    have inv_normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ (1 - u) * (1 / nmin.val) := by
      have h1 : (1 + 2 * u) * R ≤ 2 * (2 : ℝ) ^ (1000 : ℤ) :=
        mul_le_mul (le_trans (by linarith : 1 + 2 * u ≤ 1 + 2 * (1 / 10 ^ 15)) (by norm_num)) Rhi R0.le (by norm_num)
      have h2 : 1 / (2 * (2 : ℝ) ^ (1000 : ℤ)) ≤ 1 / nmin.val :=
        one_div_le_one_div_of_le mpos ((mle.trans nhi).trans h1)
      have h3 : (2 : ℝ) ^ (-1022 : ℤ) ≤ (1 / 2) * (1 / (2 * (2 : ℝ) ^ (1000 : ℤ))) := by
        have e : (1 / 2 : ℝ) * (1 / (2 * (2 : ℝ) ^ (1000 : ℤ))) = (2 : ℝ) ^ (-1002 : ℤ) := by
          rw [show (-1002 : ℤ) = -(1000) + -2 by norm_num, zpow_add₀ (two_ne_zero' ℝ), zpow_neg]
          generalize (2 : ℝ) ^ (1000 : ℤ) = P
          norm_num
          ring
        rw [e]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have h4 : (1 / 2 : ℝ) ≤ 1 - u := by unfold u; norm_num
      exact h3.trans (mul_le_mul h4 h2 (by positivity) hu1)
    have invn : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / nmin.val :=
      inv_normal.trans (mul_le_of_le_one_left (by positivity) one_sub_u_le_one)
    have dlo : (1 - u) * (1 / nmin.val) ≤ (M.div_rn float64One nmin).val := dv ▸ rn_ge_of_normal M invn
    have d0 : 0 ≤ (M.div_rn float64One nmin).val := le_trans (mul_nonneg hu1 (by positivity)) dlo
    rw [mul_rn_val M f]
    have h1 := rn_ge_of_normal M ((inv_normal.trans dlo).trans (le_mul_of_one_le_right d0 Gone))
    refine le_trans ?_ h1
    have key : (1 : ℝ) + 2 * u ≤ (1 - u) * ((1 - u) * (1 + 999 / 10 ^ 12)) := by unfold u; norm_num
    have h2 : (1 - u) * (1 / ((1 + 2 * u) * R)) ≤ (M.div_rn float64One nmin).val :=
      (mul_le_mul_of_nonneg_left inv hu1).trans dlo
    have h3 := mul_le_mul h2 G1 (by norm_num) d0
    have h4 := mul_le_mul_of_nonneg_left h3 hu1
    refine le_trans ?_ h4
    have P : (0 : ℝ) < (1 + 2 * u) * R := mul_pos (by linarith) R0
    have e : (1 - u) * ((1 - u) * (1 / ((1 + 2 * u) * R)) * (1 + 999 / 10 ^ 12))
        = ((1 - u) * ((1 - u) * (1 + 999 / 10 ^ 12))) / ((1 + 2 * u) * R) := by ring
    rw [e, div_le_div_iff₀ R0 P, one_mul]
    exact mul_le_mul_of_nonneg_right key R0.le

open Classical in
private lemma inverse_part (M : ArithModel) (a b z : Float64Val) (fξ : z.IsFin) :
    (M.mul_rn (M.div_rn float64One (M.mul_rn (M.sub_rn float64One (if b.lt float64One then b else a))
        (M.sub_rn float64One z))) float64Two).IsFin → b = float64One → a.IsFin → 0 ≤ a.val → a.val < 1 →
      ∀ ξ : ℝ, 0 ≤ ξ → 1 / 40401 ≤ 1 - ξ → |z.val - ξ| ≤ 1 / 10 ^ 15 →
      ∀ y : ℝ, 0 ≤ y → (1 - a.val) * (1 - ξ) ≤ 1 - y →
      1 / (1 - y ^ 2) ≤ (M.mul_rn (M.div_rn float64One (M.mul_rn
        (M.sub_rn float64One (if b.lt float64One then b else a)) (M.sub_rn float64One z))) float64Two).val := by
  have hu := u_nonneg
  have hu' := u_le
  have hu1 : 0 ≤ 1 - u := one_sub_u_nonneg
  have η0 := etaMin_nonneg
  have η1 := eta_tiny
  obtain ⟨fG, G1, G2⟩ := FACTOR_bounds M
  have G0 : 0 ≤ (FACTOR M).val := le_trans (by norm_num) G1
  have Gone : 1 ≤ (FACTOR M).val := le_trans (by norm_num) G1
  intro f b1 fa0 a00 a1 ξ ξ0 ξ1 near y y0 hy
  have lastv : (if b.lt float64One then b else a) = a := by
    rw [if_neg]
    rw [b1]
    change ¬ (1 : ℝ) < 1
    exact lt_irrefl _
  rw [lastv] at f ⊢
  have args := mul_rn_isFin_args M f
  have ξlt : ξ < 1 := by
    have : (0 : ℝ) < 1 / 40401 := by norm_num
    linarith
  have zlo : ξ - 1 / 10 ^ 15 ≤ z.val := by linarith [(abs_le.1 near).1]
  have zhi : z.val ≤ ξ + 1 / 10 ^ 15 := by linarith [(abs_le.1 near).2]
  have small : (1 : ℝ) / 10 ^ 15 ≤ (1 / 10 ^ 10) * (1 / 40401) := by norm_num
  have zz : 1 - z.val ≤ (1 - ξ) * (1 + 1 / 10 ^ 10) := by
    have := mul_le_mul_of_nonneg_left ξ1 (show (0 : ℝ) ≤ 1 / 10 ^ 10 by norm_num)
    linarith
  have zz0 : (1 : ℝ) / 50000 ≤ 1 - z.val := by
    have : (1 : ℝ) / 50000 + 1 / 10 ^ 15 ≤ 1 / 40401 := by norm_num
    linarith
  have az : (1 : ℝ) / 10 ^ 16 ≤ 1 - a.val :=
    le_trans (by norm_num) (one_sub_double (isFloat64Unbounded_val fa0) a00 a1)
  have one : float64One.IsFin := trivial
  have z2 : -1 ≤ z.val := by
    have : (1 : ℝ) / 10 ^ 15 ≤ 1 := by norm_num
    linarith
  have sub_fin : ∀ w : Float64Val, w.IsFin → -1 ≤ w.val → w.val < 1 →
      (M.sub_rn float64One w).IsFin ∧ (1 - u) * (1 - w.val) ≤ (M.sub_rn float64One w).val ∧
      (M.sub_rn float64One w).val ≤ (1 + u) * (1 - w.val) := by
    intro w fw w1 w2
    have fs : (M.sub_rn float64One w).IsFin := by
      rw [sub_rn_finite M one fw, val_float64One]
      refine fin_rn M ?_
      rw [abs_of_nonneg (by linarith)]
      exact le_trans (by linarith : 1 - w.val ≤ 2) (by norm_num)
    have v := sub_rn_val M fs
    rw [val_float64One, sub_eq_add_neg] at v
    have un : IsFloat64Unbounded (-w.val) := isFloat64Unbounded_neg (isFloat64Unbounded_val fw)
    have s0 : 0 ≤ 1 + -w.val := by linarith
    have h1 := rn_add_ge M isFloat64Unbounded_one un s0
    have h2 := rn_add_le M isFloat64Unbounded_one un s0
    rw [← v, ← sub_eq_add_neg] at h1 h2
    exact ⟨fs, h1, h2⟩
  have zlt : z.val < 1 := by
    have : (0 : ℝ) < 1 / 50000 := by norm_num
    linarith
  obtain ⟨fs, slo, shi⟩ := sub_fin a fa0 (le_trans (by norm_num) a00) a1
  obtain ⟨fv, vlo, vhi⟩ := sub_fin z fξ z2 zlt
  set sa := M.sub_rn float64One a with hsa
  set sz := M.sub_rn float64One z with hsz
  have sa0 : 0 ≤ sa.val := le_trans (mul_nonneg hu1 (by linarith)) slo
  have sz0 : 0 ≤ sz.val := le_trans (mul_nonneg hu1 (by linarith)) vlo
  have sa2 : sa.val ≤ 2 := shi.trans (le_trans (mul_le_mul (show 1 + u ≤ 2 by linarith)
    (show 1 - a.val ≤ 1 by linarith) (by linarith) (by norm_num)) (by norm_num))
  have sz2 : sz.val ≤ 4 := vhi.trans (le_trans (mul_le_mul (show 1 + u ≤ 2 by linarith)
    (show 1 - z.val ≤ 2 by linarith) (by linarith) (by norm_num)) (by norm_num))
  obtain ⟨fden, vden⟩ := mul_ok M fs fv (by
    rw [abs_of_nonneg (mul_nonneg sa0 sz0)]
    exact le_trans (mul_le_mul sa2 sz2 sz0 (by norm_num)) (by norm_num))
  set den := M.mul_rn sa sz with hden
  have prod_lo : (1 : ℝ) / 10 ^ 22 ≤ sa.val * sz.val := by
    have h1 : (1 : ℝ) / 10 ^ 22 ≤ ((1 - u) * (1 / 10 ^ 16)) * ((1 - u) * (1 / 50000)) := by unfold u; norm_num
    refine h1.trans (mul_le_mul ?_ ?_ (mul_nonneg hu1 (by norm_num)) sa0)
    · exact (mul_le_mul_of_nonneg_left az hu1).trans slo
    · exact (mul_le_mul_of_nonneg_left zz0 hu1).trans vlo
  have prod_n : (2 : ℝ) ^ (-1022 : ℤ) ≤ sa.val * sz.val := normal_of (le_trans (by norm_num) prod_lo)
  have dlo : (1 - u) * (sa.val * sz.val) ≤ den.val := vden ▸ rn_ge_of_normal M prod_n
  have dhi : den.val ≤ (1 + u) * (sa.val * sz.val) := vden ▸ rn_le_of_normal M prod_n
  have dpos : 0 < den.val := lt_of_lt_of_le (mul_pos (by unfold u; norm_num) (lt_of_lt_of_le (by norm_num) prod_lo)) dlo
  have den16 : den.val ≤ 16 := by
    refine dhi.trans (le_trans (mul_le_mul (show 1 + u ≤ 2 by linarith)
      (mul_le_mul sa2 sz2 sz0 (by norm_num)) (mul_nonneg sa0 sz0) (by norm_num)) (by norm_num))
  have dv := div_rn_val M one fden args.1
  rw [val_float64One] at dv
  have inv_lo : (1 : ℝ) / 16 ≤ 1 / den.val := one_div_le_one_div_of_le dpos den16
  have inv_n : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / den.val := normal_of (le_trans (by norm_num) inv_lo)
  set q := M.div_rn float64One den with hq
  have qlo : (1 - u) * (1 / den.val) ≤ q.val := dv ▸ rn_ge_of_normal M inv_n
  have q32 : 1 / 32 ≤ q.val := by
    refine le_trans ?_ qlo
    exact le_trans (show (1 : ℝ) / 32 ≤ (1 / 2) * (1 / 16) by norm_num)
      (mul_le_mul (show (1 / 2 : ℝ) ≤ 1 - u by unfold u; norm_num) inv_lo (by norm_num) hu1)
  have q0 : 0 ≤ q.val := le_trans (by norm_num) q32
  have v2 := mul_rn_val M f
  rw [val_float64Two] at v2
  have q2n : (2 : ℝ) ^ (-1022 : ℤ) ≤ q.val * 2 := normal_of (le_trans (show (1 : ℝ) / 10 ^ 33 ≤ 1 / 32 * 2 by norm_num)
    (mul_le_mul_of_nonneg_right q32 zero_le_two))
  have iq : (1 - u) * (q.val * 2) ≤ (M.mul_rn q float64Two).val := v2 ▸ rn_ge_of_normal M q2n
  set W := (M.mul_rn q float64Two).val with hW
  set P := (1 - a.val) * (1 - ξ) with hP
  have P0 : 0 < P := mul_pos (by linarith) (by linarith)
  -- the denominator is not much above `P`
  have den_le : den.val ≤ (1 + u) ^ 3 * (1 + 1 / 10 ^ 10) * P := by
    have h1 : sa.val * sz.val ≤ ((1 + u) * (1 - a.val)) * ((1 + u) * ((1 - ξ) * (1 + 1 / 10 ^ 10))) :=
      mul_le_mul shi (vhi.trans (mul_le_mul_of_nonneg_left zz (by linarith))) sz0
        (mul_nonneg (by linarith) (by linarith))
    refine dhi.trans ((mul_le_mul_of_nonneg_left h1 (by linarith)).trans (le_of_eq ?_))
    rw [hP]; ring
  have W0 : 0 ≤ W := le_trans (mul_nonneg hu1 (mul_nonneg q0 zero_le_two)) iq
  have WP : 1 ≤ W * P := by
    have h1 : (1 - u) * (1 / den.val) * 2 * (1 - u) ≤ W := by
      refine le_trans ?_ iq
      have := mul_le_mul_of_nonneg_right qlo (show (0 : ℝ) ≤ 2 * (1 - u) from mul_nonneg zero_le_two hu1)
      linarith
    have h2 : 2 * (1 - u) ^ 2 ≤ W * den.val := by
      have := mul_le_mul_of_nonneg_right h1 dpos.le
      refine le_trans (le_of_eq ?_) this
      field_simp
    have h3 := h2.trans (mul_le_mul_of_nonneg_left den_le W0)
    have key : (1 + u) ^ 3 * (1 + 1 / 10 ^ 10) ≤ 2 * (1 - u) ^ 2 := by unfold u; norm_num
    have c0 : (0 : ℝ) < (1 + u) ^ 3 * (1 + 1 / 10 ^ 10) := by unfold u; norm_num
    have h4 : (1 + u) ^ 3 * (1 + 1 / 10 ^ 10) * 1 ≤ (1 + u) ^ 3 * (1 + 1 / 10 ^ 10) * (W * P) := by
      rw [mul_one]
      refine key.trans (h3.trans (le_of_eq ?_))
      ring
    exact le_of_mul_le_mul_left h4 c0
  have y1 : y ≤ 1 := by linarith
  have Py : P ≤ 1 - y ^ 2 := by
    have : y ^ 2 ≤ y := by
      rw [pow_two]; exact mul_le_of_le_one_left y0 y1
    linarith
  have h5 : 1 / (1 - y ^ 2) ≤ 1 / P := one_div_le_one_div_of_le P0 Py
  refine h5.trans ?_
  rw [div_le_iff₀ P0]
  exact WP

private lemma weight_part (M : ArithModel) (rmin amin maxt maxx : Float64Val) (t s : RealBall)
    (ft : t.hi.IsFin ∧ t.lo.IsFin ∧ t.rad.IsFin) (fs : s.hi.IsFin ∧ s.lo.IsFin ∧ s.rad.IsFin)
    (t0 : 0 ≤ t.rad.val) (s0 : 0 ≤ s.rad.val) (tl : |t.lo.val| ≤ M.rn (u * |t.hi.val|))
    (sl : |s.lo.val| ≤ M.rn (u * |s.hi.val|))
    (low_t : rmin.IsFin → 0 < rmin.val → rmin.val ≤ t.hi.val ∧ 0 < t.hi.val)
    (low_s : amin.IsFin → 0 < amin.val → amin.val ≤ s.hi.val ∧ 0 < s.hi.val)
    (up_t : maxt.IsFin → ∃ m : Float64Val, m.IsFin ∧
      (1 - u) ^ 2 * (|t.hi.val| + |t.lo.val| + t.rad.val) ≤ m.val ∧
      M.rn (m.val * (FACTOR M).val) ≤ maxt.val ∧ m.val ≤ maxt.val)
    (up_s : maxx.IsFin → ∃ m : Float64Val, m.IsFin ∧
      (1 - u) ^ 2 * (|s.hi.val| + |s.lo.val| + s.rad.val) ≤ m.val ∧
      M.rn (m.val * (FACTOR M).val) ≤ maxx.val ∧ m.val ≤ maxx.val)
    (fwmin : (M.div_rn (M.mul_rn rmin amin) (FACTOR M)).IsFin)
    (wmin30 : (lit M (1 / 10 ^ 30)).val ≤ (M.div_rn (M.mul_rn rmin amin) (FACTOR M)).val)
    (fw : (M.mul_rn (M.mul_rn maxt maxx) (FACTOR M)).IsFin)
    (w60 : (M.mul_rn (M.mul_rn maxt maxx) (FACTOR M)).val ≤ (lit M (10 ^ 60)).val)
    (rpos : 0 < rmin.val) (apos : 0 < amin.val) :
    (stage_weight M t s).IsFin ∧ (M.div_rn (M.mul_rn rmin amin) (FACTOR M)).val ≤ (stage_weight M t s).val ∧
      (stage_weight M t s).val ≤
        (M.mul_rn (M.mul_rn maxt maxx) (FACTOR M)).val * (1 + 1 / 10 ^ 12) + (2 : ℝ) ^ (-40 : ℤ) := by
  have hu := u_nonneg
  have hu' := u_le
  have hu1 : 0 ≤ 1 - u := one_sub_u_nonneg
  have η0 := etaMin_nonneg
  have η1 := eta_tiny
  obtain ⟨fG, G1, G2⟩ := FACTOR_bounds M
  have G0 : 0 ≤ (FACTOR M).val := le_trans (by norm_num) G1
  have Gone : 1 ≤ (FACTOR M).val := le_trans (by norm_num) G1
  have pf := of_div_FACTOR M fwmin
  obtain ⟨frmin, famin⟩ := mul_rn_isFin_args M pf
  obtain ⟨rH, Hpos⟩ := low_t frmin rpos
  obtain ⟨aK, Kpos⟩ := low_s famin apos
  obtain ⟨pm, -⟩ := mul_rn_isFin_args M fw
  obtain ⟨fmt, fmx⟩ := mul_rn_isFin_args M pm
  obtain ⟨mt, fm1, lo1, mg1, mT1⟩ := up_t fmt
  obtain ⟨mx, fm2, lo2, mg2, mT2⟩ := up_s fmx
  set H := t.hi.val with hH
  set K := s.hi.val with hK
  set rt := t.rad.val with hrt
  set rx := s.rad.val with hrx
  have HK0 : 0 ≤ H * K := mul_nonneg Hpos.le Kpos.le
  -- the least weight against the product of the high words
  have vwmin := div_rn_val M pf fG fwmin
  have vpm := mul_rn_val M pf
  have rm0 : 0 ≤ rmin.val := rpos.le
  have am0 : 0 ≤ amin.val := apos.le
  have prod_le : rmin.val * amin.val ≤ H * K := mul_le_mul rH aK am0 Hpos.le
  have pv_le : (M.mul_rn rmin amin).val ≤ (1 + u) * (H * K) + etaMin / 2 := by
    rw [vpm]
    refine (rn_le M (mul_nonneg rm0 am0)).trans ?_
    have := mul_le_mul_of_nonneg_left prod_le (show (0 : ℝ) ≤ 1 + u by linarith)
    linarith
  have pv0 : 0 ≤ (M.mul_rn rmin amin).val := vpm ▸ rn_nonneg M (mul_nonneg rm0 am0)
  have wle : (M.div_rn (M.mul_rn rmin amin) (FACTOR M)).val
      ≤ (1 + u) * (((1 + u) * (H * K) + etaMin / 2) / (FACTOR M).val) + etaMin / 2 := by
    rw [vwmin]
    refine (rn_le M (div_nonneg pv0 G0)).trans ?_
    have h1 := div_le_div_of_nonneg_right pv_le G0
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 + u by linarith)
    linarith
  have l30 : (1 - u) * (1 / 10 ^ 30) ≤ (lit M (1 / 10 ^ 30)).val := by
    rw [(lit_val M (x := 1 / 10 ^ 30) (by
      rw [abs_of_nonneg (by positivity)]
      exact le_trans (by norm_num) two_le_omegaMax)).2]
    exact rn_ge_of_normal M (normal_of (by norm_num))
  have wG : (M.div_rn (M.mul_rn rmin amin) (FACTOR M)).val * (FACTOR M).val
      ≤ (1 + u) * ((1 + u) * (H * K) + etaMin / 2) + etaMin := by
    have h1 := mul_le_mul_of_nonneg_right wle G0
    have e : ((1 + u) * (((1 + u) * (H * K) + etaMin / 2) / (FACTOR M).val) + etaMin / 2) * (FACTOR M).val
        = (1 + u) * ((1 + u) * (H * K) + etaMin / 2) + etaMin / 2 * (FACTOR M).val := by
      have : (FACTOR M).val ≠ 0 := by linarith
      field_simp
    have h2 : etaMin / 2 * (FACTOR M).val ≤ etaMin / 2 * 2 :=
      mul_le_mul_of_nonneg_left (G2.trans (by norm_num)) (by linarith)
    linarith
  have w31 : (1 : ℝ) / 10 ^ 30 * (1 - u) ≤ (M.div_rn (M.mul_rn rmin amin) (FACTOR M)).val * (FACTOR M).val := by
    have h1 := l30.trans wmin30
    have h2 := le_mul_of_one_le_right (le_trans (mul_nonneg hu1 (by positivity)) h1) Gone
    linarith
  have big : 9 / 10 ^ 31 ≤ H * K := by
    by_contra c
    have c' := (not_le.1 c).le
    have h1 := mul_le_mul_of_nonneg_left c' (show (0 : ℝ) ≤ (1 + u) * (1 + u) from mul_nonneg (by linarith) (by linarith))
    have h2 : (1 + u) * (1 + u) * (9 / 10 ^ 31) + (1 + u) * (1 / 10 ^ 100 / 2) + 1 / 10 ^ 100
        < (1 : ℝ) / 10 ^ 30 * (1 - u) := by unfold u; norm_num
    have h3 := mul_le_mul_of_nonneg_left (show etaMin / 2 ≤ 1 / 10 ^ 100 / 2 by linarith)
      (show (0 : ℝ) ≤ 1 + u by linarith)
    linarith
  have ηHK : 3 * etaMin ≤ u * (H * K) := by
    have h1 : (1 : ℝ) / 10 ^ 50 ≤ u * (H * K) :=
      le_trans (show (1 : ℝ) / 10 ^ 50 ≤ u * (9 / 10 ^ 31) by unfold u; norm_num)
        (mul_le_mul_of_nonneg_left big hu)
    have h2 : (3 : ℝ) * (1 / 10 ^ 100) ≤ 1 / 10 ^ 50 := by norm_num
    linarith
  have wmin_up : (M.div_rn (M.mul_rn rmin amin) (FACTOR M)).val ≤ H * K * (1 - 9 / 10 ^ 10) := by
    have h1 : (M.div_rn (M.mul_rn rmin amin) (FACTOR M)).val * (FACTOR M).val ≤ (1 + 4 * u) * (H * K) := by
      refine wG.trans ?_
      have key : (1 + u) * (1 + u) ≤ 1 + 3 * u := by unfold u; norm_num
      have h2 := mul_le_mul_of_nonneg_right key HK0
      have h3 : (1 + u) * (etaMin / 2) ≤ 2 * (etaMin / 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith
    have key : 1 + 4 * u ≤ (1 - 9 / 10 ^ 10) * (1 + 999 / 10 ^ 12) := by unfold u; norm_num
    have h4 : (1 + 4 * u) * (H * K) ≤ H * K * (1 - 9 / 10 ^ 10) * (FACTOR M).val := by
      have h5 := mul_le_mul_of_nonneg_right key HK0
      have h6 := mul_le_mul_of_nonneg_left G1 (show (0 : ℝ) ≤ H * K * (1 - 9 / 10 ^ 10) from mul_nonneg HK0 (by norm_num))
      linarith
    exact le_of_mul_le_mul_right (h1.trans h4) (by linarith)
  -- the largest weight against the product of the upper ends
  have S1 : (1 - u) ^ 2 * (H + rt) ≤ mt.val := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) lo1
    rw [abs_of_pos Hpos]
    linarith [abs_nonneg t.lo.val]
  have S2 : (1 - u) ^ 2 * (K + rx) ≤ mx.val := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) lo2
    rw [abs_of_pos Kpos]
    linarith [abs_nonneg s.lo.val]
  have P0 : 0 ≤ (H + rt) * (K + rx) := mul_nonneg (by linarith) (by linarith)
  have HKP : H * K ≤ (H + rt) * (K + rx) :=
    mul_le_mul (le_add_of_nonneg_right t0) (le_add_of_nonneg_right s0) Kpos.le (by linarith)
  have mm : (1 - u) ^ 4 * ((H + rt) * (K + rx)) ≤ maxt.val * maxx.val := by
    have h1 := mul_le_mul (S1.trans mT1) (S2.trans mT2) (mul_nonneg (sq_nonneg _) (by linarith))
      (le_trans (mul_nonneg (sq_nonneg _) (by linarith)) (S1.trans mT1))
    refine le_trans (le_of_eq ?_) h1
    ring
  have mm31 : (1 : ℝ) / 10 ^ 31 ≤ maxt.val * maxx.val := by
    refine le_trans ?_ mm
    have h1 : (1 : ℝ) / 10 ^ 31 ≤ (1 - u) ^ 4 * (9 / 10 ^ 31) := by unfold u; norm_num
    exact h1.trans (mul_le_mul_of_nonneg_left (big.trans HKP) (pow_nonneg hu1 _))
  have vpm2 := mul_rn_val M pm
  have pp : (1 - u) * (maxt.val * maxx.val) ≤ (M.mul_rn maxt maxx).val :=
    vpm2 ▸ rn_ge_of_normal M (normal_of (le_trans (by norm_num) mm31))
  have pp32 : (1 : ℝ) / 10 ^ 32 ≤ (M.mul_rn maxt maxx).val := by
    refine le_trans ?_ pp
    have h1 : (1 : ℝ) / 10 ^ 32 ≤ (1 - u) * (1 / 10 ^ 31) := by unfold u; norm_num
    exact h1.trans (mul_le_mul_of_nonneg_left mm31 hu1)
  have pp0 : 0 ≤ (M.mul_rn maxt maxx).val := le_trans (by norm_num) pp32
  have vw := mul_rn_val M fw
  have ww : (1 - u) * ((M.mul_rn maxt maxx).val * (FACTOR M).val) ≤
      (M.mul_rn (M.mul_rn maxt maxx) (FACTOR M)).val :=
    vw ▸ rn_ge_of_normal M (normal_of (le_trans (by norm_num) (pp32.trans (le_mul_of_one_le_right pp0 Gone))))
  set w := (M.mul_rn (M.mul_rn maxt maxx) (FACTOR M)).val with hw
  have wP : (1 - u) ^ 6 * ((FACTOR M).val * ((H + rt) * (K + rx))) ≤ w := by
    have h1 : (1 - u) * ((1 - u) ^ 4 * ((H + rt) * (K + rx))) ≤ (M.mul_rn maxt maxx).val :=
      (mul_le_mul_of_nonneg_left mm hu1).trans pp
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 G0) hu1
    refine le_trans (le_of_eq ?_) (h2.trans ww)
    ring
  have w0 : 0 ≤ w := le_trans (mul_nonneg (pow_nonneg hu1 _) (mul_nonneg G0 P0)) wP
  have l60 : (lit M (10 ^ 60)).val ≤ (1 + u) * 10 ^ 60 := by
    rw [(lit_val M (x := 10 ^ 60) (by
      rw [abs_of_nonneg (by positivity)]
      exact le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) ten_pow_100_le_omegaMax)).2]
    exact rn_le_of_normal M (normal_of (by norm_num))
  have P_le : (H + rt) * (K + rx) ≤ 2 * 10 ^ 60 := by
    by_contra c
    have c' := (not_le.1 c).le
    have h1 : (1 - u) ^ 6 * ((1 + 999 / 10 ^ 12) * (2 * 10 ^ 60)) ≤
        (1 - u) ^ 6 * ((FACTOR M).val * ((H + rt) * (K + rx))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul G1 c' (by norm_num) G0) (pow_nonneg hu1 _)
    have h2 : (1 + u) * 10 ^ 60 < (1 - u) ^ 6 * ((1 + 999 / 10 ^ 12) * (2 * (10 : ℝ) ^ 60)) := by
      unfold u; norm_num
    exact absurd (((h1.trans wP).trans w60).trans l60) (not_le.2 h2)
  have Om : ∀ (m mx' : Float64Val) (S : ℝ), m.IsFin → mx'.IsFin → (1 - u) ^ 2 * S ≤ m.val →
      M.rn (m.val * (FACTOR M).val) ≤ mx'.val → 0 ≤ S → S ≤ omegaMax * (1 - 9 / 10 ^ 10) := by
    intro m mx' S fm fmx' h1 h2 S0
    have Om100 := ten_pow_100_le_omegaMax
    have m0 : 0 ≤ m.val := le_trans (mul_nonneg (sq_nonneg _) S0) h1
    by_cases hn : (2 : ℝ) ^ (-1022 : ℤ) ≤ m.val * (FACTOR M).val
    · have h3 := (rn_ge_of_normal M hn).trans (h2.trans (le_of_abs_le (abs_val_le_omegaMax fmx')))
      have h4 : (1 - u) * (((1 - u) ^ 2 * S) * (1 + 999 / 10 ^ 12)) ≤ omegaMax :=
        (mul_le_mul_of_nonneg_left (mul_le_mul h1 G1 (by norm_num) m0) hu1).trans h3
      have key : (1 : ℝ) ≤ (1 - 9 / 10 ^ 10) * ((1 - u) ^ 3 * (1 + 999 / 10 ^ 12)) := by unfold u; norm_num
      have h5 := mul_le_mul_of_nonneg_right key S0
      have h6 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 1 - 9 / 10 ^ 10 by norm_num)
      linarith
    · have h3 : m.val ≤ 1 := by
        have h4 : m.val ≤ m.val * (FACTOR M).val := le_mul_of_one_le_right m0 Gone
        exact h4.trans ((not_le.1 hn).le.trans (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)))
      have h5 : (1 / 2 : ℝ) ≤ (1 - u) ^ 2 := by unfold u; norm_num
      have h6 := mul_le_mul_of_nonneg_right h5 S0
      have h7 : (2 : ℝ) ≤ 10 ^ 100 * (1 - 9 / 10 ^ 10) := by norm_num
      have h8 := mul_le_mul_of_nonneg_right Om100 (show (0 : ℝ) ≤ 1 - 9 / 10 ^ 10 by norm_num)
      linarith
  have S1' : (1 - u) ^ 2 * (H + rt) ≤ mt.val := S1
  have tOm := Om mt maxt (H + rt) fm1 fmt S1' mg1 (by linarith)
  have sOm := Om mx maxx (K + rx) fm2 fmx S2 mg2 (by linarith)
  obtain ⟨fW, lowW, upW⟩ := product_weight M t s ft fs t0 s0 tl sl Hpos Kpos big P_le tOm sOm
  rw [← hH, ← hK] at lowW
  rw [← hH, ← hK, ← hrt, ← hrx] at upW
  refine ⟨fW, ?_, ?_⟩
  · refine wmin_up.trans (le_trans ?_ lowW)
    exact mul_le_mul_of_nonneg_left (by norm_num) HK0
  · refine upW.trans (add_le_add ?_ (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
    have key : 1 + 22 * u ≤ (1 + 1 / 10 ^ 12) * (1 - u) ^ 6 := by unfold u; norm_num
    have h1 := mul_le_mul_of_nonneg_right key (mul_nonneg G0 P0)
    have h2 := mul_le_mul_of_nonneg_left wP (show (0 : ℝ) ≤ 1 + 1 / 10 ^ 12 by norm_num)
    linarith

/-- `factor_sizes`. The numbers of the page's conclusions, each if the returned number is finite.

1. The whole numbers. 2. `table ≥ |h| + |l| + r` for each table entry with `r ≥ 0`; `coefficient ≥ |c|` if
`coefficient_max ≥ 2^-1022`, else `|c| ≤ 2^-1021` (`coefficient_max ≥ (1 - 9e-10)|c|`: PyTorch's modulus,
`ranges.md`, `_adjoint_sizes`, Open); `r_max ≥ R` and `r_inv ≥ 1/R` for `2^-1000 ≤ R ≤ 2^1000`, the nodes having the
relative error `2 u` (`orbit/cell_grid.py:45-69`).
3. `inverse_q ≥ 1/q` at every `y` with `1 - y ≥ (1 - a)(1 - ξ)`, `a` the left end of the last cell. `b = 1`: test
`orbit/cell_grid.py:95-100`. `ξ`: the largest Gauss node, `0 ≤ ξ`, `1 - ξ ≥ 1/40401` (at most 100 nodes) and computed
within `1e-15` (`Assumptions.md`, section 8, L4: open). That `1 - x ≥ (1 - a)(1 - ξ)` at all nodes is the grid's.
4. A positive `weight_min_radial` is not above the high word of each weight ball with `r ≥ 0`; the same in `x`.
5. `weight_min ≤ W' ≤ weight (1 + 1e-12) + 2^-40` for the weight `W'` of the stages, under the four tests of
`check_factor_sizes` on the weights (`defect/ranges.py:234-237`: both least weights `> 0`, `1e-30 <= weight_min`,
`weight <= 1e60`, stated as the comparisons of IEEE 754 that the program makes), `r ≥ 0` and `|l| ≤ RN(u |h|)`
(test `orbit/cell_grid.py:38`). That `weight_min` and `weight` are finite is concluded. -/
theorem factor_sizes.contract {nr na nt : ℕ} (M : ArithModel) (A : SizeArgs nr na nt) (x : Sizes)
    (out : x ∈ factor_sizes M A) :
    (x.cell_nodes = A.nodes_per_side ^ 2 ∧ x.cells = A.n_t_cells * A.n_x_cells ∧
      x.nodes = x.cells * A.nodes_per_side ^ 2 ∧ x.keys = A.keys.length ∧
      (∀ k ∈ A.keys, k.1.natAbs ≤ x.key_max ∧ k.2.natAbs ≤ x.key_max) ∧ x.fields = A.n_fields) ∧
    (x.table.IsFin → ∀ i, ∀ e ∈ A.tables i, 0 ≤ e.rad.val → |e.hi.val| + |e.lo.val| + e.rad.val ≤ x.table.val) ∧
    (x.coefficient.IsFin → ∀ c : ℝ, (1 - 9 / 10 ^ 10) * |c| ≤ A.coefficient_max.val →
      ((2 : ℝ) ^ (-1022 : ℤ) ≤ A.coefficient_max.val → |c| ≤ x.coefficient.val) ∧
      (A.coefficient_max.val < (2 : ℝ) ^ (-1022 : ℤ) → |c| ≤ (2 : ℝ) ^ (-1021 : ℤ))) ∧
    (∀ n ∈ A.radial_nodes, ∀ R : ℝ, |n.val - R| ≤ 2 * u * R → (2 : ℝ) ^ (-1000 : ℤ) ≤ R → R ≤ (2 : ℝ) ^ (1000 : ℤ) →
      (x.r_max.IsFin → R ≤ x.r_max.val) ∧
      ((∀ m ∈ A.radial_nodes, 0 < m.val) → x.r_inv.IsFin → 1 / R ≤ x.r_inv.val)) ∧
    (x.inverse_q.IsFin → A.last_x_cell.2 = float64One → A.last_x_cell.1.IsFin → 0 ≤ A.last_x_cell.1.val →
      A.last_x_cell.1.val < 1 → ∀ ξ : ℝ, 0 ≤ ξ → 1 / 40401 ≤ 1 - ξ → |A.last_rule_node.val - ξ| ≤ 1 / 10 ^ 15 →
      ∀ y : ℝ, 0 ≤ y → (1 - A.last_x_cell.1.val) * (1 - ξ) ≤ 1 - y → 1 / (1 - y ^ 2) ≤ x.inverse_q.val) ∧
    (x.weight_min_radial.IsFin → 0 < x.weight_min_radial.val →
      ∀ i, ∀ e ∈ A.radial_weights i, 0 ≤ e.rad.val → x.weight_min_radial.val ≤ e.hi.val) ∧
    (x.weight_min_angular.IsFin → 0 < x.weight_min_angular.val →
      ∀ i, ∀ e ∈ A.angular_weights i, 0 ≤ e.rad.val → x.weight_min_angular.val ≤ e.hi.val) ∧
    ((lit M 0).lt x.weight_min_radial → (lit M 0).lt x.weight_min_angular →
      (lit M (1 / 10 ^ 30)).le x.weight_min → x.weight.le (lit M (10 ^ 60)) →
      ∀ i, ∀ t ∈ A.radial_weights i, ∀ j, ∀ s ∈ A.angular_weights j, 0 ≤ t.rad.val → 0 ≤ s.rad.val →
        |t.lo.val| ≤ M.rn (u * |t.hi.val|) → |s.lo.val| ≤ M.rn (u * |s.hi.val|) →
        x.weight_min.IsFin ∧ x.weight.IsFin ∧
        (stage_weight M t s).IsFin ∧ x.weight_min.val ≤ (stage_weight M t s).val ∧
          (stage_weight M t s).val ≤ x.weight.val * (1 + 1 / 10 ^ 12) + (2 : ℝ) ^ (-40 : ℤ)) := by
  unfold factor_sizes at out
  dsimp only at out
  obtain ⟨_, fins, out⟩ := Prog.mem_bind.1 out
  obtain ⟨lt, hlt, out⟩ := Prog.mem_bind.1 out
  obtain ⟨rmin, hrmin, out⟩ := Prog.mem_bind.1 out
  obtain ⟨lx, hlx, out⟩ := Prog.mem_bind.1 out
  obtain ⟨amin, hamin, out⟩ := Prog.mem_bind.1 out
  obtain ⟨ut, hut, out⟩ := Prog.mem_bind.1 out
  obtain ⟨maxt, hmaxt, out⟩ := Prog.mem_bind.1 out
  obtain ⟨ux, hux, out⟩ := Prog.mem_bind.1 out
  obtain ⟨maxx, hmaxx, out⟩ := Prog.mem_bind.1 out
  obtain ⟨tb, htb, out⟩ := Prog.mem_bind.1 out
  obtain ⟨tab, htab, out⟩ := Prog.mem_bind.1 out
  obtain ⟨nmax, hnmax, out⟩ := Prog.mem_bind.1 out
  obtain ⟨nmin, hnmin, out⟩ := Prog.mem_bind.1 out
  obtain ⟨_, _, out⟩ := Prog.mem_bind.1 out
  obtain rfl := Prog.mem_pure.1 out
  rw [Prog.mem_require] at fins
  obtain ⟨fr, fa, ftb, fnodes, fcm, fξ⟩ := fins
  dsimp only
  refine ⟨⟨(sq _).symm, rfl, by ring, rfl, fun k hk => ?_, rfl⟩,
    table_part M A.tables tb tab ftb htb htab, coefficient_part M A.coefficient_max,
    radius_part M A.radial_nodes fnodes nmax nmin hnmax hnmin,
    inverse_part M A.last_x_cell.1 A.last_x_cell.2 A.last_rule_node fξ, ?_, ?_, ?_⟩
  · have h := le_foldr_max (A.keys.map fun k => max k.1.natAbs k.2.natAbs) _ (List.mem_map_of_mem hk)
    exact ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩
  · intro f pos i e he r0
    exact (lows_of M A.radial_weights lt rmin fr hlt hrmin f pos i e he r0).1
  · intro f pos i e he r0
    exact (lows_of M A.angular_weights lx amin fa hlx hamin f pos i e he r0).1
  · intro rp ap w30 w60 i t ht j s hs t0 s0 tl sl
    obtain ⟨frm, rpos⟩ := least_pos M A.radial_weights lt rmin fr hlt hrmin rp i t ht t0
    obtain ⟨fam, apos⟩ := least_pos M A.angular_weights lx amin fa hlx hamin ap j s hs s0
    have low_t := lows_of M A.radial_weights lt rmin fr hlt hrmin frm rpos i t ht t0
    have low_s := lows_of M A.angular_weights lx amin fa hlx hamin fam apos j s hs s0
    have up_t : maxt.IsFin → ∃ m : Float64Val, m.IsFin ∧
        (1 - u) ^ 2 * (|t.hi.val| + |t.lo.val| + t.rad.val) ≤ m.val ∧
        M.rn (m.val * (FACTOR M).val) ≤ maxt.val ∧ m.val ≤ maxt.val := fun f => by
      obtain ⟨m, fm, lo, -, -, mg, mT⟩ := ups_of M A.radial_weights ut maxt fr hut hmaxt f i t ht t0
      exact ⟨m, fm, lo, mg, mT⟩
    have up_s : maxx.IsFin → ∃ m : Float64Val, m.IsFin ∧
        (1 - u) ^ 2 * (|s.hi.val| + |s.lo.val| + s.rad.val) ≤ m.val ∧
        M.rn (m.val * (FACTOR M).val) ≤ maxx.val ∧ m.val ≤ maxx.val := fun f => by
      obtain ⟨m, fm, lo, -, -, mg, mT⟩ := ups_of M A.angular_weights ux maxx fa hux hmaxx f j s hs s0
      exact ⟨m, fm, lo, mg, mT⟩
    obtain ⟨fw, wv, fwmin⟩ := tests_fin M rmin amin maxt maxx t s t0 s0 frm fam rpos apos low_t.1 low_s.1 up_t up_s
      (largest_nni M A.radial_weights ut maxt fr hut hmaxt i t ht t0)
      (largest_nni M A.angular_weights ux maxx fa hux hmaxx j s hs s0) w60
    have w30' : (lit M (1 / 10 ^ 30)).val ≤ (M.div_rn (M.mul_rn rmin amin) (FACTOR M)).val := by
      have c30 := lit_val M (x := 1 / 10 ^ 30) (by
        rw [abs_of_nonneg (by positivity)]; exact le_trans (by norm_num) two_le_omegaMax)
      obtain ⟨c, hc, el⟩ := exists_finite_of_isFin c30.1
      obtain ⟨y, hy, ey⟩ := exists_finite_of_isFin fwmin
      rw [el, ey] at w30 ⊢; exact w30
    exact ⟨fwmin, fw, weight_part M rmin amin maxt maxx t s (fr i t ht) (fa j s hs) t0 s0 tl sl
      (fun _ _ => ⟨low_t.1, low_t.2.1⟩) (fun _ _ => ⟨low_s.1, low_s.2.1⟩) up_t up_s fwmin w30' fw wv rpos apos⟩

/-! #### A result exists -/

private lemma le_total_of {a b : Float64Val} (ha : a ≠ .nan) (hb : b ≠ .nan) : a.le b ∨ b.le a := by
  rcases a with _ | _ | _ | _ <;> rcases b with _ | _ | _ | _ <;> simp [Float64Val.le] at ha hb ⊢
  exact le_total _ _

private lemma le_trans_of {a b c : Float64Val} (h : a.le b) (h' : b.le c) : a.le c := by
  rcases a with _ | _ | _ | _ <;> rcases b with _ | _ | _ | _ <;> rcases c with _ | _ | _ | _ <;>
    simp [Float64Val.le] at h h' ⊢
  exact le_trans h h'

private lemma le_refl_of {a : Float64Val} (ha : a ≠ .nan) : a.le a := by
  rcases a with _ | _ | _ | _ <;> simp [Float64Val.le] at ha ⊢

private lemma exists_fmin : ∀ l : List Float64Val, l ≠ [] → (∀ x ∈ l, x ≠ .nan) → ∃ m, m ∈ fmin l := by
  intro l
  induction l with
  | nil => exact fun h => absurd rfl h
  | cons a t ih =>
    intro _ nn
    have na := nn a List.mem_cons_self
    by_cases ht : t = []
    · subst ht
      refine ⟨a, List.mem_cons_self, fun x hx => ?_⟩
      rw [List.mem_singleton.1 hx]; exact le_refl_of na
    obtain ⟨m, mt, least⟩ := ih ht fun x hx => nn x (List.mem_cons_of_mem _ hx)
    have nm := nn m (List.mem_cons_of_mem _ mt)
    rcases le_total_of na nm with h | h
    · refine ⟨a, List.mem_cons_self, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      exacts [le_refl_of na, le_trans_of h (least x hx)]
    · refine ⟨m, List.mem_cons_of_mem _ mt, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      exacts [h, least x hx]

private lemma exists_fmax : ∀ l : List Float64Val, l ≠ [] → (∀ x ∈ l, x ≠ .nan) → ∃ m, m ∈ fmax l := by
  intro l
  induction l with
  | nil => exact fun h => absurd rfl h
  | cons a t ih =>
    intro _ nn
    have na := nn a List.mem_cons_self
    by_cases ht : t = []
    · subst ht
      refine ⟨a, List.mem_cons_self, fun x hx => ?_⟩
      rw [List.mem_singleton.1 hx]; exact le_refl_of na
    obtain ⟨m, mt, most⟩ := ih ht fun x hx => nn x (List.mem_cons_of_mem _ hx)
    have nm := nn m (List.mem_cons_of_mem _ mt)
    rcases le_total_of nm na with h | h
    · refine ⟨a, List.mem_cons_self, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      exacts [le_refl_of na, le_trans_of (most x hx) h]
    · refine ⟨m, List.mem_cons_of_mem _ mt, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      exacts [h, most x hx]

private lemma add_ne_nan (M : ArithModel) {a b : Float64Val} (ha : a ≠ .nan) (hb : b.IsFin) :
    ieeeAdd (roundRNVal M.rn M.rn_mem) a b ≠ .nan := by
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin hb
  rcases a with ⟨x, hx⟩ | _ | _ | _
  · exact rnv_ne_nan M _
  · simp [ieeeAdd]
  · simp [ieeeAdd]
  · exact absurd rfl ha

private lemma entries_ne_nan (M : ArithModel) {e : RealBall} (h : e.hi.IsFin ∧ e.lo.IsFin ∧ e.rad.IsFin) :
    low_entry M e ≠ .nan ∧ up_entry M e ≠ .nan := by
  obtain ⟨fh, fl, fr⟩ := h
  refine ⟨?_, ?_⟩
  · unfold low_entry
    rw [M.sub_rn_eq _ e.rad]
    refine add_ne_nan M ?_ (isFin_neg_iff.2 fr)
    rw [sub_rn_finite M fh (isFin_abs_iff.2 fl)]
    exact rnv_ne_nan M _
  · unfold up_entry
    rw [M.add_rn_eq _ e.rad]
    refine add_ne_nan M ?_ fr
    rw [add_rn_finite M (isFin_abs_iff.2 fh) (isFin_abs_iff.2 fl)]
    exact rnv_ne_nan M _

/-- With finite inputs and no empty array there is a result. -/
theorem factor_sizes.exists_result {nr na nt : ℕ} (M : ArithModel) (A : SizeArgs nr na nt)
    (hr : 0 < nr) (ha : 0 < na) (ht : 0 < nt)
    (fr : ∀ i, finite_ball (A.radial_weights i)) (fa : ∀ i, finite_ball (A.angular_weights i))
    (ftb : ∀ i, finite_ball (A.tables i)) (nr' : ∀ i, A.radial_weights i ≠ []) (na' : ∀ i, A.angular_weights i ≠ [])
    (nt' : ∀ i, A.tables i ≠ []) (fnodes : ∀ n ∈ A.radial_nodes, n.IsFin) (nodes : A.radial_nodes ≠ [])
    (fcm : A.coefficient_max.IsFin) (fξ : A.last_rule_node.IsFin) (keys : A.keys ≠ []) :
    ∃ x, x ∈ factor_sizes M A := by
  obtain ⟨gv, hgv, hG⟩ := exists_finite_of_isFin (FACTOR_bounds M).1
  have g1 : 1 ≤ gv := by
    have := (FACTOR_bounds M).2.1
    rw [hG] at this
    exact le_trans (by norm_num) this
  have g0 : gv ≠ 0 := by linarith
  have gp : (0 : ℝ) < gv := by linarith
  have div_nn : ∀ m : Float64Val, m ≠ .nan → M.div_rn m (FACTOR M) ≠ .nan := by
    intro m hm
    rcases m with ⟨x, hx⟩ | _ | _ | _
    · rw [hG, M.div_rn_fin x hx gv hgv g0]; exact rnv_ne_nan M _
    · rw [hG, M.div_rn_posInf_fin_ne gv hgv g0, if_pos gp]; simp
    · rw [hG, M.div_rn_negInf_fin_ne gv hgv g0, if_pos gp]; simp
    · exact absurd rfl hm
  have mul_nn : ∀ m : Float64Val, m ≠ .nan → M.mul_rn m (FACTOR M) ≠ .nan := by
    intro m hm
    rw [hG, M.mul_rn_eq]
    rcases m with ⟨x, hx⟩ | _ | _ | _
    · exact rnv_ne_nan M _
    · simp [ieeeMul, g0, gp]
    · simp [ieeeMul, g0, gp]
    · exact absurd rfl hm
  have low : ∀ b : List RealBall, finite_ball b → b ≠ [] → ∃ r, r ∈ _low M b ∧ r ≠ .nan := by
    intro b fb nb
    have nn : ∀ x ∈ b.map (low_entry M), x ≠ .nan := fun x hx => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      exact (entries_ne_nan M (fb e he)).1
    obtain ⟨m, hm⟩ := exists_fmin _ (by simpa using nb) nn
    exact ⟨_, Prog.mem_bind.2 ⟨m, hm, Prog.mem_pure.2 rfl⟩, div_nn m (nn m hm.1)⟩
  have up : ∀ b : List RealBall, finite_ball b → b ≠ [] → ∃ r, r ∈ _up M b ∧ r ≠ .nan := by
    intro b fb nb
    have nn : ∀ x ∈ b.map (up_entry M), x ≠ .nan := fun x hx => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      exact (entries_ne_nan M (fb e he)).2
    obtain ⟨m, hm⟩ := exists_fmax _ (by simpa using nb) nn
    exact ⟨_, Prog.mem_bind.2 ⟨m, hm, Prog.mem_pure.2 rfl⟩, mul_nn m (nn m hm.1)⟩
  have of_fn : ∀ {n : ℕ} (f : Fin n → Float64Val), 0 < n → (∀ i, f i ≠ .nan) →
      (∃ m, m ∈ fmin (List.ofFn f)) ∧ ∃ m, m ∈ fmax (List.ofFn f) := by
    intro n f hn nn
    have ne : List.ofFn f ≠ [] := by
      intro h
      have := congrArg List.length h
      simp at this
      omega
    have nn' : ∀ x ∈ List.ofFn f, x ≠ .nan := fun x hx => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      exact nn i
    exact ⟨exists_fmin _ ne nn', exists_fmax _ ne nn'⟩
  choose lt hlt nlt using fun i => low _ (fr i) (nr' i)
  choose lx hlx nlx using fun i => low _ (fa i) (na' i)
  choose ut hut nut using fun i => up _ (fr i) (nr' i)
  choose ux hux nux using fun i => up _ (fa i) (na' i)
  choose tb htb ntb using fun i => up _ (ftb i) (nt' i)
  obtain ⟨rmin, hrmin⟩ := (of_fn lt hr nlt).1
  obtain ⟨amin, hamin⟩ := (of_fn lx ha nlx).1
  obtain ⟨maxt, hmaxt⟩ := (of_fn ut hr nut).2
  obtain ⟨maxx, hmaxx⟩ := (of_fn ux ha nux).2
  obtain ⟨tab, htab⟩ := (of_fn tb ht ntb).2
  have nnodes : ∀ x ∈ A.radial_nodes, x ≠ .nan := fun x hx h => by
    have := fnodes x hx
    rw [h] at this
    exact this
  obtain ⟨nmax, hnmax⟩ := exists_fmax _ nodes nnodes
  obtain ⟨nmin, hnmin⟩ := exists_fmin _ nodes nnodes
  unfold factor_sizes
  dsimp only
  exact ⟨_, Prog.mem_bind.2 ⟨(), ⟨fr, fa, ftb, fnodes, fcm, fξ⟩, Prog.mem_bind.2 ⟨lt, hlt, Prog.mem_bind.2 ⟨rmin, hrmin,
    Prog.mem_bind.2 ⟨lx, hlx, Prog.mem_bind.2 ⟨amin, hamin, Prog.mem_bind.2 ⟨ut, hut, Prog.mem_bind.2 ⟨maxt, hmaxt,
    Prog.mem_bind.2 ⟨ux, hux, Prog.mem_bind.2 ⟨maxx, hmaxx, Prog.mem_bind.2 ⟨tb, htb, Prog.mem_bind.2 ⟨tab, htab,
    Prog.mem_bind.2 ⟨nmax, hnmax, Prog.mem_bind.2 ⟨nmin, hnmin, Prog.mem_bind.2 ⟨(), keys,
    Prog.mem_pure.2 rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩


/-- The assumptions of `factor_sizes.exists_result` can hold: one ball of each kind, all numbers 1. -/
example : ∃ A : SizeArgs 1 1 1, (∀ i, finite_ball (A.radial_weights i)) ∧ (∀ i, A.radial_weights i ≠ []) ∧
    (∀ i, finite_ball (A.angular_weights i)) ∧ (∀ i, finite_ball (A.tables i)) ∧ (∀ n ∈ A.radial_nodes, n.IsFin) ∧
    A.radial_nodes ≠ [] ∧ A.coefficient_max.IsFin ∧ A.last_rule_node.IsFin ∧ A.keys ≠ [] := by
  have fb : finite_ball [⟨float64One, float64Zero, float64Zero⟩] := fun e he => by
    obtain rfl := List.mem_singleton.1 he
    exact ⟨trivial, trivial, trivial⟩
  refine ⟨⟨fun _ => [⟨float64One, float64Zero, float64Zero⟩], fun _ => [⟨float64One, float64Zero, float64Zero⟩],
    fun _ => [⟨float64One, float64Zero, float64Zero⟩], [float64One], 1, 1, 1, (float64Zero, float64One), float64Zero,
    [(0, 0)], float64One, 1⟩, fun _ => fb, fun _ => by simp, fun _ => fb, fun _ => fb, fun n hn => ?_, by simp, trivial,
    trivial, by simp⟩
  obtain rfl := List.mem_singleton.1 hn
  trivial

/-- The assumptions of conclusion 5 of `factor_sizes.contract` can hold together: one ball of each kind, all of them
the number 1. There is a result, it passes the four tests, and the balls satisfy the two conditions. -/
example (M : ArithModel) : ∃ (A : SizeArgs 1 1 1) (x : Sizes), x ∈ factor_sizes M A ∧
    (lit M 0).lt x.weight_min_radial ∧ (lit M 0).lt x.weight_min_angular ∧
    (lit M (1 / 10 ^ 30)).le x.weight_min ∧ x.weight.le (lit M (10 ^ 60)) ∧
    (∀ i, ∀ t ∈ A.radial_weights i, 0 ≤ t.rad.val ∧ |t.lo.val| ≤ M.rn (u * |t.hi.val|)) ∧
    (∀ j, ∀ s ∈ A.angular_weights j, 0 ≤ s.rad.val ∧ |s.lo.val| ≤ M.rn (u * |s.hi.val|)) ∧
    (∃ i, A.radial_weights i ≠ []) ∧ ∃ j, A.angular_weights j ≠ [] := by
  set b : RealBall := ⟨float64One, float64Zero, float64Zero⟩ with hb
  have fb : finite_ball [b] := fun e he => by
    obtain rfl := List.mem_singleton.1 he
    exact ⟨trivial, trivial, trivial⟩
  set A : SizeArgs 1 1 1 := ⟨fun _ => [b], fun _ => [b], fun _ => [b], [float64One], 1, 1, 1,
    (float64Zero, float64One), float64Zero, [(0, 0)], float64One, 1⟩ with hA
  obtain ⟨x, hx⟩ := factor_sizes.exists_result M A one_pos one_pos one_pos (fun _ => fb) (fun _ => fb)
    (fun _ => fb) (fun _ => by simp [hA]) (fun _ => by simp [hA]) (fun _ => by simp [hA])
    (fun n hn => by
      obtain rfl := List.mem_singleton.1 hn
      trivial) (by simp [hA]) trivial trivial (by simp [hA])
  have rb : ∀ t ∈ [b], 0 ≤ t.rad.val ∧ |t.lo.val| ≤ M.rn (u * |t.hi.val|) := fun t ht => by
    obtain rfl := List.mem_singleton.1 ht
    refine ⟨le_rfl, ?_⟩
    change |(0 : ℝ)| ≤ _
    rw [abs_zero]; exact rn_nonneg M (mul_nonneg u_nonneg (abs_nonneg _))
  refine ⟨A, x, hx, ?_⟩
  -- the numbers of this result
  have h1 : IsFloat64 (1 : ℝ) := by
    have h := isFloat64_natCast (show 1 ≤ 2 ^ 53 - 1 by norm_num)
    rwa [Nat.cast_one] at h
  have one : roundRNVal M.rn M.rn_mem 1 = float64One := roundRNVal_eq_self M h1
  have f0 : float64Zero.IsFin := trivial
  have f1 : float64One.IsFin := trivial
  have z0 : float64Zero.val = 0 := rfl
  have o1 : float64One.val = 1 := rfl
  have za : float64Zero.abs.val = 0 := by rw [val_abs, z0, abs_zero]
  have oa : float64One.abs.val = 1 := by rw [val_abs, o1, abs_one]
  have fz : float64Zero.abs.IsFin := isFin_abs_iff.2 trivial
  have fo : float64One.abs.IsFin := isFin_abs_iff.2 trivial
  have el : low_entry M b = float64One := by
    have s1 : M.sub_rn float64One float64Zero.abs = float64One := by
      rw [sub_rn_finite M f1 fz, o1, za, sub_zero, one]
    change M.sub_rn (M.sub_rn float64One float64Zero.abs) float64Zero = float64One
    rw [s1, sub_rn_finite M f1 f0, o1, z0, sub_zero, one]
  have eu : up_entry M b = float64One := by
    have s1 : M.add_rn float64One.abs float64Zero.abs = float64One := by
      rw [add_rn_finite M fo fz, oa, za, add_zero, one]
    change M.add_rn (M.add_rn float64One.abs float64Zero.abs) float64Zero = float64One
    rw [s1, add_rn_finite M f1 f0, o1, z0, add_zero, one]
  set q := M.div_rn float64One (FACTOR M) with hq
  set p := M.mul_rn float64One (FACTOR M) with hp
  have low : ∀ r ∈ _low M [b], r = q := fun r hr => by
    obtain ⟨m, hm, e⟩ := Prog.mem_bind.1 hr
    have : m = float64One := by simpa [el] using hm.1
    rw [Prog.mem_pure.1 e, this]
  have up : ∀ r ∈ _up M [b], r = p := fun r hr => by
    obtain ⟨m, hm, e⟩ := Prog.mem_bind.1 hr
    have : m = float64One := by simpa [eu] using hm.1
    rw [Prog.mem_pure.1 e, this]
  have of1 : ∀ (f : Fin 1 → Float64Val) (v r : Float64Val), (∀ i, f i = v) → r ∈ List.ofFn f → r = v := by
    intro f v r h hr
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hr
    exact h i
  unfold factor_sizes at hx
  dsimp only at hx
  obtain ⟨_, _, hx⟩ := Prog.mem_bind.1 hx
  obtain ⟨lt, hlt, hx⟩ := Prog.mem_bind.1 hx
  obtain ⟨rmin, hrmin, hx⟩ := Prog.mem_bind.1 hx
  obtain ⟨lx, hlx, hx⟩ := Prog.mem_bind.1 hx
  obtain ⟨amin, hamin, hx⟩ := Prog.mem_bind.1 hx
  obtain ⟨ut, hut, hx⟩ := Prog.mem_bind.1 hx
  obtain ⟨maxt, hmaxt, hx⟩ := Prog.mem_bind.1 hx
  obtain ⟨ux, hux, hx⟩ := Prog.mem_bind.1 hx
  obtain ⟨maxx, hmaxx, hx⟩ := Prog.mem_bind.1 hx
  obtain ⟨tb, htb, hx⟩ := Prog.mem_bind.1 hx
  obtain ⟨tab, htab, hx⟩ := Prog.mem_bind.1 hx
  obtain ⟨nmax, hnmax, hx⟩ := Prog.mem_bind.1 hx
  obtain ⟨nmin, hnmin, hx⟩ := Prog.mem_bind.1 hx
  obtain ⟨_, _, hx⟩ := Prog.mem_bind.1 hx
  obtain rfl := Prog.mem_pure.1 hx
  have er : rmin = q := of1 lt q rmin (fun i => low _ (Prog.mem_each.1 hlt i)) hrmin.1
  have ea : amin = q := of1 lx q amin (fun i => low _ (Prog.mem_each.1 hlx i)) hamin.1
  have et : maxt = p := of1 ut p maxt (fun i => up _ (Prog.mem_each.1 hut i)) hmaxt.1
  have ex : maxx = p := of1 ux p maxx (fun i => up _ (Prog.mem_each.1 hux i)) hmaxx.1
  dsimp only
  rw [er, ea, et, ex]
  refine ⟨?_, ?_, ?_, ?_, fun _ => rb, fun _ => rb, ⟨0, by simp [hA]⟩, ⟨0, by simp [hA]⟩⟩
  all_goals
    obtain ⟨g, hg, hG, g1, g2⟩ := FACTOR_val M
    have gp : (0 : ℝ) < g := by linarith
    have hu := u_nonneg
    have η0 := etaMin_nonneg
    have η1 := eta_tiny
    have fq : q.IsFin := div_FACTOR_fin M f1
    have vq : q.val = M.rn (1 / g) := by
      rw [hq, div_rn_val M f1 (FACTOR_bounds M).1 fq, hG]; rfl
    have gi : 9 / 10 ≤ 1 / g ∧ 1 / g ≤ 1 := by
      constructor
      · rw [le_div_iff₀ gp]; linarith
      · rw [div_le_one gp]; exact g1
    have q1 : 8 / 10 ≤ q.val := by
      rw [vq]
      refine le_trans ?_ (rn_ge M (by positivity))
      have h := mul_le_mul_of_nonneg_left gi.1 (one_sub_u_nonneg)
      have k : (8 : ℝ) / 10 + 1 / 10 ^ 100 ≤ (1 - u) * (9 / 10) := by unfold u; norm_num
      linarith
    have q2 : q.val ≤ 2 := by
      rw [vq]
      refine (rn_le M (by positivity)).trans ?_
      have h := mul_le_mul_of_nonneg_left gi.2 (show (0 : ℝ) ≤ 1 + u by linarith)
      have k : (1 + u) * 1 + 1 / 10 ^ 100 ≤ 2 := by unfold u; norm_num
      linarith
    have q0 : 0 ≤ q.val := le_trans (by norm_num) q1
  · have z := lit_val M (x := 0) (by rw [abs_zero]; exact omegaMax_nonneg)
    rw [rn_zero] at z
    obtain ⟨c, hc, el'⟩ := exists_finite_of_isFin z.1
    have c0 : c = 0 := by have := z.2; rw [el'] at this; exact this
    obtain ⟨y, hy, ey⟩ := exists_finite_of_isFin fq
    rw [ey] at q1
    rw [el', ey]
    change c < y
    change 8 / 10 ≤ y at q1
    linarith
  · have z := lit_val M (x := 0) (by rw [abs_zero]; exact omegaMax_nonneg)
    rw [rn_zero] at z
    obtain ⟨c, hc, el'⟩ := exists_finite_of_isFin z.1
    have c0 : c = 0 := by have := z.2; rw [el'] at this; exact this
    obtain ⟨y, hy, ey⟩ := exists_finite_of_isFin fq
    rw [ey] at q1
    rw [el', ey]
    change c < y
    change 8 / 10 ≤ y at q1
    linarith
  · have m1 : 1 / 2 ≤ q.val * q.val := le_trans (by norm_num) (mul_le_mul q1 q1 (by norm_num) q0)
    have m2 : q.val * q.val ≤ 4 := le_trans (mul_le_mul q2 q2 q0 (by norm_num)) (by norm_num)
    have big : |q.val * q.val| ≤ 10 ^ 90 := by
      rw [abs_of_nonneg (mul_nonneg q0 q0)]; exact m2.trans (by norm_num)
    obtain ⟨fm, vm⟩ := mul_ok M fq fq big
    have P1 : 4 / 10 ≤ (M.mul_rn q q).val := by
      rw [vm]
      refine le_trans ?_ (rn_ge M (mul_nonneg q0 q0))
      have h := mul_le_mul_of_nonneg_left m1 (one_sub_u_nonneg)
      have k : (4 : ℝ) / 10 + 1 / 10 ^ 100 ≤ (1 - u) * (1 / 2) := by unfold u; norm_num
      linarith
    have fd := div_FACTOR_fin M fm
    have D : 3 / 10 ≤ (M.div_rn (M.mul_rn q q) (FACTOR M)).val := by
      rw [div_rn_val M (b := FACTOR M) fm (FACTOR_bounds M).1 fd, hG]
      change 3 / 10 ≤ M.rn ((M.mul_rn q q).val / g)
      have h0 : (4 : ℝ) / 11 ≤ (M.mul_rn q q).val / g := by
        rw [le_div_iff₀ gp]; linarith
      refine le_trans ?_ (rn_ge M (le_trans (by norm_num) h0))
      have h := mul_le_mul_of_nonneg_left h0 (one_sub_u_nonneg)
      have k : (3 : ℝ) / 10 + 1 / 10 ^ 100 ≤ (1 - u) * (4 / 11) := by unfold u; norm_num
      linarith
    have c30 := lit_val M (x := 1 / 10 ^ 30) (by
      rw [abs_of_nonneg (by positivity)]; exact le_trans (by norm_num) two_le_omegaMax)
    have c30' : (lit M (1 / 10 ^ 30)).val ≤ 3 / 10 := by
      rw [c30.2]
      refine (rn_le M (by positivity)).trans ?_
      have k : (1 + u) * (1 / 10 ^ 30) + 1 / 10 ^ 100 ≤ 3 / 10 := by unfold u; norm_num
      linarith
    obtain ⟨c, hc, el'⟩ := exists_finite_of_isFin c30.1
    obtain ⟨y, hy, ey⟩ := exists_finite_of_isFin fd
    have h := c30'.trans D
    rw [el', ey] at h ⊢
    exact h
  · have vp : p = FACTOR M := by
      rw [hp, hG, mul_rn_finite M f1 (show (Float64Val.finite g hg).IsFin from trivial)]
      change roundRNVal M.rn M.rn_mem (1 * g) = _
      rw [one_mul]
      exact roundRNVal_eq_self M hg
    rw [vp, hG]
    have gg : |g * g| ≤ 10 ^ 90 := by
      rw [abs_of_nonneg (mul_nonneg gp.le gp.le)]
      exact le_trans (mul_le_mul g2 g2 gp.le (by norm_num)) (by norm_num)
    obtain ⟨fm, vm⟩ := mul_ok M (a := .finite g hg) (b := .finite g hg) trivial trivial gg
    change (M.mul_rn (.finite g hg) (.finite g hg)).val = M.rn (g * g) at vm
    have P0 : 0 ≤ (M.mul_rn (.finite g hg) (.finite g hg)).val := by
      rw [vm]; exact rn_nonneg M (mul_nonneg gp.le gp.le)
    have P2 : (M.mul_rn (.finite g hg) (.finite g hg)).val ≤ 2 := by
      rw [vm]
      refine (rn_le M (mul_nonneg gp.le gp.le)).trans ?_
      have h := mul_le_mul_of_nonneg_left (mul_le_mul g2 g2 gp.le (by norm_num)) (show (0 : ℝ) ≤ 1 + u by linarith)
      have k : (1 + u) * (11 / 10 * (11 / 10)) + 1 / 10 ^ 100 ≤ 2 := by unfold u; norm_num
      linarith
    have Pg : |(M.mul_rn (.finite g hg) (.finite g hg)).val * g| ≤ 10 ^ 90 := by
      rw [abs_of_nonneg (mul_nonneg P0 gp.le)]
      exact le_trans (mul_le_mul P2 g2 gp.le (by norm_num)) (by norm_num)
    obtain ⟨fw, vw⟩ := mul_ok M (b := .finite g hg) fm trivial Pg
    change (M.mul_rn (M.mul_rn (.finite g hg) (.finite g hg)) (.finite g hg)).val
      = M.rn ((M.mul_rn (.finite g hg) (.finite g hg)).val * g) at vw
    have W : (M.mul_rn (M.mul_rn (.finite g hg) (.finite g hg)) (.finite g hg)).val ≤ 3 := by
      rw [vw]
      refine (rn_le M (mul_nonneg P0 gp.le)).trans ?_
      have h := mul_le_mul_of_nonneg_left (mul_le_mul P2 g2 gp.le (by norm_num)) (show (0 : ℝ) ≤ 1 + u by linarith)
      have k : (1 + u) * (2 * (11 / 10)) + 1 / 10 ^ 100 ≤ 3 := by unfold u; norm_num
      linarith
    have c60 := lit_val M (x := 10 ^ 60) (big_fin (by
      rw [abs_of_nonneg (by positivity)]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)))
    have c60' : 3 ≤ (lit M (10 ^ 60)).val := by
      rw [c60.2]
      refine le_trans ?_ (rn_ge M (by positivity))
      have k : (3 : ℝ) + 1 / 10 ^ 100 ≤ (1 - u) * 10 ^ 60 := by unfold u; norm_num
      linarith
    obtain ⟨c, hc, el'⟩ := exists_finite_of_isFin c60.1
    obtain ⟨y, hy, ey⟩ := exists_finite_of_isFin fw
    have h := W.trans c60'
    rw [el', ey] at h ⊢
    exact h

end defect.ranges

#print axioms defect.ranges.smallest_accumulated_radius.contract
#print axioms defect.ranges.factor_sizes.contract
#print axioms defect.ranges.factor_sizes.exists_result
