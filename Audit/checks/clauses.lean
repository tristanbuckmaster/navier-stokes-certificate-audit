import Audit.Common.Prog
import Audit.Common.Float
import Audit.Common.Assumptions
import Audit.Common.Library
import Audit.weights.tail
import Audit.checks.ClausesCertificate
import NSOrbit.Proofs.Rnd433Main

/-!
# `checks/clauses.py`

Page: `clauses.md`. In Lean: `double_above`; of `first_radial_row` the step of lines 527-534; `upper_double`;
`beyond_square`; of `weights_run` the product of line 427; of `table_gaps` the five gaps of lines 455-472. The other
functions of the file are not part of this step. `certificate` is at the end.

Supporting theorems. RND-433 is used for `first_radial_row`. RND-308, named for `double_above`, is about `arb_to_ball`
(`orbit/tables.py`), not about this function, and is not used.
-/

open NSOrbit NSOrbit.KitFloat Common
open scoped Classical

namespace checks.clauses

/-! ### `double_above` -/

/-- `math.nextafter(d, inf)` of a finite `d`: the next double above, `+∞` if there is none. -/
def next_up (d : Float64Val) : Prog Float64Val :=
  Prog.any fun e => (e.IsFin ∧ d.val < e.val ∧ ∀ f : ℝ, IsFloat64 f → d.val < f → e.val ≤ f) ∨
    (e = .posInf ∧ ∀ f : ℝ, IsFloat64 f → ¬ d.val < f)

/-- `double_above`, lines 55-62, for a fraction `x`. `float` is Python's conversion of a fraction to a double; how it
rounds is an assumption of the contracts. `LARGEST` is `omegaMax`. -/
noncomputable def double_above (float : ℚ → Prog Float64Val) (x : ℚ) : Prog Float64Val :=
  if omegaMax < (x : ℝ) then pure .posInf
  else if (x : ℝ) < -omegaMax then pure (.finite (-omegaMax) isFloat64_neg_omegaMax)
  else do
    let d ← float x
    -- `Fraction(d)` stops on a `d` that is not finite
    Prog.require d.IsFin
    if (x : ℝ) ≤ d.val then pure d else next_up d

/-- The page's assumption on `float` (`Assumptions.md`, section 8, L10): for `|x| ≤ Ω`, `float` gives a finite double with
no double strictly between it and `x`. -/
def Neighbour (float : ℚ → Prog Float64Val) (x : ℚ) : Prop :=
  |(x : ℝ)| ≤ omegaMax → ∀ d ∈ float x, d.IsFin ∧
    ∀ f : ℝ, IsFloat64 f → ¬ (min d.val x < f ∧ f < max d.val x)

theorem next_up.exists_result {d : Float64Val} (hd : d.IsFin) : ∃ e, e ∈ next_up d := by
  by_cases h : d.val < omegaMax
  swap
  · exact ⟨.posInf, Or.inr ⟨rfl, fun f hf hlt => h (lt_of_lt_of_le hlt (le_trans (le_abs_self _) hf.2))⟩⟩
  obtain ⟨M⟩ : Nonempty ArithModel := arith_exists
  -- doubles are whole multiples of `η`, so the least double above `d` is `d + η` rounded upwards
  have multiple : ∀ f : ℝ, IsFloat64Unbounded f → ∃ n : ℤ, f = n * (2 : ℝ) ^ (-1074 : ℤ) := by
    rintro f ⟨m, e, -, he, rfl⟩
    obtain ⟨k, hk⟩ := Int.le.dest he
    refine ⟨m * 2 ^ k, ?_⟩
    rw [← hk, zpow_add₀ (two_ne_zero' ℝ), zpow_natCast]
    push_cast; ring
  have gap : ∀ f : ℝ, IsFloat64 f → d.val < f → d.val + (2 : ℝ) ^ (-1074 : ℤ) ≤ f := by
    intro f hf hlt
    obtain ⟨a, ha⟩ := multiple d.val (isFloat64Unbounded_val hd)
    obtain ⟨b, hb⟩ := multiple f hf.1
    have hη : (0 : ℝ) < (2 : ℝ) ^ (-1074 : ℤ) := zpow_pos two_pos _
    rw [ha, hb] at hlt ⊢
    have ab : a < b := by exact_mod_cast lt_of_mul_lt_mul_right hlt hη.le
    have : (a : ℝ) + 1 ≤ b := by exact_mod_cast ab
    calc (a : ℝ) * (2 : ℝ) ^ (-1074 : ℤ) + (2 : ℝ) ^ (-1074 : ℤ) = ((a : ℝ) + 1) * (2 : ℝ) ^ (-1074 : ℤ) := by ring
      _ ≤ b * (2 : ℝ) ^ (-1074 : ℤ) := mul_le_mul_of_nonneg_right this hη.le
  have hη : (0 : ℝ) < (2 : ℝ) ^ (-1074 : ℤ) := zpow_pos two_pos _
  have low : d.val < M.ru (d.val + (2 : ℝ) ^ (-1074 : ℤ)) :=
    lt_of_lt_of_le (lt_add_of_pos_right _ hη) (M.ru_ge _)
  have top : M.ru (d.val + (2 : ℝ) ^ (-1074 : ℤ)) ≤ omegaMax :=
    ru_le_of_le M isFloat64Unbounded_omegaMax (gap _ isFloat64_omegaMax h)
  have fin : IsFloat64 (M.ru (d.val + (2 : ℝ) ^ (-1074 : ℤ))) :=
    ⟨M.ru_mem _, abs_le.2 ⟨le_trans (neg_le_of_abs_le (isFloat64_val hd).2) low.le, top⟩⟩
  exact ⟨.finite _ fin, Or.inl ⟨trivial, low, fun f hf hlt => ru_le_of_le M hf.1 (gap f hf hlt)⟩⟩

theorem double_above.exists_result (float : ℚ → Prog Float64Val) (x : ℚ) (near : Neighbour float x)
    (some_value : ∃ d, d ∈ float x) : ∃ r, r ∈ double_above float x := by
  unfold double_above
  split_ifs with h1 h2
  · exact Prog.exists_pure _
  · exact Prog.exists_pure _
  · refine Prog.exists_bind some_value fun d hd => ?_
    have fd := (near (abs_le.2 ⟨not_lt.1 h2, not_lt.1 h1⟩) d hd).1
    refine Prog.exists_bind (Prog.exists_require fd) fun _ _ => ?_
    split_ifs
    · exact Prog.exists_pure _
    · exact next_up.exists_result fd

/-- `double_above`: the result is a double or `+∞`, never not-a-number or `−∞`; conclusion 1 (`d = +∞` exactly if
`x > Ω`), for every `float`; and `d ≥ x` under the assumption `Neighbour`. -/
theorem double_above.contract (float : ℚ → Prog Float64Val) (x : ℚ) (r : Float64Val)
    (out : r ∈ double_above float x) :
    (r.IsFin ∨ r = .posInf) ∧ (r = .posInf ↔ omegaMax < (x : ℝ)) ∧
    (Neighbour float x → r.IsFin → (x : ℝ) ≤ r.val) := by
  unfold double_above at out
  split_ifs at out with h1 h2
  · obtain rfl := Prog.mem_pure.1 out
    exact ⟨Or.inr rfl, ⟨fun _ => h1, fun _ => rfl⟩, fun _ h => h.elim⟩
  · obtain rfl := Prog.mem_pure.1 out
    exact ⟨Or.inl trivial, ⟨fun h => by simp at h, fun h => absurd h h1⟩, fun _ _ => h2.le⟩
  · obtain ⟨d, hd, out⟩ := Prog.mem_bind.1 out
    obtain ⟨_, fd, out⟩ := Prog.mem_bind.1 out
    rw [Prog.mem_require] at fd
    have hx : |(x : ℝ)| ≤ omegaMax := abs_le.2 ⟨not_lt.1 h2, not_lt.1 h1⟩
    have finite : ∀ e : Float64Val, e.IsFin → e ≠ .posInf := fun e he h => by subst h; exact he.elim
    split_ifs at out with h3
    · obtain rfl := Prog.mem_pure.1 out
      exact ⟨Or.inl fd, ⟨fun h => absurd h (finite _ fd), fun h => absurd h h1⟩, fun _ _ => h3⟩
    · rcases out with ⟨fr, gt, -⟩ | ⟨rfl, top⟩
      · refine ⟨Or.inl fr, ⟨fun h => absurd h (finite _ fr), fun h => absurd h h1⟩, fun near _ => ?_⟩
        by_contra c
        exact (near hx d hd).2 r.val (isFloat64_val fr)
          ⟨lt_of_le_of_lt (min_le_left _ _) gt, lt_of_lt_of_le (not_le.1 c) (le_max_right _ _)⟩
      · exact absurd (lt_of_lt_of_le (not_le.1 h3) (not_lt.1 h1)) (top _ isFloat64_omegaMax)

/-- Conclusion 2: if `float` rounds to nearest, a finite result is the least double that is not below `x` (and for
`x > Ω` the result is `+∞`, by `double_above.contract`). -/
theorem double_above.nearest (M : ArithModel) (float : ℚ → Prog Float64Val) (x : ℚ)
    (nearest : ∀ d ∈ float x, d = lit M x) (r : Float64Val) (out : r ∈ double_above float x) (fr : r.IsFin) :
    ∀ f : ℝ, IsFloat64 f → (x : ℝ) ≤ f → r.val ≤ f := by
  intro f hf hxf
  unfold double_above at out
  split_ifs at out with h1 h2
  · obtain rfl := Prog.mem_pure.1 out
    exact fr.elim
  · obtain rfl := Prog.mem_pure.1 out
    exact (abs_le.1 hf.2).1
  · obtain ⟨d, hd, out⟩ := Prog.mem_bind.1 out
    have hx : |(x : ℝ)| ≤ omegaMax := abs_le.2 ⟨not_lt.1 h2, not_lt.1 h1⟩
    obtain ⟨_, _, out⟩ := Prog.mem_bind.1 out
    obtain rfl := nearest d hd
    obtain ⟨-, dv⟩ := lit_val M hx
    split_ifs at out with h3
    · obtain rfl := Prog.mem_pure.1 out
      rw [dv]
      exact rn_le_of_le M hf.1 hxf
    · rcases out with ⟨-, -, least⟩ | ⟨rfl, -⟩
      · exact least f hf (lt_of_lt_of_le (not_le.1 h3) hxf)
      · exact fr.elim

/-- The assumption of `double_above.contract` can hold: `float` that rounds to nearest. -/
theorem neighbour_nearest (M : ArithModel) (x : ℚ) : Neighbour (fun y => pure (lit M y)) x := by
  intro hx d hd
  obtain rfl := Prog.mem_pure.1 hd
  obtain ⟨fd, dv⟩ := lit_val M hx
  refine ⟨fd, fun f hf ⟨h1, h2⟩ => ?_⟩
  rw [dv] at h1 h2
  rcases le_total (x : ℝ) f with h | h
  · have := rn_le_of_le M hf.1 h
    exact absurd h2 (not_lt.2 (max_le this h))
  · have := le_rn_of_le M hf.1 h
    exact absurd h1 (not_lt.2 (le_min this h))

/-! ### `first_radial_row`, lines 527-534 -/

/-- `FACTOR`, line 408: the double of `1011 / 1000`. -/
noncomputable def FACTOR (M : ArithModel) : Float64Val := lit M (1011 / 1000)

/-- Lines 527-534 of `first_radial_row`: from `t_1 = t_grid[1]` and the unscaled first row `g` (copied as 64-bit
numbers) the two truth values: the factor covers `1/(1−t_1)²`, and the first row is normal (every entry finite, every
nonzero one of size `≥ 2⁻¹⁰⁰⁰`). Both comparisons are exact. -/
noncomputable def first_radial_row {n : ℕ} (M : ArithModel) (t1 : Float64Val) (g : Fin n → Float64Val) :
    Prog (Bool × Bool) := do
  Prog.require (t1.IsFin ∧ t1.val ≠ 1)
  pure (decide (1 / (1 - t1.val) ^ 2 ≤ (FACTOR M).val * (1 - 1 / 2 ^ 53)),
    decide (∀ j, (g j).IsFin ∧ ((g j).val ≠ 0 → (2 : ℝ) ^ (-1000 : ℤ) ≤ |(g j).val|)))

theorem first_radial_row.exists_result {n : ℕ} (M : ArithModel) (t1 : Float64Val) (g : Fin n → Float64Val)
    (ht : t1.IsFin) (h1 : t1.val ≠ 1) : ∃ r, r ∈ first_radial_row M t1 g :=
  Prog.exists_bind (Prog.exists_require ⟨ht, h1⟩) fun _ _ => Prog.exists_pure _

/-- If both truth values are true, then `RN(F g_j) ≥ (1−u) F g_j ≥ g_j/(1−t_1)²` for every entry, and the stored
product, if finite, is at least `g_j/(1−t_1)²`. The assumptions `0 ≤ t_1 ≤ 1` and `g ≥ 0` are the page's
(`clauses.md`, `first_radial_row`, Assumes; tests `weights/tail.py:82` and `92-94`). -/
theorem first_radial_row.contract {n : ℕ} (M : ArithModel) (t1 : Float64Val) (g : Fin n → Float64Val)
    (t_range : 0 ≤ t1.val ∧ t1.val ≤ 1) (g_nonneg : ∀ j, 0 ≤ (g j).val)
    (out : (true, true) ∈ first_radial_row M t1 g) :
    t1.val < 1 ∧ ∀ j,
      (g j).val / (1 - t1.val) ^ 2 ≤ (1 - u) * ((FACTOR M).val * (g j).val) ∧
      (1 - u) * ((FACTOR M).val * (g j).val) ≤ M.rn ((FACTOR M).val * (g j).val) ∧
      ((M.mul_rn (FACTOR M) (g j)).IsFin →
        (g j).val / (1 - t1.val) ^ 2 ≤ (M.mul_rn (FACTOR M) (g j)).val) := by
  obtain ⟨_, t, out⟩ := Prog.mem_bind.1 out
  rw [Prog.mem_require] at t
  obtain ⟨ht, hne⟩ := t
  have e := Prog.mem_pure.1 out
  simp only [Prod.mk.injEq] at e
  have cover : 1 / (1 - t1.val) ^ 2 ≤ (FACTOR M).val * (1 - 1 / 2 ^ 53) := of_decide_eq_true e.1.symm
  have normal : ∀ j, (g j).IsFin ∧ ((g j).val ≠ 0 → (2 : ℝ) ^ (-1000 : ℤ) ≤ |(g j).val|) :=
    of_decide_eq_true e.2.symm
  have lt1 : t1.val < 1 := lt_of_le_of_ne t_range.2 hne
  have hu : (1 : ℝ) / 2 ^ 53 = u := by unfold u; norm_num
  rw [hu] at cover
  have row : ∀ j, (g j).IsFin ∧ 0 ≤ (g j).val ∧ ((g j).val = 0 ∨ (2 : ℝ) ^ (-1000 : ℤ) ≤ (g j).val) := by
    intro j
    refine ⟨(normal j).1, g_nonneg j, or_iff_not_imp_left.2 fun h => ?_⟩
    exact abs_of_nonneg (g_nonneg j) ▸ (normal j).2 h
  have F1 : 1 ≤ (FACTOR M).val := by
    have hv : (FACTOR M).val = M.rn (1011 / 1000) := (lit_val M (by
      rw [abs_of_nonneg (by norm_num)]
      exact le_trans (by norm_num) two_le_omegaMax)).2
    have hn : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1011 / 1000 :=
      (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-1022 : ℤ) ≤ 0)).trans (by norm_num)
    rw [hv]
    exact le_trans (by unfold u; norm_num) (rn_ge_of_normal M hn)
  refine ⟨lt1, fun j => ?_⟩
  have hsq : 0 < (1 - t1.val) ^ 2 := pow_pos (by linarith) 2
  have step : (g j).val / (1 - t1.val) ^ 2 ≤ (1 - u) * ((FACTOR M).val * (g j).val) := by
    have := mul_le_mul_of_nonneg_right cover (g_nonneg j)
    rw [div_eq_mul_one_div, mul_comm]
    exact this.trans (le_of_eq (by ring))
  refine ⟨step, ?_, fun fin => ?_⟩
  · rcases (row j).2.2 with h | h
    · rw [h, mul_zero, mul_zero, rn_zero]
    · refine rn_ge_of_normal M (le_trans ?_ (le_mul_of_one_le_left (g_nonneg j) F1))
      exact (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-1022 : ℤ) ≤ -1000)).trans h
  · have old := (NSOrbit.rnd_433 M 1 (fun _ => g j) t1 ht t_range.1 lt1 (fun _ => row j)
      cover (fun _ => fin)).2 0
    have c2 := mul_le_mul_of_nonneg_right cover (g_nonneg j)
    rw [div_eq_mul_one_div, mul_comm]
    exact c2.trans old.2

/-- The assumptions of `first_radial_row.contract` can hold: `t_1 = 0` and the row `(1)`. -/
example (M : ArithModel) : ∃ (t1 : Float64Val) (g : Fin 1 → Float64Val), (0 ≤ t1.val ∧ t1.val ≤ 1) ∧
    (∀ j, 0 ≤ (g j).val) ∧ (true, true) ∈ first_radial_row M t1 g := by
  have v1 : float64One.val = 1 := rfl
  have F1 : 1 + 1 / 1000 ≤ (FACTOR M).val := by
    have hv : (FACTOR M).val = M.rn (1011 / 1000) := (lit_val M (by
      rw [abs_of_nonneg (by norm_num)]
      exact le_trans (by norm_num) two_le_omegaMax)).2
    have hn : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1011 / 1000 :=
      (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-1022 : ℤ) ≤ 0)).trans (by norm_num)
    rw [hv]
    exact le_trans (by unfold u; norm_num) (rn_ge_of_normal M hn)
  refine ⟨float64Zero, fun _ => float64One, by rw [val_float64Zero]; norm_num, fun _ => by rw [v1]; norm_num, ?_⟩
  refine Prog.mem_bind.2 ⟨(), ⟨isFin_float64Zero, by rw [val_float64Zero]; norm_num⟩, Prog.mem_pure.2 ?_⟩
  have c : 1 / (1 - float64Zero.val) ^ 2 ≤ (FACTOR M).val * (1 - 1 / 2 ^ 53) := by
    rw [val_float64Zero]
    have k : (1 : ℝ) ≤ (1 + 1 / 1000) * (1 - 1 / 2 ^ 53) := by norm_num
    have := mul_le_mul_of_nonneg_right F1 (show (0 : ℝ) ≤ 1 - 1 / 2 ^ 53 by norm_num)
    simpa using k.trans this
  have nz : ∀ _ : Fin 1, float64One.IsFin ∧ (float64One.val ≠ 0 → (2 : ℝ) ^ (-1000 : ℤ) ≤ |float64One.val|) :=
    fun _ => ⟨trivial, fun _ => by
      rw [v1, abs_one]
      exact (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-1000 : ℤ) ≤ 0)).trans (by norm_num)⟩
  rw [decide_eq_true c, decide_eq_true nz]

/-! ### `upper_double`, lines 582-584 -/

/-- `upper_double(b)`. `v` is `none` if `b` is not finite, else the upper end of the ball, `man 2^exp`, rounded upwards
to 200 bits (`up`, lines 42-44). -/
noncomputable def upper_double (float : ℚ → Prog Float64Val) (v : Option (ℤ × ℤ)) : Prog Float64Val :=
  match v with
  | none => pure .posInf
  | some e => double_above float ((e.1 : ℚ) * 2 ^ e.2)

/-- **`upper_double`** (page). The result is a double or `+∞`. It is `+∞` if `b` is not finite or the upper end is
larger than the largest double. Under the assumption `Neighbour` on `float`, a finite result bounds every number of the
ball `b` (the upper end that is read is not below the ball). -/
theorem upper_double.contract (float : ℚ → Prog Float64Val) (v : Option (ℤ × ℤ)) (r : Float64Val)
    (out : r ∈ upper_double float v) :
    (r.IsFin ∨ r = .posInf) ∧ (v = none → r = .posInf) ∧
    ∀ man exp : ℤ, v = some (man, exp) →
      (r = .posInf ↔ omegaMax < (((man : ℚ) * 2 ^ exp : ℚ) : ℝ)) ∧
      (Neighbour float ((man : ℚ) * 2 ^ exp) → r.IsFin →
        (((man : ℚ) * 2 ^ exp : ℚ) : ℝ) ≤ r.val ∧
        ∀ b : Arb, b.mid + b.rad ≤ (((man : ℚ) * 2 ^ exp : ℚ) : ℝ) → ∀ x, b.Contains x → x ≤ r.val) := by
  cases v with
  | none =>
    obtain rfl := Prog.mem_pure.1 out
    exact ⟨Or.inr rfl, fun _ => rfl, fun _ _ h => by simp at h⟩
  | some e =>
    obtain ⟨c1, c2, c3⟩ := double_above.contract float _ r out
    refine ⟨c1, fun h => by simp at h, fun man exp h => ?_⟩
    obtain rfl := Option.some.inj h
    exact ⟨c2, fun near fr => ⟨c3 near fr, fun b hb x hx =>
      le_trans hx.le_upper (le_trans hb (c3 near fr))⟩⟩

theorem upper_double.exists_result (float : ℚ → Prog Float64Val) (v : Option (ℤ × ℤ))
    (h : ∀ man exp : ℤ, v = some (man, exp) → Neighbour float ((man : ℚ) * 2 ^ exp) ∧
      ∃ d, d ∈ float ((man : ℚ) * 2 ^ exp)) : ∃ r, r ∈ upper_double float v := by
  cases v with
  | none => exact Prog.exists_pure _
  | some e =>
    obtain ⟨near, some_value⟩ := h e.1 e.2 rfl
    exact double_above.exists_result float _ near some_value

/-! ### `beyond_square`, lines 587-596 -/

/-- `np.nan_to_num(a, nan=nan, posinf=inf)`; `-∞` becomes the most negative double. -/
noncomputable def nan_to_num (fill a : Float64Val) : Float64Val :=
  match a with
  | .nan => fill
  | .negInf => .finite (-omegaMax) isFloat64_neg_omegaMax
  | x => x

/-- Line 589: `r_up` of ring `i` of `N`, infinite on the last ring. -/
noncomputable def r_up (M : ArithModel) {N : ℕ} (t : Fin (N + 1) → Float64Val) (L0 : Float64Val) (i : Fin N) :
    Float64Val :=
  if (i : ℕ) + 1 = N then .posInf
  else M.div_rn (M.mul_rn L0 (t i.succ)) (M.sub_rn float64One (t i.succ))

/-- `beyond_square`, lines 587-596: is the mesh cell `(i, j)` marked? -/
noncomputable def beyond_square (M : ArithModel) {N K : ℕ} (t : Fin (N + 1) → Float64Val)
    (x : Fin (K + 1) → Float64Val) (L0 H0 : Float64Val) (i : Fin N) (j : Fin K) : Prop :=
  let factor := M.add_rn float64One (lit M (1 / 10 ^ 12))
  let rho := M.mul_rn (r_up M t L0 i) (M.sqrt_rn (M.sub_rn float64One (M.mul_rn (x j.castSucc) (x j.castSucc))))
  let rho_up := M.mul_rn (nan_to_num .posInf rho) factor
  let z_up := M.mul_rn (nan_to_num float64Zero (M.mul_rn (r_up M t L0 i) (x j.succ))) factor
  H0.le rho_up ∨ H0.le z_up

/-- A grid `0 = t_0 < t_1 < … < t_N = 1` of doubles (test `weights/tail.py:82`). -/
structure Grid {N : ℕ} (t : Fin (N + 1) → Float64Val) : Prop where
  fin : ∀ i, (t i).IsFin
  first : (t 0).val = 0
  last : (t (Fin.last N)).val = 1
  incr : StrictMono fun i => (t i).val

private lemma mul_posInf (M : ArithModel) {a : Float64Val} (af : a.IsFin) (a0 : 0 < a.val) :
    M.mul_rn .posInf a = .posInf := by
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin af
  rw [M.mul_rn_eq]
  change (if y = 0 then Float64Val.nan else if 0 < y then .posInf else .negInf) = .posInf
  have a0' : 0 < y := a0
  rw [if_neg a0'.ne', if_pos a0']

private lemma le_posInf {a : Float64Val} (af : a.IsFin) : a.le .posInf := by
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin af
  exact trivial

/-- A double that is at most the exact product is at most the rounded product, also if that is `+∞`. -/
private lemma le_mul_rn (M : ArithModel) {a b h : Float64Val} (af : a.IsFin) (bf : b.IsFin) (hf : h.IsFin)
    (h1 : 1 ≤ h.val) (le : h.val ≤ a.val * b.val) : h.le (M.mul_rn a b) := by
  rw [mul_rn_finite M af bf]
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin hf
  change y ≤ a.val * b.val at le
  change 1 ≤ y at h1
  have r : y ≤ M.rn (a.val * b.val) := le_rn_of_le M hy.1 le
  unfold roundRNVal
  split_ifs with c1 c2
  · exact r
  · exact trivial
  · exact absurd (le_trans (le_trans h1 le) (not_lt.1 c2)) (by norm_num)

/-- **`beyond_square`** (page). Each mesh cell that contains a point with `ρ ≥ H0` or `z ≥ H0` is marked, and all cells
of the last ring are marked. `ρ = R √(1-x²)`, `z = R x`, `R = L0 t/(1-t)`. `H0 ≥ 1`, as the page asks
(the value is 40960): for a tiny `H0` the products could underflow. -/
theorem beyond_square.contract (M : ArithModel) {N K : ℕ} {t : Fin (N + 1) → Float64Val}
    {x : Fin (K + 1) → Float64Val} {L0 H0 : Float64Val} (gt : Grid t) (gx : Grid x)
    (close : ∀ j, (x j).val < 1 → (x j).val ≤ 1 - 1 / 10 ^ 4)
    (Lf : L0.IsFin) (L0pos : 0 < L0.val) (Hf : H0.IsFin) (H1 : 1 ≤ H0.val) :
    (∀ (i : Fin N) (j : Fin K), ∀ T X : ℝ, (t i.castSucc).val ≤ T → T ≤ (t i.succ).val → T < 1 →
      (x j.castSucc).val ≤ X → X ≤ (x j.succ).val →
      (H0.val ≤ L0.val * T / (1 - T) * Real.sqrt (1 - X ^ 2) ∨ H0.val ≤ L0.val * T / (1 - T) * X) →
      beyond_square M t x L0 H0 i j) ∧
    (∀ (i : Fin N) (j : Fin K), (i : ℕ) + 1 = N → beyond_square M t x L0 H0 i j) := by
  have u0 := u_nonneg
  have ue : u = 1 / 9007199254740992 := by unfold u; norm_num
  have one : float64One.val = 1 := val_float64One
  have big : ∀ z : ℝ, |z| ≤ 10 → |z| ≤ omegaMax := fun z h =>
    le_trans h (le_trans (by norm_num) (le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10)
      (by norm_num : 1 ≤ 100)) ten_pow_100_le_omegaMax))
  have finr : ∀ z : ℝ, |z| ≤ 10 →
      (roundRNVal M.rn M.rn_mem z).IsFin ∧ (roundRNVal M.rn M.rn_mem z).val = M.rn z := by
    intro z h
    have f : (roundRNVal M.rn M.rn_mem z).IsFin := (roundRNVal_isFin_iff M).2 (abs_rn_le_omegaMax M (big z h))
    exact ⟨f, roundRNVal_val M f⟩
  have rel : ∀ z : ℝ, (1 : ℝ) / 10 ^ 30 ≤ z → (1 - u) * z ≤ M.rn z ∧ M.rn z ≤ (1 + u) * z := by
    intro z h
    have h' : (2 : ℝ) ^ (-1022 : ℤ) ≤ z := by
      refine le_trans ?_ h
      have a : (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 : ℝ) ^ (-100 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
      exact le_trans a (by norm_num)
    have e := abs_le.1 (rn_rel_err_pos M h')
    constructor <;> linarith [e.1, e.2]
  -- the factor `1 + 1e-12`
  obtain ⟨cf, cv⟩ := lit_val M (x := 1 / 10 ^ 12) (by
    exact big _ (by rw [abs_of_nonneg (by positivity)]; norm_num))
  have c_lo := (rel (1 / 10 ^ 12) (by norm_num)).1
  have c_hi := (rel (1 / 10 ^ 12) (by norm_num)).2
  set factor := M.add_rn float64One (lit M (1 / 10 ^ 12)) with hfac
  have fac : factor.IsFin ∧ 1 + 9000 * u ≤ factor.val ∧ factor.val ≤ 2 := by
    have s : |float64One.val + (lit M (1 / 10 ^ 12)).val| ≤ 10 := by
      rw [one, cv, abs_of_nonneg (by have := rn_nonneg M (show (0 : ℝ) ≤ 1 / 10 ^ 12 by positivity); linarith)]
      rw [ue] at c_hi
      linarith
    have e : factor = roundRNVal M.rn M.rn_mem (float64One.val + (lit M (1 / 10 ^ 12)).val) := by
      rw [hfac, add_rn_finite M isFin_float64One cf]
    obtain ⟨f, v⟩ := finr _ s
    rw [e]
    refine ⟨f, ?_, ?_⟩
    · rw [v, one, cv]
      have h1 : (1 : ℝ) + M.rn (1 / 10 ^ 12) ≥ 1 := by
        have := rn_nonneg M (show (0 : ℝ) ≤ 1 / 10 ^ 12 by positivity)
        linarith
      have h2 := (rel (1 + M.rn (1 / 10 ^ 12)) (le_trans (by norm_num) h1)).1
      refine le_trans ?_ h2
      have h3 : 1 + (1 - u) * (1 / 10 ^ 12) ≤ 1 + M.rn (1 / 10 ^ 12) := by linarith
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 (by rw [ue]; norm_num))
      rw [ue]; norm_num
    · rw [v, one, cv]
      refine le_trans (rn_le_of_le M (isFloat64Unbounded_zpow (e := 1) (by norm_num)) ?_) (by norm_num)
      rw [ue] at c_hi
      norm_num
      linarith
  obtain ⟨ff, flo, fhi⟩ := fac
  have f0 : 0 < factor.val := by
    have : (0 : ℝ) ≤ 9000 * u := by linarith
    linarith
  -- the x cells
  have xpos : ∀ j : Fin K, 0 ≤ (x j.castSucc).val ∧ (x j.castSucc).val ≤ 1 - 1 / 10 ^ 4 ∧
      0 < (x j.succ).val ∧ (x j.succ).val ≤ 1 := by
    intro j
    have a : (x 0).val ≤ (x j.castSucc).val := gx.incr.monotone (Fin.zero_le _)
    have b : (x j.castSucc).val < (x j.succ).val := gx.incr Fin.castSucc_lt_succ
    have c : (x j.succ).val ≤ (x (Fin.last K)).val := gx.incr.monotone (Fin.le_last _)
    rw [gx.first] at a
    rw [gx.last] at c
    exact ⟨a, close _ (lt_of_lt_of_le b c), lt_of_le_of_lt a b, c⟩
  -- the root
  have root : ∀ j : Fin K,
      let r := M.sqrt_rn (M.sub_rn float64One (M.mul_rn (x j.castSucc) (x j.castSucc)))
      r.IsFin ∧ (1 - 5003 * u) * Real.sqrt (1 - (x j.castSucc).val ^ 2) ≤ r.val ∧ 1 / 100 ≤ r.val ∧
        r.val ≤ 2 := by
    intro j r
    obtain ⟨a0, a1, -, -⟩ := xpos j
    set a := (x j.castSucc).val with ha
    have a2 : a ^ 2 ≤ (1 - 1 / 10 ^ 4) ^ 2 := pow_le_pow_left₀ a0 a1 2
    have y : 19999 / 100000000 ≤ 1 - a ^ 2 := by
      have : ((1 : ℝ) - 1 / 10 ^ 4) ^ 2 ≤ 1 - 19999 / 100000000 := by norm_num
      linarith
    have a21 : a ^ 2 ≤ 1 := by linarith
    have xx : |a * a| ≤ 10 := by rw [← sq, abs_of_nonneg (sq_nonneg a)]; linarith
    obtain ⟨mf, mv⟩ := finr _ xx
    have em : M.mul_rn (x j.castSucc) (x j.castSucc) = roundRNVal M.rn M.rn_mem (a * a) :=
      mul_rn_finite M (gx.fin _) (gx.fin _)
    rw [← em] at mf mv
    rw [← sq] at mv
    set m := M.mul_rn (x j.castSucc) (x j.castSucc) with hm
    have me : m.val - a ^ 2 ≤ u * a ^ 2 + etaMin := by
      rw [mv]
      have h := (abs_le.1 (abs_rn_sub_le M (a ^ 2))).2
      rw [abs_of_nonneg (sq_nonneg a)] at h
      have := etaMin_pos
      linarith
    have m0 : 0 ≤ m.val := by rw [mv]; exact rn_nonneg M (sq_nonneg a)
    have eta : etaMin ≤ u / 100000 := by
      have e : u = (2 : ℝ) ^ (-53 : ℤ) := by unfold u; norm_num
      have h : etaMin ≤ (2 : ℝ) ^ (-80 : ℤ) := by
        unfold etaMin; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
      rw [e]
      exact le_trans h (by norm_num)
    have ua : u * a ^ 2 ≤ u * (1 - 19999 / 100000000) := mul_le_mul_of_nonneg_left (by linarith only [y]) u0
    have ylow : (1 - 5001 * u) * (1 - a ^ 2) ≤ 1 - m.val := by
      have h := mul_le_mul_of_nonneg_left y (show 0 ≤ 5001 * u by linarith)
      linarith
    have k1 : (0 : ℝ) ≤ 1 - 5001 * u := by rw [ue]; norm_num
    have d0 : 1 / 10000 ≤ 1 - m.val := by
      refine le_trans ?_ ylow
      refine le_trans ?_ (mul_le_mul_of_nonneg_left y k1)
      rw [ue]; norm_num
    have d1 : |float64One.val - m.val| ≤ 10 := by
      rw [one, abs_le]; constructor <;> linarith
    obtain ⟨wf, wv⟩ := finr _ d1
    have ew : M.sub_rn float64One m = roundRNVal M.rn M.rn_mem (float64One.val - m.val) :=
      sub_rn_finite M isFin_float64One mf
    rw [← ew] at wf wv
    rw [one] at wv
    set w := M.sub_rn float64One m with hw
    have wlo : (1 - u) * (1 - m.val) ≤ w.val := by
      rw [wv]; exact (rel _ (le_trans (by norm_num) d0)).1
    have whi : w.val ≤ 1 := by
      rw [wv]; exact rn_le_of_le M isFloat64Unbounded_one (by linarith)
    have w0 : 0 ≤ w.val := le_trans (mul_nonneg (by rw [ue]; norm_num) (by linarith)) wlo
    have wq : (1 - 5002 * u) ^ 2 * (1 - a ^ 2) ≤ w.val := by
      have h1 := mul_le_mul_of_nonneg_left ylow (show 0 ≤ 1 - u by rw [ue]; norm_num)
      refine le_trans ?_ (le_trans h1 wlo)
      have k : (1 - 5002 * u) ^ 2 ≤ (1 - u) * (1 - 5001 * u) := by rw [ue]; norm_num
      have := mul_le_mul_of_nonneg_right k (show 0 ≤ 1 - a ^ 2 by linarith)
      linarith
    have k2 : (0 : ℝ) ≤ 1 - 5002 * u := by rw [ue]; norm_num
    have sq_lo : (1 - 5002 * u) * Real.sqrt (1 - a ^ 2) ≤ Real.sqrt w.val := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      exact wq
    have sy : 14 / 1000 ≤ Real.sqrt (1 - a ^ 2) := by
      refine Real.le_sqrt_of_sq_le (le_trans ?_ y)
      norm_num
    have sw : 139 / 10000 ≤ Real.sqrt w.val := by
      refine le_trans ?_ sq_lo
      refine le_trans ?_ (mul_le_mul_of_nonneg_left sy k2)
      rw [ue]; norm_num
    have sw1 : Real.sqrt w.val ≤ 1 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith
    have er : r = roundRNVal M.rn M.rn_mem (Real.sqrt w.val) := sqrt_rn_finite M wf w0
    have sz : |Real.sqrt w.val| ≤ 10 := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]; linarith
    obtain ⟨rf, rv⟩ := finr _ sz
    rw [← er] at rf rv
    have rlo := (rel (Real.sqrt w.val) (le_trans (by norm_num) sw)).1
    rw [← rv] at rlo
    have k3 : (0 : ℝ) ≤ 1 - u := by rw [ue]; norm_num
    refine ⟨rf, ?_, ?_, ?_⟩
    · have k : 1 - 5003 * u ≤ (1 - u) * (1 - 5002 * u) := by rw [ue]; norm_num
      have h1 := mul_le_mul_of_nonneg_right k (Real.sqrt_nonneg (1 - a ^ 2))
      have h2 := mul_le_mul_of_nonneg_left sq_lo k3
      linarith
    · refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left sw k3) rlo)
      rw [ue]; norm_num
    · rw [rv]
      exact le_trans (rn_le_of_le M isFloat64Unbounded_one sw1) (by norm_num)
  -- the last ring
  have last : ∀ (i : Fin N) (j : Fin K), (i : ℕ) + 1 = N → beyond_square M t x L0 H0 i j := by
    intro i j h
    obtain ⟨rf, -, rlo, -⟩ := root j
    have r0 : 0 < (M.sqrt_rn (M.sub_rn float64One (M.mul_rn (x j.castSucc) (x j.castSucc)))).val :=
      lt_of_lt_of_le (by norm_num) rlo
    unfold beyond_square
    refine Or.inl ?_
    rw [r_up, if_pos h, mul_posInf M rf r0]
    change H0.le (M.mul_rn .posInf factor)
    rw [mul_posInf M ff f0]
    exact le_posInf Hf
  refine ⟨fun i j T X Tl Tu T1 Xl Xu far => ?_, last⟩
  by_cases hl : (i : ℕ) + 1 = N
  · exact last i j hl
  obtain ⟨rf, rsq, rlo, rhi⟩ := root j
  obtain ⟨a0, a1, b0, b1⟩ := xpos j
  -- the end point t of the ring
  have tf := gt.fin i.succ
  have i1 : i.succ < Fin.last N := by
    rw [Fin.lt_def, Fin.val_succ, Fin.val_last]
    have := i.isLt
    omega
  have tlt : (t i.succ).val < 1 := by
    have h : (t i.succ).val < (t (Fin.last N)).val := gt.incr i1
    rwa [gt.last] at h
  have tge : 0 ≤ (t i.castSucc).val := by
    have h : (t 0).val ≤ (t i.castSucc).val := gt.incr.monotone (Fin.zero_le _)
    rwa [gt.first] at h
  have T0 : 0 ≤ T := le_trans tge Tl
  set τ := (t i.succ).val with hτ
  have τ0 : 0 ≤ τ := le_trans T0 Tu
  set L := L0.val with hL
  set P := L * τ / (1 - τ) with hP
  have s0 : 0 < 1 - τ := by linarith
  have P0 : 0 ≤ P := div_nonneg (mul_nonneg L0pos.le τ0) s0.le
  have RP : L * T / (1 - T) ≤ P := by
    rw [hP, div_le_div_iff₀ (by linarith) s0]
    nlinarith [mul_le_mul_of_nonneg_left Tu L0pos.le]
  have R0 : 0 ≤ L * T / (1 - T) := div_nonneg (mul_nonneg L0pos.le T0) (by linarith)
  have X0 : 0 ≤ X := le_trans a0 Xl
  -- the bounds of rho and z on the cell
  have rhoP : L * T / (1 - T) * Real.sqrt (1 - X ^ 2) ≤ P * Real.sqrt (1 - (x j.castSucc).val ^ 2) := by
    refine mul_le_mul RP (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _) P0
    have := pow_le_pow_left₀ a0 Xl 2
    linarith
  have zP : L * T / (1 - T) * X ≤ P * (x j.succ).val := mul_le_mul RP Xu X0 P0
  have sy1 : Real.sqrt (1 - (x j.castSucc).val ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_left (by norm_num)]
    have := sq_nonneg (x j.castSucc).val
    linarith
  -- then `P ≥ 1`, so all numbers are normal
  have P1 : 1 ≤ P := by
    rcases far with h | h
    · exact le_trans H1 (le_trans h (le_trans rhoP (mul_le_of_le_one_right P0 sy1)))
    · exact le_trans H1 (le_trans h (le_trans zP (mul_le_of_le_one_right P0 b1)))
  -- the quotient
  have Ltau : 1 - τ ≤ L * τ := by
    rw [hP, le_div_iff₀ s0, one_mul] at P1
    exact P1
  have dbl : (t i.succ).val ≤ 1 - u := by
    have h : τ < 1 := tlt
    have d : IsFloat64 τ := isFloat64_val tf
    obtain ⟨m, e, hm, he, eq⟩ := d.1
    by_contra c
    rw [not_le, ← hτ] at c
    have half : 1 / 2 < τ := lt_trans (by rw [ue]; norm_num) c
    have e53 : -53 ≤ e := by
      by_contra ce
      have h1 : (2 : ℝ) ^ e ≤ (2 : ℝ) ^ (-54 : ℤ) := zpow_le_zpow_right₀ one_le_two (by omega)
      have h2 : (m : ℝ) ≤ (2 : ℝ) ^ (53 : ℤ) := by
        have : m ≤ 2 ^ 53 := le_trans (abs_le.1 hm).2 (by norm_num)
        exact_mod_cast this
      have h3 := mul_le_mul h2 h1 (by positivity) (by positivity)
      rw [← eq, ← zpow_add₀ (two_ne_zero' ℝ)] at h3
      norm_num at h3
      linarith
    obtain ⟨k, hk⟩ := Int.le.dest e53
    have mult : τ = ((m * 2 ^ k : ℤ) : ℝ) * (2 : ℝ) ^ (-53 : ℤ) := by
      rw [eq, ← hk, zpow_add₀ (two_ne_zero' ℝ), zpow_natCast]
      push_cast; ring
    have U : (2 : ℝ) ^ (-53 : ℤ) = u := by unfold u; norm_num
    have N1 : (1 : ℝ) = ((2 ^ 53 : ℤ) : ℝ) * u := by unfold u; norm_num
    rw [U] at mult
    have upos : 0 < u := by rw [ue]; norm_num
    have l1 : m * 2 ^ k < 2 ^ 53 := by
      have h' : ((m * 2 ^ k : ℤ) : ℝ) * u < ((2 ^ 53 : ℤ) : ℝ) * u := by rw [← mult, ← N1]; exact h
      exact_mod_cast lt_of_mul_lt_mul_right h' upos.le
    have l2 : ((m * 2 ^ k : ℤ) : ℝ) ≤ ((2 ^ 53 - 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : m * 2 ^ k ≤ 2 ^ 53 - 1)
    have l3 := mul_le_mul_of_nonneg_right l2 upos.le
    rw [← mult] at l3
    have l4 : ((2 ^ 53 - 1 : ℤ) : ℝ) * u = 1 - u := by unfold u; norm_num
    rw [l4] at l3
    linarith
  have slo : u ≤ 1 - τ := by linarith
  have Lt : u / 2 ≤ L * τ := le_trans (by linarith) (le_trans slo Ltau)
  have LtL : L * τ ≤ L := mul_le_of_le_one_right L0pos.le tlt.le
  have Ldbl : IsFloat64 L := isFloat64_val Lf
  obtain ⟨af, av⟩ : (M.mul_rn L0 (t i.succ)).IsFin ∧ (M.mul_rn L0 (t i.succ)).val = M.rn (L * τ) := by
    have e := mul_rn_finite M Lf tf
    have f : (M.mul_rn L0 (t i.succ)).IsFin := by
      rw [e, roundRNVal_isFin_iff M, ← hL, ← hτ, abs_of_nonneg (rn_nonneg M (mul_nonneg L0pos.le τ0))]
      exact le_trans (rn_le_of_le M Ldbl.1 LtL) (le_trans (le_abs_self _) Ldbl.2)
    exact ⟨f, mul_rn_val M f⟩
  have small : ∀ z : ℝ, u / 2 ≤ z → 1 / 10 ^ 30 ≤ z := fun z h => le_trans (by rw [ue]; norm_num) h
  have alo := (rel _ (small _ Lt)).1
  rw [← av] at alo
  obtain ⟨sf, sv⟩ : (M.sub_rn float64One (t i.succ)).IsFin ∧
      (M.sub_rn float64One (t i.succ)).val = M.rn (1 - τ) := by
    have e : M.sub_rn float64One (t i.succ) = roundRNVal M.rn M.rn_mem (float64One.val - (t i.succ).val) :=
      sub_rn_finite M isFin_float64One tf
    rw [e, one, ← hτ]
    exact finr _ (by rw [abs_of_pos s0]; linarith)
  have sb := rel _ (small (1 - τ) (by linarith))
  rw [← sv] at sb
  set a := M.mul_rn L0 (t i.succ) with haa
  set s := M.sub_rn float64One (t i.succ) with hss
  have k3 : (0 : ℝ) < 1 - u := by rw [ue]; norm_num
  have spos : 0 < s.val := lt_of_lt_of_le (mul_pos k3 s0) sb.1
  have apos : 0 ≤ a.val := le_trans (mul_nonneg k3.le (mul_nonneg L0pos.le τ0)) alo
  have quot : (1 - u) / (1 + u) * P ≤ a.val / s.val := by
    have e : (1 - u) / (1 + u) * P = (1 - u) * (L * τ) / ((1 + u) * (1 - τ)) := by
      rw [hP]; field_simp
    rw [e]
    exact div_le_div₀ apos alo spos sb.2
  have quot1 : 99 / 100 ≤ a.val / s.val := by
    refine le_trans ?_ quot
    refine le_trans ?_ (mul_le_mul_of_nonneg_left P1 (by rw [ue]; norm_num))
    rw [ue]; norm_num
  have rq : r_up M t L0 i = roundRNVal M.rn M.rn_mem (a.val / s.val) := by
    rw [r_up, if_neg hl, div_rn_finite M af sf spos.ne']
  have qlo := (rel (a.val / s.val) (le_trans (by norm_num) quot1)).1
  -- both bounds, in the two cases: the quotient is finite or `+∞`
  unfold beyond_square
  change H0.le (M.mul_rn (nan_to_num .posInf (M.mul_rn (r_up M t L0 i)
      (M.sqrt_rn (M.sub_rn float64One (M.mul_rn (x j.castSucc) (x j.castSucc)))))) factor) ∨
    H0.le (M.mul_rn (nan_to_num float64Zero (M.mul_rn (r_up M t L0 i) (x j.succ))) factor)
  set r := M.sqrt_rn (M.sub_rn float64One (M.mul_rn (x j.castSucc) (x j.castSucc))) with hr
  have r0 : 0 < r.val := lt_of_lt_of_le (by norm_num) rlo
  have xf := gx.fin j.succ
  have top : ∀ b : Float64Val, b = .posInf → H0.le (M.mul_rn (nan_to_num .posInf b) factor) ∧
      H0.le (M.mul_rn (nan_to_num float64Zero b) factor) := by
    intro b e
    rw [e]
    change H0.le (M.mul_rn .posInf factor) ∧ H0.le (M.mul_rn .posInf factor)
    rw [mul_posInf M ff f0]
    exact ⟨le_posInf Hf, le_posInf Hf⟩
  by_cases qf : (roundRNVal M.rn M.rn_mem (a.val / s.val)).IsFin
  swap
  · have qinf : r_up M t L0 i = .posInf := by
      rw [rq]
      unfold roundRNVal at qf ⊢
      split_ifs at qf ⊢ with c1 c2
      · exact (qf trivial).elim
      · rfl
      · exact absurd (lt_of_lt_of_le (by norm_num) quot1) c2
    refine Or.inl (top _ ?_).1
    rw [qinf, mul_posInf M rf r0]
  have qv := roundRNVal_val M qf
  rw [← rq] at qf qv
  set q := r_up M t L0 i with hq
  rw [← qv] at qlo
  have q9 : 98 / 100 ≤ q.val := by
    refine le_trans ?_ qlo
    refine le_trans ?_ (mul_le_mul_of_nonneg_left quot1 k3.le)
    rw [ue]; norm_num
  have qP : (1 - u) * ((1 - u) / (1 + u)) * P ≤ q.val := by
    refine le_trans (le_of_eq (mul_assoc _ _ _)) (le_trans (mul_le_mul_of_nonneg_left quot k3.le) qlo)
  have q0 : 0 ≤ q.val := le_trans (by norm_num) q9
  -- a product `q b` with `q b ≥ 1/1000`: finite with the usual error, or `+∞`
  have prod : ∀ b : Float64Val, b.IsFin → 0 ≤ b.val → 1 / 1000 ≤ q.val * b.val → ∀ z : Float64Val,
      (1 ≤ z.val → z.IsFin → z.val ≤ (1 - u) * (q.val * b.val) * factor.val →
        H0 = z → H0.le (M.mul_rn (nan_to_num .posInf (M.mul_rn q b)) factor) ∧
          H0.le (M.mul_rn (nan_to_num float64Zero (M.mul_rn q b)) factor)) := by
    intro b bf b00 qb z _ _ hz hHz
    subst hHz
    have e := mul_rn_finite M qf bf
    have pos : 0 < q.val * b.val := lt_of_lt_of_le (by norm_num) qb
    by_cases pf : (M.mul_rn q b).IsFin
    swap
    · have pinf : M.mul_rn q b = .posInf := by
        rw [e] at pf ⊢
        unfold roundRNVal at pf ⊢
        split_ifs at pf ⊢
        · exact (pf trivial).elim
        · rfl
      exact top _ pinf
    have pv := mul_rn_val M pf
    have plo := (rel _ (le_trans (by norm_num) qb)).1
    rw [← pv] at plo
    have keep : ∀ n : Float64Val, nan_to_num n (M.mul_rn q b) = M.mul_rn q b := by
      intro n
      obtain ⟨y, hy, ey⟩ := exists_finite_of_isFin pf
      rw [ey]; rfl
    rw [keep, keep]
    have res : H0.le (M.mul_rn (M.mul_rn q b) factor) :=
      le_mul_rn M pf ff Hf H1 (le_trans hz (mul_le_mul_of_nonneg_right plo f0.le))
    exact ⟨res, res⟩
  -- the numbers: `(1-u) q b factor ≥ P c` for `b ≥ (1-5003u) c`
  have gain : ∀ b c : ℝ, 0 ≤ c → (1 - 5003 * u) * c ≤ b → P * c ≤ (1 - u) * (q.val * b) * factor.val := by
    intro b c c0 h
    have k1 : (0 : ℝ) ≤ 1 - 5003 * u := by rw [ue]; norm_num
    have k4 : (0 : ℝ) ≤ (1 - u) * ((1 - u) / (1 + u)) := by rw [ue]; norm_num
    have h1 := mul_le_mul qP h (mul_nonneg k1 c0) q0
    have h2 := mul_le_mul_of_nonneg_left h1 k3.le
    have h3 := mul_le_mul h2 flo (show (0 : ℝ) ≤ 1 + 9000 * u by rw [ue]; norm_num)
      (mul_nonneg k3.le (mul_nonneg q0 (le_trans (mul_nonneg k1 c0) h)))
    refine le_trans ?_ h3
    have k : 1 ≤ (1 - u) * ((1 - u) * ((1 - u) / (1 + u)) * (1 - 5003 * u)) * (1 + 9000 * u) := by
      rw [ue]; norm_num
    have h4 := mul_le_mul_of_nonneg_right k (mul_nonneg P0 c0)
    rw [one_mul] at h4
    exact le_trans h4 (le_of_eq (by ring))
  rcases far with h | h
  · refine Or.inl ?_
    have need : H0.val ≤ (1 - u) * (q.val * r.val) * factor.val :=
      le_trans h (le_trans rhoP (gain _ _ (Real.sqrt_nonneg _) rsq))
    have qr : 1 / 1000 ≤ q.val * r.val :=
      le_trans (by norm_num) (mul_le_mul q9 rlo (by norm_num) q0)
    exact (prod r rf r0.le qr H0 H1 Hf need rfl).1
  · refine Or.inr ?_
    have k1 : (1 : ℝ) - 5003 * u ≤ 1 := by linarith
    have need : H0.val ≤ (1 - u) * (q.val * (x j.succ).val) * factor.val :=
      le_trans h (le_trans zP (gain _ _ b0.le (mul_le_of_le_one_left b0.le k1)))
    have qb : 1 / 1000 ≤ q.val * (x j.succ).val := by
      by_contra c
      rw [not_le] at c
      have h1 : (1 - u) * (q.val * (x j.succ).val) * factor.val ≤ 1 * (1 / 1000) * 2 :=
        mul_le_mul (mul_le_mul (by linarith) c.le (mul_nonneg q0 b0.le) zero_le_one) fhi f0.le (by norm_num)
      linarith
    exact (prod _ xf b0.le qb H0 H1 Hf need rfl).2

/-- The assumptions of `beyond_square.contract` can hold: two rings and two intervals in `x`, `L0 = 1`, `H0 = 1`. -/
example : ∃ t : Fin 3 → Float64Val, Grid t ∧ (∀ j, (t j).val < 1 → (t j).val ≤ 1 - 1 / 10 ^ 4) ∧
    float64One.IsFin ∧ 0 < float64One.val ∧ 1 ≤ float64One.val := by
  have h : IsFloat64 ((2 : ℝ) ^ (-1 : ℤ)) := isFloat64_zpow (by norm_num) (by norm_num)
  set half : Float64Val := .finite _ h with hh
  have hv : half.val = 1 / 2 := by rw [hh]; change (2 : ℝ) ^ (-1 : ℤ) = 1 / 2; norm_num
  refine ⟨![float64Zero, half, float64One], ⟨?_, val_float64Zero, val_float64One, ?_⟩, ?_, isFin_float64One,
    by rw [val_float64One]; norm_num, by rw [val_float64One]⟩
  · intro i
    fin_cases i
    · exact isFin_float64Zero
    · exact trivial
    · exact isFin_float64One
  · rw [Fin.strictMono_iff_lt_succ]
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · change float64Zero.val < half.val
      rw [val_float64Zero, hv]; norm_num
    · change half.val < float64One.val
      rw [val_float64One, hv]; norm_num
  · intro j
    fin_cases j
    · intro _; change float64Zero.val ≤ _; rw [val_float64Zero]; norm_num
    · intro _; change half.val ≤ _; rw [hv]; norm_num
    · intro c; exact absurd c (by change ¬ float64One.val < 1; rw [val_float64One]; norm_num)

/-! ### `weights_run`, line 427 -/

/-- Line 427: the factor times the stored bound, rounded. -/
noncomputable def weights_run (M : ArithModel) (factor g : Float64Val) : Float64Val := M.mul_rn factor g

/-- **`weights_run`, the product** (page, conclusion 1: `g' ≥ (1-u) F g`). For a double `F ≥ 1` and a stored bound
`g = 0` or `g ≥ 2^-1000`: a finite product is at least `(1-u) F g` and at least `g`; otherwise it is `+∞` (and the
test `weights/tail.py:92-93` stops). -/
theorem weights_run.contract (M : ArithModel) {F g : Float64Val} (Ff : F.IsFin) (F1 : 1 ≤ F.val) (gf : g.IsFin)
    (range : g.val = 0 ∨ (2 : ℝ) ^ (-1000 : ℤ) ≤ g.val) :
    ((weights_run M F g).IsFin → (1 - u) * (F.val * g.val) ≤ (weights_run M F g).val ∧
      g.val ≤ (weights_run M F g).val) ∧
    (¬ (weights_run M F g).IsFin → weights_run M F g = .posInf) := by
  have g0 : 0 ≤ g.val := by
    rcases range with h | h
    · rw [h]
    · exact le_trans (by positivity) h
  have le : g.val ≤ F.val * g.val := le_mul_of_one_le_left g0 F1
  have p0 : 0 ≤ F.val * g.val := le_trans g0 le
  have e : weights_run M F g = roundRNVal M.rn M.rn_mem (F.val * g.val) := mul_rn_finite M Ff gf
  refine ⟨fun f => ?_, fun f => ?_⟩
  · have v : (weights_run M F g).val = M.rn (F.val * g.val) := mul_rn_val M f
    rw [v]
    refine ⟨?_, le_rn_of_le M (isFloat64Unbounded_val gf) le⟩
    rcases range with h | h
    · rw [h, mul_zero, mul_zero, rn_zero]
    · have n : (2 : ℝ) ^ (-1022 : ℤ) ≤ F.val * g.val :=
        le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num)) (le_trans h le)
      have a := (abs_le.1 (rn_rel_err_pos M n)).1
      linarith
  · rw [e] at f ⊢
    unfold roundRNVal at f ⊢
    split_ifs at f ⊢ with c1 c2
    · exact (f trivial).elim
    · rfl
    · have z : F.val * g.val = 0 := le_antisymm (not_lt.1 c2) p0
      exact absurd (by rw [z, rn_zero, abs_zero]; exact omegaMax_nonneg) c1

/-- The assumptions of `weights_run.contract` can hold: `F = 1`, `g = 1`. -/
example : float64One.IsFin ∧ 1 ≤ float64One.val ∧ float64One.IsFin ∧
    (float64One.val = 0 ∨ (2 : ℝ) ^ (-1000 : ℤ) ≤ float64One.val) := by
  refine ⟨isFin_float64One, by rw [val_float64One], isFin_float64One, Or.inr ?_⟩
  rw [val_float64One]
  exact le_trans (zpow_le_zpow_right₀ one_le_two (show (-1000 : ℤ) ≤ 0 by norm_num)) (by norm_num)

/-! ### `table_gaps`, lines 455-472 -/

/-- `np.minimum` of two numbers: "not a number" is handed on. -/
noncomputable def np_min (a b : Float64Val) : Float64Val :=
  open Classical in if a = .nan ∨ b = .nan then .nan else if b.lt a then b else a

/-- `cc.cell_min` for one cell `K`: the minimum over the mesh cells of its list, which is not empty. -/
noncomputable def cell_min {n : ℕ} (v : Fin (n + 1) → Float64Val) : Float64Val :=
  (List.ofFn v).foldl np_min .posInf

/-- Lines 455-472 for one cell `K` and one pair of classes. `h`, `e`, `a_ω`, `a_s`, `B` are the numbers of
`coefficient_bounds` for the mesh cells of the list of `K`, `row` the five numbers of the table. Entry 3 has
`_pair_test` (`weights/tail.py:331-334`) written out. -/
noncomputable def table_gaps (M : ArithModel) {n : ℕ} (h e a_ω a_s B : Fin (n + 1) → Float64Val)
    (row : Fin 5 → Float64Val) : Fin 5 → Float64Val :=
  ![M.sub_rn (cell_min h) (row 0), M.sub_rn (cell_min e) (row 1), row 2,
    M.sub_rn (cell_min fun z => M.add_rn (a_s z)
      (M.mul_rn float64Two (weights.tail.minZero (M.sub_rn (a_ω z) (row 2))))) (row 3),
    M.sub_rn (cell_min B) (row 4)]

/-- The order of the numbers that are not "not a number". -/
noncomputable def ord : Float64Val → EReal
  | .finite x _ => (x : EReal)
  | .posInf => ⊤
  | .negInf => ⊥
  | .nan => ⊥

private lemma le_ord {a b : Float64Val} (ha : a ≠ .nan) (hb : b ≠ .nan) : a.le b ↔ ord a ≤ ord b := by
  rcases a with ⟨x, hx⟩ | _ | _ | _ <;> rcases b with ⟨y, hy⟩ | _ | _ | _ <;>
    simp_all [Float64Val.le, ord, EReal.coe_le_coe_iff]

private lemma lt_ord {a b : Float64Val} (ha : a ≠ .nan) (hb : b ≠ .nan) : a.lt b ↔ ord a < ord b := by
  rcases a with ⟨x, hx⟩ | _ | _ | _ <;> rcases b with ⟨y, hy⟩ | _ | _ | _ <;>
    simp_all [Float64Val.lt, ord, EReal.coe_lt_coe_iff, EReal.coe_lt_top, EReal.bot_lt_coe]

private lemma np_min_nan (x : Float64Val) : np_min .nan x = .nan := by
  unfold np_min; rw [if_pos (Or.inl rfl)]

private lemma foldl_np_nan : ∀ l : List Float64Val, l.foldl np_min .nan = .nan
  | [] => rfl
  | x :: l => by rw [List.foldl_cons, np_min_nan]; exact foldl_np_nan l

private lemma le_np_min {f s x : Float64Val} (hf : f ≠ .nan) (h : np_min s x ≠ .nan) :
    f.le (np_min s x) ↔ f.le s ∧ f.le x := by
  have hs : s ≠ .nan := fun c => h (by unfold np_min; rw [if_pos (Or.inl c)])
  have hx : x ≠ .nan := fun c => h (by unfold np_min; rw [if_pos (Or.inr c)])
  have e : np_min s x ≠ .nan ∧ ord (np_min s x) = min (ord s) (ord x) := by
    unfold np_min
    rw [if_neg (not_or.2 ⟨hs, hx⟩)]
    split_ifs with c
    · exact ⟨hx, (min_eq_right ((lt_ord hx hs).1 c).le).symm⟩
    · exact ⟨hs, (min_eq_left (not_lt.1 fun d => c ((lt_ord hx hs).2 d))).symm⟩
  rw [le_ord hf e.1, le_ord hf hs, le_ord hf hx, e.2, le_min_iff]

private lemma le_foldl_np {f : Float64Val} (hf : f ≠ .nan) : ∀ (l : List Float64Val) (s : Float64Val),
    l.foldl np_min s ≠ .nan → (f.le (l.foldl np_min s) ↔ f.le s ∧ ∀ x ∈ l, f.le x)
  | [], s, _ => by simp
  | y :: l, s, h => by
      rw [List.foldl_cons] at h ⊢
      have p : np_min s y ≠ .nan := fun c => h (by rw [c]; exact foldl_np_nan l)
      rw [le_foldl_np hf l _ h, le_np_min hf p, List.forall_mem_cons, and_assoc]

private lemma le_cell_min {n : ℕ} {v : Fin (n + 1) → Float64Val} {f : Float64Val} (hf : f ≠ .nan)
    (h : cell_min v ≠ .nan) : f.le (cell_min v) ↔ ∀ z, f.le (v z) := by
  rw [cell_min, le_foldl_np hf _ _ h, List.forall_mem_ofFn_iff]
  refine ⟨fun a => a.2, fun a => ⟨?_, a⟩⟩
  rcases f with ⟨x, hx⟩ | _ | _ | _
  · exact trivial
  · exact trivial
  · exact trivial
  · exact (hf rfl).elim

/-- The sign of a rounded difference of doubles is the sign of the exact one. -/
private lemma rn_sub_sign (M : ArithModel) {a b : Float64Val} (af : a.IsFin) (bf : b.IsFin) :
    (b.val ≤ a.val → 0 ≤ M.rn (a.val - b.val)) ∧ (a.val < b.val → M.rn (a.val - b.val) ≤ -etaMin) := by
  refine ⟨fun h => rn_nonneg M (by linarith), fun h => ?_⟩
  obtain ⟨na, ea⟩ := exists_int_mul_etaMin (isFloat64Unbounded_val af)
  obtain ⟨nb, eb⟩ := exists_int_mul_etaMin (isFloat64Unbounded_val bf)
  have lt : na < nb := by
    rw [ea, eb] at h
    exact_mod_cast lt_of_mul_lt_mul_right h etaMin_pos.le
  have le : a.val - b.val ≤ ((-1 : ℤ) : ℝ) * (2 : ℝ) ^ (-1074 : ℤ) := by
    have h1 : (na : ℝ) - nb ≤ -1 := by
      have : (na : ℝ) + 1 ≤ nb := by exact_mod_cast lt
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 etaMin_pos.le
    have e : ((-1 : ℤ) : ℝ) * (2 : ℝ) ^ (-1074 : ℤ) = -1 * etaMin := by unfold etaMin; norm_num
    rw [e, ea, eb, ← sub_mul]
    exact h2
  have dbl : IsFloat64Unbounded (((-1 : ℤ) : ℝ) * (2 : ℝ) ^ (-1074 : ℤ)) :=
    isFloat64Unbounded_dyadic (by norm_num) le_rfl
  refine le_trans (rn_le_of_le M dbl le) (le_of_eq ?_)
  unfold etaMin; norm_num

private lemma gap_sign (M : ArithModel) {a b : Float64Val} (f : (M.sub_rn a b).IsFin) :
    a.IsFin ∧ b.IsFin ∧ (0 ≤ (M.sub_rn a b).val ↔ b.le a) := by
  obtain ⟨af, bf⟩ := sub_rn_isFin_args M f
  refine ⟨af, bf, ?_⟩
  have v := sub_rn_val M f
  have s := rn_sub_sign M af bf
  have le : b.le a ↔ b.val ≤ a.val := by
    obtain ⟨x, hx, ex⟩ := exists_finite_of_isFin af
    obtain ⟨y, hy, ey⟩ := exists_finite_of_isFin bf
    rw [ex, ey]
    exact Iff.rfl
  rw [v, le]
  refine ⟨fun h => not_lt.1 fun c => ?_, s.1⟩
  have := s.2 c
  have := etaMin_pos
  linarith

private lemma gap_min (M : ArithModel) {n : ℕ} (v : Fin (n + 1) → Float64Val) (b : Float64Val)
    (f : (M.sub_rn (cell_min v) b).IsFin) : 0 ≤ (M.sub_rn (cell_min v) b).val ↔ ∀ z, b.le (v z) := by
  obtain ⟨mf, bf, s⟩ := gap_sign M f
  have nn : ∀ d : Float64Val, d.IsFin → d ≠ .nan := fun d h c => by rw [c] at h; exact h
  rw [s, le_cell_min (nn b bf) (nn _ mf)]

/-- What `coefficient_bounds` gives for the pair `a_ω`, `a_s` of one mesh cell against the exact numbers `Aω`, `As`
(its conclusions 3 and 4, and the size of `a_ω`). `pairHeld_of_coefficient_bounds` proves it from the contract. -/
def PairHeld (a_ω a_s : Float64Val) (Aω As : ℝ) : Prop :=
  ∃ U1 M1 S : ℝ, 0 ≤ S ∧ a_ω.val ≤ Aω - (48900 * u * (2 + |U1| + |M1|) + 230 * u * S) ∧
    a_s.val + u * |a_s.val| ≤ As - 138000 * u ∧ |a_ω.val| ≤ 1 + 10 * (|U1| + |M1| + S)

/-- **`table_gaps`, the five gaps** (page, conclusion 2, and the contract of `_pair_test`), for one cell `K` and one
pair of classes, if all five are finite (test :466). Rows 0, 1, 4: the gap is `≥ 0` exactly if the inequality holds
on all mesh cells of the list of `K`. Row 2 is the number of the table. If `0 ≤ b_ω ≤ 80000` and gap 3 is `≥ 0`, then
`As + 2 min(Aω - b_ω, 0) ≥ b_s` on each mesh cell whose `a_ω`, `a_s` are not `+∞`. No test of the gaps excludes
`+∞` (an entry `+∞` is lost in the minimum). It is excluded outside this function: the inputs are tested finite
(`weights/tail.py:224, 234`) and an overflow would be a range event, which the summary refuses. That is not stated here.
Also not stated: the page's last step, that the inequalities for the held numbers pass to the exact ones by the contract
of `coefficient_bounds`. -/
theorem table_gaps.contract (M : ArithModel) {n : ℕ} (h e a_ω a_s B : Fin (n + 1) → Float64Val)
    (row : Fin 5 → Float64Val) (fin : ∀ r, (table_gaps M h e a_ω a_s B row r).IsFin) :
    let g := table_gaps M h e a_ω a_s B row
    (0 ≤ (g 0).val ↔ ∀ z, (row 0).le (h z)) ∧ (0 ≤ (g 1).val ↔ ∀ z, (row 1).le (e z)) ∧ g 2 = row 2 ∧
    (0 ≤ (g 4).val ↔ ∀ z, (row 4).le (B z)) ∧
    (0 ≤ (row 2).val → (row 2).val ≤ 80000 → 0 ≤ (g 3).val → ∀ z, a_ω z ≠ .posInf → a_s z ≠ .posInf →
      ∀ Aω As : ℝ, PairHeld (a_ω z) (a_s z) Aω As → (row 3).val ≤ As + 2 * min (Aω - (row 2).val) 0) := by
  intro g
  refine ⟨gap_min M h _ (fin 0), gap_min M e _ (fin 1), rfl, gap_min M B _ (fin 4), ?_⟩
  intro b0 b80 g3 z nω ns Aω As held
  have u0 := u_nonneg
  have ue : u = 1 / 9007199254740992 := by unfold u; norm_num
  have eta0 := etaMin_pos
  have eta : 4 * etaMin ≤ u := by
    have e : u = (2 : ℝ) ^ (-53 : ℤ) := by unfold u; norm_num
    have h : etaMin ≤ (2 : ℝ) ^ (-55 : ℤ) := by
      unfold etaMin; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
    rw [e]
    exact le_trans (mul_le_mul_of_nonneg_left h (by norm_num)) (by norm_num)
  have bf : (row 2).IsFin := fin 2
  set b := row 2 with hb
  set Q : Fin (n + 1) → Float64Val := fun z => M.add_rn (a_s z)
    (M.mul_rn float64Two (weights.tail.minZero (M.sub_rn (a_ω z) b))) with hQ
  have f3 : (M.sub_rn (cell_min Q) (row 3)).IsFin := fin 3
  have all := (gap_min M Q _ f3).1 g3 z
  obtain ⟨mf, b3f, -⟩ := gap_sign M f3
  have rf : (row 3).IsFin := b3f
  -- the number of `z` under the minimum is not "not a number" and not `-∞`
  have le_m : (cell_min Q).le (Q z) := by
    have mn : cell_min Q ≠ .nan := fun c => by rw [c] at mf; exact mf
    refine (le_cell_min mn mn).1 ?_ z
    obtain ⟨y, hy, ey⟩ := exists_finite_of_isFin mf
    rw [ey]
    exact le_refl y
  have Qn : Q z ≠ .nan ∧ Q z ≠ .negInf := by
    obtain ⟨y, hy, ey⟩ := exists_finite_of_isFin mf
    rw [ey] at le_m
    exact ⟨fun c => by rw [c] at le_m; exact le_m, fun c => by rw [c] at le_m; exact le_m⟩
  set d := M.sub_rn (a_ω z) b with hd
  set t := M.mul_rn float64Two (weights.tail.minZero d) with ht
  have Qz : Q z = M.add_rn (a_s z) t := rfl
  have two : float64Two.val = 2 := val_float64Two
  have z0 : float64Zero.val = 0 := val_float64Zero
  have bot : ∀ a : Float64Val, M.add_rn a .negInf = .negInf ∨ M.add_rn a .negInf = .nan := by
    intro a
    rw [M.add_rn_eq]
    rcases a with ⟨y, hy⟩ | _ | _ | _ <;> simp [ieeeAdd]
  have nanr : ∀ a : Float64Val, M.add_rn a .nan = .nan := by
    intro a
    rw [M.add_rn_eq]
    rcases a with ⟨y, hy⟩ | _ | _ | _ <;> simp [ieeeAdd]
  have t_bot : t ≠ .negInf := by
    intro c
    rw [Qz, c] at Qn
    rcases bot (a_s z) with h' | h'
    · exact Qn.2 h'
    · exact Qn.1 h'
  have t_nan : t ≠ .nan := by
    intro c
    rw [Qz, c] at Qn
    exact Qn.1 (nanr _)
  have two_bot : M.mul_rn float64Two .negInf = .negInf := by
    rw [M.mul_rn_eq]; norm_num [ieeeMul, float64Two]
  have two_nan : M.mul_rn float64Two .nan = .nan := by
    rw [M.mul_rn_eq]; simp [ieeeMul, float64Two]
  have mz_bot : weights.tail.minZero .negInf = .negInf := by
    unfold weights.tail.minZero; rw [if_pos (Or.inr (by exact trivial))]
  have mz_nan : weights.tail.minZero .nan = .nan := by
    unfold weights.tail.minZero; rw [if_pos (Or.inl rfl)]
  have mz_top : weights.tail.minZero .posInf = float64Zero := by
    unfold weights.tail.minZero
    rw [if_neg]
    rintro (c | c)
    · exact absurd c (by simp)
    · exact c
  have ωf : (a_ω z).IsFin := by
    rcases eω : a_ω z with ⟨x, hx⟩ | _ | _ | _
    · exact trivial
    · exact (nω eω).elim
    · have e1 : d = .negInf := by
        rw [hd, eω, sub_rn_eq_add_rn_neg M]
        obtain ⟨y, hy, ey⟩ := exists_finite_of_isFin bf
        rw [ey, M.add_rn_eq]
        simp [ieeeAdd, Float64Val.neg]
      exact (t_bot (by rw [ht, e1, mz_bot, two_bot])).elim
    · have e1 : d = .nan := by
        rw [hd, eω, sub_rn_eq_add_rn_neg M]
        obtain ⟨y, hy, ey⟩ := exists_finite_of_isFin bf
        rw [ey, M.add_rn_eq]
        simp [ieeeAdd, Float64Val.neg]
      exact (t_nan (by rw [ht, e1, mz_nan, two_nan])).elim
  set δ := (a_ω z).val - b.val with hδ
  have de : d = roundRNVal M.rn M.rn_mem δ := sub_rn_finite M ωf bf
  have zdbl : IsFloat64Unbounded (0 : ℝ) := by
    simpa using isFloat64Unbounded_dyadic (m := 0) (e := 0) (by norm_num) (by norm_num)
  have down : ∀ x : ℝ, x ≤ 0 → (roundRNVal M.rn M.rn_mem x).IsFin ∨ roundRNVal M.rn M.rn_mem x = .negInf := by
    intro x hx
    have r : M.rn x ≤ 0 := rn_le_of_le M zdbl hx
    unfold roundRNVal
    split_ifs with c1 c2
    · exact Or.inl trivial
    · exact absurd c2 (not_lt.2 hx)
    · exact Or.inr rfl
  -- `minZero d` is finite, and `t` is finite
  have wcase : (0 ≤ δ ∧ weights.tail.minZero d = float64Zero) ∨
      (δ < 0 ∧ d.IsFin ∧ d.val = M.rn δ ∧ weights.tail.minZero d = d) := by
    by_cases c : 0 ≤ δ
    · refine Or.inl ⟨c, ?_⟩
      have r : 0 ≤ M.rn δ := rn_nonneg M c
      by_cases f : d.IsFin
      · have v : d.val = M.rn δ := by
          rw [de] at f ⊢; exact roundRNVal_val M f
        obtain ⟨y, hy, ey⟩ := exists_finite_of_isFin f
        rw [ey] at v ⊢
        change y = M.rn δ at v
        unfold weights.tail.minZero
        rw [if_neg]
        rintro (c' | c')
        · exact absurd c' (by simp)
        · change y < float64Zero.val at c'
          rw [z0] at c'
          linarith
      · have top : d = .posInf := by
          rw [de] at f ⊢
          unfold roundRNVal at f ⊢
          split_ifs at f ⊢ with c1 c2
          · exact (f trivial).elim
          · rfl
          · exact absurd (by rw [le_antisymm (not_lt.1 c2) c, rn_zero, abs_zero]; exact omegaMax_nonneg) c1
        rw [top, mz_top]
    · rw [not_le] at c
      have f : d.IsFin := by
        rcases down δ c.le with f | f
        · rw [de]; exact f
        · exact (t_bot (by rw [ht, de, f, mz_bot, two_bot])).elim
      have v : d.val = M.rn δ := by
        rw [de] at f ⊢; exact roundRNVal_val M f
      have neg : M.rn δ ≤ -etaMin := (rn_sub_sign M ωf bf).2 (by linarith)
      refine Or.inr ⟨c, f, v, ?_⟩
      obtain ⟨y, hy, ey⟩ := exists_finite_of_isFin f
      rw [ey] at v ⊢
      change y = M.rn δ at v
      unfold weights.tail.minZero
      rw [if_pos]
      refine Or.inr ?_
      change y < float64Zero.val
      rw [z0]
      linarith
  have wf : (weights.tail.minZero d).IsFin ∧ (weights.tail.minZero d).val ≤ 0 := by
    rcases wcase with ⟨_, e1⟩ | ⟨c, f, v, e1⟩
    · rw [e1, z0]; exact ⟨isFin_float64Zero, le_rfl⟩
    · have neg : M.rn δ ≤ -etaMin := (rn_sub_sign M ωf bf).2 (by linarith)
      rw [e1, v]; exact ⟨f, by linarith⟩
  set w := weights.tail.minZero d with hw
  have te : t = roundRNVal M.rn M.rn_mem (2 * w.val) := by
    rw [ht, mul_rn_finite M isFin_float64Two wf.1, two]
  have tf : t.IsFin := by
    rcases down (2 * w.val) (by linarith [wf.2]) with f | f
    · rw [te]; exact f
    · exact (t_bot (by rw [te, f])).elim
  have sf : (a_s z).IsFin := by
    rcases es : a_s z with ⟨x, hx⟩ | _ | _ | _
    · exact trivial
    · exact (ns es).elim
    · have e1 : M.add_rn (.negInf) t = .negInf := by
        obtain ⟨y, hy, ey⟩ := exists_finite_of_isFin tf
        rw [ey, M.add_rn_eq]
        simp [ieeeAdd]
      exact (Qn.2 (by rw [Qz, es, e1])).elim
    · have e1 : M.add_rn (.nan) t = .nan := by
        rw [M.add_rn_eq]
        rcases t with ⟨y, hy⟩ | _ | _ | _ <;> simp [ieeeAdd]
      exact (Qn.1 (by rw [Qz, es, e1])).elim
  have dbl2 : IsFloat64Unbounded (2 * w.val) := by
    obtain ⟨m, k, hm, hk, eq⟩ := isFloat64Unbounded_val wf.1
    refine ⟨m, k + 1, hm, by omega, ?_⟩
    rw [eq, zpow_add_one₀ (two_ne_zero' ℝ)]; ring
  have tv : t.val = 2 * w.val := by
    have f := tf
    rw [te] at f ⊢
    rw [roundRNVal_val M f, rn_of_unbounded M dbl2]
  -- the number under the minimum
  set X := (a_s z).val + 2 * w.val with hX
  have Qe : Q z = roundRNVal M.rn M.rn_mem X := by
    rw [Qz, add_rn_finite M sf tf, tv]
  have Xle : M.rn X ≤ (a_s z).val :=
    rn_le_of_le M (isFloat64Unbounded_val sf) (by rw [hX]; linarith [wf.2])
  have Qf : (Q z).IsFin := by
    by_cases f : (roundRNVal M.rn M.rn_mem X).IsFin
    · rw [Qe]; exact f
    · exfalso
      have g : roundRNVal M.rn M.rn_mem X = .negInf := by
        unfold roundRNVal at f ⊢
        split_ifs at f ⊢ with c1 c2
        · exact (f trivial).elim
        · refine absurd ?_ c1
          have h1 := (abs_le.1 (isFloat64_val sf).2).2
          rw [abs_of_nonneg (rn_nonneg M c2.le)]
          exact le_trans Xle h1
        · rfl
      exact Qn.2 (by rw [Qe, g])
  have Qv : (Q z).val = M.rn X := by
    have f := Qf
    rw [Qe] at f ⊢
    exact roundRNVal_val M f
  have low : (row 3).val ≤ M.rn X := by
    rw [← Qv]
    obtain ⟨y1, hy1, e1⟩ := exists_finite_of_isFin rf
    obtain ⟨y2, hy2, e2⟩ := exists_finite_of_isFin Qf
    rw [e1, e2] at all ⊢
    exact all
  obtain ⟨U1, M1, S, S0, hω, hs, hsize⟩ := held
  refine le_trans low ?_
  have hus : 0 ≤ u * |(a_s z).val| := mul_nonneg u0 (abs_nonneg _)
  have R0 : 0 ≤ 48900 * u * (2 + |U1| + |M1|) + 230 * u * S := by
    have h1 := abs_nonneg U1
    have h2 := abs_nonneg M1
    exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) u0) (by linarith))
      (mul_nonneg (mul_nonneg (by norm_num) u0) S0)
  rcases wcase with ⟨c, e1⟩ | ⟨c, f, v, e1⟩
  · have w00 : w.val = 0 := by rw [e1, z0]
    have XA : X = (a_s z).val := by rw [hX, w00]; ring
    rw [XA, rn_of_unbounded M (isFloat64Unbounded_val sf)]
    have m0 : min (Aω - b.val) 0 = 0 := min_eq_right (by linarith)
    rw [m0]
    linarith
  · have wd : w.val = M.rn δ := by rw [e1, v]
    have neg : M.rn δ ≤ -etaMin := (rn_sub_sign M ωf bf).2 (by linarith)
    have ad : |δ| = -δ := abs_of_neg c
    have r1 := (abs_le.1 (abs_rn_sub_le M δ)).2
    have r0 := (abs_le.1 (abs_rn_sub_le M δ)).1
    rw [ad] at r1 r0
    have absw : |w.val| ≤ (1 + u) * (-δ) + etaMin / 2 := by
      rw [wd, abs_of_nonpos (by linarith)]
      linarith
    have absX : |X| ≤ |(a_s z).val| + 2 * ((1 + u) * (-δ) + etaMin / 2) := by
      refine le_trans (abs_add_le _ _) ?_
      rw [abs_mul, abs_two]
      linarith
    have r2 := (abs_le.1 (abs_rn_sub_le M X)).2
    have uX := mul_le_mul_of_nonneg_left absX u0
    have u1 : u ≤ 1 := by rw [ue]; norm_num
    have ueta : u * etaMin ≤ etaMin := mul_le_of_le_one_left eta0.le u1
    have main : M.rn X ≤ (a_s z).val + u * |(a_s z).val| + 2 * δ + (4 + 2 * u) * u * (-δ) + 4 * etaMin := by
      rw [wd] at hX
      linarith
    have k2 : 0 ≤ 2 - (4 + 2 * u) * u := by rw [ue]; norm_num
    rcases le_total b.val Aω with c' | c'
    · have m0 : min (Aω - b.val) 0 = 0 := min_eq_right (by linarith)
      rw [m0]
      have h1 := mul_nonneg k2 (show 0 ≤ -δ by linarith)
      linarith
    · have m1 : min (Aω - b.val) 0 = Aω - b.val := min_eq_left (by linarith)
      rw [m1]
      have dR : δ + (48900 * u * (2 + |U1| + |M1|) + 230 * u * S) ≤ Aω - b.val := by
        rw [hδ]; linarith
      have dsize : -δ ≤ 80001 + 10 * (|U1| + |M1| + S) := by
        have h1 := (abs_le.1 hsize).1
        rw [hδ]; linarith
      have k3 : (4 + 2 * u) * u * (-δ) ≤ (4001 / 1000 * u) * (80001 + 10 * (|U1| + |M1| + S)) := by
        refine mul_le_mul ?_ dsize (by linarith) (mul_nonneg (by norm_num) u0)
        exact mul_le_mul_of_nonneg_right (by rw [ue]; norm_num) u0
      have h1 := abs_nonneg U1
      have h2 := abs_nonneg M1
      have n1 := mul_nonneg u0 h1
      have n2 := mul_nonneg u0 h2
      have n3 := mul_nonneg u0 S0
      linarith

/-- `PairHeld` follows from the contract of `coefficient_bounds`: with the notation of that contract, `Aω` is the
right side of its conclusion 3 and `As` that of its conclusion 4, both without the reserves. -/
theorem pairHeld_of_coefficient_bounds (M : ArithModel)
    {U0 U1 U2 U3 M0 M1 M2 M3 th_lo th_up th_d2 vp_lo vp_up vp_d2 c w0 L0sq t_lo t_up : Float64Val} {L0 : ℝ}
    (ht : t_lo.IsFin ∧ 0 ≤ t_lo.val ∧ t_lo.val ≤ 1) (htu : t_up.IsFin ∧ 0 ≤ t_up.val ∧ t_up.val ≤ 1)
    (hL : 0 < L0) (hq : L0sq.IsFin ∧ |L0sq.val - L0 ^ 2| ≤ 8 * u * L0 ^ 2)
    (hU : U0.IsFin ∧ U1.IsFin ∧ U2.IsFin ∧ U3.IsFin) (hM : M0.IsFin ∧ M1.IsFin ∧ M2.IsFin ∧ M3.IsFin)
    (hfun : th_lo.IsFin ∧ th_up.IsFin ∧ th_d2.IsFin ∧ vp_lo.IsFin ∧ vp_up.IsFin ∧ vp_d2.IsFin)
    (hc : c.IsFin ∧ 0 ≤ c.val) (hw : w0.IsFin ∧ 0 ≤ w0.val) (rows0 : 0 ≤ U0.val ∧ 0 ≤ M0.val)
    (quiet : weights.tail.CoeffQuiet M U0 M0 U3 M3 vp_d2 c w0 (weights.tail.sOf M t_lo)
      (weights.tail.sOf M t_up) L0sq)
    (o : weights.tail.Coeffs)
    (ho : o = weights.tail.CertificateCells.coefficient_bounds M U0 U1 U2 U3 M0 M1 M2 M3 th_lo th_up th_d2 vp_lo
      vp_up vp_d2 c w0 (weights.tail.sOf M t_lo) (weights.tail.sOf M t_up) L0sq)
    (ωf : o.a_omega.IsFin) (sf : o.a_s.IsFin)
    {vp S Ap Am vp' S' D cform w' Cp Cm : ℝ}
    (a1 : U1.val ≤ Ap - 49000 * u * (|U1.val| + 1)) (a2 : M1.val ≤ Am - 49000 * u * (|M1.val| + 1))
    (a3 : vp + 240 * u * S ≤ vp_up.val) (a4 : |vp_up.val| ≤ (1 + 20 * u) * S + 1 / 10 ^ 299) (S0 : 0 ≤ S)
    (b1 : vp_lo.val ≤ vp' - 250 * u * S') (b2 : |vp_lo.val| ≤ (1 + 20 * u) * S') (S0' : 0 ≤ S') (D0 : 0 ≤ D)
    (b3 : (1 + 49 * u) * D ≤ th_d2.val) (cf0 : 0 ≤ cform) (b4 : (1 + 7 * u) * cform ≤ c.val)
    (b5 : w' ≤ (1 + u) * w0.val) (b6 : U2.val ≤ Cp - 69000 * u * (|U2.val| + 1))
    (b7 : M2.val ≤ Cm - 69000 * u * (|M2.val| + 1)) :
    PairHeld o.a_omega o.a_s (1 / 4 + Ap + Am - vp) (vp' - D - cform * w' + Cp + Cm) := by
  have con := weights.tail.CertificateCells.coefficient_bounds.contract M (U2 := U2) (th_lo := th_lo)
    (th_up := th_up) (th_d2 := th_d2) (vp_lo := vp_lo) (vp_up := vp_up) ht htu hL hq hU hM hfun hc hw rows0 quiet
  rw [← ho] at con
  obtain ⟨-, -, c3, c4, -, -⟩ := con
  refine ⟨U1.val, M1.val, S, S0, c3 ωf vp S Ap Am a1 a2 a3 a4 S0,
    c4 sf vp' S' D cform w' Cp Cm b1 b2 S0' D0 b3 cf0 b4 b5 b6 b7, ?_⟩
  -- the size of `a_ω`
  have u0 := u_nonneg
  have ue : u = 1 / 9007199254740992 := by unfold u; norm_num
  have e : o.a_omega = M.sub_rn (M.add_rn (M.add_rn (lit M (1 / 4)) U1) M1) vp_up := by rw [ho]; rfl
  rw [e] at ωf ⊢
  obtain ⟨s2f, vf⟩ := sub_rn_isFin_args M ωf
  obtain ⟨s1f, m1f⟩ := add_rn_isFin_args M s2f
  obtain ⟨qf, u1f⟩ := add_rn_isFin_args M s1f
  obtain ⟨-, qv⟩ := weights.tail.quarter_facts M
  have eta : etaMin ≤ u := by
    have e : u = (2 : ℝ) ^ (-53 : ℤ) := by unfold u; norm_num
    rw [e]; unfold etaMin; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
  have step : ∀ y B : ℝ, |y| ≤ B → |M.rn y| ≤ (1 + u) * B + u := by
    intro y B h
    have a := abs_rn_sub_le M y
    have b := abs_sub_abs_le_abs_sub (M.rn y) y
    have c := mul_le_mul_of_nonneg_left h u0
    have := etaMin_pos
    linarith
  have h1 : |(M.add_rn (lit M (1 / 4)) U1).val| ≤ (1 + u) * (1 / 4 + |U1.val|) + u := by
    rw [add_rn_val M s1f, qv]
    exact step _ _ (le_trans (abs_add_le _ _) (by rw [abs_of_nonneg]; norm_num))
  have h2 : |(M.add_rn (M.add_rn (lit M (1 / 4)) U1) M1).val|
      ≤ (1 + u) * ((1 + u) * (1 / 4 + |U1.val|) + u + |M1.val|) + u := by
    rw [add_rn_val M s2f]
    exact step _ _ (le_trans (abs_add_le _ _) (by linarith))
  have h3 : |(M.sub_rn (M.add_rn (M.add_rn (lit M (1 / 4)) U1) M1) vp_up).val|
      ≤ (1 + u) * ((1 + u) * ((1 + u) * (1 / 4 + |U1.val|) + u + |M1.val|) + u
        + ((1 + 20 * u) * S + 1 / 10 ^ 299)) + u := by
    rw [sub_rn_val M ωf]
    exact step _ _ (le_trans (abs_sub _ _) (by linarith))
  refine le_trans h3 ?_
  have a0 := abs_nonneg U1.val
  have b0 := abs_nonneg M1.val
  have tiny : (1 : ℝ) / 10 ^ 299 ≤ 1 / 10 := by
    apply one_div_le_one_div_of_le (by norm_num)
    exact le_trans (by norm_num : (10 : ℝ) ≤ 10 ^ 1) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have u9 : u ≤ 1 / 1000 := by rw [ue]; norm_num
  have m : ∀ z k : ℝ, 0 ≤ z → z ≤ k → (1 + u) * z ≤ (1001 / 1000) * k := fun z k z0 h =>
    mul_le_mul (by linarith) h z0 (by norm_num)
  have k1 := m (1 / 4 + |U1.val|) (1 / 4 + |U1.val|) (by positivity) le_rfl
  have n1 : 0 ≤ (1 + u) * (1 / 4 + |U1.val|) + u + |M1.val| := by positivity
  have k2 := m ((1 + u) * (1 / 4 + |U1.val|) + u + |M1.val|)
    ((1001 / 1000) * (1 / 4 + |U1.val|) + u + |M1.val|) n1 (by linarith)
  have n2 : 0 ≤ (1 + u) * ((1 + u) * (1 / 4 + |U1.val|) + u + |M1.val|) + u
      + ((1 + 20 * u) * S + 1 / 10 ^ 299) := by positivity
  have k4 : (1 + 20 * u) * S ≤ 2 * S := mul_le_mul_of_nonneg_right (by linarith) S0
  have k3 := m _ ((1001 / 1000) * ((1001 / 1000) * (1 / 4 + |U1.val|) + u + |M1.val|) + u + (2 * S + 1 / 10)) n2
    (by linarith)
  linarith

/-- The assumptions of `table_gaps.contract` can hold: all numbers 0, one mesh cell. All five gaps are finite, gap 3
is `≥ 0`, the entries are not `+∞`, and `PairHeld` holds with `Aω = 1`, `As = 1`. -/
example (M : ArithModel) :
    let z : Fin 1 → Float64Val := fun _ => float64Zero
    let g := table_gaps M z z z z z (fun _ => float64Zero)
    (∀ r, (g r).IsFin) ∧ 0 ≤ (g 3).val ∧ float64Zero ≠ .posInf ∧ PairHeld float64Zero float64Zero 1 1 := by
  have z0 : float64Zero.val = 0 := val_float64Zero
  have ue : u = 1 / 9007199254740992 := by unfold u; norm_num
  have r0 : roundRNVal M.rn M.rn_mem 0 = float64Zero := by
    have e : M.rn 0 = 0 := rn_of_isFloat64 M RoundingBallsAux.isFloat64_zero
    have f : (roundRNVal M.rn M.rn_mem 0).IsFin := by
      rw [roundRNVal_isFin_iff M, e, abs_zero]; exact omegaMax_nonneg
    have v : (roundRNVal M.rn M.rn_mem 0).val = 0 := by rw [roundRNVal_val M f, e]
    obtain ⟨x, hx, ex⟩ := exists_finite_of_isFin f
    rw [ex] at v ⊢
    change x = 0 at v
    subst v
    rfl
  have sub0 : M.sub_rn float64Zero float64Zero = float64Zero := by
    rw [sub_rn_finite M isFin_float64Zero isFin_float64Zero, z0, sub_zero, r0]
  have mul0 : M.mul_rn float64Two float64Zero = float64Zero := by
    rw [mul_rn_finite M isFin_float64Two isFin_float64Zero, z0, mul_zero, r0]
  have add0 : M.add_rn float64Zero float64Zero = float64Zero := by
    rw [add_rn_finite M isFin_float64Zero isFin_float64Zero, z0, add_zero, r0]
  have min0 : weights.tail.minZero float64Zero = float64Zero := by
    unfold weights.tail.minZero; split_ifs <;> rfl
  have cm : cell_min (fun _ : Fin 1 => float64Zero) = float64Zero := by
    have h : np_min .posInf float64Zero = float64Zero := by
      unfold np_min
      rw [if_neg (by simp [float64Zero]), if_pos (show float64Zero.lt .posInf from trivial)]
    simpa [cell_min, List.ofFn_succ] using h
  intro z g
  have all : ∀ r, g r = float64Zero := by
    intro r
    fin_cases r <;> simp [g, z, table_gaps, cm, min0, sub0, mul0, add0]
  refine ⟨fun r => by rw [all r]; exact isFin_float64Zero, by rw [all 3, z0], by simp [float64Zero], ?_⟩
  refine ⟨0, 0, 0, le_rfl, ?_, ?_, ?_⟩ <;> simp only [z0, ue] <;> norm_num

section
open final

/-! ### `certificate`, lines 183-403

The definition and the proof are in the helper `ClausesCertificate.lean`; the instance on which the assumptions hold
together is in `ClausesCertificateExample.lean`. -/

/-- **`certificate`** (page, conclusions 1-7; what is left out is said in the helper). If the truth value is true: the
fractions are not below the values
(`Upper`), satisfy the inequalities for them and for the fixed pair (`Clauses`), the 54 tests hold with the constant
`2/√3` (`Tests`), the stated numbers satisfy theirs (`StatedBounds`), (N5) holds for the fraction `R`, and the
statements (e1)-(e7) of `last_inequalities` hold, also with the fractions (`Meaning`), and the fractions `D`, `D0` and
the stated inclusions contain the charge of the pins (`Charged`). -/
theorem certificate.contract {k L : ℕ} (X : last_inequalities.Input k L) (az : Fin k → ℝ) (eps_s : ℝ)
    (o : Certificate k) (out : o ∈ certificate X az eps_s) (passed : o.passed = true) :
    Upper (sob X) az o.B o.pin o.F ∧ Clauses (sob X) o.B o.F eps_s ∧ last_inequalities.Tests (sob X) o.B ∧
    StatedBounds (sharp X) o.B3 ∧ 2 * o.F.R / √X.w0 < X.gradW_lower ∧
    last_inequalities.rho (sob X) ≤ 59 / 250000 ∧ last_inequalities.S_3 (sharp X) ≤ 2 / √3 ∧
    ∀ (GH G0 : Fin k → Fin k → ℝ) (N_D : Fin k → ℝ) (rho_star : ℝ),
      last_inequalities.Stages (sob X) GH G0 N_D rho_star → X.d_sup = 0 →
      last_inequalities.Concludes (sob X) o.B N_D rho_star ∧ Meaning (sob X) o.F ∧ Charged X az o.F N_D rho_star :=
  certificate.core X az eps_s o out passed

/-- A result exists if both calls of `last_inequalities` pass their own tests. -/
theorem certificate.exists_result {k L : ℕ} (X : last_inequalities.Input k L) (az : Fin k → ℝ) (eps_s : ℝ)
    (h2 : last_inequalities.Requires (sob X)) (h3 : last_inequalities.Requires (sharp X)) :
    ∃ o, o ∈ certificate X az eps_s :=
  certificate.exists_core X az eps_s h2 h3

end

end checks.clauses

#print axioms checks.clauses.double_above.contract
#print axioms checks.clauses.double_above.nearest
#print axioms checks.clauses.first_radial_row.contract
#print axioms checks.clauses.upper_double.contract
#print axioms checks.clauses.beyond_square.contract
#print axioms checks.clauses.weights_run.contract
#print axioms checks.clauses.table_gaps.contract
#print axioms checks.clauses.pairHeld_of_coefficient_bounds
#print axioms checks.clauses.certificate.contract
