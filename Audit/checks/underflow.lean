import Audit.Common.Float
import Audit.Common.Prog
import NSOrbit.Proofs.KitFloat

/-!
# `checks/underflow.py`: `_note`, `checked_single.single`

Page: `underflow.md`. `_note` is one step of the rerun of the scalars: the record of one operation (lines 40-49).
`single` is the rounding to single precision with its test (lines 176-180).

Outside Lean: the class `Followed` and its four operations, `cell_range`, which calls are followed, the storing and
joining of the records, and the test of `merged` on them.
-/

open NSOrbit NSOrbit.KitFloat Common
open scoped Classical

namespace checks.underflow

/-! ## `_note` (lines 40-49) -/

/-- The list `_NOTE`: smallest size `s`, largest size `g`, number `z` of zeros with operands that are not 0, count
`N`. -/
structure Record where
  s : Float64Val
  g : Float64Val
  z : ℕ
  N : ℕ

/-- The start value `[math.inf, 0., 0, 0]`. -/
def start : Record := ⟨.posInf, float64Zero, 0, 0⟩

/-- `_note`, lines 40-49. `value` is the result of one operation on doubles. The first output is the returned value,
the same double (in the class `Followed`); the second is the changed record. `size == size` is false exactly for "not a
number". -/
noncomputable def _note (r : Record) (value : Float64Val) (operands_nonzero : Bool) : Float64Val × Record :=
  let size := value.abs
  let s := if size ≠ float64Zero ∧ size.lt r.s then size else r.s
  let z := if size = float64Zero then r.z + operands_nonzero.toNat else r.z
  let g := if ¬ size.le r.g then (if size = .nan then .posInf else size) else r.g
  (value, ⟨s, g, z, r.N + 1⟩)

/-- The record after a sequence of calls since the start value. -/
noncomputable def record (calls : List (Float64Val × Bool)) : Record :=
  calls.foldl (fun r c => (_note r c.1 c.2).2) start

private lemma abs_eq_zero_iff (v : Float64Val) : v.abs = float64Zero ↔ v.IsFin ∧ v.val = 0 := by
  cases v <;> simp [Float64Val.abs, float64Zero, Float64Val.IsFin, Float64Val.val]

/-- What holds for the record after the calls `l`. -/
private structure Inv (l : List (Float64Val × Bool)) (r : Record) : Prop where
  count : r.N = l.length
  g_kind : r.g = .posInf ∨ r.g.IsFin
  s_kind : r.s = .posInf ∨ r.s.IsFin
  zero : r.z = 0 → ∀ c ∈ l, c.1.IsFin → c.1.val = 0 → c.2 = false
  large : r.g.IsFin → ∀ c ∈ l, c.1.IsFin ∧ |c.1.val| ≤ r.g.val
  small : ∀ c ∈ l, c.1.IsFin → c.1.val ≠ 0 → r.s.IsFin ∧ r.s.val ≤ |c.1.val|

private lemma inv_step {l : List (Float64Val × Bool)} {r : Record} (h : Inv l r) (c : Float64Val × Bool) :
    Inv (l ++ [c]) (_note r c.1 c.2).2 := by
  obtain ⟨v, f⟩ := c
  -- the new `g`: kind, not below the old one, and not below the size of `v` if finite
  have G : ∀ g' : Float64Val, g' = (if ¬ v.abs.le r.g then (if v.abs = .nan then .posInf else v.abs) else r.g) →
      (g' = .posInf ∨ g'.IsFin) ∧ (g'.IsFin → v.IsFin ∧ |v.val| ≤ g'.val ∧ (r.g.IsFin ∧ r.g.val ≤ g'.val)) := by
    intro g' e
    rcases h.g_kind with k | k
    · have e' : g' = .posInf := by
        rw [e, k]
        rcases v with ⟨x, hx⟩ | _ | _ | _ <;> simp [Float64Val.abs, Float64Val.le]
      exact ⟨Or.inl e', fun c => by rw [e'] at c; exact c.elim⟩
    · obtain ⟨y, hy, ey⟩ := exists_finite_of_isFin k
      rcases v with ⟨x, hx⟩ | _ | _ | _
      · by_cases c : |x| ≤ y
        · have e' : g' = r.g := by
            rw [e, ey]
            exact if_neg (not_not_intro c)
          rw [e', ey]
          exact ⟨Or.inr trivial, fun _ => ⟨trivial, c, trivial, le_rfl⟩⟩
        · have e' : g' = (Float64Val.finite x hx).abs := by
            rw [e, ey, if_pos (show ¬ (Float64Val.finite x hx).abs.le (.finite y hy) from c),
              if_neg (by simp [Float64Val.abs])]
          rw [e', ey]
          exact ⟨Or.inr trivial, fun _ => ⟨trivial, le_rfl, trivial, (not_le.1 c).le⟩⟩
      all_goals
        have e' : g' = .posInf := by
          rw [e, ey]
          simp [Float64Val.abs, Float64Val.le]
        exact ⟨Or.inl e', fun c => by rw [e'] at c; exact c.elim⟩
  -- the new `s`: kind, not above the old one, and not above the size of `v` if finite and not 0
  have S : ∀ s' : Float64Val, s' = (if v.abs ≠ float64Zero ∧ v.abs.lt r.s then v.abs else r.s) →
      (s' = .posInf ∨ s'.IsFin) ∧ (r.s.IsFin → s'.IsFin ∧ s'.val ≤ r.s.val) ∧
      (v.IsFin → v.val ≠ 0 → s'.IsFin ∧ s'.val ≤ |v.val|) := by
    intro s' e
    by_cases c : v.abs ≠ float64Zero ∧ v.abs.lt r.s
    · rw [if_pos c] at e
      subst e
      obtain ⟨-, lt⟩ := c
      rcases v with ⟨x, hx⟩ | _ | _ | _
      · refine ⟨Or.inr trivial, fun k => ?_, fun _ _ => ⟨trivial, le_rfl⟩⟩
        obtain ⟨y, hy, ey⟩ := exists_finite_of_isFin k
        rw [ey] at lt ⊢
        exact ⟨trivial, le_of_lt lt⟩
      all_goals
        rcases h.s_kind with k | k
        · rw [k] at lt; exact lt.elim
        · obtain ⟨y, hy, ey⟩ := exists_finite_of_isFin k
          rw [ey] at lt; exact lt.elim
    · rw [if_neg c] at e
      subst e
      refine ⟨h.s_kind, fun k => ⟨k, le_rfl⟩, fun fv nz => ?_⟩
      obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin fv
      have nz' : (Float64Val.finite x hx).abs ≠ float64Zero := fun e => nz ((abs_eq_zero_iff _).1 e).2
      have nlt : ¬ (Float64Val.finite x hx).abs.lt r.s := fun l => c ⟨nz', l⟩
      rcases h.s_kind with k | k
      · rw [k] at nlt; exact (nlt trivial).elim
      · obtain ⟨y, hy, ey⟩ := exists_finite_of_isFin k
        rw [ey] at nlt ⊢
        exact ⟨trivial, not_lt.1 nlt⟩
  obtain ⟨gk, gv⟩ := G _ rfl
  obtain ⟨sk, sold, snew⟩ := S _ rfl
  refine
    { count := by simp [_note, h.count]
      g_kind := gk
      s_kind := sk
      zero := ?_
      large := ?_
      small := ?_ }
  · intro z0 c hc fin val
    have z0' : (if v.abs = float64Zero then r.z + f.toNat else r.z) = 0 := z0
    have old : r.z = 0 := by
      split_ifs at z0' <;> omega
    rcases List.mem_append.1 hc with hc | hc
    · exact h.zero old c hc fin val
    · rw [List.mem_singleton] at hc
      subst hc
      rw [if_pos ((abs_eq_zero_iff v).2 ⟨fin, val⟩)] at z0'
      cases f
      · rfl
      · simp at z0'
  · intro fin c hc
    obtain ⟨fv, av, fg, le⟩ := gv fin
    rcases List.mem_append.1 hc with hc | hc
    · obtain ⟨a, b⟩ := h.large fg c hc
      exact ⟨a, b.trans le⟩
    · rw [List.mem_singleton] at hc
      subst hc
      exact ⟨fv, av⟩
  · intro c hc fin nz
    rcases List.mem_append.1 hc with hc | hc
    · obtain ⟨a, b⟩ := h.small c hc fin nz
      obtain ⟨a', b'⟩ := sold a
      exact ⟨a', b'.trans b⟩
    · rw [List.mem_singleton] at hc
      subst hc
      exact snew fin nz

private lemma inv_record (calls : List (Float64Val × Bool)) : Inv calls (record calls) := by
  induction calls using List.reverseRecOn with
  | nil =>
    exact ⟨rfl, Or.inr isFin_float64Zero, Or.inl rfl, fun _ c hc => by simp at hc,
      fun _ c hc => by simp at hc, fun c hc => by simp at hc⟩
  | append_singleton l c ih =>
    have e : record (l ++ [c]) = (_note (record l) c.1 c.2).2 := by
      simp [record, List.foldl_append]
    rw [e]
    exact inv_step ih c

/-- **`_note`** (page, `_note`). One call returns the same double and counts one. After any sequence of calls since the
start value: if `z = 0` and the largest size `g` is finite, then every noted value is finite; every noted value that is
not 0 has a size between `s` and `g`; and a noted 0 had an operand 0 (the flag was false). -/
theorem _note.contract (calls : List (Float64Val × Bool)) (z0 : (record calls).z = 0)
    (g_fin : (record calls).g.IsFin) :
    (∀ r v f, (_note r v f).1 = v ∧ (_note r v f).2.N = r.N + 1) ∧
    (record calls).N = calls.length ∧
    ∀ c ∈ calls, c.1.IsFin ∧ |c.1.val| ≤ (record calls).g.val ∧
      (c.1.val ≠ 0 → (record calls).s.IsFin ∧ (record calls).s.val ≤ |c.1.val|) ∧
      (c.1.val = 0 → c.2 = false) := by
  have h := inv_record calls
  refine ⟨fun _ _ _ => ⟨rfl, rfl⟩, h.count, fun c hc => ?_⟩
  obtain ⟨fin, le⟩ := h.large g_fin c hc
  exact ⟨fin, le, h.small c hc fin, h.zero z0 c hc fin⟩

/-- The assumptions of `_note.contract` can be met, with a value that is noted: one call with the value 1. -/
example : (record [(float64One, true)]).z = 0 ∧ (record [(float64One, true)]).g.IsFin := by
  have e : (record [(float64One, true)]) = (_note start float64One true).2 := rfl
  have a : float64One.abs = float64One := by
    unfold float64One Float64Val.abs
    simp
  have nz : float64One ≠ float64Zero := fun h => by
    have := congrArg Float64Val.val h
    rw [val_float64One, val_float64Zero] at this
    exact one_ne_zero this
  have nle : ¬ float64One.le float64Zero := by
    change ¬ (1 : ℝ) ≤ 0
    norm_num
  have nan : float64One ≠ .nan := by unfold float64One; simp
  rw [e]
  unfold _note start
  simp only [a, if_neg nz, if_pos nle, if_neg nan]
  exact ⟨trivial, isFin_float64One⟩

/-! ## `checked_single.single` (lines 176-180) -/

/-- `float(numpy.float32(v))` (`cells/leaf_setup.py:24-26`, `cells/charges.py:38-40`): `v` rounded to 24 digits
(IEEE 754), infinite from `2^128` on. A number of 32 bits is held as the equal number of 64 bits. -/
noncomputable def binary32 (M : ArithModel) : Float64Val → Float64Val
  | .finite v _ =>
      if h : |M.rn32 v| < (2 : ℝ) ^ (128 : ℤ) then
        .finite (M.rn32 v) (by
          obtain ⟨n, e, hn, he, hx⟩ := M.rn32_mem v
          refine ⟨⟨n, e, le_trans hn (by norm_num), le_trans (by norm_num) he, hx⟩, ?_⟩
          obtain ⟨k, hk⟩ : ∃ k : ℤ, k = 1023 := ⟨_, rfl⟩
          have big : (2 : ℝ) ^ (128 : ℤ) ≤ (2 : ℝ) ^ (1023 : ℤ) :=
            zpow_le_zpow_right₀ (by norm_num) (by norm_num)
          exact le_trans h.le (le_trans big (two_zpow_le_omegaMax le_rfl)))
      else if 0 < M.rn32 v then .posInf else .negInf
  | x => x

/-- The module constant `SINGLE_FLOOR`: the double nearest to `10⁻³⁰`. -/
noncomputable def SINGLE_FLOOR (M : ArithModel) : Float64Val := lit M (1 / 10 ^ 30)

/-- `checked_single(rounding).single(v)`, lines 176-180, for `rounding` the function `single` of `cells/charges.py`.
`(r == 0) == (v == 0)` and `r == 0 or abs(r) > SINGLE_FLOOR` are the two tests. A double equals 0 exactly if it is the
stored zero (the sign of zero is not kept; "not a number" equals nothing). The record is not touched. -/
noncomputable def checked_single.single (M : ArithModel) (v : Float64Val) : Prog Float64Val := do
  let r := binary32 M v
  Prog.require ((r = float64Zero ↔ v = float64Zero) ∧
    (r = float64Zero ∨ Float64Val.lt (SINGLE_FLOOR M) r.abs))
  pure r

/-- The double `1e-30` is not below `10^-30`. -/
private lemma floor_above (M : ArithModel) : (1 : ℝ) / 10 ^ 30 ≤ M.rn (1 / 10 ^ 30) := by
  have du : IsFloat64Unbounded ((5708990770823840 : ℤ) * (2 : ℝ) ^ (-152 : ℤ)) :=
    isFloat64Unbounded_dyadic (by norm_num) (by norm_num)
  have xd : (1 : ℝ) / 10 ^ 30 ≤ (5708990770823840 : ℤ) * (2 : ℝ) ^ (-152 : ℤ) := by norm_num
  have near := M.rn_nearest (1 / 10 ^ 30) _ du
  rw [abs_of_nonneg (sub_nonneg.2 xd)] at near
  by_contra c
  rw [not_le] at c
  rw [abs_of_nonpos (by linarith)] at near
  have low : (2 : ℝ) ^ (-100 : ℤ) ≤ M.rn (1 / 10 ^ 30) := by
    have h : (2 : ℝ) ^ (-100 : ℤ) + (5708990770823840 : ℤ) * (2 : ℝ) ^ (-152 : ℤ) ≤ 2 * (1 / 10 ^ 30) := by
      norm_num
    linarith
  -- a double from `2^-100` on is a whole multiple of `2^-152`
  obtain ⟨m, e, hm, -, hy⟩ := M.rn_mem (1 / 10 ^ 30)
  have he : -152 ≤ e := by
    by_contra h
    have h1 : (2 : ℝ) ^ e ≤ (2 : ℝ) ^ (-153 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : (m : ℝ) ≤ 2 ^ 53 - 1 := by exact_mod_cast (abs_le.1 hm).2
    have h3 : (m : ℝ) * (2 : ℝ) ^ e ≤ (2 ^ 53 - 1) * (2 : ℝ) ^ (-153 : ℤ) :=
      mul_le_mul h2 h1 (by positivity) (by norm_num)
    have h4 : ((2 : ℝ) ^ 53 - 1) * (2 : ℝ) ^ (-153 : ℤ) < (2 : ℝ) ^ (-100 : ℤ) := by norm_num
    have h5 : M.rn (1 / 10 ^ 30) ≤ ((2 : ℝ) ^ 53 - 1) * (2 : ℝ) ^ (-153 : ℤ) := le_of_eq_of_le hy h3
    exact lt_irrefl _ (lt_of_le_of_lt (low.trans h5) h4)
  obtain ⟨j, hj⟩ := Int.le.dest he
  have mult : M.rn (1 / 10 ^ 30) = ((m * 2 ^ j : ℤ) : ℝ) * (2 : ℝ) ^ (-152 : ℤ) := by
    rw [hy, ← hj, zpow_add₀ (two_ne_zero' ℝ), zpow_natCast]
    push_cast; ring
  have pos : (0 : ℝ) < (2 : ℝ) ^ (-152 : ℤ) := by positivity
  have lt : ((m * 2 ^ j : ℤ) : ℝ) * (2 : ℝ) ^ (-152 : ℤ)
      < ((5708990770823840 : ℤ) : ℝ) * (2 : ℝ) ^ (-152 : ℤ) := by
    rw [← mult]; exact lt_of_lt_of_le c xd
  have ltz : m * 2 ^ j < 5708990770823840 := by
    exact_mod_cast lt_of_mul_lt_mul_right lt pos.le
  have le1 : ((m * 2 ^ j : ℤ) : ℝ) ≤ (5708990770823839 : ℤ) := by exact_mod_cast (by omega : m * 2 ^ j ≤ 5708990770823839)
  have le2 := mul_le_mul_of_nonneg_right le1 pos.le
  rw [← mult] at le2
  have h : ((5708990770823839 : ℤ) : ℝ) * (2 : ℝ) ^ (-152 : ℤ) + (5708990770823840 : ℤ) * (2 : ℝ) ^ (-152 : ℤ)
      < 2 * (1 / 10 ^ 30) := by norm_num
  linarith

private lemma floor_val (M : ArithModel) :
    (SINGLE_FLOOR M).IsFin ∧ (1 : ℝ) / 10 ^ 30 ≤ (SINGLE_FLOOR M).val := by
  obtain ⟨f, v⟩ := lit_val M (x := 1 / 10 ^ 30) (by
    rw [abs_of_nonneg (by positivity)]; exact le_trans (by norm_num) one_le_omegaMax)
  exact ⟨f, by rw [SINGLE_FLOOR, v]; exact floor_above M⟩

/-- **`checked_single.single`** (page). If the call returns `r`: `r` is the double of the inner rounding; it is 0
exactly if `v` is 0; if it is not 0 it is `+∞`, `-∞` or of size above `10^-30`; and `v` is not "not a number". An
infinite `r` is not refused (example below). -/
theorem checked_single.single.contract (M : ArithModel) (v r : Float64Val)
    (out : r ∈ checked_single.single M v) :
    r = binary32 M v ∧ (r = float64Zero ↔ v = float64Zero) ∧
    (r ≠ float64Zero → r = .posInf ∨ r = .negInf ∨ (r.IsFin ∧ (1 : ℝ) / 10 ^ 30 < |r.val|)) ∧
    v ≠ .nan := by
  obtain ⟨_, t, out⟩ := Prog.mem_bind.1 out
  rw [Prog.mem_require] at t
  obtain rfl := Prog.mem_pure.1 out
  obtain ⟨zero, large⟩ := t
  obtain ⟨ff, fv⟩ := floor_val M
  obtain ⟨s, hs, es⟩ := exists_finite_of_isFin ff
  have sv : (1 : ℝ) / 10 ^ 30 ≤ s := by rw [es] at fv; exact fv
  refine ⟨rfl, zero, fun nz => ?_, fun nan => ?_⟩
  · have l := large.resolve_left nz
    rw [es] at l
    rcases h : binary32 M v with ⟨x, hx⟩ | _ | _ | _
    · rw [h] at l
      refine Or.inr (Or.inr ⟨trivial, lt_of_le_of_lt sv ?_⟩)
      exact l
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · rw [h] at l
      exact l.elim
  · subst nan
    have b : binary32 M .nan = .nan := rfl
    have n0 : (Float64Val.nan) ≠ float64Zero := by simp [float64Zero]
    rw [b] at large
    have l := large.resolve_left n0
    rw [es] at l
    exact l

private lemma rn32_self (M : ArithModel) {x : ℝ} (hx : IsFloat32Unbounded x) : M.rn32 x = x := by
  have h := M.rn32_nearest x x hx
  rw [sub_self, abs_zero] at h
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h)

private lemma binary32_small (M : ArithModel) {v : ℝ} (hv : IsFloat64 v) (h : M.rn32 v = v)
    (small : |v| < (2 : ℝ) ^ (128 : ℤ)) : binary32 M (.finite v hv) = .finite v hv := by
  simp only [binary32]
  rw [dif_pos (by rw [h]; exact small)]
  congr

/-- A result exists: the zero passes; 1 passes; and `2^200` passes with the result `+∞`. -/
theorem checked_single.single.exists_result (M : ArithModel) :
    float64Zero ∈ checked_single.single M float64Zero ∧
    float64One ∈ checked_single.single M float64One ∧
    ∃ v : Float64Val, v.IsFin ∧ Float64Val.posInf ∈ checked_single.single M v := by
  obtain ⟨ff, fv⟩ := floor_val M
  obtain ⟨s, hs, es⟩ := exists_finite_of_isFin ff
  have s1 : s < 1 := by
    have h : (SINGLE_FLOOR M).val = M.rn (1 / 10 ^ 30) := (lit_val M (x := 1 / 10 ^ 30) (by
      rw [abs_of_nonneg (by positivity)]; exact le_trans (by norm_num) one_le_omegaMax)).2
    have h2 : M.rn (1 / 10 ^ 30) ≤ (2 : ℝ) ^ (-1 : ℤ) :=
      rn_le_of_le M (isFloat64Unbounded_zpow (by norm_num)) (by norm_num)
    rw [es] at h
    change s = _ at h
    rw [h]
    exact lt_of_le_of_lt h2 (by norm_num)
  have z32 : M.rn32 0 = 0 := rn32_self M ⟨0, 0, by norm_num, by norm_num, by norm_num⟩
  have o32 : M.rn32 1 = 1 := rn32_self M ⟨1, 0, by norm_num, by norm_num, by norm_num⟩
  have b0 : binary32 M float64Zero = float64Zero :=
    binary32_small M _ z32 (by rw [abs_zero]; positivity)
  have b1 : binary32 M float64One = float64One :=
    binary32_small M _ o32 (by rw [abs_one]; exact one_lt_zpow₀ one_lt_two (by norm_num))
  have one_ne : float64One ≠ float64Zero := fun h => by
    have := congrArg Float64Val.val h
    rw [val_float64One, val_float64Zero] at this
    exact one_ne_zero this
  refine ⟨?_, ?_, ?_⟩
  · refine Prog.mem_bind.2 ⟨(), ?_, Prog.mem_pure.2 b0.symm⟩
    rw [Prog.mem_require, b0]
    exact ⟨Iff.rfl, Or.inl rfl⟩
  · refine Prog.mem_bind.2 ⟨(), ?_, Prog.mem_pure.2 b1.symm⟩
    rw [Prog.mem_require, b1]
    refine ⟨Iff.rfl, Or.inr ?_⟩
    have a : float64One.abs = float64One := by
      unfold float64One Float64Val.abs
      simp
    rw [a, es]
    exact s1
  · have big : IsFloat64 ((2 : ℝ) ^ (200 : ℤ)) := isFloat64_zpow (by norm_num) (by norm_num)
    have b32 : M.rn32 ((2 : ℝ) ^ (200 : ℤ)) = (2 : ℝ) ^ (200 : ℤ) :=
      rn32_self M ⟨1, 200, by norm_num, by norm_num, by norm_num⟩
    have big128 : ¬ |M.rn32 ((2 : ℝ) ^ (200 : ℤ))| < (2 : ℝ) ^ (128 : ℤ) := by
      rw [b32, abs_of_pos (by positivity), not_lt]
      exact zpow_le_zpow_right₀ one_le_two (by norm_num)
    have b : binary32 M (.finite _ big) = .posInf := by
      simp only [binary32]
      rw [dif_neg big128, if_pos (by rw [b32]; positivity)]
    refine ⟨.finite _ big, trivial, Prog.mem_bind.2 ⟨(), ?_, Prog.mem_pure.2 b.symm⟩⟩
    rw [Prog.mem_require, b]
    have n1 : (Float64Val.posInf) ≠ float64Zero := by simp [float64Zero]
    have n2 : (Float64Val.finite _ big) ≠ float64Zero := fun h => by
      have := congrArg Float64Val.val h
      rw [val_float64Zero] at this
      exact (zpow_pos two_pos (200 : ℤ)).ne' this
    refine ⟨⟨fun h => (n1 h).elim, fun h => (n2 h).elim⟩, Or.inr ?_⟩
    have a : Float64Val.posInf.abs = .posInf := rfl
    rw [a, es]
    exact trivial

end checks.underflow

#print axioms checks.underflow._note.contract
#print axioms checks.underflow.checked_single.single.contract
