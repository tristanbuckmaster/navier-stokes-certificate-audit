import Audit.Common.FactorAux

/-!
# `elimination/factor.py`

Page: `factor.md`. `M` is the rounded arithmetic of the card.

For each function: a definition that follows its steps, and one theorem `name.contract` for what the page concludes.
A call of another function of the program is an argument of the definition; what its page concludes is then a named
hypothesis of the contract.

A "place" is a pair (row, column) of numbers. One subtraction of `crt_tile` at a place is `sub Z V`: the pairs that it
may leave when it takes the number `Z` off the pair `V`.

Helper definitions and lemmas are in `Audit/Common/FactorAux.lean`.

The dense way (`_Sweep.diagonal`, `_Sweep.panel`, what they give to `_Sweep.recurse` as `leaf_spec`, and
`eliminate_front_dense`): a state of one pass holds what the program holds (the factor, the signs, the pairs, the sums)
and, for the proof only, the list of the numbers subtracted at each place and the exact sums `gD`, `gB`, `gC` of the
moduli of the high words. Calls of other functions are arguments; what their pages conclude are the hypotheses `OneSub`
(`crt_tile`), `AbsSame`, `AbsRect` (`abs_sums`) and `Quantised` (`to_integers`, `residues_of`).

The packed way (`pivot_tiles`, `rows_of_x`, `schur_complement`): one step each, as `LEAN_SCOPE.md` names it: the arithmetic
of one own row (one place in `schur_complement`). Passes, buffers, streams, gathering and storing are not modelled.
`TileElimination.eliminate`, the sums of `abs_sums` and the scaling kernel are callees with named hypotheses.
`PackedFront.conclude_packed` puts the three results into `PackedFront.conclude.contract`.
The sum of the residuals below the tile is new for every chunk in `pivot_tiles` (`factor.py:837-841`); in `rows_of_x`
one sum goes through all chunks and is added to `r` once (`factor.py:928-951`).
-/

open NSOrbit NSOrbit.KitFloat Common

namespace elimination.factor

section Lists

open NSOrbit NSOrbit.KitFloat Common
open NSOrbit.Rnd2aDefs (cutRange middleOf ceilDiv)
open scoped BigOperators ComplexConjugate


open elimination.stored_forms (SUM_FACTOR UNDERFLOW_FLOOR)

open arith.residue_product (exact_pow2)

open arith.kernels.front_kernels (diag_add_kernel)

open arith.kernels.balls (Memory)

/-- `pending_surplus`. `forms` are the parts, in the order of line 563. For a part `S`, `S i` is what it has for the
unknown at place `i` of `ids`: its loss and its exponent, or nothing (lines 563-564; a part has an unknown at most
once, test `elimination/stored_forms.py:538`). `e i` is the exponent of the front. Result: the entry `i` of the output. -/
noncomputable def pending_surplus (M : ArithModel) (forms : List (ℕ → Option (Float64Val × ℤ))) (e : ℕ → ℤ)
    (i : ℕ) : Float64Val :=
  let p_sum := forms.foldl (fun acc S => (S i).elim acc fun t => M.add_rn acc (pending_term M (e i) t)) float64Zero
  M.add_rn (M.mul_rn p_sum SUM_FACTOR) UNDERFLOW_FLOOR

private lemma pending_term_bounds (M : ArithModel) {e : ℤ} {t : Float64Val × ℤ} (h0 : NonNegOrInf t.1)
    (hu : -304 ≤ t.2 - e ∨ t.1.val ≤ 2 ^ (150 : ℤ)) (fin : (pending_term M e t).IsFin) :
    t.1.IsFin ∧ 0 ≤ (pending_term M e t).val ∧
      (1 - u) * (t.1.val * (4 : ℝ) ^ (t.2 - e)) - 2 ^ (-926 : ℤ) ≤ (pending_term M e t).val := by
  have ha := mul_rn_isFin_args M fin
  have hv := mul_rn_val M fin
  have s0 : 0 ≤ t.1.val := h0.2 ha.1
  have four : (4 : ℝ) ^ (t.2 - e) = 2 ^ (2 * (t.2 - e)) := by
    rw [zpow_mul]; norm_num
  have x0 : 0 ≤ t.1.val * (4 : ℝ) ^ (t.2 - e) := mul_nonneg s0 (zpow_nonneg (by norm_num) _)
  have tiny : etaMin / 2 ≤ (2 : ℝ) ^ (-926 : ℤ) := by
    have h1 : etaMin ≤ (2 : ℝ) ^ (-926 : ℤ) := by
      unfold etaMin; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (-926 : ℤ) := zpow_nonneg (by norm_num) _
    linarith
  obtain ⟨mid, low, high, -, -⟩ := arith.residue_product.exact_pow2.contract (2 * (t.2 - e))
  change (pending_term M e t).val = _ at hv
  refine ⟨ha.1, ?_, ?_⟩
  · rw [hv]
    refine rn_nonneg M (mul_nonneg s0 ?_)
    by_cases h1 : -1074 ≤ 2 * (t.2 - e)
    · by_cases h2 : 2 * (t.2 - e) ≤ 1023
      · rw [(mid h1 h2).2]; exact zpow_nonneg (by norm_num) _
      · have := ha.2
        rw [high (by omega)] at this
        exact this.elim
    · rw [low (by omega), val_float64Zero]
  by_cases h1 : -1074 ≤ 2 * (t.2 - e)
  · by_cases h2 : 2 * (t.2 - e) ≤ 1023
    · rw [hv, (mid h1 h2).2, ← four]
      have := rn_ge M x0
      linarith
    · have := ha.2
      rw [high (by omega)] at this
      exact this.elim
  · have s150 : t.1.val ≤ 2 ^ (150 : ℤ) := hu.resolve_left (by omega)
    have p : (4 : ℝ) ^ (t.2 - e) ≤ 2 ^ (-1076 : ℤ) := by
      rw [four]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have q : t.1.val * (4 : ℝ) ^ (t.2 - e) ≤ 2 ^ (-926 : ℤ) := by
      refine (mul_le_mul s150 p (zpow_nonneg (by norm_num) _) (zpow_nonneg (by norm_num) _)).trans_eq ?_
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    rw [hv, low (by omega), val_float64Zero, mul_zero, rn_zero]
    have h3 : (1 - u) * (t.1.val * (4 : ℝ) ^ (t.2 - e)) ≤ t.1.val * (4 : ℝ) ^ (t.2 - e) :=
      mul_le_of_le_one_left x0 (by linarith [u_nonneg])
    linarith

/-- **`pending_surplus`** (lines 560-566; page, `pending_surplus`). If the output is finite, then all losses that went
into it are finite, it is at least `(1 + 2^-31)` times the exact loss `p`, and it is at least `2^-900`.
`sur_nonneg`: the makers of a part (page, Assumes, second item). `no_underflow`: the test
`elimination/kernels/factor.cu:202-205` (page, third item). `few`: at most `2^20` parts, on this data (no line tests it;
page, Open). -/
theorem pending_surplus.contract (M : ArithModel) (forms : List (ℕ → Option (Float64Val × ℤ))) (e : ℕ → ℤ) (i : ℕ)
    (sur_nonneg : ∀ S ∈ forms, ∀ t, S i = some t → NonNegOrInf t.1)
    (no_underflow : ∀ S ∈ forms, ∀ t, S i = some t → -304 ≤ t.2 - e i ∨ t.1.val ≤ 2 ^ (150 : ℤ))
    (few : forms.length ≤ 2 ^ 20)
    (fin : (pending_surplus M forms e i).IsFin) :
    (∀ S ∈ forms, ∀ t, S i = some t → t.1.IsFin) ∧
    (1 + 2 ^ (-31 : ℤ)) * ((forms.filterMap fun S => S i).map fun t => t.1.val * (4 : ℝ) ^ (t.2 - e i)).sum
      ≤ (pending_surplus M forms e i).val ∧
    (2 : ℝ) ^ (-900 : ℤ) ≤ (pending_surplus M forms e i).val := by
  set terms := forms.filterMap fun S => S i with hterms
  have mem : ∀ t, t ∈ terms ↔ ∃ S ∈ forms, S i = some t := fun t => List.mem_filterMap
  have len : terms.length ≤ 2 ^ 20 := (List.length_filterMap_le _ _).trans few
  set S := terms.foldl (fun acc t => M.add_rn acc (pending_term M (e i) t)) float64Zero with hS
  have val : pending_surplus M forms e i = M.add_rn (M.mul_rn S SUM_FACTOR) UNDERFLOW_FLOOR := by
    unfold pending_surplus
    rw [hS, hterms, ← fold_parts]
  rw [val] at fin ⊢
  set s1 := M.mul_rn S SUM_FACTOR with hs1
  have f1 := add_rn_isFin_args M fin
  have f2 := mul_rn_isFin_args M (a := S) (b := SUM_FACTOR) f1.1
  have f3 := (foldl_add_rn_isFin_args M terms (pending_term M (e i)) float64Zero f2.1).2
  have each : ∀ t ∈ terms, t.1.IsFin ∧ 0 ≤ (pending_term M (e i) t).val ∧
      (1 - u) * (t.1.val * (4 : ℝ) ^ (t.2 - e i)) - 2 ^ (-926 : ℤ) ≤ (pending_term M (e i) t).val := by
    intro t ht
    obtain ⟨F, hF, h⟩ := (mem t).1 ht
    exact pending_term_bounds M (sur_nonneg F hF t h) (no_underflow F hF t h) (f3 t ht)
  set P := (terms.map fun t => t.1.val * (4 : ℝ) ^ (t.2 - e i)).sum with hP
  have P0 : 0 ≤ P := by
    refine List.sum_nonneg fun x hx => ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    obtain ⟨F, hF, h⟩ := (mem t).1 ht
    exact mul_nonneg ((sur_nonneg F hF t h).2 (each t ht).1) (zpow_nonneg (by norm_num) _)
  set T := (terms.map fun t => (pending_term M (e i) t).val).sum with hT
  have T0 : 0 ≤ T := by
    refine List.sum_nonneg fun x hx => ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    exact (each t ht).2.1
  have c906 : (terms.length : ℝ) * (2 : ℝ) ^ (-926 : ℤ) ≤ (2 : ℝ) ^ (-906 : ℤ) := by
    have h1 : (terms.length : ℝ) ≤ (2 : ℝ) ^ (20 : ℤ) := by exact_mod_cast len
    refine (mul_le_mul_of_nonneg_right h1 (zpow_nonneg (by norm_num) _)).trans_eq ?_
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  have low : (1 - u) * P - 2 ^ (-906 : ℤ) ≤ T :=
    le_trans (by linarith) (sum_lower_shift _ _ _ _ terms fun t ht => (each t ht).2.2)
  have pow33 : 1 - (2 : ℝ) ^ (-33 : ℤ) ≤ (1 - u) ^ terms.length := by
    refine le_trans ?_ (bernoulli_one_sub_u terms.length)
    have h1 : (terms.length : ℝ) ≤ (2 : ℝ) ^ 20 := by exact_mod_cast len
    have h2 : (terms.length : ℝ) * u ≤ (2 : ℝ) ^ 20 * u := mul_le_mul_of_nonneg_right h1 u_nonneg
    have h3 : (2 : ℝ) ^ 20 * u = (2 : ℝ) ^ (-33 : ℤ) := by unfold u; norm_num
    linarith
  have c33 : (0 : ℝ) ≤ 1 - (2 : ℝ) ^ (-33 : ℤ) := by norm_num
  have Slow : (1 - (2 : ℝ) ^ (-33 : ℤ)) * ((1 - u) * P - 2 ^ (-906 : ℤ)) ≤ S.val := by
    have h := (foldl_add_rn_bounds M terms (pending_term M (e i)) float64Zero f2.1
      (by rw [val_float64Zero]) (fun t ht => (each t ht).2.1)).1
    rw [val_float64Zero, zero_add, ← hT, ← hS] at h
    exact (mul_le_mul_of_nonneg_left low c33).trans ((mul_le_mul_of_nonneg_right pow33 T0).trans h)
  have S0 : 0 ≤ S.val := by
    have h := (foldl_add_rn_bounds M terms (pending_term M (e i)) float64Zero f2.1
      (by rw [val_float64Zero]) (fun t ht => (each t ht).2.1)).1
    rw [val_float64Zero, zero_add, ← hT, ← hS] at h
    exact (mul_nonneg (one_sub_u_pow_nonneg _) T0).trans h
  have sf : SUM_FACTOR.val = 1 + 2 ^ (-30 : ℤ) := rfl
  have ff : UNDERFLOW_FLOOR.val = 2 ^ (-900 : ℤ) := rfl
  have sf0 : (0 : ℝ) ≤ 1 + 2 ^ (-30 : ℤ) := by norm_num
  have s1low : (1 - u) * (S.val * (1 + 2 ^ (-30 : ℤ))) - etaMin / 2 ≤ s1.val := by
    rw [hs1, mul_rn_val M f1.1, sf]
    exact rn_ge M (mul_nonneg S0 sf0)
  have s10 : 0 ≤ s1.val := by
    rw [hs1, mul_rn_val M f1.1, sf]
    exact rn_nonneg M (mul_nonneg S0 sf0)
  have f0 : (0 : ℝ) ≤ 2 ^ (-900 : ℤ) := zpow_nonneg (by norm_num) _
  have v := add_rn_val M fin
  rw [ff] at v
  have vlow : (1 - u) * (s1.val + 2 ^ (-900 : ℤ)) ≤ (M.add_rn s1 UNDERFLOW_FLOOR).val := by
    rw [v, ← ff]
    exact rn_add_ge M (isFloat64Unbounded_val f1.1) (isFloat64Unbounded_val f1.2) (by rw [ff]; linarith)
  have u1 : (0 : ℝ) ≤ 1 - u := one_sub_u_nonneg
  refine ⟨fun F hF t h => (each t ((mem t).2 ⟨F, hF, h⟩)).1, ?_, ?_⟩
  · refine le_trans ?_ vlow
    set k := (1 - u) * (1 + (2 : ℝ) ^ (-30 : ℤ)) * (1 - (2 : ℝ) ^ (-33 : ℤ)) with hk
    have k0 : 0 ≤ k := mul_nonneg (mul_nonneg u1 sf0) c33
    have k2 : k ≤ 2 := by rw [hk]; unfold u; norm_num
    have main : 1 + (2 : ℝ) ^ (-31 : ℤ) ≤ (1 - u) * (1 - u) * k := by rw [hk]; unfold u; norm_num
    have chain : k * ((1 - u) * P - 2 ^ (-906 : ℤ)) - etaMin / 2 ≤ s1.val := by
      refine le_trans ?_ s1low
      have h := mul_le_mul_of_nonneg_left Slow (mul_nonneg u1 sf0)
      have e : (1 - u) * (1 + (2 : ℝ) ^ (-30 : ℤ)) * S.val = (1 - u) * (S.val * (1 + 2 ^ (-30 : ℤ))) := by ring
      rw [e, ← mul_assoc, ← hk] at h
      exact sub_le_sub_right h _
    have b : (2 : ℝ) ^ (-906 : ℤ) = 2 ^ (-900 : ℤ) / 64 := by
      rw [show (-906 : ℤ) = -900 + -6 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num [div_eq_mul_inv]
    have c : etaMin ≤ (2 : ℝ) ^ (-900 : ℤ) / 4 := by
      have h1 : etaMin ≤ (2 : ℝ) ^ (-902 : ℤ) := by
        unfold etaMin; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have h2 : (2 : ℝ) ^ (-902 : ℤ) = 2 ^ (-900 : ℤ) / 4 := by
        rw [show (-902 : ℤ) = -900 + -2 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num [div_eq_mul_inv]
      linarith
    have kb : k * (2 : ℝ) ^ (-906 : ℤ) ≤ 2 ^ (-900 : ℤ) / 32 := by
      rw [b]
      have h := mul_le_mul_of_nonneg_right k2 (show (0 : ℝ) ≤ 2 ^ (-900 : ℤ) / 64 by positivity)
      linarith
    have inner : (1 - u) * k * P ≤ s1.val + 2 ^ (-900 : ℤ) := by
      have e : k * ((1 - u) * P - 2 ^ (-906 : ℤ)) = (1 - u) * k * P - k * 2 ^ (-906 : ℤ) := by ring
      rw [e] at chain
      linarith
    calc (1 + (2 : ℝ) ^ (-31 : ℤ)) * P ≤ (1 - u) * (1 - u) * k * P := mul_le_mul_of_nonneg_right main P0
      _ = (1 - u) * ((1 - u) * k * P) := by ring
      _ ≤ (1 - u) * (s1.val + 2 ^ (-900 : ℤ)) := mul_le_mul_of_nonneg_left inner u1
  · rw [v]
    exact le_rn_of_le M (isFloat64Unbounded_zpow (by norm_num)) (by linarith)

/-- The assumptions of `pending_surplus.contract` can be met with a part: loss 0, exponent 0, front exponent 0. -/
example (M : ArithModel) : ∃ forms : List (ℕ → Option (Float64Val × ℤ)), forms.length = 1 ∧
    (∀ S ∈ forms, ∀ t, S 0 = some t → NonNegOrInf t.1) ∧
    (∀ S ∈ forms, ∀ t, S 0 = some t → -304 ≤ t.2 - 0 ∨ t.1.val ≤ 2 ^ (150 : ℤ)) ∧
    (pending_surplus M forms (fun _ => 0) 0).IsFin := by
  refine ⟨[fun _ => some (float64Zero, 0)], rfl, ?_, ?_, ?_⟩
  · intro S hS t h
    obtain rfl := List.mem_singleton.1 hS
    cases h; exact nonNegOrInf_zero
  · intro S hS t h
    obtain rfl := List.mem_singleton.1 hS
    cases h; exact Or.inl (by norm_num)
  · have p := (arith.residue_product.exact_pow2.contract 0).1 (by norm_num) (by norm_num)
    have z : ∀ b : Float64Val, b.IsFin → M.mul_rn float64Zero b = float64Zero := by
      intro b hb
      have h : IsFloat64 (float64Zero.val * b.val) := by rw [val_float64Zero, zero_mul]; exact isFloat64_zero
      rw [mul_rn_of_exact M isFin_float64Zero hb h]
      exact eq_of_isFin_val trivial trivial (by rw [val_finite, val_float64Zero, zero_mul])
    have sf : SUM_FACTOR.IsFin := trivial
    have ff : UNDERFLOW_FLOOR.IsFin := trivial
    have t : pending_term M 0 (float64Zero, 0) = float64Zero := z _ p.1
    have h : IsFloat64 (float64Zero.val + UNDERFLOW_FLOOR.val) := by
      rw [val_float64Zero, zero_add]; exact isFloat64_val ff
    unfold pending_surplus
    simp only [List.foldl_cons, List.foldl_nil, Option.elim_some, t, add_rn_zero_zero, z _ sf]
    rw [add_rn_of_exact M isFin_float64Zero ff h]
    trivial

/-- `PackedFront.diag_shift`. `H a j c`, `L a j c`: the words of part `c` of the entry in row `a`, column `j` of the
pair; an entry has `κ` numbers (`cx + 1`). Lines 729-731 put the diagonal entries and the amounts `val[pos]` side by side
without gaps (here in one `Memory`), line 732 starts `diag_add_kernel` (by `fk_diag_add`, `⌈n/128⌉` blocks), and lines
733-734 write the two words back. -/
noncomputable def PackedFront.diag_shift (M : ArithModel) (κ m c0 width : ℕ) (pos : ℕ → ℕ) (val : ℕ → Float64Val)
    (sg : Float64Val) (H L : ℕ → ℕ → ℕ → Float64Val) :
    Prog ((ℕ → ℕ → ℕ → Float64Val) × (ℕ → ℕ → ℕ → Float64Val)) :=
  let rows := diag_rows m c0 width pos
  let n := rows.length
  let row := fun t => rows.getD t 0
  let col := fun t => pos (row t) - c0
  let gathered : Memory := fun a =>
    if a.toNat < n * κ then H (row (a.toNat / κ)) (col (a.toNat / κ)) (a.toNat % κ)
    else if a.toNat < n * κ + n * κ then
      L (row ((a.toNat - n * κ) / κ)) (col ((a.toNat - n * κ) / κ)) ((a.toNat - n * κ) % κ)
    else val (pos (row (a.toNat - (n * κ + n * κ))))
  do
    let after ← diag_add_kernel M 0 ((n * κ : ℕ) : ℤ) (κ : ℤ) n (some ((n * κ + n * κ : ℕ) : ℤ)) float64Zero sg
      ((n + 127) / 128) gathered
    let put := fun (base : ℕ) (X : ℕ → ℕ → ℕ → Float64Val) (a j c : ℕ) =>
      if a ∈ rows ∧ j = pos a - c0 ∧ c < κ then after ((base + rows.idxOf a * κ + c : ℕ) : ℤ) else X a j c
    pure (put 0 H, put (n * κ) L)

theorem PackedFront.diag_shift.exists_result (M : ArithModel) (κ m c0 width : ℕ) (pos : ℕ → ℕ) (val : ℕ → Float64Val)
    (sg : Float64Val) (H L : ℕ → ℕ → ℕ → Float64Val) :
    ∃ r, r ∈ PackedFront.diag_shift M κ m c0 width pos val sg H L := by
  unfold PackedFront.diag_shift
  exact Prog.exists_bind (arith.kernels.front_kernels.diag_add_kernel.exists_result ..) fun _ _ => Prog.exists_pure _

/-- **`PackedFront.diag_shift`** (lines 723-735; page), with the sign `-1` of both callers. Row `a` of the pair is the
row `pos a` of the front.
1. If the diagonal place of row `a` lies in the columns of the pair, the real part `(h', l')` of this entry satisfies,
   if `l'` is finite: the old words, the amount `v = val (pos a)` and `h'` are finite, `h' + l' ≤ h + l - v`, and
   `|l'| ≤ u |h'|`.
2. All other numbers of the pair are unchanged.
The page also asks that the places `pos a` are different; this is not needed here. `parts`: an entry has at least one
number. -/
theorem PackedFront.diag_shift.contract (M : ArithModel) (κ m c0 width : ℕ) (pos : ℕ → ℕ) (val : ℕ → Float64Val)
    (H L H' L' : ℕ → ℕ → ℕ → Float64Val) (parts : 0 < κ)
    (out : (H', L') ∈ PackedFront.diag_shift M κ m c0 width pos val float64One.neg H L) :
    (∀ a < m, c0 ≤ pos a → pos a < c0 + width →
      let j := pos a - c0
      (L' a j 0).IsFin → (H a j 0).IsFin ∧ (L a j 0).IsFin ∧ (val (pos a)).IsFin ∧ (H' a j 0).IsFin ∧
        (H' a j 0).val + (L' a j 0).val ≤ (H a j 0).val + (L a j 0).val - (val (pos a)).val ∧
        |(L' a j 0).val| ≤ u * |(H' a j 0).val|) ∧
    (∀ a j c, ¬ (a < m ∧ c0 ≤ pos a ∧ pos a < c0 + width ∧ j = pos a - c0 ∧ c = 0) →
      H' a j c = H a j c ∧ L' a j c = L a j c) := by
  unfold PackedFront.diag_shift at out
  simp only [Prog.mem_bind, Prog.mem_pure, Prod.mk.injEq] at out
  obtain ⟨after, ker, rfl, rfl⟩ := out
  set rows := diag_rows m c0 width pos with hrows
  set n := rows.length with hn
  have memr : ∀ a, a ∈ rows ↔ a < m ∧ c0 ≤ pos a ∧ pos a < c0 + width := by
    intro a; rw [hrows]; simp [diag_rows]
  have idx : ∀ a ∈ rows, rows.idxOf a < n ∧ rows.getD (rows.idxOf a) 0 = a := by
    intro a ha
    have h : rows.idxOf a < n := List.idxOf_lt_length_iff.2 ha
    refine ⟨h, ?_⟩
    rw [List.getD_eq_getElem _ _ h, List.getElem_idxOf]
  have lt : ∀ i < n, i * κ < n * κ := fun i hi => Nat.mul_lt_mul_of_pos_right hi parts
  have con := arith.kernels.front_kernels.diag_add_kernel.contract M 0 ((n * κ : ℕ) : ℤ) (κ : ℤ) n
    (some ((n * κ + n * κ : ℕ) : ℤ)) float64Zero float64One.neg ((n + 127) / 128) _ after (by omega)
    (fun i _ j _ h => by
      have h' : i * κ = j * κ := by exact_mod_cast h
      exact Nat.eq_of_mul_eq_mul_right parts h')
    (fun i hi j _ h => by
      have h' : i * κ = n * κ + j * κ := by
        have : ((i * κ : ℕ) : ℤ) = ((n * κ + j * κ : ℕ) : ℤ) := by push_cast at h ⊢; linarith
        exact_mod_cast this
      have := lt i hi
      omega)
    (fun p hp i _ j hj => by
      obtain rfl := Option.some.inj hp
      have := lt j hj
      constructor <;> intro h
      · have : ((n * κ + n * κ + i : ℕ) : ℤ) = ((j * κ : ℕ) : ℤ) := by push_cast at h ⊢; linarith
        have h' : n * κ + n * κ + i = j * κ := by exact_mod_cast this
        omega
      · have : ((n * κ + n * κ + i : ℕ) : ℤ) = ((n * κ + j * κ : ℕ) : ℤ) := by push_cast at h ⊢; linarith
        have h' : n * κ + n * κ + i = n * κ + j * κ := by exact_mod_cast this
        omega)
    (Or.inr rfl) ker
  obtain ⟨keep, ent⟩ := con
  -- a place that is not the real part of a gathered diagonal entry keeps its number
  have other : ∀ t i c, i < n → c < κ → c ≠ 0 → (t = 0 ∨ t = n * κ) →
      ∀ k < n, ((t + i * κ + c : ℕ) : ℤ) ≠ 0 + (k : ℤ) * (κ : ℤ) ∧
        ((t + i * κ + c : ℕ) : ℤ) ≠ ((n * κ : ℕ) : ℤ) + (k : ℤ) * (κ : ℤ) := by
    intro t i c hi hc c0' ht k hk
    have md : ∀ q, (q * κ + (i * κ + c)) % κ = c := by
      intro q
      rw [show q * κ + (i * κ + c) = c + (q + i) * κ by ring, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
    have ne : ∀ q r, q * κ + (i * κ + c) ≠ r * κ := by
      intro q r h
      have := md q
      rw [h, Nat.mul_mod_left] at this
      exact c0' this.symm
    have e : ∀ q, t = q * κ → t + i * κ + c ≠ k * κ ∧ t + i * κ + c ≠ n * κ + k * κ := by
      intro q hq
      constructor
      · rw [hq, add_assoc]; exact ne q k
      · rw [hq, add_assoc, show n * κ + k * κ = (n + k) * κ by ring]; exact ne q (n + k)
    have e' : t + i * κ + c ≠ k * κ ∧ t + i * κ + c ≠ n * κ + k * κ := by
      rcases ht with h | h
      · exact e 0 (by simp [h])
      · exact e n h
    constructor
    · intro h
      exact e'.1 (by rw [zero_add] at h; exact_mod_cast h)
    · intro h
      exact e'.2 (by exact_mod_cast h)
  constructor
  · intro a ha h1 h2 j
    have ar : a ∈ rows := (memr a).2 ⟨ha, h1, h2⟩
    obtain ⟨hi, get⟩ := idx a ar
    set i := rows.idxOf a with hidef
    have ik := lt i hi
    have E := (ent i hi).1
    have div : i * κ / κ = i := Nat.mul_div_cancel _ parts
    have md : i * κ % κ = 0 := Nat.mul_mod_left _ _
    have a0 : (0 : ℤ) + (i : ℤ) * (κ : ℤ) = ((i * κ : ℕ) : ℤ) := by push_cast; ring
    have a1 : ((n * κ : ℕ) : ℤ) + (i : ℤ) * (κ : ℤ) = ((n * κ + i * κ : ℕ) : ℤ) := by push_cast; ring
    have a2 : ((n * κ + n * κ : ℕ) : ℤ) + (i : ℤ) = ((n * κ + n * κ + i : ℕ) : ℤ) := by push_cast; ring
    have n1 : ¬ n * κ + i * κ < n * κ := by omega
    have n2 : n * κ + i * κ < n * κ + n * κ := by omega
    have n3 : ¬ n * κ + n * κ + i < n * κ := by omega
    have n4 : ¬ n * κ + n * κ + i < n * κ + n * κ := by omega
    simp only [Option.elim_some] at E
    rw [a0, a1, a2] at E
    simp only [Int.toNat_natCast, if_pos ik, if_neg n1, if_pos n2, if_neg n3, if_neg n4, Nat.add_sub_cancel_left,
      div, md, get] at E
    have p0 : a ∈ rows ∧ j = pos a - c0 ∧ 0 < κ := ⟨ar, rfl, parts⟩
    simp only [if_pos p0, ← hidef, Nat.zero_add, Nat.add_zero]
    intro fin
    obtain ⟨f1, f2, f3, f4, -, le, low, -⟩ := E fin
    refine ⟨f1, f2, f3, f4, ?_, low⟩
    have m1 : (float64One.neg).val = -1 := by rw [val_neg]; rfl
    rw [m1] at le
    change _ ≤ (H a j 0).val + (L a j 0).val + -1 * (val (pos a)).val at le
    linarith
  · intro a j c h
    by_cases hp : a ∈ rows ∧ j = pos a - c0 ∧ c < κ
    · obtain ⟨ar, ej, hc⟩ := hp
      have c0' : c ≠ 0 := by
        intro e
        exact h ⟨((memr a).1 ar).1, ((memr a).1 ar).2.1, ((memr a).1 ar).2.2, ej, e⟩
      obtain ⟨hi, get⟩ := idx a ar
      set i := rows.idxOf a with hidef
      have p : a ∈ rows ∧ j = pos a - c0 ∧ c < κ := ⟨ar, ej, hc⟩
      simp only [if_pos p, ← hidef, Nat.zero_add]
      have ic : i * κ + c < n * κ := by
        have h1 : (i + 1) * κ ≤ n * κ := Nat.mul_le_mul_right _ hi
        rw [Nat.add_mul, one_mul] at h1
        omega
      have div : (i * κ + c) / κ = i := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ parts, Nat.div_eq_of_lt hc, Nat.zero_add]
      have md : (i * κ + c) % κ = c := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
      constructor
      · have o := keep ((i * κ + c : ℕ) : ℤ) (fun k hk => by
          have := other 0 i c hi hc c0' (Or.inl rfl) k hk
          rwa [Nat.zero_add] at this)
        rw [o]
        simp only [Int.toNat_natCast, if_pos ic, div, md, get, ej]
      · have o := keep ((n * κ + i * κ + c : ℕ) : ℤ) (other (n * κ) i c hi hc c0' (Or.inr rfl))
        rw [o]
        have n1 : ¬ n * κ + i * κ + c < n * κ := by omega
        have n2 : n * κ + i * κ + c < n * κ + n * κ := by omega
        have sub : n * κ + i * κ + c - n * κ = i * κ + c := by omega
        simp only [Int.toNat_natCast, if_neg n1, if_pos n2, sub, div, md, get, ej]
    · simp only [if_neg hp, and_self]

/-- The assumption of `PackedFront.diag_shift.contract` can be met. -/
example (M : ArithModel) : (0 < 1) ∧
    ∃ r, r ∈ PackedFront.diag_shift M 1 1 0 1 (fun _ => 0) (fun _ => float64Zero) float64One.neg
      (fun _ _ _ => float64Zero) (fun _ _ _ => float64Zero) :=
  ⟨Nat.one_pos, PackedFront.diag_shift.exists_result ..⟩

/-- `_Sweep.update`. `F`: the columns of the factor in the rows of `M` (lines 224); `G`: those in the rows of `D` (line
217); `s`: the signs; `sub`: the subtraction of `crt_tile` (lines 229-233). `V` is `M` before the call, by places. The
pieces of `G` and of `F` are turned into integers exactly by `residues_of` (which reports otherwise), and
`modular_tile` multiplies them exactly, so the only step with rounding is `sub`. -/
noncomputable def _Sweep.update {k : Kind} (sub : ℂ → PairOf k → Prog (PairOf k)) (F G : ℕ → ℕ → ℂ) (s : ℕ → ℂ)
    (cx first : Bool) (j0 jm j1 m : ℕ) (V : ℕ × ℕ → PairOf k) : Prog (ℕ × ℕ → PairOf k) :=
  (update_tiles cx first jm j1 m).foldlM (fun V W => subtract_tile sub (update_Z F G s j0 jm) W V) V

theorem _Sweep.update.exists_result {k : Kind} (sub : ℂ → PairOf k → Prog (PairOf k)) (F G : ℕ → ℕ → ℂ) (s : ℕ → ℂ)
    (cx first : Bool) (j0 jm j1 m : ℕ) (V : ℕ × ℕ → PairOf k) (h : ∀ z v, ∃ w, w ∈ sub z v) :
    ∃ r, r ∈ _Sweep.update sub F G s cx first j0 jm j1 m V :=
  exists_tiles sub _ h _ _

/-- **`_Sweep.update`** (lines 214-233; page). The places are `(i, j)` with `jm ≤ j < j1` and `i < m`, in the first pass
only `j ≤ i`. Each of them has had exactly one subtraction, of `Z = Σ_{j0 ≤ c < jm} F_ic s_c conj(G_jc)` with `|Z| ≤ 1`;
no other place changes.
`signs`, `rowsF`, `rowsG`: the test of `residues_of` (no report: every row of a piece has norm at most 1, and the signs
are `±1`; page, `residues_of`). In the first pass `G = F`, and `rowsF` asks only for the rows from `jm` on: line 222
reads no other rows, and above the block of the diagonal `M` still holds old numbers. That `sub` is one subtraction as
`crt_tile` makes it is the contract of `crt_tile` (`arith/residue_product.py:443-464`). -/
theorem _Sweep.update.contract {k : Kind} (sub : ℂ → PairOf k → Prog (PairOf k)) (F G : ℕ → ℕ → ℂ) (s : ℕ → ℂ)
    (cx first : Bool) (j0 jm j1 m : ℕ) (V W : ℕ × ℕ → PairOf k)
    (signs : ∀ c, ‖s c‖ ≤ 1)
    (rowsF : ∀ i < m, (if first then jm else 0) ≤ i → ∑ c ∈ Finset.Ico j0 jm, ‖F i c‖ ^ 2 ≤ 1)
    (rowsG : ∀ j, jm ≤ j → j < j1 → ∑ c ∈ Finset.Ico j0 jm, ‖G j c‖ ^ 2 ≤ 1)
    (out : W ∈ _Sweep.update sub F G s cx first j0 jm j1 m V) :
    (∀ p ∈ arith.front.places jm j1 0 m first,
      ‖update_Z F G s j0 jm p‖ ≤ 1 ∧ W p ∈ sub (update_Z F G s j0 jm p) (V p)) ∧
    (∀ p, p ∉ arith.front.places jm j1 0 m first → W p = V p) := by
  obtain ⟨cov, pw⟩ := update_tiles_spec cx first jm j1 m
  have R := run_tiles sub (update_Z F G s j0 jm) _ pw V W out
  constructor
  · intro p hp
    have h := arith.front.mem_places.1 hp
    have low : (if first then jm else 0) ≤ p.1 := by
      cases first
      · exact Nat.zero_le _
      · exact le_trans h.1.2.1 (by simpa using h.2)
    exact ⟨norm_signed_le_one _ _ _ _ signs (rowsF _ h.1.1 low) (rowsG _ h.1.2.1 h.1.2.2), (R p).1 ((cov p).2 hp)⟩
  · intro p hp
    exact (R p).2 fun W' h hW' => hp ((cov p).1 ⟨W', h, hW'⟩)

/-- The assumptions of `_Sweep.update.contract` can be met: the factor 0, one column of each kind. -/
example : ∃ W, W ∈ _Sweep.update (k := .real) (fun _ v => pure v) (fun _ _ => 0) (fun _ _ => 0) (fun _ => 1) false true
    0 1 2 2 (fun _ => ⟨float64Zero, float64Zero⟩) ∧
    ‖(1 : ℂ)‖ ≤ 1 ∧ (∀ i < 2, ∑ _c ∈ Finset.Ico 0 1, ‖(0 : ℂ)‖ ^ 2 ≤ 1) := by
  obtain ⟨W, h⟩ := _Sweep.update.exists_result (k := .real) (fun _ v => pure v) (fun _ _ => 0) (fun _ _ => 0)
    (fun _ => 1) false true 0 1 2 2 (fun _ => ⟨float64Zero, float64Zero⟩) (fun _ _ => Prog.exists_pure _)
  exact ⟨W, h, by simp, fun _ _ => by simp⟩

/-- `_dense_schur`. `F`: the factor, `s`: the signs; `sub`: the subtraction of `crt_tile` (lines 1324-1326). `V` is the
pair before, by places. Second result: the number of pieces (lines 1313, 1327). -/
noncomputable def _dense_schur {κ : Kind} (sub : ℂ → PairOf κ → Prog (PairOf κ)) (F : ℕ → ℕ → ℂ) (s : ℕ → ℂ)
    (cx : Bool) (block nChan k n : ℕ) (V : ℕ × ℕ → PairOf κ) : Prog ((ℕ × ℕ → PairOf κ) × ℕ) :=
  (cutRange 0 k (schur_width block nChan k n)).foldlM (fun st q => do
    let W ← (schur_tiles cx k n).foldlM (fun V W => subtract_tile sub (update_Z F F s q.1 q.2) W V) st.1
    pure (W, st.2 + 1)) (V, 0)

theorem _dense_schur.exists_result {κ : Kind} (sub : ℂ → PairOf κ → Prog (PairOf κ)) (F : ℕ → ℕ → ℂ) (s : ℕ → ℂ)
    (cx : Bool) (block nChan k n : ℕ) (V : ℕ × ℕ → PairOf κ) (h : ∀ z v, ∃ w, w ∈ sub z v) :
    ∃ r, r ∈ _dense_schur sub F s cx block nChan k n V := by
  unfold _dense_schur
  generalize cutRange 0 k (schur_width block nChan k n) = l
  generalize (V, 0) = st
  induction l generalizing st with
  | nil => exact Prog.exists_pure _
  | cons q l ih =>
    rw [List.foldlM_cons]
    exact Prog.exists_bind (Prog.exists_bind (exists_tiles sub _ h _ _) fun _ _ => Prog.exists_pure _)
      fun a _ => ih a

/-- **`_dense_schur`** (lines 1304-1327; page). `c` is the returned number of pieces of columns, `c ≥ 1`.
1. A place `(i, j)` with `k ≤ j ≤ i < n` has had exactly `c` subtractions (`Subtracted`: one `sub` after the other), one
   of each `Z` in `zs`; `|Z| ≤ 1`, and their sum is `(F J F*)_ij`. The error of one subtraction is what the contract of
   `crt_tile` says about `sub`.
2. No other place changes, so nothing above the diagonal.
3. The factor is not an output.
`kpos`: `0 < k` (test `:1189-1190`). `block_pos`: `block` is 512. `signs`, `rows`: the test of `residues_of` for each
piece (page, `_dense_schur`, Assumes). `rows` asks only for the rows of `R`: lines 1317 and 1320 read no other rows,
and in the rows of the pivots the pair still holds old numbers above the blocks of the diagonal. -/
theorem _dense_schur.contract {κ : Kind} (sub : ℂ → PairOf κ → Prog (PairOf κ)) (F : ℕ → ℕ → ℂ) (s : ℕ → ℂ)
    (cx : Bool) (block nChan k n c : ℕ) (V W : ℕ × ℕ → PairOf κ) (kpos : 0 < k) (block_pos : 0 < block)
    (signs : ∀ m, ‖s m‖ ≤ 1)
    (rows : ∀ q ∈ cutRange 0 k (schur_width block nChan k n), ∀ i < n, k ≤ i →
      ∑ m ∈ Finset.Ico q.1 q.2, ‖F i m‖ ^ 2 ≤ 1)
    (out : (W, c) ∈ _dense_schur sub F s cx block nChan k n V) :
    c = (cutRange 0 k (schur_width block nChan k n)).length ∧ 1 ≤ c ∧
    (∀ p ∈ arith.front.places k n 0 n true, ∃ zs : List ℂ, arith.front.Subtracted sub zs (V p) (W p) ∧
      zs.length = c ∧ (∀ z ∈ zs, ‖z‖ ≤ 1) ∧ zs.sum = ∑ m ∈ Finset.Ico 0 k, F p.1 m * s m * conj (F p.2 m)) ∧
    (∀ p, p ∉ arith.front.places k n 0 n true → W p = V p) := by
  have wpos : 0 < schur_width block nChan k n := lt_of_lt_of_le block_pos (le_max_left _ _)
  have ch := NSOrbit.LapRnd121Sums.cutRange_chain 0 k _ wpos (Nat.zero_le k)
  obtain ⟨cov, pw⟩ := schur_tiles_spec cx k n
  unfold _dense_schur at out
  set l := cutRange 0 k (schur_width block nChan k n) with hl
  have loop : ∀ (l : List (ℕ × ℕ)) (st r : (ℕ × ℕ → PairOf κ) × ℕ),
      r ∈ l.foldlM (fun st q => do
        let W ← (schur_tiles cx k n).foldlM (fun V W => subtract_tile sub (update_Z F F s q.1 q.2) W V) st.1
        pure (W, st.2 + 1)) st →
      r.2 = st.2 + l.length ∧
      (∀ p ∈ arith.front.places k n 0 n true,
        arith.front.Subtracted sub (l.map fun q => update_Z F F s q.1 q.2 p) (st.1 p) (r.1 p)) ∧
      (∀ p, p ∉ arith.front.places k n 0 n true → r.1 p = st.1 p) := by
    intro l
    induction l with
    | nil =>
      intro st r hr
      obtain rfl : r = st := hr
      exact ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    | cons q l ih =>
      intro st r hr
      rw [List.foldlM_cons] at hr
      obtain ⟨st1, ⟨W1, h1, e⟩, hr⟩ := hr
      obtain rfl : st1 = (W1, st.2 + 1) := e
      have R := run_tiles sub _ _ pw st.1 W1 h1
      obtain ⟨i1, i2, i3⟩ := ih _ r hr
      refine ⟨by rw [i1, List.length_cons]; omega, fun p hp => ?_, fun p hp => ?_⟩
      · exact ⟨W1 p, (R p).1 ((cov p).2 hp), i2 p hp⟩
      · rw [i3 p hp]
        exact (R p).2 fun W' h hW' => hp ((cov p).1 ⟨W', h, hW'⟩)
  obtain ⟨h1, h2, h3⟩ := loop l (V, 0) (W, c) out
  have len : c = l.length := by simpa using h1
  have lpos : 1 ≤ l.length := by
    rcases hl' : l with _ | ⟨q, t⟩
    · rw [hl'] at ch
      have : 0 = k := ch
      omega
    · simp
  refine ⟨len, len ▸ lpos, fun p hp => ?_, h3⟩
  have P := arith.front.mem_places.1 hp
  have low : p.2 ≤ p.1 := by simpa using P.2
  refine ⟨_, h2 p hp, by rw [List.length_map, len], fun z hz => ?_, ?_⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hz
    exact norm_signed_le_one _ _ _ _ signs (rows q hq _ P.1.1 (le_trans P.1.2.1 low))
      (rows q hq _ (lt_of_le_of_lt low P.1.1) P.1.2.1)
  · exact chain_sum_list (fun m => F p.1 m * s m * conj (F p.2 m)) ch

/-- The assumptions of `_dense_schur.contract` can be met: the factor 0, one pivot, one row of `R`. -/
example : ∃ W c, (W, c) ∈ _dense_schur (κ := .real) (fun _ v => pure v) (fun _ _ => 0) (fun _ => 1) false 512 4 1 2
    (fun _ => ⟨float64Zero, float64Zero⟩) ∧ 0 < 1 ∧ 0 < 512 := by
  obtain ⟨⟨W, c⟩, h⟩ := _dense_schur.exists_result (κ := .real) (fun _ v => pure v) (fun _ _ => 0) (fun _ => 1) false 512
    4 1 2 (fun _ => ⟨float64Zero, float64Zero⟩) (fun _ _ => Prog.exists_pure _)
  exact ⟨W, c, h, Nat.one_pos, by norm_num⟩

/-! ## `_Sweep.recurse`, lines 297-311 -/

/-- `_Sweep.recurse`. `leaf a b` is lines 299-307 on one block of columns `[a, b)`: `diagonal` or the stored factor read
again by `residues_of`, then `panel`. `upd j0 jm j1` is `update`. The second result is the returned number. With
`block = 0` the division of line 308 fails: no result. -/
noncomputable def _Sweep.recurse {σ : Type} (leaf : ℕ → ℕ → σ → Prog σ) (upd : ℕ → ℕ → ℕ → σ → Prog σ)
    (block j0 j1 : ℕ) (s : σ) : Prog (σ × ℕ) :=
  if h1 : j1 - j0 ≤ block then do
    let t ← leaf j0 j1 s
    pure (t, 1)
  else if h0 : 0 < block then do
    let a ← _Sweep.recurse leaf upd block j0 (middleOf block j0 j1) s     -- 309
    let t ← upd j0 (middleOf block j0 j1) j1 a.1                          -- 310
    let c ← _Sweep.recurse leaf upd block (middleOf block j0 j1) j1 t     -- 311
    pure (c.1, max a.2 (1 + c.2))
  else Prog.any fun _ => False
termination_by j1 - j0
decreasing_by
  all_goals
    have := NSOrbit.LapRnd121Sums.mid_spec (block := block) (c0 := j0) (c1 := j1) h0 (by omega)
    omega

theorem _Sweep.recurse.exists_result {σ : Type} (leaf : ℕ → ℕ → σ → Prog σ) (upd : ℕ → ℕ → ℕ → σ → Prog σ)
    (block : ℕ) (hb : 0 < block) (h0 : ∀ a b s, ∃ t, t ∈ leaf a b s) (h1 : ∀ a b c s, ∃ t, t ∈ upd a b c s)
    (j0 j1 : ℕ) (s : σ) : ∃ r, r ∈ _Sweep.recurse leaf upd block j0 j1 s := by
  induction hd : j1 - j0 using Nat.strong_induction_on generalizing j0 j1 s with
  | _ d ih =>
    unfold _Sweep.recurse
    split
    · exact Prog.exists_bind (h0 _ _ s) fun _ _ => Prog.exists_pure _
    · rename_i big
      have m := NSOrbit.LapRnd121Sums.mid_spec (block := block) (c0 := j0) (c1 := j1) hb (by omega)
      refine Prog.exists_bind (ih _ (by omega) _ _ s rfl) fun a _ => ?_
      refine Prog.exists_bind (h1 _ _ _ a.1) fun t _ => ?_
      exact Prog.exists_bind (ih _ (by omega) _ _ t rfl) fun _ _ => Prog.exists_pure _

/-- **`_Sweep.recurse`** (lines 297-311; page). `K` is the number of columns of `D`, `m` the number of rows of the
pass. For a call on the columns `[j0, j1)`, with `j0` a multiple of `block` and `j1` a multiple of `block` or `K`:
conclusions 1 to 4 of `eliminate` hold for these columns (`Treated`), with `ρ ≥ 1` the returned number; at a place, `m`
of the sum runs from `j0` to the end of the block of its column, and each number subtracted is the part of the sum over
a run of these columns, the runs one after the other (`Treated.total` gives the sum).
`leaf_spec`: what a call on one block does, from `diagonal` or `residues_of` and then `panel` (their sections of the
page). `upd_spec`: `_Sweep.update.contract`. Both are the page's "contracts of `update`, `diagonal`, `panel` and
`residues_of`". `block_pos`: `block` is 512. -/
theorem _Sweep.recurse.contract {σ : Type} (leaf : ℕ → ℕ → σ → Prog σ) (upd : ℕ → ℕ → ℕ → σ → Prog σ)
    (O : Seen σ) (first : Bool) (m K block : ℕ) (good : ℂ → Prop) (block_pos : 0 < block)
    (leaf_spec : ∀ a b, block ∣ a → a < b → b - a ≤ block → b ≤ K → (block ∣ b ∨ b = K) → ∀ s, ∀ t ∈ leaf a b s,
      Treated O first m (fun _ => b) good a b 1 s t)
    (upd_spec : ∀ a b c s, ∀ t ∈ upd a b c s, a < b → b < c → c ≤ K → Updated O first m a b c s t)
    (j0 j1 : ℕ) (start : block ∣ j0) (lt : j0 < j1) (le : j1 ≤ K) (stop : block ∣ j1 ∨ j1 = K)
    (s : σ) (r : σ × ℕ) (out : r ∈ _Sweep.recurse leaf upd block j0 j1 s) :
    Treated O first m (blockEnd block K) good j0 j1 r.2 s r.1 ∧ 1 ≤ r.2 := by
  induction hd : j1 - j0 using Nat.strong_induction_on generalizing j0 j1 s r with
  | _ d ih =>
    unfold _Sweep.recurse at out
    by_cases small : j1 - j0 ≤ block
    · rw [dif_pos small] at out
      obtain ⟨t, ht, e⟩ := out
      obtain rfl : r = (t, 1) := e
      refine ⟨(leaf_spec j0 j1 start lt small le stop s t ht).ends fun j a b => ?_, le_rfl⟩
      obtain ⟨q, hq⟩ := start
      have hj : j / block = q := by
        refine Nat.div_eq_of_lt_le ?_ ?_
        · rw [Nat.mul_comm, ← hq]; exact a
        · rw [Nat.add_mul, one_mul, Nat.mul_comm, ← hq]; omega
      have qb : q * block = j0 := by rw [Nat.mul_comm, hq]
      unfold blockEnd
      rw [hj, qb]
      rcases stop with ⟨w, hw⟩ | h
      · have : j1 = j0 + block := by
          have h1 : block * q < block * w := by omega
          have h2 : q < w := Nat.lt_of_mul_lt_mul_left h1
          have h3 : block * (q + 1) ≤ block * w := Nat.mul_le_mul_left _ h2
          rw [Nat.mul_add, mul_one] at h3
          omega
        omega
      · omega
    · rw [dif_neg small, dif_pos block_pos] at out
      have M := NSOrbit.LapRnd121Sums.mid_spec (block := block) (c0 := j0) (c1 := j1) block_pos (by omega)
      set mid := middleOf block j0 j1 with hmid
      have dvd : block ∣ mid := by
        rw [hmid]; unfold middleOf
        exact Nat.dvd_add start (dvd_mul_left _ _)
      obtain ⟨a, ha, t, ht, c, hc, e⟩ := out
      obtain rfl : r = (c.1, max a.2 (1 + c.2)) := e
      have L := ih _ (by omega) j0 mid start M.1 (by omega) (Or.inl dvd) s a ha rfl
      have U := upd_spec j0 mid j1 a.1 t ht M.1 M.2 le
      have R := ih _ (by omega) mid j1 dvd M.2 le stop t c hc rfl
      have self : ∀ j, j < j1 → j < blockEnd block K j := by
        intro j hj
        have h1 := Nat.div_add_mod j block
        have h2 := Nat.mod_lt j block_pos
        rw [Nat.mul_comm] at h1
        unfold blockEnd
        omega
      refine ⟨step M.1.le M.2.le (fun j hj => ?_) (fun j a b => lt_of_le_of_lt a (self j b)) self L.1 U R.1,
        le_trans L.2 (le_max_left _ _)⟩
      obtain ⟨q, hq⟩ := dvd
      have h1 : j / block < q := Nat.div_lt_of_lt_mul (hq ▸ hj)
      have h2 : (j / block + 1) * block ≤ q * block := Nat.mul_le_mul_right _ h1
      rw [Nat.add_mul, one_mul, Nat.mul_comm q, ← hq] at h2
      exact le_trans (min_le_right _ _) h2

/-- The assumptions of `_Sweep.recurse.contract` can be met: a factor 0, two blocks of one column; `leaf` and `upd`
write one 0 into the history of their places. -/
example : ∃ (O : Seen (ℕ × ℕ → List ℂ)) (leaf : ℕ → ℕ → (ℕ × ℕ → List ℂ) → Prog (ℕ × ℕ → List ℂ))
    (upd : ℕ → ℕ → ℕ → (ℕ × ℕ → List ℂ) → Prog (ℕ × ℕ → List ℂ)),
    (∀ a b s, ∀ t ∈ leaf a b s, Treated O true 2 (fun _ => b) (fun _ => True) a b 1 s t) ∧
    (∀ a b c s, ∀ t ∈ upd a b c s, a < b → b < c → c ≤ 2 → Updated O true 2 a b c s t) ∧
    ∀ s, ∃ r, r ∈ _Sweep.recurse leaf upd 1 0 2 s := by
  let add : ℕ → ℕ → (ℕ × ℕ → List ℂ) → (ℕ × ℕ → List ℂ) :=
    fun a b s p => if p ∈ arith.front.places a b 0 2 true then s p ++ [0] else s p
  refine ⟨⟨fun s => s, fun _ _ => (0, 0), fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => [], fun _ _ _ => 0,
    fun _ _ _ => 0, fun _ _ => 1⟩, fun a b s => pure (add a b s), fun _ b c s => pure (add b c s), ?_, ?_, ?_⟩
  · intro a b s t ht
    obtain rfl : t = add a b s := ht
    have ab : ∀ p ∈ arith.front.places a b 0 2 true, a ≤ b := fun p hp =>
      le_of_lt (lt_of_le_of_lt (arith.front.mem_places.1 hp).1.2.1 (arith.front.mem_places.1 hp).1.2.2)
    exact ⟨fun p hp => ⟨[(a, b)], ⟨rfl, ab p hp, rfl⟩, by simp [add, hp, update_Z], le_rfl, le_rfl, by simp [update_Z]⟩,
      fun _ _ => by simp [abs1], fun _ _ => by simp [abs1], fun h => by simp at h, fun h => by simp at h,
      fun _ _ => ⟨[], by simp, by simp⟩, fun _ _ _ => by simp, fun _ _ _ => ⟨trivial, trivial⟩,
      fun p hp => ⟨if_neg hp, rfl⟩, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩
  · intro a b c s t ht _ _ _
    obtain rfl : t = add b c s := ht
    exact ⟨fun p hp => ⟨0, if_pos hp, by simp, by simp [update_Z]⟩, fun p hp => ⟨if_neg hp, rfl⟩, ⟨rfl, rfl, rfl⟩,
      ⟨rfl, rfl, rfl, rfl⟩⟩
  · intro s
    exact _Sweep.recurse.exists_result _ _ 1 Nat.one_pos (fun _ _ _ => Prog.exists_pure _)
      (fun _ _ _ _ => Prog.exists_pure _) 0 2 s

/-! ## `TileElimination.residues_of`, lines 165-175 -/

open arith.kernels.residue_product (Rows RestOk)

/-- `TileElimination.residues_of`. `to_int` is the call of `to_integers` (lines 167-169): its rests and its norms. Line
172 sets bit 4 if `rest != 0` for some row, which is also so if the rest is not a number or infinite; the last part of
the result says that it does. The signs of line 175 only change residues. -/
def TileElimination.residues_of (n_rows : ℕ) (to_int : Prog ((ℕ → Float64Val) × (ℕ → Float64Val))) :
    Prog (((ℕ → Float64Val) × (ℕ → Float64Val)) × Prop) := do
  let x ← to_int
  pure (x, ∃ i < n_rows, ¬ ((x.1 i).IsFin ∧ (x.1 i).val = 0))

theorem TileElimination.residues_of.exists_result (n_rows : ℕ) (to_int : Prog ((ℕ → Float64Val) × (ℕ → Float64Val)))
    (h : ∃ r, r ∈ to_int) : ∃ r, r ∈ TileElimination.residues_of n_rows to_int :=
  Prog.exists_bind h fun _ _ => Prog.exists_pure _

/-- **`TileElimination.residues_of`** (lines 165-175; page). `D` are the rows that were given, `b = bits`; a position `a`
runs over both parts of a complex entry. If the bit is not set, for each row:
1. each number is exactly a grid number `N 2^-b` with a whole number `N = D.integer b i a`;
2. `Σ N^2 ≤ 4^b`, that is, the row has norm at most 1.
`rows`: conclusions 2, 3 and 5 of `to_integers` with `s_i = b` (`arith.residue_product.to_integers.contract`, `RestOk`;
no report of bits 1 and 4, and `row_exp` has an entry `b` for each row: page, Assumes). `exps`: no inner exponents.
Conclusion 3 of the page (what the residues are remainders of) is exact arithmetic of whole numbers and is not stated
here. -/
theorem TileElimination.residues_of.contract (n_rows bits : ℕ)
    (to_int : Prog ((ℕ → Float64Val) × (ℕ → Float64Val))) (D : Rows) (exps : ∀ a < D.n_vals, D.e a = 0)
    (rows : ∀ x ∈ to_int, ∀ i < n_rows, RestOk D bits bits i (x.1 i) (x.2 i))
    (x : (ℕ → Float64Val) × (ℕ → Float64Val)) (bad : Prop)
    (out : (x, bad) ∈ TileElimination.residues_of n_rows to_int) (good : ¬ bad) : ∀ i < n_rows,
    (∀ a < D.n_vals, D.x i a = (D.integer bits i a : ℝ) * (2 : ℝ) ^ (-(bits : ℤ))) ∧
    ∑ a ∈ Finset.range D.n_vals, ((D.integer bits i a : ℤ) : ℝ) ^ 2 ≤ (4 : ℝ) ^ bits ∧
    ∑ a ∈ Finset.range D.n_vals, (D.x i a) ^ 2 ≤ 1 := by
  obtain ⟨r, hr, e⟩ := out
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  intro i hi
  obtain ⟨-, -, -, -, norm, top, exact, -⟩ := rows x hr i hi
  have zero : (x.1 i).val = 0 := by
    by_contra h
    exact good ⟨i, hi, fun c => h c.2⟩
  have four : ((2 : ℝ) ^ (bits : ℤ)) ^ 2 = (4 : ℝ) ^ bits := by
    rw [zpow_natCast, ← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  have eq : ∀ a < D.n_vals, D.x i a = (D.integer bits i a : ℝ) * (2 : ℝ) ^ (-(bits : ℤ)) := by
    intro a ha
    have h := exact zero a ha
    rw [exps a ha, add_zero] at h
    rw [h, mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero, mul_one]
  have sum := norm.trans (top.trans_eq four)
  refine ⟨eq, sum, ?_⟩
  have h : ∑ a ∈ Finset.range D.n_vals, (D.x i a) ^ 2 =
      (∑ a ∈ Finset.range D.n_vals, ((D.integer bits i a : ℤ) : ℝ) ^ 2) * ((2 : ℝ) ^ (-(bits : ℤ))) ^ 2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a ha => by rw [eq a (Finset.mem_range.1 ha), mul_pow]
  rw [h]
  refine (mul_le_mul_of_nonneg_right sum (sq_nonneg _)).trans_eq ?_
  rw [← four, ← mul_pow, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero, one_pow]

/-- The assumptions of `residues_of.contract` can be met: one row without a column, all rests 0. -/
example : ∃ (D : Rows) (o : ((ℕ → Float64Val) × (ℕ → Float64Val)) × Prop), (∀ a < D.n_vals, D.e a = 0) ∧
    (∀ x ∈ (pure (fun _ => float64Zero, fun _ => float64Zero) : Prog ((ℕ → Float64Val) × (ℕ → Float64Val))),
      ∀ i < 1, RestOk D 90 90 i (x.1 i) (x.2 i)) ∧
    o ∈ TileElimination.residues_of 1 (pure (fun _ => float64Zero, fun _ => float64Zero)) ∧ ¬ o.2 := by
  refine ⟨⟨fun _ => float64Zero, none, 0, 0, 0, none, 1⟩, ((fun _ => float64Zero, fun _ => float64Zero),
    ∃ i < 1, ¬ (float64Zero.IsFin ∧ float64Zero.val = 0)), fun a ha => absurd ha (Nat.not_lt_zero _), fun x hx i _ => ?_,
    ⟨_, rfl, rfl⟩, fun ⟨_, _, h⟩ => h ⟨isFin_float64Zero, val_float64Zero⟩⟩
  obtain rfl : x = (fun _ => float64Zero, fun _ => float64Zero) := hx
  have z : float64Zero.val = 0 := val_float64Zero
  refine ⟨⟨isFin_float64Zero, z.ge, isFin_float64Zero, z.ge⟩, fun a ha => absurd ha (Nat.not_lt_zero _),
    by simp [z], by simp [z], by simp [z], by rw [z, zero_pow two_ne_zero]; exact sq_nonneg _,
    fun _ a ha => absurd ha (Nat.not_lt_zero _), fun h => absurd z h⟩

/-! ## Forms: what `conclude` and the steps after it use (page, Lemma 3) -/

open scoped Matrix

open Cells (qf herm scatter sel ElimIneq)

/-! ## `PackedFront.conclude`, lines 1130-1175 -/

open elimination.stored_forms (grid)

/-- Lines 1136-1139 for one row: `r` the reduced sum, `T = rounds + N + 1`. The product of line 1137 is a product of
the host, taken from left to right. -/
noncomputable def PackedFront.conclude.loss (M : ArithModel) (cx : Bool) (r : Float64Val) (T n : ℕ) : Float64Val :=
  let apriori := M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn (lit M (2 ^ (-104 : ℤ))) (lit M T)) (lit M 10))
    (lit M ((cx.toNat + 1 : ℕ) : ℝ))) (lit M n)
  M.mul_rn (M.add_rn (M.mul_rn r (lit M (1 + 2 ^ (-51 : ℤ)))) apriori) SUM_FACTOR

/-- Line 1157 for a row of `R`: `n2 = n - k`. -/
noncomputable def PackedFront.conclude.stored (M : ArithModel) (cx : Bool) (n2 : ℕ) (sur : Float64Val) : Float64Val :=
  M.mul_rn (M.add_rn sur (grid M cx n2)) SUM_FACTOR

/-- `PackedFront.conclude`, ONE STEP: the tests of lines 1134-1135 and 1148, the losses of lines 1136-1139 and the
stored losses of line 1157. `r`: the sums after `reduce_sum`; `q`, `amax`: the sums of squares and the largest entries
of the rows. -/
noncomputable def PackedFront.conclude (M : ArithModel) (cx : Bool) (n k T : ℕ) (r q amax : Fin n → Float64Val)
    (bits : ℕ) (delta : Float64Val) : Prog ((Fin n → Float64Val) × (Fin n → Float64Val)) := do
  Prog.require (∀ i, Float64Val.le (M.mul_rn (q i) SUM_FACTOR) (lit M (4 ^ bits)) ∧
    Float64Val.le (amax i) (lit M (8 * ((cx.toNat + 1 : ℕ) : ℝ))))                                  -- 1134-1135
  let sur := fun i => PackedFront.conclude.loss M cx (r i) T n
  Prog.require ((∀ i : Fin n, (i : ℕ) < k → Float64Val.lt (sur i) delta) ∧ ∀ i, (sur i).IsFin)    -- 1148
  pure (sur, fun i => PackedFront.conclude.stored M cx (n - k) (sur i))

theorem PackedFront.conclude.exists_result (M : ArithModel) (cx : Bool) (n k T : ℕ) (r q amax : Fin n → Float64Val)
    (bits : ℕ) (delta : Float64Val)
    (t1 : ∀ i, Float64Val.le (M.mul_rn (q i) SUM_FACTOR) (lit M (4 ^ bits)) ∧
      Float64Val.le (amax i) (lit M (8 * ((cx.toNat + 1 : ℕ) : ℝ))))
    (t2 : (∀ i : Fin n, (i : ℕ) < k → Float64Val.lt (PackedFront.conclude.loss M cx (r i) T n) delta) ∧
      ∀ i, (PackedFront.conclude.loss M cx (r i) T n).IsFin) :
    ∃ o, o ∈ PackedFront.conclude M cx n k T r q amax bits delta :=
  Prog.exists_bind (Prog.exists_require t1) fun _ _ =>
    Prog.exists_bind (Prog.exists_require t2) fun _ _ => Prog.exists_pure _

/-- A finite loss is at least `(1 + 2^-31) (rstar + 40 u^2 d n T)`. -/
private lemma loss_ge (M : ArithModel) (cx : Bool) {r : Float64Val} {T n : ℕ} {rstar : ℝ} (rs : 0 ≤ rstar)
    (held : r.IsFin → (1 - 2 ^ (-33 : ℤ)) * rstar ≤ r.val) (T1 : 1 ≤ T) (few : T ≤ 2 ^ 22) (n1 : 1 ≤ n)
    (small : n < 2 ^ 30) (fin : (PackedFront.conclude.loss M cx r T n).IsFin) :
    (1 + 2 ^ (-31 : ℤ)) * (rstar + 40 * u ^ 2 * (cx.toNat + 1 : ℕ) * n * T)
      ≤ (PackedFront.conclude.loss M cx r T n).val := by
  unfold PackedFront.conclude.loss at fin ⊢
  -- `η = etaMin / 2`: `linarith` must not see a division next to powers with negative exponents
  obtain ⟨η, hη⟩ : ∃ η : ℝ, etaMin = 2 * η := ⟨etaMin / 2, by ring⟩
  have ηh : etaMin / 2 = η := by rw [hη]; ring
  have η0 : 0 ≤ η := by rw [← ηh]; unfold etaMin; positivity
  set d := cx.toNat + 1 with hd
  have d2 : d ≤ 2 := by rw [hd]; cases cx <;> simp
  have d1 : 1 ≤ d := by omega
  have f2 := mul_rn_isFin_args M fin
  have f3 := add_rn_isFin_args M f2.1
  have f4 := mul_rn_isFin_args M f3.1
  have l104 := lit_exact M (isFloat64_zpow (e := -104) (by norm_num) (by norm_num))
  have lT := lit_exact M (x := (T : ℝ)) (by simpa using dyadic T 0 (by omega) (by norm_num) (by norm_num))
  have l10 := lit_exact M (x := (10 : ℝ)) (by simpa using dyadic 10 0 (by norm_num) (by norm_num) (by norm_num))
  have ld := lit_exact M (x := (d : ℝ)) (by simpa using dyadic d 0 (by omega) (by norm_num) (by norm_num))
  have ln := lit_exact M (x := (n : ℝ)) (by simpa using dyadic n 0 (by omega) (by norm_num) (by norm_num))
  have exact : ∀ (a b : Float64Val) (m : ℕ), a.IsFin → b.IsFin → a.val * b.val = (m : ℝ) * 2 ^ (-104 : ℤ) →
      m < 2 ^ 53 → (M.mul_rn a b).IsFin ∧ (M.mul_rn a b).val = (m : ℝ) * 2 ^ (-104 : ℤ) := by
    intro a b m ha hb e hm
    have h : IsFloat64 (a.val * b.val) := by rw [e]; exact dyadic m _ hm (by norm_num) (by norm_num)
    rw [mul_rn_of_exact M ha hb h]
    exact ⟨trivial, e⟩
  have dT : d * T ≤ 2 ^ 23 := le_trans (Nat.mul_le_mul d2 few) (by norm_num)
  obtain ⟨g1, v1⟩ := exact _ _ T l104.1 lT.1 (by rw [l104.2, lT.2, mul_comm]) (by omega)
  obtain ⟨g2, v2⟩ := exact _ _ (T * 10) g1 l10.1 (by rw [v1, l10.2]; push_cast; ring) (by omega)
  obtain ⟨g3, v3⟩ := exact _ _ (T * 10 * d) g2 ld.1 (by rw [v2, ld.2]; push_cast; ring) (by
    have h : T * 10 * d = d * T * 10 := by ring
    omega)
  set a3 := M.mul_rn (M.mul_rn (M.mul_rn (lit M (2 ^ (-104 : ℤ))) (lit M T)) (lit M 10)) (lit M (d : ℝ)) with ha3
  set A : ℝ := 40 * u ^ 2 * d * n * T with hA
  have Aeq : a3.val * (lit M (n : ℝ)).val = A := by
    rw [v3, ln.2, hA]
    have : (40 : ℝ) * u ^ 2 = 10 * 2 ^ (-104 : ℤ) := by unfold u; norm_num
    rw [this]; push_cast; ring
  have A0 : 0 ≤ A := by positivity
  have Abig : (2 : ℝ) ^ (-101 : ℤ) ≤ A := by
    have h1 : (1 : ℝ) ≤ (d : ℝ) * n * T := by
      have : 1 ≤ d * n * T := Nat.mul_pos (Nat.mul_pos d1 n1) T1
      exact_mod_cast this
    have h2 : (2 : ℝ) ^ (-101 : ℤ) ≤ 40 * u ^ 2 := by unfold u; norm_num
    have h3 : (0 : ℝ) ≤ 40 * u ^ 2 := by positivity
    have h4 := mul_le_mul_of_nonneg_left h1 h3
    rw [hA]
    have e : 40 * u ^ 2 * (d : ℝ) * n * T = 40 * u ^ 2 * ((d : ℝ) * n * T) := by ring
    linarith
  set ap := M.mul_rn a3 (lit M (n : ℝ)) with hap
  have u0 := one_sub_u_nonneg
  have eta : etaMin ≤ (2 : ℝ) ^ (-200 : ℤ) := by
    unfold etaMin; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have aplow : (1 - u) * A - η ≤ ap.val := by
    rw [hap, mul_rn_val M f3.2, Aeq, ← ηh]
    exact rn_ge M A0
  have ap0 : 0 ≤ ap.val := by
    rw [hap, mul_rn_val M f3.2, Aeq]
    exact rn_nonneg M A0
  have c : IsFloat64 (1 + (2 : ℝ) ^ (-51 : ℤ)) := by
    have e : (1 : ℝ) + 2 ^ (-51 : ℤ) = ((2 ^ 51 + 1 : ℕ) : ℝ) * 2 ^ (-51 : ℤ) := by push_cast; norm_num
    rw [e]; exact dyadic _ _ (by norm_num) (by norm_num) (by norm_num)
  have lc := lit_exact M c
  have rfin := f4.1
  have r_low := held rfin
  have c33 : (0 : ℝ) ≤ 1 - (2 : ℝ) ^ (-33 : ℤ) := by norm_num
  have r0 : 0 ≤ r.val := le_trans (mul_nonneg c33 rs) r_low
  set t1 := M.mul_rn r (lit M (1 + 2 ^ (-51 : ℤ))) with ht1
  have t1low : r.val ≤ t1.val := by
    rw [ht1, mul_rn_val M f3.1, lc.2]
    refine le_rn_of_le M (isFloat64Unbounded_val rfin) ?_
    exact le_mul_of_one_le_right r0 (le_add_of_nonneg_right (by positivity))
  have t10 : 0 ≤ t1.val := le_trans r0 t1low
  set t2 := M.add_rn t1 ap with ht2
  have t2low : (1 - u) * (t1.val + ap.val) ≤ t2.val := by
    rw [ht2, add_rn_val M f2.1]
    exact rn_add_ge M (isFloat64Unbounded_val f3.1) (isFloat64Unbounded_val f3.2) (add_nonneg t10 ap0)
  have t20 : 0 ≤ t2.val := le_trans (mul_nonneg u0 (add_nonneg t10 ap0)) t2low
  have sf : SUM_FACTOR.val = 1 + 2 ^ (-30 : ℤ) := rfl
  have sf0 : (0 : ℝ) ≤ 1 + 2 ^ (-30 : ℤ) := by norm_num
  have slow : (1 - u) * (t2.val * (1 + 2 ^ (-30 : ℤ))) - η ≤ (M.mul_rn t2 SUM_FACTOR).val := by
    rw [mul_rn_val M fin, sf, ← ηh]
    exact rn_ge M (mul_nonneg t20 sf0)
  set k := (1 - u) * (1 - u) * (1 + (2 : ℝ) ^ (-30 : ℤ)) with hk
  have k0 : 0 ≤ k := mul_nonneg (mul_nonneg u0 u0) sf0
  have k2 : k ≤ 2 := by rw [hk]; unfold u; norm_num
  have m1 : 1 + (2 : ℝ) ^ (-31 : ℤ) ≤ k * (1 - (2 : ℝ) ^ (-33 : ℤ)) := by rw [hk]; unfold u; norm_num
  have m2 : 1 + (2 : ℝ) ^ (-31 : ℤ) + 2 ^ (-33 : ℤ) ≤ k * (1 - u) := by rw [hk]; unfold u; norm_num
  have main : k * ((1 - (2 : ℝ) ^ (-33 : ℤ)) * rstar + ((1 - u) * A - η)) - η
      ≤ (M.mul_rn t2 SUM_FACTOR).val := by
    refine le_trans ?_ slow
    refine sub_le_sub_right ?_ _
    have h1 : (1 - (2 : ℝ) ^ (-33 : ℤ)) * rstar + ((1 - u) * A - η) ≤ t1.val + ap.val :=
      add_le_add (r_low.trans t1low) aplow
    refine (mul_le_mul_of_nonneg_left h1 k0).trans ?_
    have h3 := mul_le_mul_of_nonneg_left t2low (mul_nonneg u0 sf0)
    have e : k * (t1.val + ap.val) = (1 - u) * (1 + 2 ^ (-30 : ℤ)) * ((1 - u) * (t1.val + ap.val)) := by rw [hk]; ring
    have e' : (1 - u) * (1 + (2 : ℝ) ^ (-30 : ℤ)) * t2.val = (1 - u) * (t2.val * (1 + 2 ^ (-30 : ℤ))) := by ring
    exact e.le.trans (h3.trans e'.le)
  refine le_trans ?_ main
  have p1 := mul_le_mul_of_nonneg_right m1 rs
  have p2 := mul_le_mul_of_nonneg_right m2 A0
  have p3 : k * η ≤ etaMin := by
    rw [hη]; exact mul_le_mul_of_nonneg_right k2 η0
  have p4 : 2 * etaMin ≤ (2 : ℝ) ^ (-33 : ℤ) * A := by
    have h1 : (2 : ℝ) ^ (-134 : ℤ) ≤ (2 : ℝ) ^ (-33 : ℤ) * A := by
      have h := mul_le_mul_of_nonneg_left Abig (show (0 : ℝ) ≤ 2 ^ (-33 : ℤ) by positivity)
      rwa [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)] at h
    have h2 : 2 * (2 : ℝ) ^ (-200 : ℤ) ≤ (2 : ℝ) ^ (-134 : ℤ) := by norm_num
    linarith only [h1, h2, eta]
  have e : k * ((1 - (2 : ℝ) ^ (-33 : ℤ)) * rstar + ((1 - u) * A - η)) - η =
      k * (1 - (2 : ℝ) ^ (-33 : ℤ)) * rstar + k * (1 - u) * A - k * η - η := by ring
  have e0 : (0 : ℝ) ≤ etaMin := by unfold etaMin; positivity
  rw [e]
  linarith only [p1, p2, p3, p4, e0, η0, hη]

/-- A finite stored loss is at least the loss plus the grid `g = n2 (cx+1) 2^-92`. -/
private lemma stored_loss_ge (M : ArithModel) (cx : Bool) {n2 : ℕ} {sur : Float64Val} (small : n2 < 2 ^ 30)
    (s0 : (2 : ℝ) ^ (-101 : ℤ) ≤ sur.val) (fin : (PackedFront.conclude.stored M cx n2 sur).IsFin) :
    sur.val + (n2 * (cx.toNat + 1) : ℕ) * 2 ^ (-92 : ℤ) ≤ (PackedFront.conclude.stored M cx n2 sur).val := by
  unfold PackedFront.conclude.stored at fin ⊢
  obtain ⟨η, hη⟩ : ∃ η : ℝ, etaMin = 2 * η := ⟨etaMin / 2, by ring⟩
  have ηh : etaMin / 2 = η := by rw [hη]; ring
  have η0 : 0 ≤ η := by rw [← ηh]; unfold etaMin; positivity
  set w := n2 * (cx.toNat + 1) with hw
  have w53 : w < 2 ^ 53 := by
    have : cx.toNat + 1 ≤ 2 := by cases cx <;> simp
    have := Nat.mul_le_mul (le_of_lt small) this
    omega
  have gl := lit_exact M (dyadic w (-92) w53 (by norm_num) (by norm_num))
  have gv : (grid M cx n2).IsFin ∧ (grid M cx n2).val = (w : ℝ) * 2 ^ (-92 : ℤ) := gl
  have f1 := mul_rn_isFin_args M fin
  have f2 := add_rn_isFin_args M f1.1
  set g : ℝ := (w : ℝ) * 2 ^ (-92 : ℤ) with hg
  have g0 : 0 ≤ g := by positivity
  have sur0 : 0 ≤ sur.val := le_trans (by positivity) s0
  have u0 := one_sub_u_nonneg
  have t : (1 - u) * (sur.val + g) ≤ (M.add_rn sur (grid M cx n2)).val := by
    rw [add_rn_val M f1.1, gv.2]
    refine rn_add_ge M (isFloat64Unbounded_val f2.1) ?_ (add_nonneg sur0 g0)
    rw [← gv.2]; exact isFloat64Unbounded_val gv.1
  set t2 := M.add_rn sur (grid M cx n2) with ht2
  have t20 : 0 ≤ t2.val := le_trans (mul_nonneg u0 (add_nonneg sur0 g0)) t
  have sf : SUM_FACTOR.val = 1 + 2 ^ (-30 : ℤ) := rfl
  have sf0 : (0 : ℝ) ≤ 1 + 2 ^ (-30 : ℤ) := by norm_num
  have slow : (1 - u) * (t2.val * (1 + 2 ^ (-30 : ℤ))) - η ≤ (M.mul_rn t2 SUM_FACTOR).val := by
    rw [mul_rn_val M fin, sf, ← ηh]
    exact rn_ge M (mul_nonneg t20 sf0)
  have m : 1 + (2 : ℝ) ^ (-31 : ℤ) ≤ (1 - u) * (1 - u) * (1 + 2 ^ (-30 : ℤ)) := by unfold u; norm_num
  have h1 := mul_le_mul_of_nonneg_left t (mul_nonneg u0 sf0)
  have h2 := mul_le_mul_of_nonneg_right m (add_nonneg sur0 g0)
  have h3 : η ≤ (2 : ℝ) ^ (-31 : ℤ) * sur.val := by
    have a : (2 : ℝ) ^ (-132 : ℤ) ≤ (2 : ℝ) ^ (-31 : ℤ) * sur.val := by
      have h := mul_le_mul_of_nonneg_left s0 (show (0 : ℝ) ≤ 2 ^ (-31 : ℤ) by positivity)
      rwa [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)] at h
    have b : etaMin ≤ (2 : ℝ) ^ (-132 : ℤ) := by
      unfold etaMin; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith only [a, b, hη, η0]
  have h4 : (0 : ℝ) ≤ (2 : ℝ) ^ (-31 : ℤ) * g := by positivity
  linarith

/-- A finite loss of a row with a sum `r ≤ 2^40` is small. -/
private lemma loss_le (M : ArithModel) (cx : Bool) {r : Float64Val} {T n : ℕ} (r0 : 0 ≤ r.val)
    (r40 : r.val ≤ 2 ^ (40 : ℤ)) (few : T ≤ 2 ^ 22) (small : n < 2 ^ 30)
    (fin : (PackedFront.conclude.loss M cx r T n).IsFin) :
    (PackedFront.conclude.loss M cx r T n).val ≤ 2 ^ (43 : ℤ) := by
  unfold PackedFront.conclude.loss at fin ⊢
  set d := cx.toNat + 1 with hd
  have d2 : d ≤ 2 := by rw [hd]; cases cx <;> simp
  have f2 := mul_rn_isFin_args M fin
  have f3 := add_rn_isFin_args M f2.1
  have f4 := mul_rn_isFin_args M f3.1
  have f5 := mul_rn_isFin_args M f3.2
  have f6 := mul_rn_isFin_args M f5.1
  have f7 := mul_rn_isFin_args M f6.1
  have l104 := lit_exact M (isFloat64_zpow (e := -104) (by norm_num) (by norm_num))
  have lT := lit_exact M (x := (T : ℝ)) (by simpa using dyadic T 0 (by omega) (by norm_num) (by norm_num))
  have l10 := lit_exact M (x := (10 : ℝ)) (by simpa using dyadic 10 0 (by norm_num) (by norm_num) (by norm_num))
  have ld := lit_exact M (x := (d : ℝ)) (by simpa using dyadic d 0 (by omega) (by norm_num) (by norm_num))
  have ln := lit_exact M (x := (n : ℝ)) (by simpa using dyadic n 0 (by omega) (by norm_num) (by norm_num))
  have c : IsFloat64 (1 + (2 : ℝ) ^ (-51 : ℤ)) := by
    have e : (1 : ℝ) + 2 ^ (-51 : ℤ) = ((2 ^ 51 + 1 : ℕ) : ℝ) * 2 ^ (-51 : ℤ) := by push_cast; norm_num
    rw [e]; exact dyadic _ _ (by norm_num) (by norm_num) (by norm_num)
  have lc := lit_exact M c
  -- one product of numbers between 0 and powers of two
  have prod : ∀ (a b : Float64Val) (i j : ℤ), (M.mul_rn a b).IsFin → 0 ≤ a.val → 0 ≤ b.val → a.val ≤ 2 ^ i →
      b.val ≤ 2 ^ j → -1074 ≤ i + j → i + j ≤ 1023 →
      0 ≤ (M.mul_rn a b).val ∧ (M.mul_rn a b).val ≤ 2 ^ (i + j) := by
    intro a b i j f a0 b0 ai bj lo hi
    rw [mul_rn_val M f]
    refine ⟨rn_nonneg M (mul_nonneg a0 b0), rn_le_of_le M (isFloat64Unbounded_zpow lo) ?_⟩
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact mul_le_mul ai bj b0 (by positivity)
  have Tb : (T : ℝ) ≤ 2 ^ (22 : ℤ) := by exact_mod_cast few
  have nb : (n : ℝ) ≤ 2 ^ (30 : ℤ) := by exact_mod_cast small.le
  have db : (d : ℝ) ≤ 2 ^ (1 : ℤ) := by rw [zpow_one]; exact_mod_cast d2
  have g1 := prod _ _ (-104) 22 f7.1 (by rw [l104.2]; positivity) (by rw [lT.2]; positivity) l104.2.le
    (lT.2.le.trans Tb) (by norm_num) (by norm_num)
  have g2 := prod _ _ (-104 + 22) 4 f6.1 g1.1 (by rw [l10.2]; norm_num) g1.2 (by rw [l10.2]; norm_num) (by norm_num)
    (by norm_num)
  have g3 := prod _ _ (-104 + 22 + 4) 1 f5.1 g2.1 (by rw [ld.2]; positivity) g2.2 (ld.2.le.trans db) (by norm_num)
    (by norm_num)
  have g4 := prod _ _ (-104 + 22 + 4 + 1) 30 f3.2 g3.1 (by rw [ln.2]; positivity) g3.2 (ln.2.le.trans nb) (by norm_num)
    (by norm_num)
  have g5 := prod _ _ 40 1 f3.1 r0 (by rw [lc.2]; positivity) r40 (by rw [lc.2]; norm_num) (by norm_num) (by norm_num)
  set ap := M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn (lit M (2 ^ (-104 : ℤ))) (lit M T)) (lit M 10))
    (lit M (d : ℝ))) (lit M n) with hap
  set t1 := M.mul_rn r (lit M (1 + 2 ^ (-51 : ℤ))) with ht1
  have ap1 : ap.val ≤ 2 ^ (41 : ℤ) := g4.2.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have t2 : 0 ≤ (M.add_rn t1 ap).val ∧ (M.add_rn t1 ap).val ≤ 2 ^ (42 : ℤ) := by
    rw [add_rn_val M f2.1]
    refine ⟨rn_nonneg M (add_nonneg g5.1 g4.1), rn_le_of_le M (isFloat64Unbounded_zpow (by norm_num)) ?_⟩
    have e : (2 : ℝ) ^ (42 : ℤ) = 2 ^ (41 : ℤ) + 2 ^ (41 : ℤ) := by norm_num
    rw [e]
    exact add_le_add (g5.2.trans_eq (by norm_num)) ap1
  have sf : SUM_FACTOR.val = 1 + 2 ^ (-30 : ℤ) := rfl
  exact (prod _ _ 42 1 fin t2.1 (by rw [sf]; positivity) t2.2 (by rw [sf]; norm_num) (by norm_num) (by norm_num)).2
    |>.trans_eq (by norm_num)

/-- The stored loss of line 1157 of a moderate loss is finite. -/
private lemma stored_fin (M : ArithModel) (cx : Bool) {n2 : ℕ} {sur : Float64Val} (small : n2 < 2 ^ 30)
    (sf : sur.IsFin) (s0 : 0 ≤ sur.val) (s43 : sur.val ≤ 2 ^ (43 : ℤ)) :
    (PackedFront.conclude.stored M cx n2 sur).IsFin := by
  have d2 : cx.toNat + 1 ≤ 2 := by cases cx <;> simp
  set w := n2 * (cx.toNat + 1) with hw
  have w31 : w ≤ 2 ^ 31 := le_trans (Nat.mul_le_mul small.le d2) (by norm_num)
  have gl := lit_exact M (dyadic w (-92) (by omega) (by norm_num) (by norm_num))
  have gv : (grid M cx n2).IsFin ∧ (grid M cx n2).val = (w : ℝ) * 2 ^ (-92 : ℤ) := gl
  have g0 : 0 ≤ (grid M cx n2).val := by rw [gv.2]; positivity
  have g1 : (grid M cx n2).val ≤ 2 ^ (43 : ℤ) := by
    rw [gv.2]
    have h : (w : ℝ) ≤ 2 ^ (31 : ℤ) := by exact_mod_cast w31
    refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have big : ∀ e : ℤ, -1074 ≤ e → e ≤ 1023 → ∀ x : ℝ, 0 ≤ x → x ≤ 2 ^ e → |M.rn x| ≤ omegaMax := by
    intro e lo hi x x0 xe
    refine abs_rn_le_omegaMax M ?_
    rw [abs_of_nonneg x0]
    exact xe.trans ((le_abs_self _).trans (isFloat64_zpow lo hi).2)
  have a44 : sur.val + (grid M cx n2).val ≤ 2 ^ (44 : ℤ) := by
    have e : (2 : ℝ) ^ (44 : ℤ) = 2 ^ (43 : ℤ) + 2 ^ (43 : ℤ) := by norm_num
    rw [e]; exact add_le_add s43 g1
  have af : (M.add_rn sur (grid M cx n2)).IsFin :=
    (add_rn_isFin_iff M).2 ⟨sf, gv.1, big 44 (by norm_num) (by norm_num) _ (add_nonneg s0 g0) a44⟩
  have av := add_rn_val M af
  have t0 : 0 ≤ (M.add_rn sur (grid M cx n2)).val := by rw [av]; exact rn_nonneg M (add_nonneg s0 g0)
  have t44 : (M.add_rn sur (grid M cx n2)).val ≤ 2 ^ (44 : ℤ) := by
    rw [av]; exact rn_le_of_le M (isFloat64Unbounded_zpow (by norm_num)) a44
  have v : SUM_FACTOR.val = 1 + 2 ^ (-30 : ℤ) := rfl
  refine (mul_rn_isFin_iff M).2 ⟨af, trivial, big 45 (by norm_num) (by norm_num) _ (mul_nonneg t0 (by
    rw [v]; positivity)) ?_⟩
  have e : (2 : ℝ) ^ (45 : ℤ) = 2 ^ (44 : ℤ) * 2 := by norm_num
  rw [e, v]
  exact mul_le_mul t44 (by norm_num) (by positivity) (by positivity)

/-- **`PackedFront.conclude`** (lines 1130-1175; page), one step. `n = k + m`: `k` pivots and `m` rows in `R`;
`d = cx + 1`; `N` the number of parts, `T = rounds + N + 1`.

Page assumptions, as hypotheses:
* `count`, `few`, `small`: `rounds` is far below `2^22`, `n < 2^30` (page, Why, steps 1 and 2);
* `held`: `r_i` has been added up with at most `2^20` roundings to nearest, all other additions go upwards, so it is
  at least `(1 - 2^-33)` times the exact sum `rstar_i` (page, Assumes and Why, step 3);
* `qsum`, `blocks`: `q_i` is the sum of the squares of the norms `ν` of the blocks (`_Sweep.recurse.contract`,
  `squares`); `vnn`: a norm is never negative (`to_integers`, `int_norm`).

Concludes:
1. every row passes with `Σ ν^2 ≤ 4^90`, so its norm is at most 1, and its `amax` is at most `8d` (line 1135);
2. every loss is finite and at least `(1 + 2^-31)(rstar_i + 40 u^2 d n T)`;
3. for a pivot the loss is below `delta`;
4. an error whose row sum is at most what `pivot_tiles` and `rows_of_x` allow (page, Why, step 3, first line) has a row
   sum at most the loss;
5. the elimination inequality (page, Lemma 3 and Why, step 5). Here the hypotheses are the conclusions of
   `pivot_tiles`, `rows_of_x`, `schur_complement` and `pack_rows`, with `D = diag (2^-e)`:
   `D Mx D = F J F* + (C on R x R) + diag t + E`; `t ≥ delta` on the pivots and `t ≥ 0` on `R` (`t = v' - p`, from
   `diag_shift` and `pending_surplus`); the errors `E` as in 4; `C` within `d 2^-92` of the grid numbers `2^-92 Ns`.
   On a pivot `t` need not reach `delta`: the shift is `RN(pending + delta)` (line 773), so only
   `t ≥ RN(pending + delta) - p` with the exact loss `p` and `pending ≥ (1 + 2^-31) p` (`diag_shift.contract`,
   `pending_surplus.contract`). This is above every 64-bit number below `delta`, so above the loss. `delta ≥ 2^-1000`
   is for the caller: this function does not test it (`elimination/numeric.py:108` asks `0 < delta <= 1e-9` of its caller); the default is `1e-21`,
   `count/tree_stage.py:26` gives `1e-19`, a repetition multiplies by 100 (`elimination/numeric.py:30, 348`), and
   `assembly/final_system.py:666` takes it from the configuration.
   `r_i ≤ 2^40` on `R`: page, Why, step 4 (`|W_ij| < 19` there, from the pairs; not proved here).
   Then the stored losses of line 1157 are finite and above 0, and
   `x* Mx x + Σ_c |f_c* x|^2 ≥ Σ_(p pivot) (t_p - loss_p) 4^(e_p) |x_p|^2 + S[x_R]`, with positive factors, for the
   stored form `S` on `R` with these losses.
Not in this step: the hashed sums, the fault words, `rowmax` (page, conclusions 3, 5 in part and 7). -/
theorem PackedFront.conclude.contract (M : ArithModel) (cx : Bool) {k m : ℕ} (T N rounds : ℕ)
    (count : T = rounds + N + 1) (few : T ≤ 2 ^ 22) (small : k + m < 2 ^ 30)
    (r q amax : Fin (k + m) → Float64Val) (delta : Float64Val) (deltafin : delta.IsFin)
    (sur s : Fin (k + m) → Float64Val)
    (rstar : Fin (k + m) → ℝ) (rstar0 : ∀ i, 0 ≤ rstar i)
    (held : ∀ i, (r i).IsFin → (1 - 2 ^ (-33 : ℤ)) * rstar i ≤ (r i).val)
    (norms : Fin (k + m) → List Float64Val)
    (qsum : ∀ i, q i = (norms i).foldl (fun a ν => M.add_rn a (M.mul_rn ν ν)) float64Zero)
    (blocks : ∀ i, (norms i).length ≤ 2 ^ 20) (vnn : ∀ i, ∀ ν ∈ norms i, NonNegOrInf ν)
    (out : (sur, s) ∈ PackedFront.conclude M cx (k + m) k T r q amax 90 delta) :
    (∀ i, ((norms i).map fun ν => ν.val ^ 2).sum ≤ (4 : ℝ) ^ 90 ∧
      Float64Val.le (amax i) (lit M (8 * ((cx.toNat + 1 : ℕ) : ℝ)))) ∧
    (∀ i, (sur i).IsFin ∧
      (1 + 2 ^ (-31 : ℤ)) * (rstar i + 40 * u ^ 2 * (cx.toNat + 1 : ℕ) * (k + m : ℕ) * T) ≤ (sur i).val) ∧
    (∀ i : Fin (k + m), (i : ℕ) < k → (sur i).val < delta.val) ∧
    (∀ (i : Fin (k + m)) (err : Fin (k + m) → ℂ),
      ∑ j, abs1 (err j) ≤ (1 + u) * rstar i
        + (k + m : ℕ) * (cx.toNat + 1 : ℕ) * u ^ 2 * (25 * N + 11 * rounds) + (k + m : ℕ) * 2 ^ (-1073 : ℤ) →
      ∑ j, abs1 (err j) ≤ (sur i).val) ∧
    (∀ {K : ℕ} (Mx E : Matrix (Fin (k + m)) (Fin (k + m)) ℂ) (F : Matrix (Fin (k + m)) (Fin K) ℂ) (σ : Fin K → ℝ)
      (C : Matrix (Fin m) (Fin m) ℂ) (t : Fin (k + m) → ℝ) (e : Fin (k + m) → ℤ) (ids : Fin m → ℕ)
      (Ns : Fin m → Fin m → ℤ × ℤ),
      (∀ c, σ c = 1 ∨ σ c = -1) → E.IsHermitian → C.IsHermitian →
      Matrix.diagonal (fun i => (2 : ℂ) ^ (-e i)) * Mx * Matrix.diagonal (fun i => (2 : ℂ) ^ (-e i)) =
        F * Matrix.diagonal (fun c => (σ c : ℂ)) * Fᴴ + scatter (Fin.natAdd k) (Fin.natAdd k) C
          + Matrix.diagonal (fun i => (t i : ℂ)) + E →
      (∀ i, ∑ j, abs1 (E i j) ≤ (1 + u) * rstar i
        + (k + m : ℕ) * (cx.toNat + 1 : ℕ) * u ^ 2 * (25 * N + 11 * rounds) + (k + m : ℕ) * 2 ^ (-1073 : ℤ)) →
      (2 : ℝ) ^ (-1000 : ℤ) ≤ delta.val →
      (∀ i : Fin (k + m), (i : ℕ) < k → ∃ (pend : Float64Val) (p : ℝ), pend.IsFin ∧ (M.add_rn pend delta).IsFin ∧
        0 ≤ p ∧ (1 + 2 ^ (-31 : ℤ)) * p ≤ pend.val ∧ (M.add_rn pend delta).val - p ≤ t i) →
      (∀ i : Fin m, 0 ≤ t (Fin.natAdd k i)) →
      (∀ i j, ‖C i j - herm (fun i j => (2 : ℂ) ^ (-92 : ℤ) * ⟨(Ns i j).1, (Ns i j).2⟩) i j‖
        ≤ (cx.toNat + 1 : ℕ) * 2 ^ (-92 : ℤ)) →
      (∀ i : Fin m, (r (Fin.natAdd k i)).val ≤ 2 ^ (40 : ℤ)) →
      (∀ i : Fin m, (s (Fin.natAdd k i)).IsFin ∧ 0 < (s (Fin.natAdd k i)).val) ∧
      ElimIneq Mx (fun c i => if σ c < 0 then F i c * (2 : ℂ) ^ (e i) else 0)
        (fun p => (t p - (sur p).val) * (4 : ℝ) ^ (e p)) (Fin.natAdd k)
        (Cells.StoredForm.value ⟨ids, Ns, fun i => e (Fin.natAdd k i), fun i => s (Fin.natAdd k i)⟩)) := by
  unfold PackedFront.conclude at out
  obtain ⟨_, t1, hr⟩ := Prog.mem_bind.1 out
  obtain ⟨_, t2, last⟩ := Prog.mem_bind.1 hr
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Prog.mem_pure.1 last)
  set d := cx.toNat + 1 with hd
  have d1 : 1 ≤ d := by omega
  have d2 : d ≤ 2 := by rw [hd]; cases cx <;> simp
  have T1 : 1 ≤ T := by omega
  have loss : ∀ i : Fin (k + m), (1 + 2 ^ (-31 : ℤ)) * (rstar i + 40 * u ^ 2 * d * (k + m : ℕ) * T)
      ≤ (PackedFront.conclude.loss M cx (r i) T (k + m)).val := fun i =>
    loss_ge M cx (rstar0 i) (held i) T1 few (Fin.pos i) small (t2.2 i)
  -- conclusion 4
  have errs : ∀ (i : Fin (k + m)) (err : Fin (k + m) → ℂ),
      ∑ j, abs1 (err j) ≤ (1 + u) * rstar i
        + (k + m : ℕ) * d * u ^ 2 * (25 * N + 11 * rounds) + (k + m : ℕ) * 2 ^ (-1073 : ℤ) →
      ∑ j, abs1 (err j) ≤ (PackedFront.conclude.loss M cx (r i) T (k + m)).val := by
    intro i err h
    refine h.trans (le_trans ?_ (loss i))
    have n1 : 1 ≤ k + m := Fin.pos i
    set n : ℝ := ((k + m : ℕ) : ℝ) with hn
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have dr : (1 : ℝ) ≤ d := by exact_mod_cast d1
    have Te : (T : ℝ) = rounds + N + 1 := by rw [count]; push_cast; ring
    have c1 : (1 + u) * rstar i ≤ (1 + 2 ^ (-31 : ℤ)) * rstar i :=
      mul_le_mul_of_nonneg_right (by unfold u; norm_num) (rstar0 i)
    have eta : (2 : ℝ) ^ (-1073 : ℤ) ≤ u ^ 2 := by
      have h1 : (2 : ℝ) ^ (-1073 : ℤ) ≤ (2 : ℝ) ^ (-106 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have h2 : u ^ 2 = (2 : ℝ) ^ (-106 : ℤ) := by unfold u; norm_num
      rw [h2]; exact h1
    have c2 : n * 2 ^ (-1073 : ℤ) ≤ n * d * u ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left eta n0
      have h2 : n * u ^ 2 ≤ n * d * u ^ 2 :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right n0 dr) (sq_nonneg _)
      linarith
    have c3 : n * d * u ^ 2 * (25 * N + 11 * rounds) + n * d * u ^ 2 ≤ 40 * u ^ 2 * d * n * T := by
      have w : (0 : ℝ) ≤ n * d * u ^ 2 := by positivity
      have h : (25 * N + 11 * rounds : ℝ) + 1 ≤ 40 * T := by
        rw [Te]
        have a : (0 : ℝ) ≤ N := Nat.cast_nonneg _
        have b : (0 : ℝ) ≤ rounds := Nat.cast_nonneg _
        linarith
      have := mul_le_mul_of_nonneg_left h w
      have e : n * d * u ^ 2 * (40 * T) = 40 * u ^ 2 * d * n * T := by ring
      linarith
    have A0 : (0 : ℝ) ≤ 40 * u ^ 2 * d * n * T := by positivity
    have c4 : 40 * u ^ 2 * d * n * T ≤ (1 + 2 ^ (-31 : ℤ)) * (40 * u ^ 2 * d * n * T) :=
      le_mul_of_one_le_left A0 (le_add_of_nonneg_right (by positivity))
    rw [mul_add]
    linarith
  refine ⟨fun i => ?_, fun i => ⟨t2.2 i, loss i⟩, fun i hi => lt_val (t2.2 i) deltafin (t2.1 i hi), errs, ?_⟩
  · exact ⟨squares_le M (norms i) (blocks i) (vnn i) (qsum i ▸ (t1 i).1), (t1 i).2⟩
  intro K Mx E F σ C t e ids Ns signs Eh Ch eq Eerr dbig shifted tR packC rR
  have rfin : ∀ i : Fin (k + m), (r i).IsFin := by
    intro i
    have f := t2.2 i
    unfold PackedFront.conclude.loss at f
    exact (mul_rn_isFin_args M (add_rn_isFin_args M (mul_rn_isFin_args M f).1).1).1
  have sfin : ∀ i : Fin m, (PackedFront.conclude.stored M cx (k + m - k)
      (PackedFront.conclude.loss M cx (r (Fin.natAdd k i)) T (k + m))).IsFin := by
    intro i
    have r0 : 0 ≤ (r (Fin.natAdd k i)).val :=
      le_trans (mul_nonneg (by norm_num) (rstar0 _)) (held _ (rfin _))
    have l0 : 0 ≤ (PackedFront.conclude.loss M cx (r (Fin.natAdd k i)) T (k + m)).val := by
      refine le_trans (mul_nonneg (by positivity) (add_nonneg (rstar0 _) ?_)) (loss _)
      positivity
    exact stored_fin M cx (by omega) (t2.2 _) l0 (loss_le M cx r0 (rR i) few small (t2.2 _))
  set sur := fun i => PackedFront.conclude.loss M cx (r i) T (k + m) with hsur
  have sbig : ∀ i : Fin (k + m), (2 : ℝ) ^ (-101 : ℤ) ≤ (sur i).val := by
    intro i
    refine le_trans ?_ (loss i)
    have n1 : 1 ≤ k + m := Fin.pos i
    have h1 : (1 : ℝ) ≤ (d : ℝ) * (k + m : ℕ) * T := by
      have : 1 ≤ d * (k + m) * T := Nat.mul_pos (Nat.mul_pos d1 n1) T1
      exact_mod_cast this
    have h2 : (2 : ℝ) ^ (-101 : ℤ) ≤ 40 * u ^ 2 := by unfold u; norm_num
    have h3 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 40 * u ^ 2 by positivity)
    have e : 40 * u ^ 2 * (d : ℝ) * (k + m : ℕ) * T = 40 * u ^ 2 * ((d : ℝ) * (k + m : ℕ) * T) := by ring
    have A0 : (0 : ℝ) ≤ 40 * u ^ 2 * d * (k + m : ℕ) * T := by positivity
    have h4 : rstar i + 40 * u ^ 2 * d * (k + m : ℕ) * T
        ≤ (1 + 2 ^ (-31 : ℤ)) * (rstar i + 40 * u ^ 2 * d * (k + m : ℕ) * T) :=
      le_mul_of_one_le_left (add_nonneg (rstar0 i) A0) (le_add_of_nonneg_right (by positivity))
    have := rstar0 i
    linarith
  have sge : ∀ i : Fin m, (sur (Fin.natAdd k i)).val + (m * d : ℕ) * 2 ^ (-92 : ℤ)
      ≤ (PackedFront.conclude.stored M cx (k + m - k) (sur (Fin.natAdd k i))).val := by
    intro i
    have h := stored_loss_ge M cx (n2 := k + m - k) (sur := sur (Fin.natAdd k i)) (by omega) (sbig _) (sfin i)
    rwa [Nat.add_sub_cancel_left] at h ⊢
  have Erow : ∀ i, ∑ j, ‖E i j‖ ≤ (sur i).val := fun i =>
    (Finset.sum_le_sum fun j _ => Complex.norm_le_abs_re_add_abs_im _).trans (errs i (E i) (Eerr i))
  have below : ∀ i : Fin (k + m), (i : ℕ) < k → (sur i).val < t i := by
    intro i hi
    obtain ⟨pend, p, pf, af, p0, hp, ht⟩ := shifted i hi
    exact shift_above M deltafin af p0 hp dbig (t2.2 i) (lt_val (t2.2 i) deltafin (t2.1 i hi)) ht
  obtain ⟨spos, ineq⟩ := conclude_algebra Mx E F σ C t (fun i => (sur i).val) e ids Ns _ signs Eh Ch eq Erow packC sge
    below tR (fun i => lt_of_lt_of_le (zpow_pos (by norm_num) _) (sbig i))
  exact ⟨fun i => ⟨sfin i, spos i⟩, ineq⟩

/-- The assumptions of `PackedFront.conclude.contract` can be met: one pivot, no row in `R`, all sums 0, `delta = 1`. -/
example (M : ArithModel) : ∃ o, o ∈ PackedFront.conclude M false (1 + 0) 1 1 (fun _ => float64Zero)
    (fun _ => float64Zero) (fun _ => float64Zero) 90 float64One := by
  have mul : ∀ (a b : Float64Val) (x : ℝ), a.IsFin → b.IsFin → a.val * b.val = x → IsFloat64 x →
      (M.mul_rn a b).IsFin ∧ (M.mul_rn a b).val = x := by
    rintro a b x ha hb rfl h
    rw [mul_rn_of_exact M ha hb h]
    exact ⟨trivial, rfl⟩
  have l104 := lit_exact M (isFloat64_zpow (e := -104) (by norm_num) (by norm_num))
  have l1 := lit_exact M (x := ((1 : ℕ) : ℝ)) (by simpa using dyadic 1 0 (by norm_num) (by norm_num) (by norm_num))
  have l10 := lit_exact M (x := (10 : ℝ)) (by simpa using dyadic 10 0 (by norm_num) (by norm_num) (by norm_num))
  have d : (((false.toNat + 1 : ℕ)) : ℝ) = ((1 : ℕ) : ℝ) := by simp
  have v : ∀ m : ℕ, m < 2 ^ 53 → IsFloat64 ((m : ℝ) * 2 ^ (-104 : ℤ)) := fun m h =>
    dyadic m _ h (by norm_num) (by norm_num)
  have g1 := mul _ _ (((1 : ℕ) : ℝ) * 2 ^ (-104 : ℤ)) l104.1 l1.1 (by rw [l104.2, l1.2]; ring) (v 1 (by norm_num))
  have g2 := mul _ _ (((10 : ℕ) : ℝ) * 2 ^ (-104 : ℤ)) g1.1 l10.1 (by rw [g1.2, l10.2]; push_cast; ring)
    (v 10 (by norm_num))
  have g3 := mul _ _ (((10 : ℕ) : ℝ) * 2 ^ (-104 : ℤ)) g2.1 l1.1 (by rw [g2.2, l1.2, Nat.cast_one, mul_one])
    (v 10 (by norm_num))
  have g4 := mul _ _ (((10 : ℕ) : ℝ) * 2 ^ (-104 : ℤ)) g3.1 l1.1 (by rw [g3.2, l1.2, Nat.cast_one, mul_one])
    (v 10 (by norm_num))
  have zero : ∀ b : Float64Val, b.IsFin → M.mul_rn float64Zero b = float64Zero := by
    intro b hb
    have h := mul float64Zero b 0 isFin_float64Zero hb (by rw [val_float64Zero, zero_mul]) isFloat64_zero
    exact eq_of_isFin_val h.1 isFin_float64Zero (by rw [h.2, val_float64Zero])
  have c51 : IsFloat64 (1 + (2 : ℝ) ^ (-51 : ℤ)) := by
    have e : (1 : ℝ) + 2 ^ (-51 : ℤ) = ((2 ^ 51 + 1 : ℕ) : ℝ) * 2 ^ (-51 : ℤ) := by push_cast; norm_num
    rw [e]; exact dyadic _ _ (by norm_num) (by norm_num) (by norm_num)
  have sf : SUM_FACTOR.val = 1 + 2 ^ (-30 : ℤ) := rfl
  have sff : SUM_FACTOR.IsFin := trivial
  have loss : (PackedFront.conclude.loss M false float64Zero 1 (1 + 0)).IsFin ∧
      (PackedFront.conclude.loss M false float64Zero 1 (1 + 0)).val < 1 := by
    unfold PackedFront.conclude.loss
    simp only [Nat.add_zero, d]
    rw [zero _ (lit_exact M c51).1]
    set ap := M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn (lit M (2 ^ (-104 : ℤ))) (lit M ((1 : ℕ) : ℝ))) (lit M 10))
      (lit M ((1 : ℕ) : ℝ))) (lit M ((1 : ℕ) : ℝ)) with hap
    have av : ap.val = ((10 : ℕ) : ℝ) * 2 ^ (-104 : ℤ) := g4.2
    have h : IsFloat64 (float64Zero.val + ap.val) := by
      rw [val_float64Zero, zero_add, av]; exact v 10 (by norm_num)
    have add : (M.add_rn float64Zero ap).IsFin ∧ (M.add_rn float64Zero ap).val = ap.val := by
      rw [add_rn_of_exact M isFin_float64Zero g4.1 h]
      exact ⟨trivial, by rw [val_finite, val_float64Zero, zero_add]⟩
    have last := mul _ _ (((10 * (2 ^ 30 + 1) : ℕ) : ℝ) * 2 ^ (-134 : ℤ)) add.1 sff
      (by rw [add.2, av, sf]; push_cast; norm_num) (dyadic _ _ (by norm_num) (by norm_num) (by norm_num))
    refine ⟨last.1, ?_⟩
    rw [last.2]
    push_cast
    norm_num
  have q : M.mul_rn float64Zero SUM_FACTOR = float64Zero := zero _ sff
  have four : IsFloat64 ((4 : ℝ) ^ 90) := by
    have e : (4 : ℝ) ^ 90 = (2 : ℝ) ^ (180 : ℤ) := by norm_num
    rw [e]; exact isFloat64_zpow (by norm_num) (by norm_num)
  have le0 : ∀ x : ℝ, IsFloat64 x → 0 ≤ x → Float64Val.le float64Zero (lit M x) := by
    intro x hx x0
    have e : lit M x = .finite x hx := roundRNVal_eq_self M hx
    rw [e]; exact x0
  have eight : IsFloat64 (8 * ((false.toNat + 1 : ℕ) : ℝ)) := by
    have e : 8 * ((false.toNat + 1 : ℕ) : ℝ) = ((8 : ℕ) : ℝ) * 2 ^ (0 : ℤ) := by simp
    rw [e]; exact dyadic 8 0 (by norm_num) (by norm_num) (by norm_num)
  refine PackedFront.conclude.exists_result M false (1 + 0) 1 1 _ _ _ 90 float64One
    (fun _ => ⟨by rw [q]; exact le0 _ four (by positivity), le0 _ eight (by positivity)⟩)
    ⟨fun _ _ => ?_, fun _ => loss.1⟩
  obtain ⟨a, ha, e⟩ := exists_finite_of_isFin loss.1
  have h := loss.2
  rw [e] at h ⊢
  exact h

end Lists

section Dense

open NSOrbit NSOrbit.KitFloat Common
open NSOrbit.Rnd2aDefs (cutRange middleOf ceilDiv)
open scoped BigOperators ComplexConjugate Matrix


open elimination.stored_forms (SUM_FACTOR UNDERFLOW_FLOOR)

open arith.residue_product (exact_pow2)

open arith.front (places mem_places Subtracted)

open Cells (qf herm ElimIneq)

/-! ## `_Sweep.diagonal`, lines 235-270 -/

/-- `_Sweep.diagonal` on the block `[a, b)`. Lines 241-257 are proposals: the number `n_neg` of negative signs (the last
columns of the block) and, through `quant`, the factor, which line 259 puts on the grid. Line 261 reads it again. Lines
262-265: at each place `j ≤ i` of the block one subtraction of `(F J F*)_ij`; line 266: the sums of the high words.
Lines 267-268: the block now holds the factor. -/
noncomputable def _Sweep.diagonal {k : Kind} (sub : ℂ → PairOf k → Prog (PairOf k))
    (absSame : ℕ → ℕ → (ℕ → ℕ → NumOf k) → (ℕ → Float64Val) → Prog (ℕ → Float64Val))
    (quant : ℕ → ℕ → ℕ → ℕ → Prog ((ℕ → ℕ → ℂ) × (ℕ → Float64Val)))
    (a b : ℕ) (s : DenseState k) : Prog (DenseState k) := do
  let n_neg ← Prog.any fun n : ℕ => n ≤ b - a
  let q ← quant a b a b
  let neg : ℕ → Bool := fun c => if c ∈ Finset.Ico a b then decide (b - n_neg ≤ c) else s.neg c
  let F : ℕ → ℕ → ℂ := fun i c =>
    if c ∈ Finset.Ico a b then (if i ∈ Finset.Ico a b then q.1 i c else 0) else s.F i c
  let W ← Prog.each fun p : ℕ × ℕ =>
    if p ∈ places a b a b true then sub (update_Z F F (signOf neg) a b p) (s.work p) else pure (s.work p)
  let rD ← absSame a b (fun i j => (W (i, j)).hi) s.rD
  pure { s with
    F := F, neg := neg, work := W, rD := rD
    sq := fun i => if i ∈ Finset.Ico a b then s.sq i ++ [q.2 i] else s.sq i }

theorem _Sweep.diagonal.exists_result {k : Kind} (sub : ℂ → PairOf k → Prog (PairOf k))
    (absSame : ℕ → ℕ → (ℕ → ℕ → NumOf k) → (ℕ → Float64Val) → Prog (ℕ → Float64Val))
    (quant : ℕ → ℕ → ℕ → ℕ → Prog ((ℕ → ℕ → ℂ) × (ℕ → Float64Val)))
    (hs : ∀ Z V, ∃ W, W ∈ sub Z V) (ha : ∀ a b X old, ∃ r, r ∈ absSame a b X old) (hq : ∀ a b c d, ∃ q, q ∈ quant a b c d)
    (a b : ℕ) (s : DenseState k) : ∃ t, t ∈ _Sweep.diagonal sub absSame quant a b s := by
  unfold _Sweep.diagonal
  refine Prog.exists_bind ⟨0, Nat.zero_le _⟩ fun n _ => Prog.exists_bind (hq _ _ _ _) fun q _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun p => ?_) fun W _ =>
    Prog.exists_bind (ha _ _ _ _) fun _ _ => Prog.exists_pure _
  split
  · exact hs _ _
  · exact Prog.exists_pure _

/-- **`_Sweep.diagonal`** (lines 235-270; page). `t` is the state after the call on the block `[a, b)`.
The signs of the block are `±1`. 1. The factor has grid numbers, each row of it has norm at most 1 in this block, and the
rows outside the block count as 0 there. 2. Each place `j ≤ i` of the block has had one subtraction of `Z = (F J F*)_ij`
with `|Z| ≤ 1`, and the pair has `|l| ≤ u |h|`; no other pair changes. 3. If `rD_i` is finite afterwards, then it was
before, the high words of the whole Hermitian row are finite, and it has grown by at least the sum of their moduli.
4. `qB_i` has got one square, of a norm that bounds the row.
`hsub`, `habs`, `hq`: the contracts of `crt_tile`, `abs_sums`, `to_integers` with `residues_of`. `sums0`: the sums are
never negative (they start as 0). The candidates and the signs are arbitrary. -/
theorem _Sweep.diagonal.contract {k : Kind} (sub : ℂ → PairOf k → Prog (PairOf k))
    (absSame : ℕ → ℕ → (ℕ → ℕ → NumOf k) → (ℕ → Float64Val) → Prog (ℕ → Float64Val))
    (quant : ℕ → ℕ → ℕ → ℕ → Prog ((ℕ → ℕ → ℂ) × (ℕ → Float64Val))) (good : ℂ → Prop) (good0 : good 0)
    (hsub : OneSub sub) (hq : Quantised good quant) (a b : ℕ) (s t : DenseState k)
    (out : t ∈ _Sweep.diagonal sub absSame quant a b s) :
    ((∀ c, c ∉ Finset.Ico a b → t.neg c = s.neg c) ∧
      t.rB = s.rB ∧ t.rC = s.rC ∧ t.hist = s.hist ∧ t.gD = s.gD ∧ t.gB = s.gB ∧ t.gC = s.gC) ∧
    ((∀ i c, c ∉ Finset.Ico a b → t.F i c = s.F i c) ∧ (∀ i, ∀ c ∈ Finset.Ico a b, good (t.F i c)) ∧
      (∀ i, ∑ c ∈ Finset.Ico a b, ‖t.F i c‖ ^ 2 ≤ 1) ∧
      (∀ i, i ∉ Finset.Ico a b → ∀ c ∈ Finset.Ico a b, t.F i c = 0)) ∧
    ((∀ p ∈ places a b a b true, ‖update_Z t.F t.F (signOf t.neg) a b p‖ ≤ 1 ∧
        t.work p ∈ sub (update_Z t.F t.F (signOf t.neg) a b p) (s.work p) ∧ (t.work p).Low u ∧
        ((t.work p).hi.IsFin → abs1 (t.work p).val ≤ (1 + u) * NumOf.size (t.work p).hi)) ∧
      (∀ p, p ∉ places a b a b true → t.work p = s.work p)) ∧
    (AbsSame NumOf.size NumOf.IsFin absSame → (∀ i, NonNegOrInf (s.rD i)) →
      (∀ i, NonNegOrInf (t.rD i)) ∧ (∀ i, i ∉ Finset.Ico a b → t.rD i = s.rD i) ∧
      ∀ i ∈ Finset.Ico a b, (t.rD i).IsFin → (s.rD i).IsFin ∧
        (∀ j ∈ Finset.Ico a b, (t.work (max i j, min i j)).hi.IsFin) ∧
        (s.rD i).val + ∑ j ∈ Finset.Ico a b, NumOf.size (t.work (max i j, min i j)).hi ≤ (t.rD i).val) ∧
    (∀ i, ∃ N, t.sq i = s.sq i ++ N ∧ N.length ≤ (if i ∈ Finset.Ico a b then 1 else 0) ∧
      (∀ ν ∈ N, ν.IsFin ∧ 0 ≤ ν.val) ∧
      (i ∈ Finset.Ico a b → ∑ c ∈ Finset.Ico a b, ‖t.F i c‖ ^ 2 ≤
        (N.map fun ν => (ν.val * (2 : ℝ) ^ (-90 : ℤ)) ^ 2).sum)) := by
  unfold _Sweep.diagonal at out
  obtain ⟨n, -, q, hqm, W, hW, rD, hrD, e⟩ := out
  obtain rfl := Prog.mem_pure.1 e
  dsimp only
  set neg : ℕ → Bool := fun c => if c ∈ Finset.Ico a b then decide (b - n ≤ c) else s.neg c with hneg
  set F : ℕ → ℕ → ℂ := fun i c =>
    if c ∈ Finset.Ico a b then (if i ∈ Finset.Ico a b then q.1 i c else 0) else s.F i c with hF
  have rows := hq a b a b q hqm
  have Fin : ∀ i ∈ Finset.Ico a b, ∀ c ∈ Finset.Ico a b, F i c = q.1 i c := fun i hi c hc => by
    simp only [hF, if_pos hc, if_pos hi]
  have Fout : ∀ i, i ∉ Finset.Ico a b → ∀ c ∈ Finset.Ico a b, F i c = 0 := fun i hi c hc => by
    simp only [hF, if_pos hc, if_neg hi]
  have Fgood : ∀ i, ∀ c ∈ Finset.Ico a b, good (F i c) := by
    intro i c hc
    by_cases hi : i ∈ Finset.Ico a b
    · rw [Fin i hi c hc]; exact (rows i hi).1 c hc
    · rw [Fout i hi c hc]; exact good0
  have Fsum : ∀ i ∈ Finset.Ico a b, ∑ c ∈ Finset.Ico a b, ‖F i c‖ ^ 2 = ∑ c ∈ Finset.Ico a b, ‖q.1 i c‖ ^ 2 :=
    fun i hi => Finset.sum_congr rfl fun c hc => by rw [Fin i hi c hc]
  have Fnorm : ∀ i, ∑ c ∈ Finset.Ico a b, ‖F i c‖ ^ 2 ≤ 1 := by
    intro i
    by_cases hi : i ∈ Finset.Ico a b
    · rw [Fsum i hi]; exact (rows i hi).2.1
    · rw [Finset.sum_eq_zero fun c hc => by rw [Fout i hi c hc, norm_zero, zero_pow two_ne_zero]]
      exact zero_le_one
  have one : ∀ p ∈ places a b a b true, ‖update_Z F F (signOf neg) a b p‖ ≤ 1 ∧
      W p ∈ sub (update_Z F F (signOf neg) a b p) (s.work p) ∧ (W p).Low u := by
    intro p hp
    have z : ‖update_Z F F (signOf neg) a b p‖ ≤ 1 :=
      dense_inner_le _ _ _ _ (norm_signOf neg) (Fnorm p.1) (Fnorm p.2)
    have m := hW p
    dsimp only at m
    rw [if_pos hp] at m
    exact ⟨z, m, (hsub _ _ z _ m).1⟩
  have same : ∀ p, p ∉ places a b a b true → W p = s.work p := by
    intro p hp
    have m := hW p
    dsimp only at m
    rwa [if_neg hp] at m
  refine ⟨⟨fun c hc => by simp only [hneg, if_neg hc], rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨fun i c hc => by simp only [hF, if_neg hc], Fgood, Fnorm, Fout⟩,
    ⟨fun p hp => ⟨(one p hp).1, (one p hp).2.1, (one p hp).2.2, fun hf => ?_⟩, same⟩, fun habs sums0 => ?_,
    fun i => ?_⟩
  · rw [size_eq_abs1]; exact low_val _ (one p hp).2.2 hf
  · obtain ⟨h1, h2, h3⟩ := habs a b _ _ sums0 rD hrD
    exact ⟨h1, h2, h3⟩
  · by_cases hi : i ∈ Finset.Ico a b
    · simp only [if_pos hi]
      obtain ⟨-, -, fin, pos, norm⟩ := rows i hi
      refine ⟨[q.2 i], rfl, le_rfl, fun ν hν => ?_, fun _ => ?_⟩
      · obtain rfl := List.mem_singleton.1 hν
        exact ⟨fin, pos⟩
      · have e : ∑ c ∈ Finset.Ico a b, ‖if c ∈ Finset.Ico a b then q.1 i c else s.F i c‖ ^ 2 =
            ∑ c ∈ Finset.Ico a b, ‖q.1 i c‖ ^ 2 := Finset.sum_congr rfl fun c hc => by rw [if_pos hc]
        rw [e]
        simpa using norm
    · simp only [if_neg hi]
      exact ⟨[], (List.append_nil _).symm, le_rfl, fun ν hν => absurd hν List.not_mem_nil, fun h => absurd h hi⟩

/-- `_Sweep.panel`: the strips of at most `ROW_CHUNK` rows of `[i0, m)` (lines 281-282). -/
noncomputable def _Sweep.panel {k : Kind} (sub : ℂ → PairOf k → Prog (PairOf k))
    (absRect : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → NumOf k) → (ℕ → Float64Val) → (ℕ → Float64Val) →
      Prog ((ℕ → Float64Val) × (ℕ → Float64Val)))
    (quant : ℕ → ℕ → ℕ → ℕ → Prog ((ℕ → ℕ → ℂ) × (ℕ → Float64Val)))
    (first : Bool) (G : ℕ → ℕ → ℂ) (neg : ℕ → Bool) (i0 m a b : ℕ) (s : DenseState k) : Prog (DenseState k) :=
  (cutRange i0 m ROW_CHUNK).foldlM (fun s q => dense_strip sub absRect quant first G neg a b q.1 q.2 s) s

theorem _Sweep.panel.exists_result {k : Kind} (sub : ℂ → PairOf k → Prog (PairOf k))
    (absRect : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → NumOf k) → (ℕ → Float64Val) → (ℕ → Float64Val) →
      Prog ((ℕ → Float64Val) × (ℕ → Float64Val)))
    (quant : ℕ → ℕ → ℕ → ℕ → Prog ((ℕ → ℕ → ℂ) × (ℕ → Float64Val)))
    (hs : ∀ Z V, ∃ W, W ∈ sub Z V) (ha : ∀ a b c d X x y, ∃ r, r ∈ absRect a b c d X x y)
    (hq : ∀ a b c d, ∃ q, q ∈ quant a b c d)
    (first : Bool) (G : ℕ → ℕ → ℂ) (neg : ℕ → Bool) (i0 m a b : ℕ) (s : DenseState k) :
    ∃ t, t ∈ _Sweep.panel sub absRect quant first G neg i0 m a b s := by
  unfold _Sweep.panel
  generalize cutRange i0 m ROW_CHUNK = l
  induction l generalizing s with
  | nil => exact Prog.exists_pure _
  | cons q l ih =>
    rw [List.foldlM_cons]
    refine Prog.exists_bind ?_ fun t _ => ih t
    unfold dense_strip
    refine Prog.exists_bind (hq _ _ _ _) fun _ _ => ?_
    refine Prog.exists_bind (Prog.exists_each fun p => ?_) fun W _ =>
      Prog.exists_bind (ha _ _ _ _ _ _ _) fun _ _ => Prog.exists_pure _
    split
    · exact hs _ _
    · exact Prog.exists_pure _

/-- **`_Sweep.panel`** (lines 272-295; page), the step of lines 288-295. `t` is the state after the call on the rows
`[i0, m)` and the block `[a, b)`; `G` is the factor of the block (`rb`) and `neg` its signs.
`Panelled`: the rows are grid numbers of norm at most 1 (other numbers of `F` are unchanged); each place has had one
subtraction of `Z = Σ_{c ∈ [a,b)} F_ic s_c conj(G_jc)` with `|Z| ≤ 1`, and its pair has `|l| ≤ u |h|`; no other pair
changes; `qB_i` has got a square of a norm that bounds the row.
`PanelSums`: a finite sum of a row or column has grown by at least the sum of the moduli of the high words in it, which
are then finite (first pass: both kinds in `rD`; else rows in `rB`, columns in `rC`).
`sep`: in the first pass the rows are below the block (line 304). `rowsG`: the block of the factor was made by
`diagonal` or read by `residues_of`. The stored inverse is arbitrary. -/
theorem _Sweep.panel.contract {k : Kind} (sub : ℂ → PairOf k → Prog (PairOf k))
    (absRect : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → NumOf k) → (ℕ → Float64Val) → (ℕ → Float64Val) →
      Prog ((ℕ → Float64Val) × (ℕ → Float64Val)))
    (quant : ℕ → ℕ → ℕ → ℕ → Prog ((ℕ → ℕ → ℂ) × (ℕ → Float64Val))) (good : ℂ → Prop)
    (hsub : OneSub sub) (hq : Quantised good quant) (first : Bool) (G : ℕ → ℕ → ℂ) (neg : ℕ → Bool) (i0 m a b : ℕ)
    (i0m : i0 ≤ m) (sep : first = true → b ≤ i0)
    (rowsG : ∀ j ∈ Finset.Ico a b, ∑ c ∈ Finset.Ico a b, ‖G j c‖ ^ 2 ≤ 1)
    (s t : DenseState k) (hneg : s.neg = neg) (out : t ∈ _Sweep.panel sub absRect quant first G neg i0 m a b s) :
    Panelled sub good G neg a b i0 m s t ∧
      (AbsRect NumOf.size NumOf.IsFin absRect → SumsStart s → SumsStart t ∧ PanelSums first a b i0 m s t) := by
  have ch := NSOrbit.LapRnd121Sums.cutRange_chain i0 m ROW_CHUNK (by unfold ROW_CHUNK; norm_num) i0m
  unfold _Sweep.panel at out
  generalize cutRange i0 m ROW_CHUNK = l at out ch
  clear i0m
  induction l generalizing i0 s with
  | nil =>
    obtain rfl : t = s := out
    obtain rfl : i0 = m := ch
    have empty : ∀ i, i ∉ Finset.Ico i0 i0 := fun i => by simp
    have none : ∀ p, p ∉ places a b i0 i0 false := fun p h => empty _ (mem_panel.1 h).1
    refine ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, fun _ _ _ => rfl, fun i h => absurd h (empty i),
      fun p h => absurd h (none p), fun _ _ => rfl, fun i => ⟨[], (List.append_nil _).symm, Nat.zero_le _,
        fun ν h => absurd h List.not_mem_nil, fun h => absurd h (empty i)⟩⟩, fun _ start => ⟨start, ?_⟩⟩
    obtain ⟨sD, sB, sC⟩ := start
    constructor
    · intro _
      refine ⟨fun i => ?_, fun p h => absurd h (none p), rfl, rfl⟩
      simpa [empty i] using DenseGain.refl (sD i)
    · intro _
      refine ⟨fun i => ?_, fun j => ?_, fun p h => absurd h (none p), rfl⟩
      · simpa [empty i] using DenseGain.refl (sB i)
      · simpa using DenseGain.refl (sC j)
  | cons q l ih =>
    obtain ⟨e1, le, rest⟩ := ch
    rw [List.foldlM_cons] at out
    obtain ⟨s1, h1, out⟩ := out
    obtain ⟨c1, c2⟩ := q
    dsimp only at e1 le rest h1
    subst e1
    obtain ⟨P1, S1⟩ := strip_spec sub absRect quant good hsub hq first G neg a b c1 c2 sep rowsG s s1 h1 hneg
    obtain ⟨P2, S2⟩ := ih c2 (fun f => (sep f).trans le) s1 (P1.signs.trans hneg) out rest
    have c2m := NSOrbit.LapRnd121Sums.chain_le rest
    refine ⟨(panel_compose (first := first) le c2m P1 P2).1, fun habs start => ?_⟩
    obtain ⟨st1, ps1⟩ := S1 habs start
    obtain ⟨st2, ps2⟩ := S2 habs st1
    exact ⟨st2, (panel_compose le c2m P1 P2).2 ps1 ps2⟩

/-- The sums that a panel of one pass does not touch. -/
private lemma panel_keeps {k : Kind} (sub : ℂ → PairOf k → Prog (PairOf k))
    (absRect : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → NumOf k) → (ℕ → Float64Val) → (ℕ → Float64Val) →
      Prog ((ℕ → Float64Val) × (ℕ → Float64Val)))
    (quant : ℕ → ℕ → ℕ → ℕ → Prog ((ℕ → ℕ → ℂ) × (ℕ → Float64Val)))
    (first : Bool) (G : ℕ → ℕ → ℂ) (neg : ℕ → Bool) (i0 m a b : ℕ) (s t : DenseState k)
    (out : t ∈ _Sweep.panel sub absRect quant first G neg i0 m a b s) :
    (first = true → t.rB = s.rB ∧ t.rC = s.rC) ∧ (first = false → t.rD = s.rD) := by
  unfold _Sweep.panel at out
  generalize cutRange i0 m ROW_CHUNK = l at out
  induction l generalizing s with
  | nil =>
    obtain rfl : t = s := out
    exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
  | cons q l ih =>
    rw [List.foldlM_cons] at out
    obtain ⟨s1, h1, out⟩ := out
    have K := ih s1 out
    unfold dense_strip at h1
    obtain ⟨_, -, _, -, _, -, e⟩ := h1
    have e' := Prog.mem_pure.1 e
    subst e'
    cases first with
    | true => exact ⟨fun _ => K.1 rfl, fun h => absurd h (by simp)⟩
    | false => exact ⟨fun h => absurd h (by simp), fun _ => K.2 rfl⟩

/-- Lines 301 and 304-306 (first pass): `diagonal`, then `panel` for the rows below the block, if there are any. -/
noncomputable def dense_leaf {k : Kind} (sub : ℂ → PairOf k → Prog (PairOf k))
    (absSame : ℕ → ℕ → (ℕ → ℕ → NumOf k) → (ℕ → Float64Val) → Prog (ℕ → Float64Val))
    (absRect : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → NumOf k) → (ℕ → Float64Val) → (ℕ → Float64Val) →
      Prog ((ℕ → Float64Val) × (ℕ → Float64Val)))
    (quant : ℕ → ℕ → ℕ → ℕ → Prog ((ℕ → ℕ → ℂ) × (ℕ → Float64Val)))
    (m a b : ℕ) (s : DenseState k) : Prog (DenseState k) := do
  let t ← _Sweep.diagonal sub absSame quant a b s
  let v ← (if b < m then _Sweep.panel sub absRect quant true t.F t.neg b m a b t else pure t : Prog (DenseState k))
  pure (dense_ghost (places a b 0 m true) true (update_Z v.F v.F (signOf v.neg) a b) s v)

/-- Lines 303 and 306 (second pass): the block of the factor `G0` with the signs `neg0` is read again by `residues_of`,
then `panel` for all rows of the pass. The other rows of the factor of the pass count as 0. -/
noncomputable def dense_leaf_rest {k : Kind} (sub : ℂ → PairOf k → Prog (PairOf k))
    (absRect : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → NumOf k) → (ℕ → Float64Val) → (ℕ → Float64Val) →
      Prog ((ℕ → Float64Val) × (ℕ → Float64Val)))
    (quant : ℕ → ℕ → ℕ → ℕ → Prog ((ℕ → ℕ → ℂ) × (ℕ → Float64Val)))
    (G0 : ℕ → ℕ → ℂ) (neg0 : ℕ → Bool) (m a b : ℕ) (s : DenseState k) : Prog (DenseState k) := do
  let v ← _Sweep.panel sub absRect quant false G0 neg0 0 m a b
    { s with neg := neg0, F := fun i c => if c ∈ Finset.Ico a b then 0 else s.F i c }
  pure (dense_ghost (places a b 0 m false) false (update_Z v.F G0 (signOf neg0) a b) s v)

/-- What a leaf of the first pass has done to the state, without the sums. -/
private lemma dense_leaf_facts {k : Kind} (sub : ℂ → PairOf k → Prog (PairOf k))
    (absSame : ℕ → ℕ → (ℕ → ℕ → NumOf k) → (ℕ → Float64Val) → Prog (ℕ → Float64Val))
    (absRect : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → NumOf k) → (ℕ → Float64Val) → (ℕ → Float64Val) →
      Prog ((ℕ → Float64Val) × (ℕ → Float64Val)))
    (quant : ℕ → ℕ → ℕ → ℕ → Prog ((ℕ → ℕ → ℂ) × (ℕ → Float64Val))) (good : ℂ → Prop) (good0 : good 0)
    (hsub : OneSub sub) (hq : Quantised good quant) (m a b : ℕ) (ab : a ≤ b) (bm : b ≤ m) (s t : DenseState k)
    (out : t ∈ dense_leaf sub absSame absRect quant m a b s) :
    (∀ c, c ∉ Finset.Ico a b → t.neg c = s.neg c) ∧
    (∀ i c, c ∉ Finset.Ico a b → t.F i c = s.F i c) ∧ (∀ i, ∀ c ∈ Finset.Ico a b, good (t.F i c)) ∧
    (∀ i, ∑ c ∈ Finset.Ico a b, ‖t.F i c‖ ^ 2 ≤ 1) ∧
    (∀ i, i < a → ∀ c ∈ Finset.Ico a b, t.F i c = 0) ∧
    (∀ p ∈ places a b 0 m true, ‖update_Z t.F t.F (signOf t.neg) a b p‖ ≤ 1 ∧
      t.work p ∈ sub (update_Z t.F t.F (signOf t.neg) a b p) (s.work p) ∧ (t.work p).Low u ∧
      t.hist p = s.hist p ++ [update_Z t.F t.F (signOf t.neg) a b p]) ∧
    (∀ p, p ∉ places a b 0 m true → t.work p = s.work p ∧ t.hist p = s.hist p) ∧
    (∀ i, i < m → ∃ N, t.sq i = s.sq i ++ N ∧ N.length ≤ 1 ∧ (∀ ν ∈ N, ν.IsFin ∧ 0 ≤ ν.val) ∧
      ∑ c ∈ Finset.Ico a b, ‖t.F i c‖ ^ 2 ≤ (N.map fun ν => (ν.val * (2 : ℝ) ^ (-90 : ℤ)) ^ 2).sum) ∧
    (∀ i, m ≤ i → t.sq i = s.sq i) ∧
    (t.rB = s.rB ∧ t.rC = s.rC ∧ t.gB = s.gB ∧ t.gC = s.gC) ∧
    (∀ x, t.gD x = s.gD x +
      ∑ p ∈ (places a b 0 m true).filter (fun p => p.1 = x ∨ p.2 = x), abs1 (lastOf (t.work p)).2) ∧
    (AbsSame NumOf.size NumOf.IsFin absSame → AbsRect NumOf.size NumOf.IsFin absRect → SumsStart s → SumsStart t ∧
      (∀ x, DenseGain (s.rD x) (t.rD x)
        (∑ p ∈ (places a b 0 m true).filter (fun p => p.1 = x ∨ p.2 = x), abs1 (lastOf (t.work p)).2))) := by
  unfold dense_leaf at out
  obtain ⟨d, hd, v, hv, e⟩ := out
  obtain rfl := Prog.mem_pure.1 e
  obtain ⟨⟨dneg, drB, drC, dhist, dgD, dgB, dgC⟩, ⟨dkeep, dgood, dnorm, dzero⟩, ⟨done, dsame⟩, dsums, dsq⟩ :=
    _Sweep.diagonal.contract sub absSame quant good good0 hsub hq a b s d hd
  -- the panel, also if it is empty
  have pan : Panelled sub good d.F d.neg a b b m d v ∧
      (AbsRect NumOf.size NumOf.IsFin absRect → SumsStart d → SumsStart v ∧ PanelSums true a b b m d v) := by
    by_cases h : b < m
    · rw [if_pos h] at hv
      exact _Sweep.panel.contract sub absRect quant good hsub hq true d.F d.neg b m a b bm (fun _ => le_rfl)
        (fun j _ => dnorm j) d v rfl hv
    · rw [if_neg h] at hv
      obtain rfl := Prog.mem_pure.1 hv
      obtain rfl : b = m := by omega
      refine _Sweep.panel.contract sub absRect quant good hsub hq true v.F v.neg b b a b le_rfl (fun _ => le_rfl)
        (fun j _ => dnorm j) v v rfl ?_
      unfold _Sweep.panel
      have z : cutRange b b ROW_CHUNK = [] := by
        have : ceilDiv (b - b) ROW_CHUNK = 0 := by rw [Nat.sub_self]; rfl
        unfold cutRange
        rw [this]; rfl
      rw [z]; rfl
  obtain ⟨P, PS⟩ := pan
  have FD : ∀ i, i ∈ Finset.Ico a b → ∀ c, v.F i c = d.F i c := fun i hi c => by
    refine P.keep i c fun h => ?_
    have a1 := Finset.mem_Ico.1 hi
    have a2 := Finset.mem_Ico.1 h.1
    omega
  have Fk : ∀ i c, c ∉ Finset.Ico a b → v.F i c = d.F i c := fun i c hc => P.keep i c fun h => hc h.2
  have WD : ∀ p ∈ places a b a b true, v.work p = d.work p := fun p hp => by
    refine P.same p fun h => ?_
    have a1 := (mem_places.1 hp).1
    have a2 := Finset.mem_Ico.1 (mem_panel.1 h).1
    omega
  have WP : ∀ p ∈ places a b b m false, d.work p = s.work p := fun p hp => by
    refine dsame p fun h => ?_
    have a1 := (mem_places.1 h).1
    have a2 := Finset.mem_Ico.1 (mem_panel.1 hp).1
    omega
  have inD : ∀ p ∈ places a b a b true, p.1 ∈ Finset.Ico a b ∧ p.2 ∈ Finset.Ico a b := fun p hp => by
    have h := mem_places.1 hp
    simp only [if_true] at h
    simp only [Finset.mem_Ico]
    omega
  have gr : ∀ i, ∀ c ∈ Finset.Ico a b, good (v.F i c) := by
    intro i c hc
    by_cases h : i ∈ Finset.Ico b m
    · exact (P.rows i h).1 c hc
    · rw [P.keep i c fun c' => h c'.1]; exact dgood i c hc
  have nm : ∀ i, ∑ c ∈ Finset.Ico a b, ‖v.F i c‖ ^ 2 ≤ 1 := by
    intro i
    by_cases h : i ∈ Finset.Ico b m
    · exact (P.rows i h).2
    · rw [Finset.sum_congr rfl fun c _ => by rw [P.keep i c fun c' => h c'.1]]
      exact dnorm i
  have zD : ∀ p ∈ places a b a b true, update_Z v.F v.F (signOf v.neg) a b p =
      update_Z d.F d.F (signOf d.neg) a b p := by
    intro p hp
    unfold update_Z
    rw [P.signs]
    exact Finset.sum_congr rfl fun c _ => by rw [FD _ (inD p hp).1, FD _ (inD p hp).2]
  have zP : ∀ p ∈ places a b b m false, update_Z v.F v.F (signOf v.neg) a b p =
      update_Z v.F d.F (signOf d.neg) a b p := by
    intro p hp
    have h := mem_panel.1 hp
    unfold update_Z
    rw [P.signs]
    exact Finset.sum_congr rfl fun c _ => by rw [FD _ h.2]
  have split := fun p => first_places (a := a) (b := b) (m := m) (p := p) ab bm
  have one : ∀ p ∈ places a b 0 m true, ‖update_Z v.F v.F (signOf v.neg) a b p‖ ≤ 1 ∧
      v.work p ∈ sub (update_Z v.F v.F (signOf v.neg) a b p) (s.work p) ∧ (v.work p).Low u := by
    intro p hp
    rcases (split p).1 hp with h | h
    · rw [zD p h, WD p h]
      exact ⟨(done p h).1, (done p h).2.1, (done p h).2.2.1⟩
    · have q := P.one p h
      rw [WP p h] at q
      rw [zP p h]
      exact q
  have same : ∀ p, p ∉ places a b 0 m true → v.work p = s.work p := by
    intro p hp
    rw [P.same p fun h => hp ((split p).2 (Or.inr h)), dsame p fun h => hp ((split p).2 (Or.inl h))]
  have vhist : v.hist = s.hist := P.ghosts.1.trans dhist
  have vgD : v.gD = s.gD := P.ghosts.2.1.trans dgD
  have vgB : v.gB = s.gB := P.ghosts.2.2.1.trans dgB
  have vgC : v.gC = s.gC := P.ghosts.2.2.2.trans dgC
  refine ⟨fun c hc => ?_, fun i c hc => ?_, gr, nm, fun i hi c hc => ?_, fun p hp => ?_, fun p hp => ?_,
    fun i hi => ?_, fun i hi => ?_, ?_, fun x => rfl, fun hS hR start => ?_⟩
  · change v.neg c = s.neg c
    rw [P.signs]; exact dneg c hc
  · change v.F i c = s.F i c
    rw [Fk i c hc]; exact dkeep i c hc
  · change v.F i c = 0
    rw [P.keep i c fun h => by have := Finset.mem_Ico.1 h.1; omega]
    exact dzero i (by rw [Finset.mem_Ico]; omega) c hc
  · exact ⟨(one p hp).1, (one p hp).2.1, (one p hp).2.2, if_pos hp⟩
  · exact ⟨same p hp, if_neg hp⟩
  · change ∃ N, v.sq i = s.sq i ++ N ∧ _
    obtain ⟨N1, e1, l1, v1, q1⟩ := dsq i
    obtain ⟨N2, e2, l2, v2, q2⟩ := P.squares i
    have nn : ∀ N : List Float64Val, 0 ≤ (N.map fun ν => (ν.val * (2 : ℝ) ^ (-90 : ℤ)) ^ 2).sum := fun N =>
      List.sum_nonneg fun y hy => by
        obtain ⟨ν, -, rfl⟩ := List.mem_map.1 hy; exact sq_nonneg _
    refine ⟨N1 ++ N2, by rw [e2, e1, List.append_assoc], ?_, fun ν hν => ?_, ?_⟩
    · rw [List.length_append]
      refine (Nat.add_le_add l1 l2).trans ?_
      simp only [Finset.mem_Ico]
      split_ifs <;> omega
    · rcases List.mem_append.1 hν with h | h
      · exact v1 ν h
      · exact v2 ν h
    · change ∑ c ∈ Finset.Ico a b, ‖v.F i c‖ ^ 2 ≤ _
      rw [List.map_append, List.sum_append]
      rcases Nat.lt_or_ge i a with h | h
      · have z : ∑ c ∈ Finset.Ico a b, ‖v.F i c‖ ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun c hc => ?_
          rw [P.keep i c fun h' => by have := Finset.mem_Ico.1 h'.1; omega,
            dzero i (by rw [Finset.mem_Ico]; omega) c hc, norm_zero, zero_pow two_ne_zero]
        rw [z]; exact add_nonneg (nn _) (nn _)
      rcases Nat.lt_or_ge i b with h' | h'
      · have m1 : i ∈ Finset.Ico a b := Finset.mem_Ico.2 ⟨h, h'⟩
        rw [Finset.sum_congr rfl fun c _ => by rw [FD i m1 c]]
        have := q1 m1
        have := nn N2
        linarith
      · have := q2 (Finset.mem_Ico.2 ⟨h', hi⟩)
        have := nn N1
        linarith
  · change v.sq i = s.sq i
    obtain ⟨N1, e1, l1, -, -⟩ := dsq i
    obtain ⟨N2, e2, l2, -, -⟩ := P.squares i
    have n1 : i ∉ Finset.Ico a b := by rw [Finset.mem_Ico]; omega
    have n2 : i ∉ Finset.Ico b m := by rw [Finset.mem_Ico]; omega
    rw [if_neg n1] at l1
    rw [if_neg n2] at l2
    rw [e2, e1, List.eq_nil_of_length_eq_zero (Nat.le_zero.1 l1), List.eq_nil_of_length_eq_zero (Nat.le_zero.1 l2),
      List.append_nil, List.append_nil]
  · have vk : v.rB = d.rB ∧ v.rC = d.rC := by
      by_cases h : b < m
      · rw [if_pos h] at hv
        exact (panel_keeps sub absRect quant true d.F d.neg b m a b d v hv).1 rfl
      · rw [if_neg h] at hv
        have e := Prog.mem_pure.1 hv
        rw [e]; exact ⟨rfl, rfl⟩
    exact ⟨vk.1.trans drB, vk.2.trans drC, rfl, rfl⟩
  · obtain ⟨sD, sB, sC⟩ := start
    obtain ⟨dn, dk, dg⟩ := dsums hS sD
    have startd : SumsStart d := ⟨dn, drB.symm ▸ sB, drC.symm ▸ sC⟩
    obtain ⟨stv, ps⟩ := PS hR startd
    obtain ⟨pg, pf, -, -⟩ := ps.d rfl
    refine ⟨stv, fun x => ⟨stv.1 x, fun f => ?_⟩⟩
    change (v.rD x).IsFin at f
    change (s.rD x).IsFin ∧ (s.rD x).val +
      ∑ p ∈ (places a b 0 m true).filter (fun p => p.1 = x ∨ p.2 = x), abs1 (lastOf (v.work p)).2 ≤ (v.rD x).val
    obtain ⟨fd, le⟩ := (pg x).2 f
    have sz : ∀ p, (v.work p).hi.IsFin → abs1 (lastOf (v.work p)).2 = NumOf.size (v.work p).hi := fun p h => by
      rw [lastOf_fin h, size_eq_abs1]
    have prow : (if x ∈ Finset.Ico b m then ∑ j ∈ Finset.Ico a b, abs1 (lastOf (v.work (x, j))).2 else 0) =
        (if x ∈ Finset.Ico b m then ∑ j ∈ Finset.Ico a b, NumOf.size (v.work (x, j)).hi else 0) := by
      split
      · next h =>
        exact Finset.sum_congr rfl fun j hj => sz _ (pf (x, j) (mem_panel.2 ⟨h, hj⟩) (Or.inl f))
      · rfl
    have pcol : (if x ∈ Finset.Ico a b then ∑ i ∈ Finset.Ico b m, abs1 (lastOf (v.work (i, x))).2 else 0) =
        (if x ∈ Finset.Ico a b then ∑ i ∈ Finset.Ico b m, NumOf.size (v.work (i, x)).hi else 0) := by
      split
      · next h =>
        exact Finset.sum_congr rfl fun i hi => sz _ (pf (i, x) (mem_panel.2 ⟨hi, h⟩) (Or.inr f))
      · rfl
    rw [rowcol_sum (fun p => abs1 (lastOf (v.work p)).2) ab bm x, prow, pcol]
    by_cases hx : x ∈ Finset.Ico a b
    · obtain ⟨fs, wf, ld⟩ := dg x hx fd
      have blk : ∑ j ∈ Finset.Ico a b, abs1 (lastOf (v.work (max x j, min x j))).2 =
          ∑ j ∈ Finset.Ico a b, NumOf.size (d.work (max x j, min x j)).hi := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have m' : (max x j, min x j) ∈ places a b a b true := by
          have h1 := Finset.mem_Ico.1 hx
          have h2 := Finset.mem_Ico.1 hj
          rw [mem_places]; simp only [if_true]; omega
        have fw : (v.work (max x j, min x j)).hi.IsFin := by rw [WD _ m']; exact wf j hj
        rw [sz _ fw, WD _ m']
      refine ⟨fs, ?_⟩
      simp only [if_pos hx] at le ⊢
      rw [blk]
      linarith
    · rw [dk x hx] at fd le
      refine ⟨fd, ?_⟩
      simp only [if_neg hx] at le ⊢
      linarith

/-! ## `leaf_spec` of `_Sweep.recurse`, both passes -/

/-- **`leaf_spec` of `_Sweep.recurse`, first pass**: what `diagonal` and `panel` give on one block. -/
theorem dense_leaf.leaf_spec {k : Kind} (sub : ℂ → PairOf k → Prog (PairOf k))
    (absSame : ℕ → ℕ → (ℕ → ℕ → NumOf k) → (ℕ → Float64Val) → Prog (ℕ → Float64Val))
    (absRect : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → NumOf k) → (ℕ → Float64Val) → (ℕ → Float64Val) →
      Prog ((ℕ → Float64Val) × (ℕ → Float64Val)))
    (quant : ℕ → ℕ → ℕ → ℕ → Prog ((ℕ → ℕ → ℂ) × (ℕ → Float64Val))) (good : ℂ → Prop) (good0 : good 0)
    (hsub : OneSub sub) (hq : Quantised good quant) (G0 : ℕ → ℕ → ℂ) (neg0 : ℕ → Bool) (m a b : ℕ)
    (lt : a < b) (bm : b ≤ m) (s t : DenseState k) (out : t ∈ dense_leaf sub absSame absRect quant m a b s) :
    Treated (dense_seen true G0 neg0) true m (fun _ => b) good a b 1 s t := by
  obtain ⟨nkeep, keep, gr, nm, -, one, same, sq, -, -, gd, -⟩ :=
    dense_leaf_facts sub absSame absRect quant good good0 hsub hq m a b lt.le bm s t out
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun _ x => ?_, fun h => absurd h (by simp), fun h => absurd h (by simp),
    fun i hi => ?_, fun i j _ => ?_, fun i c hc => ⟨gr i c hc, gr i c hc⟩, fun p hp => ?_, fun i c hc => ?_⟩
  · obtain ⟨z, -, -, h⟩ := one p hp
    refine ⟨[(a, b)], ⟨rfl, lt.le, rfl⟩, h, le_rfl, le_rfl, fun q hq => ?_⟩
    obtain rfl := List.mem_singleton.1 hq
    exact z
  · exact lastOf_low _ (one p hp).2.2.1
  · exact (gd x).ge
  · obtain ⟨N, e, -, -, q⟩ := sq i hi
    refine ⟨N.map fun ν => ν.val * (2 : ℝ) ^ (-90 : ℤ), ?_, ?_⟩
    · change (t.sq i).map _ = (s.sq i).map _ ++ _
      rw [e, List.map_append]
    · rw [List.map_map]; exact q
  · rw [Finset.filter_true_of_mem (fun _ _ => rfl)]
    exact ⟨nm i, nm i⟩
  · obtain ⟨w, h⟩ := same p hp
    exact ⟨h, congrArg lastOf w⟩
  · have n : c ∉ Finset.Ico a b := by rw [Finset.mem_Ico]; omega
    refine ⟨keep i c n, keep i c n, ?_⟩
    change signOf t.neg c = signOf s.neg c
    unfold signOf; rw [nkeep c n]

/-- **`leaf_spec` of `_Sweep.recurse`, second pass**: the block of the factor read again, then `panel`. `gridG`,
`rowsG` are what the first pass gives for its factor. -/
theorem dense_leaf_rest.leaf_spec {k : Kind} (sub : ℂ → PairOf k → Prog (PairOf k))
    (absRect : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → NumOf k) → (ℕ → Float64Val) → (ℕ → Float64Val) →
      Prog ((ℕ → Float64Val) × (ℕ → Float64Val)))
    (quant : ℕ → ℕ → ℕ → ℕ → Prog ((ℕ → ℕ → ℂ) × (ℕ → Float64Val))) (good : ℂ → Prop) (good0 : good 0)
    (hsub : OneSub sub) (hq : Quantised good quant) (G0 : ℕ → ℕ → ℂ) (neg0 : ℕ → Bool) (m a b : ℕ)
    (lt : a < b) (gridG : ∀ i, ∀ c ∈ Finset.Ico a b, good (G0 i c))
    (rowsG : ∀ j, ∑ c ∈ Finset.Ico a b, ‖G0 j c‖ ^ 2 ≤ 1)
    (s t : DenseState k) (out : t ∈ dense_leaf_rest sub absRect quant G0 neg0 m a b s) :
    Treated (dense_seen false G0 neg0) false m (fun _ => b) good a b 1 s t := by
  unfold dense_leaf_rest at out
  obtain ⟨v, hv, e⟩ := out
  obtain rfl := Prog.mem_pure.1 e
  set s' : DenseState k := { s with neg := neg0, F := fun i c => if c ∈ Finset.Ico a b then 0 else s.F i c }
    with hs'
  have P := (_Sweep.panel.contract sub absRect quant good hsub hq false G0 neg0 0 m a b (Nat.zero_le _)
    (fun h => absurd h (by simp)) (fun j _ => rowsG j) s' v rfl hv).1
  have vhist : v.hist = s.hist := P.ghosts.1
  have Fk : ∀ i c, c ∉ Finset.Ico a b → v.F i c = s.F i c := fun i c hc => by
    rw [P.keep i c fun h => hc h.2]
    exact if_neg hc
  have Fz : ∀ i, i ∉ Finset.Ico 0 m → ∀ c ∈ Finset.Ico a b, v.F i c = 0 := fun i hi c hc => by
    rw [P.keep i c fun h => hi h.1]
    exact if_pos hc
  have gr : ∀ i, ∀ c ∈ Finset.Ico a b, good (v.F i c) := by
    intro i c hc
    by_cases h : i ∈ Finset.Ico 0 m
    · exact (P.rows i h).1 c hc
    · rw [Fz i h c hc]; exact good0
  have nm : ∀ i, ∑ c ∈ Finset.Ico a b, ‖v.F i c‖ ^ 2 ≤ 1 := by
    intro i
    by_cases h : i ∈ Finset.Ico 0 m
    · exact (P.rows i h).2
    · rw [Finset.sum_eq_zero fun c hc => by rw [Fz i h c hc, norm_zero, zero_pow two_ne_zero]]
      exact zero_le_one
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun h => absurd h (by simp), fun _ x => le_rfl, fun _ x => le_rfl,
    fun i hi => ?_, fun i j _ => ?_, fun i c hc => ⟨gr i c hc, gridG i c hc⟩, fun p hp => ?_, fun i c hc => ?_⟩
  · have z := (P.one p hp).1
    refine ⟨[(a, b)], ⟨rfl, lt.le, rfl⟩, if_pos hp, le_rfl, le_rfl, fun q hq => ?_⟩
    obtain rfl := List.mem_singleton.1 hq
    exact z
  · exact lastOf_low _ (P.one p hp).2.2
  · obtain ⟨N, e, -, -, q⟩ := P.squares i
    refine ⟨N.map fun ν => ν.val * (2 : ℝ) ^ (-90 : ℤ), ?_, ?_⟩
    · change (v.sq i).map _ = (s.sq i).map _ ++ _
      rw [e, List.map_append]
    · rw [List.map_map]; exact q (Finset.mem_Ico.2 ⟨Nat.zero_le _, hi⟩)
  · rw [Finset.filter_true_of_mem (fun _ _ => rfl)]
    exact ⟨nm i, rowsG i⟩
  · refine ⟨if_neg hp, congrArg lastOf (P.same p hp)⟩
  · have n : c ∉ Finset.Ico a b := by rw [Finset.mem_Ico]; omega
    exact ⟨Fk i c n, rfl, rfl⟩

/-! ## `update` inside `recurse` (line 310) -/

/-- Line 310 with the state: `update`, which reports unless `residues_of` accepts the rows that it reads (lines 217
and 224; the report ends the call at line 1291). -/
noncomputable def dense_upd {k : Kind} (sub : ℂ → PairOf k → Prog (PairOf k)) (cx first : Bool) (G0 : ℕ → ℕ → ℂ)
    (neg0 : ℕ → Bool) (m a b c : ℕ) (s : DenseState k) : Prog (DenseState k) := do
  let G := if first then s.F else G0
  let neg := if first then s.neg else neg0
  Prog.require ((∀ i < m, (if first then b else 0) ≤ i → ∑ x ∈ Finset.Ico a b, ‖s.F i x‖ ^ 2 ≤ 1) ∧
    ∀ j, b ≤ j → j < c → ∑ x ∈ Finset.Ico a b, ‖G j x‖ ^ 2 ≤ 1)
  let W ← _Sweep.update sub s.F G (signOf neg) cx first a b c m s.work
  pure { s with
    work := W
    hist := fun p => if p ∈ places b c 0 m first then s.hist p ++ [update_Z s.F G (signOf neg) a b p]
      else s.hist p }

private lemma dense_upd_facts {k : Kind} (sub : ℂ → PairOf k → Prog (PairOf k)) (cx first : Bool)
    (G0 : ℕ → ℕ → ℂ) (neg0 : ℕ → Bool) (m a b c : ℕ) (s t : DenseState k)
    (out : t ∈ dense_upd sub cx first G0 neg0 m a b c s) :
    Updated (dense_seen first G0 neg0) first m a b c s t ∧
    t.F = s.F ∧ t.rD = s.rD ∧ t.rB = s.rB ∧ t.rC = s.rC ∧ t.gD = s.gD ∧ t.gB = s.gB ∧ t.gC = s.gC ∧
    t.sq = s.sq ∧ ∀ p, ∃ zs, t.hist p = s.hist p ++ zs ∧ Subtracted sub zs (s.work p) (t.work p) := by
  unfold dense_upd at out
  simp only [Prog.mem_bind, Prog.mem_pure, Prog.mem_require] at out
  obtain ⟨_, ⟨rF, rG⟩, W, hW, e⟩ := out
  subst e
  have U := _Sweep.update.contract sub s.F (if first then s.F else G0) (signOf (if first then s.neg else neg0)) cx
    first a b c m s.work W (norm_signOf _) rF rG hW
  refine ⟨⟨fun p hp => ?_, fun p hp => ?_, ?_, ⟨rfl, rfl, rfl, rfl⟩⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    fun p => ?_⟩
  · refine ⟨_, if_pos hp, (U.1 p hp).1, ?_⟩
    cases first <;> rfl
  · exact ⟨if_neg hp, congrArg lastOf (U.2 p hp)⟩
  · cases first <;> exact ⟨rfl, rfl, rfl⟩
  · by_cases hp : p ∈ places b c 0 m first
    · exact ⟨_, if_pos hp, W p, (U.1 p hp).2, rfl⟩
    · exact ⟨[], (if_neg hp).trans (List.append_nil _).symm, U.2 p hp⟩

/-! ## What `recurse` keeps -/

/-- A relation between the states before and after a run of columns that holds for `leaf` and for `update`, and can be
composed, holds for `recurse`. Also: the returned number is at most the number of columns. -/
private lemma dense_recurse_keeps {σ : Type} (leaf : ℕ → ℕ → σ → Prog σ) (upd : ℕ → ℕ → ℕ → σ → Prog σ)
    (R : ℕ → ℕ → σ → σ → Prop) (trans : ∀ a b c x y z, a ≤ b → b ≤ c → R a b x y → R b c y z → R a c x z)
    (block K : ℕ) (block_pos : 0 < block)
    (hl : ∀ a b, block ∣ a → a < b → b - a ≤ block → b ≤ K → (block ∣ b ∨ b = K) → ∀ s, ∀ t ∈ leaf a b s, R a b s t)
    (hu : ∀ a b c s, ∀ t ∈ upd a b c s, R b b s t)
    (j0 j1 : ℕ) (start : block ∣ j0) (lt : j0 < j1) (le : j1 ≤ K) (stop : block ∣ j1 ∨ j1 = K)
    (s : σ) (r : σ × ℕ) (out : r ∈ _Sweep.recurse leaf upd block j0 j1 s) : R j0 j1 s r.1 ∧ r.2 ≤ j1 - j0 := by
  induction hd : j1 - j0 using Nat.strong_induction_on generalizing j0 j1 s r with
  | _ d ih =>
    unfold _Sweep.recurse at out
    by_cases small : j1 - j0 ≤ block
    · rw [dif_pos small] at out
      obtain ⟨t, ht, e⟩ := out
      obtain rfl : r = (t, 1) := e
      exact ⟨hl j0 j1 start lt small le stop s t ht, by change 1 ≤ d; omega⟩
    · rw [dif_neg small, dif_pos block_pos] at out
      have m := NSOrbit.LapRnd121Sums.mid_spec (block := block) (c0 := j0) (c1 := j1) block_pos (by omega)
      have dm : block ∣ middleOf block j0 j1 := by
        unfold middleOf
        exact Nat.dvd_add start (Nat.dvd_mul_left _ _)
      obtain ⟨x, hx, t, ht, y, hy, e⟩ := out
      obtain rfl : r = (y.1, max x.2 (1 + y.2)) := e
      have h1 := ih _ (by omega) _ _ start m.1 (by omega) (Or.inl dm) s x hx rfl
      have h2 := hu _ _ _ _ t ht
      have h3 := ih _ (by omega) _ _ dm m.2 le stop t y hy rfl
      refine ⟨trans _ _ _ _ _ _ m.1.le m.2.le h1.1 (trans _ _ _ _ _ _ le_rfl m.2.le h2 h3.1), ?_⟩
      have a1 := h1.2
      have a2 := h3.2
      change max x.2 (1 + y.2) ≤ d
      omega

private lemma dense_upd_step {k : Kind} (sub : ℂ → PairOf k → Prog (PairOf k)) (cx first : Bool)
    (G0 : ℕ → ℕ → ℂ) (neg0 : ℕ → Bool) (m a b c : ℕ) (s t : DenseState k)
    (out : t ∈ dense_upd sub cx first G0 neg0 m a b c s) : DenseStep sub b b s t ∧ t.F = s.F := by
  obtain ⟨-, eF, eD, eB, eC, gD, gB, gC, eq, sb⟩ := dense_upd_facts sub cx first G0 neg0 m a b c s t out
  refine ⟨⟨sb, fun i => ?_, fun i h => by rw [eq]; exact h, fun start => ?_⟩, eF⟩
  · rw [eq]; omega
  · obtain ⟨sD, sB, sC⟩ := start
    refine ⟨⟨by rw [eD]; exact sD, by rw [eB]; exact sB, by rw [eC]; exact sC⟩, fun x => ?_⟩
    rw [eD, eB, eC, gD, gB, gC, sub_self, sub_self, sub_self]
    exact ⟨DenseGain.refl (sD x), DenseGain.refl (sB x), DenseGain.refl (sC x)⟩

/-- The leaf of the first pass in this relation; also: imaginary words 0 on the diagonal are kept, and the factor stays
0 to the right of the block of its row. -/
private lemma dense_leaf_step {k : Kind} (sub : ℂ → PairOf k → Prog (PairOf k))
    (absSame : ℕ → ℕ → (ℕ → ℕ → NumOf k) → (ℕ → Float64Val) → Prog (ℕ → Float64Val))
    (absRect : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → NumOf k) → (ℕ → Float64Val) → (ℕ → Float64Val) →
      Prog ((ℕ → Float64Val) × (ℕ → Float64Val)))
    (quant : ℕ → ℕ → ℕ → ℕ → Prog ((ℕ → ℕ → ℂ) × (ℕ → Float64Val))) (good : ℂ → Prop) (good0 : good 0)
    (hsub : OneSub sub) (hreal : OneSubReal sub) (hq : Quantised good quant)
    (habs : AbsSame NumOf.size NumOf.IsFin absSame) (habr : AbsRect NumOf.size NumOf.IsFin absRect)
    (block K a b : ℕ) (block_pos : 0 < block) (da : block ∣ a) (lt : a < b) (short : b - a ≤ block) (bK : b ≤ K)
    (s t : DenseState k) (out : t ∈ dense_leaf sub absSame absRect quant K a b s) :
    DenseStep sub a b s t ∧ (∀ i, ImZero (s.work (i, i)) → ImZero (t.work (i, i))) ∧
    ((∀ j c, blockEnd block K j ≤ c → s.F j c = 0) → ∀ j c, blockEnd block K j ≤ c → t.F j c = 0) := by
  obtain ⟨-, keep, -, -, zero, one, same, sq, sqK, ⟨eB, eC, gB, gC⟩, gd, sums⟩ :=
    dense_leaf_facts sub absSame absRect quant good good0 hsub hq K a b lt.le bK s t out
  refine ⟨⟨fun p => ?_, fun i => ?_, fun i h => ?_, fun start => ?_⟩, fun i h => ?_, fun old j c hc => ?_⟩
  · by_cases hp : p ∈ places a b 0 K true
    · exact ⟨_, (one p hp).2.2.2, t.work p, (one p hp).2.1, rfl⟩
    · exact ⟨[], (same p hp).2.trans (List.append_nil _).symm, (same p hp).1⟩
  · rcases Nat.lt_or_ge i K with hi | hi
    · obtain ⟨N, e, l, -, -⟩ := sq i hi
      rw [e, List.length_append]
      omega
    · rw [sqK i hi]
      omega
  · rcases Nat.lt_or_ge i K with hi | hi
    · obtain ⟨N, e, -, v, -⟩ := sq i hi
      rw [e]
      intro ν hν
      rcases List.mem_append.1 hν with q | q
      · exact h ν q
      · exact nonNegOrInf_of_fin (v ν q).1 (v ν q).2
    · rw [sqK i hi]; exact h
  · obtain ⟨st, gain⟩ := sums habs habr start
    refine ⟨st, fun x => ⟨(gain x).mono ?_, ?_, ?_⟩⟩
    · rw [gd x]
      exact le_of_eq (by ring)
    · rw [eB, gB, sub_self]; exact DenseGain.refl (start.2.1 x)
    · rw [eC, gC, sub_self]; exact DenseGain.refl (start.2.2 x)
  · by_cases hp : (i, i) ∈ places a b 0 K true
    · refine hreal _ _ ?_ h _ (one _ hp).2.1
      unfold update_Z
      rw [Complex.im_sum]
      refine Finset.sum_eq_zero fun c _ => ?_
      unfold signOf
      split <;> simp [Complex.mul_im, Complex.mul_re] <;> ring
    · rw [(same _ hp).1]; exact h
  · by_cases hc' : c ∈ Finset.Ico a b
    · have c1 := Finset.mem_Ico.1 hc'
      refine zero j ?_ c hc'
      unfold blockEnd at hc
      have hj : j < j / block * block + block := by
        have h1 := Nat.div_add_mod j block
        have h2 := Nat.mod_lt j block_pos
        rw [Nat.mul_comm] at h1
        omega
      have h1 : j / block * block + block ≤ c := by
        rcases Nat.lt_or_ge c (j / block * block + block) with h | h
        · have : K ≤ c := by
            rcases Nat.le_total K (j / block * block + block) with q | q
            · rwa [min_eq_left q] at hc
            · rw [min_eq_right q] at hc; omega
          omega
        · exact h
      obtain ⟨q, hq'⟩ := da
      have h2 : j / block < q + 1 := by
        have : (j / block) * block < (q + 1) * block := by
          have : c < block * q + block := by omega
          rw [Nat.add_mul, one_mul, Nat.mul_comm q]; omega
        exact Nat.lt_of_mul_lt_mul_right this
      rcases Nat.lt_or_ge (j / block) q with h3 | h3
      · have : (j / block + 1) * block ≤ q * block := Nat.mul_le_mul_right _ h3
        rw [Nat.add_mul, one_mul, Nat.mul_comm q, ← hq'] at this
        omega
      · have e : j / block = q := by omega
        rw [e, Nat.mul_comm q, ← hq'] at h1
        omega
    · rw [keep j c hc']; exact old j c hc

/-- The leaf of the second pass in this relation. -/
private lemma dense_rest_leaf_step {k : Kind} (sub : ℂ → PairOf k → Prog (PairOf k))
    (absRect : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → NumOf k) → (ℕ → Float64Val) → (ℕ → Float64Val) →
      Prog ((ℕ → Float64Val) × (ℕ → Float64Val)))
    (quant : ℕ → ℕ → ℕ → ℕ → Prog ((ℕ → ℕ → ℂ) × (ℕ → Float64Val))) (good : ℂ → Prop)
    (hsub : OneSub sub) (hq : Quantised good quant) (habr : AbsRect NumOf.size NumOf.IsFin absRect)
    (G0 : ℕ → ℕ → ℂ) (neg0 : ℕ → Bool) (m a b : ℕ) (lt : a < b)
    (rowsG : ∀ j, ∑ c ∈ Finset.Ico a b, ‖G0 j c‖ ^ 2 ≤ 1)
    (s t : DenseState k) (out : t ∈ dense_leaf_rest sub absRect quant G0 neg0 m a b s) :
    DenseStep sub a b s t := by
  unfold dense_leaf_rest at out
  obtain ⟨v, hv, e⟩ := out
  have e' := Prog.mem_pure.1 e
  subst e'
  set s' : DenseState k := { s with neg := neg0, F := fun i c => if c ∈ Finset.Ico a b then 0 else s.F i c }
    with hs'
  obtain ⟨P, PS⟩ := _Sweep.panel.contract sub absRect quant good hsub hq false G0 neg0 0 m a b (Nat.zero_le _)
    (fun h => absurd h (by simp)) (fun j _ => rowsG j) s' v rfl hv
  have vhist : v.hist = s.hist := P.ghosts.1
  refine ⟨fun p => ?_, fun i => ?_, fun i h => ?_, fun start => ?_⟩
  · by_cases hp : p ∈ places a b 0 m false
    · exact ⟨_, if_pos hp, v.work p, (P.one p hp).2.1, rfl⟩
    · exact ⟨[], (if_neg hp).trans (List.append_nil _).symm, P.same p hp⟩
  · change (v.sq i).length ≤ (s.sq i).length + (b - a)
    obtain ⟨N, e, l, -, -⟩ := P.squares i
    change v.sq i = s.sq i ++ N at e
    rw [e, List.length_append]
    have : N.length ≤ 1 := l.trans (by split <;> omega)
    omega
  · change ∀ ν ∈ v.sq i, NonNegOrInf ν
    obtain ⟨N, e, -, w, -⟩ := P.squares i
    change v.sq i = s.sq i ++ N at e
    rw [e]
    intro ν hν
    rcases List.mem_append.1 hν with q | q
    · exact h ν q
    · exact nonNegOrInf_of_fin (w ν q).1 (w ν q).2
  · have start' : SumsStart s' := start
    obtain ⟨stv, ps⟩ := PS habr start'
    obtain ⟨pB, pC, pf, pD⟩ := ps.r rfl
    refine ⟨stv, fun x => ?_⟩
    have vD : v.rD = s.rD := pD
    have gD : v.gD = s.gD := P.ghosts.2.1
    have gB : v.gB = s.gB := P.ghosts.2.2.1
    have gC : v.gC = s.gC := P.ghosts.2.2.2
    refine ⟨?_, ?_, ?_⟩
    · change DenseGain (s.rD x) (v.rD x) (s.gD x - s.gD x)
      rw [vD, sub_self]; exact DenseGain.refl (start.1 x)
    · change DenseGain (s.rB x) (v.rB x)
        ((s.gB x + ∑ p ∈ (places a b 0 m false).filter (fun p => p.1 = x), abs1 (lastOf (v.work p)).2) - s.gB x)
      rw [add_sub_cancel_left, panel_row_sum (fun p => abs1 (lastOf (v.work p)).2)]
      refine ⟨(pB x).1, fun f => ?_⟩
      obtain ⟨f0, le⟩ := (pB x).2 f
      refine ⟨f0, le_trans (add_le_add le_rfl (le_of_eq ?_)) le⟩
      by_cases hx : x < m
      · rw [if_pos hx, if_pos (Finset.mem_Ico.2 ⟨Nat.zero_le _, hx⟩)]
        refine Finset.sum_congr rfl fun j hj => ?_
        have fw := pf (x, j) (mem_panel.2 ⟨Finset.mem_Ico.2 ⟨Nat.zero_le _, hx⟩, hj⟩) (Or.inl f)
        rw [lastOf_fin fw, size_eq_abs1]
      · rw [if_neg hx, if_neg fun h => hx (Finset.mem_Ico.1 h).2]
    · change DenseGain (s.rC x) (v.rC x)
        ((s.gC x + ∑ p ∈ (places a b 0 m false).filter (fun p => p.2 = x), abs1 (lastOf (v.work p)).2) - s.gC x)
      rw [add_sub_cancel_left, panel_col_sum (fun p => abs1 (lastOf (v.work p)).2)]
      refine ⟨(pC x).1, fun f => ?_⟩
      obtain ⟨f0, le⟩ := (pC x).2 f
      refine ⟨f0, le_trans (add_le_add le_rfl (le_of_eq ?_)) le⟩
      by_cases hx : x ∈ Finset.Ico a b
      · rw [if_pos hx, if_pos hx]
        refine Finset.sum_congr rfl fun i hi => ?_
        have fw := pf (i, x) (mem_panel.2 ⟨hi, hx⟩) (Or.inr f)
        rw [lastOf_fin fw, size_eq_abs1]
      · rw [if_neg hx, if_neg hx]

/-- Lines 1253-1254 for the rows `[a, c)` of `R`: `eliminate` on these rows, with the factor and the signs of `P`. -/
noncomputable def dense_rest_strip {κ : Kind} (sub : ℂ → PairOf κ → Prog (PairOf κ)) (cx : Bool)
    (absRect : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → NumOf κ) → (ℕ → Float64Val) → (ℕ → Float64Val) →
      Prog ((ℕ → Float64Val) × (ℕ → Float64Val)))
    (quant : ℕ → ℕ → ℕ → ℕ → Prog ((ℕ → ℕ → ℂ) × (ℕ → Float64Val)))
    (G0 : ℕ → ℕ → ℂ) (neg0 : ℕ → Bool) (block k a c : ℕ) (st : FrontState κ) : Prog (FrontState κ) := do
  let t ← _Sweep.recurse (dense_leaf_rest sub absRect quant G0 neg0 (c - a))
    (dense_upd sub cx false G0 neg0 (c - a)) block 0 k
    { dense_zero (fun p => st.work (a + p.1, p.2)) with rC := st.r }
  pure {
    F := fun i j => if a ≤ i ∧ i < c then t.1.F (i - a) j else st.F i j
    work := fun p => if a ≤ p.1 ∧ p.1 < c ∧ p.2 < k then t.1.work (p.1 - a, p.2) else st.work p
    r := fun i => if i < k then t.1.rC i else if a ≤ i ∧ i < c then t.1.rB (i - a) else st.r i
    sq := fun i => if a ≤ i ∧ i < c then t.1.sq (i - a) else st.sq i
    T := max st.T t.2 }

private lemma dense_strip_inv {κ : Kind} (sub : ℂ → PairOf κ → Prog (PairOf κ)) (cx : Bool)
    (absRect : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → NumOf κ) → (ℕ → Float64Val) → (ℕ → Float64Val) →
      Prog ((ℕ → Float64Val) × (ℕ → Float64Val)))
    (quant : ℕ → ℕ → ℕ → ℕ → Prog ((ℕ → ℕ → ℂ) × (ℕ → Float64Val))) (good : ℂ → Prop) (good0 : good 0)
    (hsub : OneSub sub) (hq : Quantised good quant) (habr : AbsRect NumOf.size NumOf.IsFin absRect)
    (block k : ℕ) (block_pos : 0 < block) (kpos : 0 < k) (s1 : DenseState κ) (rounds : ℕ) (V : ℕ × ℕ → PairOf κ)
    (zeroF : ∀ j c, blockEnd block k j ≤ c → s1.F j c = 0)
    (gridF : ∀ i, ∀ c < k, good (s1.F i c))
    (blockF : ∀ a b, block ∣ a → a < b → b - a ≤ block → b ≤ k → ∀ j, ∑ c ∈ Finset.Ico a b, ‖s1.F j c‖ ^ 2 ≤ 1)
    (a c : ℕ) (ka : k ≤ a) (ac : a ≤ c) (st st' : FrontState κ) (inv : DenseInv sub good k s1 rounds V a st)
    (out : st' ∈ dense_rest_strip sub cx absRect quant s1.F s1.neg block k a c st) :
    DenseInv sub good k s1 rounds V c st' := by
  unfold dense_rest_strip at out
  obtain ⟨t, ht, e⟩ := out
  have e' := Prog.mem_pure.1 e
  subst e'
  set s0 : DenseState κ := { dense_zero (fun p => st.work (a + p.1, p.2)) with rC := st.r } with hs0
  have TR := (_Sweep.recurse.contract (dense_leaf_rest sub absRect quant s1.F s1.neg (c - a))
    (dense_upd sub cx false s1.F s1.neg (c - a)) (dense_seen false s1.F s1.neg) false (c - a) k block good block_pos
    (fun x y _ lt short le _ s u hu => dense_leaf_rest.leaf_spec sub absRect quant good good0 hsub hq s1.F s1.neg
      (c - a) x y lt (fun i c' hc' => gridF i c' (lt_of_lt_of_le (Finset.mem_Ico.1 hc').2 le))
      (blockF x y ‹_› lt short le) s u hu)
    (fun x y z s u hu _ _ _ => (dense_upd_facts sub cx false s1.F s1.neg (c - a) x y z s u hu).1)
    0 k (dvd_zero _) kpos le_rfl (Or.inr rfl) s0 t ht).1
  have K := dense_recurse_keeps (dense_leaf_rest sub absRect quant s1.F s1.neg (c - a))
    (dense_upd sub cx false s1.F s1.neg (c - a)) (DenseStep sub)
    (fun _ _ _ _ _ _ h1 h2 h3 h4 => dense_step_trans sub h1 h2 h3 h4) block k block_pos
    (fun x y dx lt short le _ s u hu => dense_rest_leaf_step sub absRect quant good hsub hq habr s1.F s1.neg
      (c - a) x y lt (blockF x y dx lt short le) s u hu)
    (fun x y z s u hu => (dense_upd_step sub cx false s1.F s1.neg (c - a) x y z s u hu).1)
    0 k (dvd_zero _) kpos le_rfl (Or.inr rfl) s0 t ht
  obtain ⟨⟨chain, len, norms, gains⟩, depth⟩ := K
  have start : SumsStart s0 := ⟨fun _ => dense_nn_zero, fun _ => dense_nn_zero, inv.rnn⟩
  obtain ⟨stt, gain⟩ := gains start
  have mem : ∀ i j, i < c - a → j < k → (i, j) ∈ places 0 k 0 (c - a) false := fun i j hi hj =>
    mem_panel.2 ⟨Finset.mem_Ico.2 ⟨Nat.zero_le _, hi⟩, Finset.mem_Ico.2 ⟨Nat.zero_le _, hj⟩⟩
  have Fk : ∀ i, i < k → ∀ j, st.F i j = s1.F i j := fun i hi j => by
    rw [(inv.old i (by omega)).1 j]; exact if_pos hi
  have Wnew : ∀ i j, a ≤ i → i < c → j < k →
      (if a ≤ (i, j).1 ∧ (i, j).1 < c ∧ (i, j).2 < k then t.1.work ((i, j).1 - a, (i, j).2) else st.work (i, j))
        = t.1.work (i - a, j) := fun i j h1 h2 h3 => if_pos ⟨h1, h2, h3⟩
  have Wold : ∀ i j, ¬ (a ≤ i ∧ i < c ∧ j < k) →
      (if a ≤ (i, j).1 ∧ (i, j).1 < c ∧ (i, j).2 < k then t.1.work ((i, j).1 - a, (i, j).2) else st.work (i, j))
        = st.work (i, j) := fun i j h => if_neg h
  have Vold : ∀ i j, a ≤ i → st.work (i, j) = V (i, j) := fun i j h => by
    rw [inv.work (i, j) (by simp only; omega)]
    exact if_neg (show ¬ i < k by omega)
  refine ⟨fun i j ki ic jk => ?_, fun i ki ic => ?_, fun i => ?_, fun i ki ic f => ?_, fun i ik f => ?_,
    fun p hp => ?_, fun i hi => ?_, ?_⟩
  · dsimp only
    rcases Nat.lt_or_ge i a with h | h
    · obtain ⟨zs, sb, l1, l2, z1, zsum⟩ := inv.chain i j ki h jk
      refine ⟨zs, ?_, l1, l2.trans (le_max_left _ _), z1, ?_⟩
      · rw [if_neg (by omega)]; exact sb
      · rw [zsum]
        refine Finset.sum_congr rfl fun c' _ => ?_
        rw [if_neg (show ¬ (a ≤ i ∧ i < c) by omega), if_neg (show ¬ (a ≤ j ∧ j < c) by omega)]
    · have hi : i - a < c - a := by omega
      obtain ⟨zs, he, l1, l2, z1, zsum⟩ := TR.total (i - a, j) (mem _ _ hi jk)
      obtain ⟨zs', he', sb⟩ := chain (i - a, j)
      have h1 : t.1.hist (i - a, j) = zs := by
        change t.1.hist (i - a, j) = [] ++ zs at he
        simpa using he
      have h2 : t.1.hist (i - a, j) = zs' := by
        change t.1.hist (i - a, j) = [] ++ zs' at he'
        simpa using he'
      obtain rfl : zs = zs' := h1.symm.trans h2
      refine ⟨zs, ?_, l1, l2.trans (le_max_right _ _), z1, ?_⟩
      · rw [if_pos ⟨h, ic, jk⟩, show V (i, j) = s0.work (i - a, j) from ?_]
        · exact sb
        · change V (i, j) = st.work (a + (i - a), j)
          rw [show a + (i - a) = i by omega, Vold i j h]
      · rw [zsum]
        change ∑ c' ∈ Finset.Ico 0 (blockEnd block k j), t.1.F (i - a) c' * signOf s1.neg c' * conj (s1.F j c') = _
        rw [Finset.sum_subset (s₂ := Finset.Ico 0 k)]
        · refine Finset.sum_congr rfl fun c' _ => ?_
          rw [if_pos ⟨h, ic⟩, if_neg (show ¬ (a ≤ j ∧ j < c) by omega), Fk j jk]
        · exact Finset.Ico_subset_Ico le_rfl (min_le_left _ _)
        · intro c' _ hc'
          rw [Finset.mem_Ico, not_and, not_lt] at hc'
          rw [zeroF j c' (hc' (Nat.zero_le _)), map_zero, mul_zero]
  · dsimp only
    rcases Nat.lt_or_ge i a with h | h
    · have o : ¬ (a ≤ i ∧ i < c) := by omega
      simp only [if_neg o]
      exact inv.rows i ki h
    · have o : a ≤ i ∧ i < c := ⟨h, ic⟩
      simp only [if_pos o]
      have hi : i - a < c - a := by omega
      refine ⟨fun c' hc' => (TR.grid (i - a) c' hc').1, ?_, ?_,
        norms (i - a) fun ν h => absurd h List.not_mem_nil⟩
      · obtain ⟨N, he, le⟩ := TR.squares (i - a) hi
        have h1 : (t.1.sq (i - a)).map (fun ν => ν.val * (2 : ℝ) ^ (-90 : ℤ)) = N := by
          change (t.1.sq (i - a)).map _ = [] ++ N at he
          simpa using he
        rw [← h1, List.map_map] at le
        exact le
      · have := len (i - a)
        change (t.1.sq (i - a)).length ≤ 0 + (k - 0) at this
        omega
  · dsimp only
    split
    · exact stt.2.2 i
    · split
      · exact stt.2.1 _
      · exact inv.rnn i
  · dsimp only at f ⊢
    rw [if_neg (show ¬ i < k by omega)] at f ⊢
    rcases Nat.lt_or_ge i a with h | h
    · have o : ¬ (a ≤ i ∧ i < c) := by omega
      rw [if_neg o] at f ⊢
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) (inv.rR i ki h f)
      rw [if_neg (show ¬ (a ≤ i ∧ i < c ∧ j < k) by omega)]
    · have o : a ≤ i ∧ i < c := ⟨h, ic⟩
      rw [if_pos o] at f ⊢
      have hi : i - a < c - a := by omega
      have S := TR.sumsB rfl (i - a)
      change (0 : ℝ) + ∑ p ∈ (places 0 k 0 (c - a) false).filter (fun p => p.1 = i - a),
        abs1 (lastOf (t.1.work p)).2 ≤ t.1.gB (i - a) at S
      rw [zero_add, panel_row_sum (fun p => abs1 (lastOf (t.1.work p)).2), if_pos hi] at S
      have G := (gain (i - a)).2.1
      change DenseGain float64Zero (t.1.rB (i - a)) (t.1.gB (i - a) - 0) at G
      have g := (G.2 f).2
      rw [val_float64Zero, zero_add, sub_zero] at g
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun j hj => ?_)) (S.trans g)
      rw [if_pos ⟨h, ic, (Finset.mem_Ico.1 hj).2⟩]
  · dsimp only at f ⊢
    rw [if_pos ik] at f ⊢
    have G := (gain i).2.2
    change DenseGain (st.r i) (t.1.rC i) (t.1.gC i - 0) at G
    obtain ⟨f0, g⟩ := G.2 f
    rw [sub_zero] at g
    obtain ⟨fd, le⟩ := inv.rP i ik f0
    refine ⟨fd, ?_⟩
    have S := TR.sumsC rfl i
    change (0 : ℝ) + ∑ p ∈ (places 0 k 0 (c - a) false).filter (fun p => p.2 = i),
      abs1 (lastOf (t.1.work p)).2 ≤ t.1.gC i at S
    rw [zero_add, panel_col_sum (fun p => abs1 (lastOf (t.1.work p)).2),
      if_pos (Finset.mem_Ico.2 ⟨Nat.zero_le _, ik⟩)] at S
    rw [← Finset.sum_Ico_consecutive _ ka ac, ← add_assoc]
    have left : ∑ i' ∈ Finset.Ico k a, abs1 (lastOf
        (if a ≤ i' ∧ i' < c ∧ i < k then t.1.work (i' - a, i) else st.work (i', i))).2 =
        ∑ i' ∈ Finset.Ico k a, abs1 (lastOf (st.work (i', i))).2 := by
      refine Finset.sum_congr rfl fun i' hi' => ?_
      have := (Finset.mem_Ico.1 hi').2
      rw [if_neg (by omega)]
    have right : ∑ i' ∈ Finset.Ico a c, abs1 (lastOf
        (if a ≤ i' ∧ i' < c ∧ i < k then t.1.work (i' - a, i) else st.work (i', i))).2 =
        ∑ i' ∈ Finset.Ico 0 (c - a), abs1 (lastOf (t.1.work (i', i))).2 := by
      rw [← dense_shift_sum _ a c ac]
      refine Finset.sum_congr rfl fun i' hi' => ?_
      have := (Finset.mem_Ico.1 hi').2
      rw [if_pos ⟨by omega, by omega, ik⟩, Nat.add_sub_cancel_left]
    rw [left, right]
    linarith
  · dsimp only
    rw [if_neg fun h => hp ⟨le_trans ka h.1, h.2.1, h.2.2⟩]
    exact inv.work p fun h => hp ⟨h.1, lt_of_lt_of_le h.2.1 ac, h.2.2⟩
  · dsimp only
    have o : ¬ (a ≤ i ∧ i < c) := fun h => hi ⟨le_trans ka h.1, h.2⟩
    have o' : ¬ (k ≤ i ∧ i < a) := fun h => hi ⟨h.1, lt_of_lt_of_le h.2 ac⟩
    obtain ⟨h1, h2, h3⟩ := inv.old i o'
    refine ⟨fun j => by rw [if_neg o]; exact h1 j, by rw [if_neg o]; exact h2, fun ki => ?_⟩
    rw [if_neg (show ¬ i < k by omega), if_neg o]
    exact h3 ki
  · dsimp only
    refine ⟨inv.T.1.trans (le_max_left _ _), max_le inv.T.2 ?_⟩
    omega

private lemma dense_strips_inv {κ : Kind} (sub : ℂ → PairOf κ → Prog (PairOf κ)) (cx : Bool)
    (absRect : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → NumOf κ) → (ℕ → Float64Val) → (ℕ → Float64Val) →
      Prog ((ℕ → Float64Val) × (ℕ → Float64Val)))
    (quant : ℕ → ℕ → ℕ → ℕ → Prog ((ℕ → ℕ → ℂ) × (ℕ → Float64Val))) (good : ℂ → Prop) (good0 : good 0)
    (hsub : OneSub sub) (hq : Quantised good quant) (habr : AbsRect NumOf.size NumOf.IsFin absRect)
    (block k n : ℕ) (block_pos : 0 < block) (kpos : 0 < k) (kn : k ≤ n) (s1 : DenseState κ) (rounds : ℕ)
    (V : ℕ × ℕ → PairOf κ) (zeroF : ∀ j c, blockEnd block k j ≤ c → s1.F j c = 0)
    (gridF : ∀ i, ∀ c < k, good (s1.F i c))
    (blockF : ∀ a b, block ∣ a → a < b → b - a ≤ block → b ≤ k → ∀ j, ∑ c ∈ Finset.Ico a b, ‖s1.F j c‖ ^ 2 ≤ 1)
    (st st' : FrontState κ) (inv : DenseInv sub good k s1 rounds V k st)
    (out : st' ∈ (cutRange k n 32768).foldlM
      (fun st q => dense_rest_strip sub cx absRect quant s1.F s1.neg block k q.1 q.2 st) st) :
    DenseInv sub good k s1 rounds V n st' := by
  have ch := NSOrbit.LapRnd121Sums.cutRange_chain k n 32768 (by norm_num) kn
  generalize cutRange k n 32768 = l at out ch
  have go : ∀ (l : List (ℕ × ℕ)) (x : ℕ) (st : FrontState κ), k ≤ x → NSOrbit.LapRnd121Sums.Chain l x n →
      DenseInv sub good k s1 rounds V x st → st' ∈ l.foldlM
        (fun st q => dense_rest_strip sub cx absRect quant s1.F s1.neg block k q.1 q.2 st) st →
      DenseInv sub good k s1 rounds V n st' := by
    intro l
    induction l with
    | nil =>
      intro x st _ ch inv out
      obtain rfl : st' = st := out
      obtain rfl : x = n := ch
      exact inv
    | cons q l ih =>
      intro x st kx ch inv out
      obtain ⟨e1, le, rest⟩ := ch
      rw [List.foldlM_cons] at out
      obtain ⟨u, hu, out⟩ := out
      obtain ⟨c1, c2⟩ := q
      dsimp only at e1 le rest hu
      subst e1
      exact ih c2 u (kx.trans le) rest (dense_strip_inv sub cx absRect quant good good0 hsub hq habr block k block_pos
        kpos s1 rounds V zeroF gridF blockF c1 c2 kx le st u inv hu) out
  exact go l k st le_rfl ch inv out

/-- `_dense_schur` keeps imaginary words 0 on the diagonal, and every pair that it has written has `|l| ≤ u |h|`. -/
private lemma dense_schur_real {κ : Kind} (sub : ℂ → PairOf κ → Prog (PairOf κ)) (hreal : OneSubReal sub)
    (F : ℕ → ℕ → ℂ) (neg : ℕ → Bool) (cx : Bool) (block nChan k n c : ℕ) (V W : ℕ × ℕ → PairOf κ)
    (out : (W, c) ∈ _dense_schur sub F (signOf neg) cx block nChan k n V) :
    ∀ i, ImZero (V (i, i)) → ImZero (W (i, i)) := by
  intro i h
  have zreal : ∀ q1 q2, (update_Z F F (signOf neg) q1 q2 (i, i)).im = 0 := by
    intro q1 q2
    unfold update_Z
    rw [Complex.im_sum]
    refine Finset.sum_eq_zero fun x _ => ?_
    unfold signOf
    split <;> simp [Complex.mul_im, Complex.mul_re] <;> ring
  have tile : ∀ (q : ℕ × ℕ) (l : List (Finset (ℕ × ℕ))) (V W : ℕ × ℕ → PairOf κ),
      W ∈ l.foldlM (fun V T => subtract_tile sub (update_Z F F (signOf neg) q.1 q.2) T V) V →
      ImZero (V (i, i)) → ImZero (W (i, i)) := by
    intro q l
    induction l with
    | nil =>
      intro V W hw h
      obtain rfl : W = V := hw
      exact h
    | cons T l ih =>
      intro V W hw h
      rw [List.foldlM_cons] at hw
      obtain ⟨X, hX, hw⟩ := hw
      refine ih X W hw ?_
      have m := hX (i, i)
      dsimp only at m
      split at m
      · exact hreal _ _ (zreal _ _) h _ m
      · rw [Prog.mem_pure.1 m]; exact h
  unfold _dense_schur at out
  have go : ∀ (l : List (ℕ × ℕ)) (st r : (ℕ × ℕ → PairOf κ) × ℕ), r ∈ l.foldlM (fun st q => do
      let W ← (schur_tiles cx k n).foldlM
        (fun V W => subtract_tile sub (update_Z F F (signOf neg) q.1 q.2) W V) st.1
      pure (W, st.2 + 1)) st → ImZero (st.1 (i, i)) → ImZero (r.1 (i, i)) := by
    intro l
    induction l with
    | nil =>
      intro st r hr h
      obtain rfl : r = st := hr
      exact h
    | cons q l ih =>
      intro st r hr h
      rw [List.foldlM_cons] at hr
      obtain ⟨u, hu, hr⟩ := hr
      obtain ⟨X, hX, e⟩ := hu
      rw [Prog.mem_pure.1 e] at hr
      exact ih _ _ hr (tile q _ _ _ hX h)
  exact go _ _ _ out h

private lemma dense_loss_ge (M : ArithModel) (T n N : ℕ) (r r0 a w S1 S2 : Float64Val) (e : ℤ) (SD SA : ℝ)
    (T1 : 1 ≤ T) (T16 : T ≤ 65536) (n1 : 1 ≤ n) (n22 : n < 2 ^ 22) (N53 : N < 2 ^ 53) (elo : -450 ≤ e)
    (ehi : e ≤ 900) (hw : w = exact_pow2 (-e)) (rnn : NonNegOrInf r) (r0nn : NonNegOrInf r0) (ann : NonNegOrInf a)
    (s1nn : NonNegOrInf S1) (s2nn : NonNegOrInf S2) (SD0 : 0 ≤ SD) (SA0 : 0 ≤ SA)
    (s1 : S1.IsFin → (1 - u) ^ (n - 1) * SD ≤ S1.val) (s2 : S2.IsFin → (1 - u) ^ n * SA - n * (etaMin / 2) ≤ S2.val)
    (fin : (dense_loss M T n N r r0 a w S1 S2).IsFin) :
    r.IsFin ∧ r0.IsFin ∧ a.IsFin ∧
    (1 + u) * r.val + 3 * u ^ 2 * T * (r0.val + (T + 1) * n) +
      (2 : ℝ) ^ (-104 : ℤ) * N * 2 ^ (-e) * (a.val * SD + SA) ≤
      (dense_loss M T n N r r0 a w S1 S2).val + (2 : ℝ) ^ (-600 : ℤ) := by
  unfold dense_loss at fin ⊢
  set c1 := lit M (1 + (2 : ℝ) ^ (-51 : ℤ)) with hc1
  set l104 := lit M ((2 : ℝ) ^ (-104 : ℤ)) with hl104
  set lT := lit M (T : ℝ) with hlT
  set N1 := lit M ((T + 1) * n : ℕ) with hN1
  set lN := lit M (N : ℝ) with hlN
  set r' := M.mul_rn r c1 with hr'
  set eta := M.mul_rn l104 lT with heta
  set x := M.add_rn r0 N1 with hx
  set q := M.mul_rn eta x with hq
  set s0 := M.add_rn r' q with hs0
  set c := M.mul_rn l104 lN with hc
  set cu := M.mul_rn c w with hcu
  set y := M.mul_rn a S1 with hy
  set v := M.add_rn y S2 with hv
  set t1 := M.mul_rn cu v with ht1
  set t := M.mul_rn t1 SUM_FACTOR with ht
  set s1' := M.add_rn s0 t with hs1'
  set s2' := M.add_rn s1' UNDERFLOW_FLOOR with hs2'
  have f0 := (mul_rn_isFin_args M fin).1
  have f1 := (add_rn_isFin_args M f0).1
  obtain ⟨fs0, ft⟩ := add_rn_isFin_args M f1
  obtain ⟨fr', fq⟩ := add_rn_isFin_args M fs0
  have fr := (mul_rn_isFin_args M fr').1
  obtain ⟨feta, fx⟩ := mul_rn_isFin_args M fq
  have fr0 := (add_rn_isFin_args M fx).1
  have ft1 := (mul_rn_isFin_args M ft).1
  obtain ⟨fcu, fv⟩ := mul_rn_isFin_args M ft1
  obtain ⟨fy, fS2⟩ := add_rn_isFin_args M fv
  obtain ⟨fa, fS1⟩ := mul_rn_isFin_args M fy
  -- the constants
  have v1 : c1.IsFin ∧ c1.val = 1 + (2 : ℝ) ^ (-51 : ℤ) := by
    refine dense_lit_exact M ?_
    have e : (1 : ℝ) + 2 ^ (-51 : ℤ) = ((2 ^ 51 + 1 : ℤ) : ℝ) * 2 ^ (-51 : ℤ) := by push_cast; norm_num
    rw [e]; exact isFloat64_dyadic (by norm_num) (by norm_num) (by norm_num)
  have v104 : l104.IsFin ∧ l104.val = (2 : ℝ) ^ (-104 : ℤ) :=
    dense_lit_exact M (isFloat64_zpow (by norm_num) (by norm_num))
  have vT : lT.IsFin ∧ lT.val = T := by
    have := dense_lit_nat M T 0 (by omega) (by norm_num) (by norm_num)
    simpa using this
  have vN1 : N1.IsFin ∧ N1.val = ((T + 1) * n : ℕ) := by
    have small : (T + 1) * n < 2 ^ 53 := by
      have : (T + 1) * n ≤ 65537 * 2 ^ 22 := Nat.mul_le_mul (by omega) (by omega)
      omega
    have := dense_lit_nat M ((T + 1) * n) 0 small (by norm_num) (by norm_num)
    simpa only [zpow_zero, mul_one, ← hN1] using this
  have vN : lN.IsFin ∧ lN.val = N := by
    have := dense_lit_nat M N 0 N53 (by norm_num) (by norm_num)
    simpa using this
  have veta : eta.val = (T : ℝ) * 2 ^ (-104 : ℤ) := by
    rw [heta, mul_rn_val M feta, v104.2, vT.2, mul_comm]
    refine rn_of_unbounded M ?_
    have := isFloat64_dyadic (m := (T : ℤ)) (e := -104) (by rw [Nat.abs_cast]; omega) (by norm_num) (by norm_num)
    simpa using this.1
  have vw : w.IsFin ∧ w.val = 2 ^ (-e) := by
    rw [hw]
    exact (arith.residue_product.exact_pow2.contract (-e)).1 (by omega) (by omega)
  have dy : ∀ d : ℤ, -1074 ≤ d → d ≤ 900 → IsFloat64Unbounded ((N : ℝ) * 2 ^ d) := fun d lo hi => by
    have := isFloat64_dyadic (m := (N : ℤ)) (e := d) (by rw [Nat.abs_cast]; omega) lo (by omega)
    simpa using this.1
  have fc : c.IsFin := (mul_rn_isFin_args M fcu).1
  have vc : c.val = (N : ℝ) * 2 ^ (-104 : ℤ) := by
    rw [hc, mul_rn_val M fc, v104.2, vN.2, mul_comm]
    exact rn_of_unbounded M (dy _ (by norm_num) (by norm_num))
  have vcu : cu.val = (N : ℝ) * 2 ^ (-104 - e) := by
    have prod : c.val * w.val = (N : ℝ) * 2 ^ (-104 - e) := by
      rw [vc, vw.2, mul_assoc, ← zpow_add₀ (two_ne_zero' ℝ), ← sub_eq_add_neg]
    rw [hcu, mul_rn_val M fcu, prod]
    exact rn_of_unbounded M (dy _ (by omega) (by omega))
  -- everything is at least 0
  have nc1 : NonNegOrInf c1 := nonNegOrInf_of_fin v1.1 (by rw [v1.2]; positivity)
  have n104 : NonNegOrInf l104 := nonNegOrInf_of_fin v104.1 (by rw [v104.2]; positivity)
  have nlT : NonNegOrInf lT := nonNegOrInf_of_fin vT.1 (by rw [vT.2]; positivity)
  have nN1 : NonNegOrInf N1 := nonNegOrInf_of_fin vN1.1 (by rw [vN1.2]; positivity)
  have nlN : NonNegOrInf lN := nonNegOrInf_of_fin vN.1 (by rw [vN.2]; positivity)
  have nw : NonNegOrInf w := nonNegOrInf_of_fin vw.1 (by rw [vw.2]; positivity)
  have nUF : NonNegOrInf UNDERFLOW_FLOOR := nonNegOrInf_of_fin trivial (by
    change (0 : ℝ) ≤ (2 : ℝ) ^ (-900 : ℤ)
    positivity)
  have nSF : NonNegOrInf SUM_FACTOR := nonNegOrInf_of_fin trivial (by
    rw [show SUM_FACTOR.val = 1 + 2 ^ (-30 : ℤ) from rfl]; positivity)
  have nr' : NonNegOrInf r' := Common.nonNegOrInf_mul_rn M rnn nc1
  have neta : NonNegOrInf eta := Common.nonNegOrInf_mul_rn M n104 nlT
  have nx : NonNegOrInf x := nonNegOrInf_add_rn M r0nn nN1
  have nq : NonNegOrInf q := Common.nonNegOrInf_mul_rn M neta nx
  have ns0 : NonNegOrInf s0 := nonNegOrInf_add_rn M nr' nq
  have ncu : NonNegOrInf cu := Common.nonNegOrInf_mul_rn M (Common.nonNegOrInf_mul_rn M n104 nlN) nw
  have ny : NonNegOrInf y := Common.nonNegOrInf_mul_rn M ann s1nn
  have nv : NonNegOrInf v := nonNegOrInf_add_rn M ny s2nn
  have nt1 : NonNegOrInf t1 := Common.nonNegOrInf_mul_rn M ncu nv
  have nt : NonNegOrInf t := Common.nonNegOrInf_mul_rn M nt1 nSF
  have ns1' : NonNegOrInf s1' := nonNegOrInf_add_rn M ns0 nt
  have ns2' : NonNegOrInf s2' := nonNegOrInf_add_rn M ns1' nUF
  have r_0 := rnn.2 fr
  have r0_0 := r0nn.2 fr0
  have a_0 := ann.2 fa
  -- the rounded steps
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = etaMin / 2 := ⟨_, rfl⟩
  rw [← hh] at s2
  have h0 : 0 ≤ h := by rw [hh]; unfold etaMin; positivity
  have hv' : h = (2 : ℝ) ^ (-1075 : ℤ) := by
    rw [hh]; unfold etaMin
    rw [show (-1074 : ℤ) = -1075 + 1 by norm_num, zpow_add₀ (two_ne_zero' ℝ), zpow_one]
    ring
  have mulg : ∀ p q : Float64Val, NonNegOrInf p → NonNegOrInf q → (M.mul_rn p q).IsFin →
      (1 - u) * (p.val * q.val) - h ≤ (M.mul_rn p q).val := by
    intro p q hp hq f
    obtain ⟨fp, fq⟩ := mul_rn_isFin_args M f
    rw [mul_rn_val M f, hh]
    exact rn_ge M (mul_nonneg (hp.2 fp) (hq.2 fq))
  have addg : ∀ p q : Float64Val, NonNegOrInf p → NonNegOrInf q → (M.add_rn p q).IsFin →
      (1 - u) * (p.val + q.val) ≤ (M.add_rn p q).val := by
    intro p q hp hq f
    obtain ⟨fp, fq⟩ := add_rn_isFin_args M f
    rw [add_rn_val M f]
    exact rn_add_ge M (isFloat64Unbounded_val fp) (isFloat64Unbounded_val fq) (add_nonneg (hp.2 fp) (hq.2 fq))
  have u0 := u_nonneg
  have um : (0 : ℝ) ≤ 1 - u := one_sub_u_nonneg
  have e1 : r.val ≤ r'.val := by
    rw [hr', mul_rn_val M fr', v1.2]
    refine le_rn_of_le M (isFloat64Unbounded_val fr) ?_
    exact le_mul_of_one_le_right r_0 (le_add_of_nonneg_right (by positivity))
  have e2 := addg r0 N1 r0nn nN1 fx
  have e3 := mulg eta x neta nx fq
  have e4 := addg r' q nr' nq fs0
  have e5 := addg s0 t ns0 nt f1
  have e6 := addg s1' UNDERFLOW_FLOOR ns1' nUF f0
  have e7 := mulg s2' SUM_FACTOR ns2' nSF fin
  have e8 := mulg a S1 ann s1nn fy
  have e9 := addg y S2 ny s2nn fv
  have e10 := mulg cu v ncu nv ft1
  have e11 := mulg t1 SUM_FACTOR nt1 nSF ft
  rw [← hx, ← hq, ← hs0, ← hs1', ← hs2', ← hy, ← hv, ← ht1, ← ht] at *
  have sf : SUM_FACTOR.val = 1 + 2 ^ (-30 : ℤ) := rfl
  set F : ℝ := 1 + 2 ^ (-30 : ℤ) with hF
  rw [sf] at e7 e11
  have F0 : 0 ≤ F := by rw [hF]; positivity
  have F2 : F ≤ 2 := by rw [hF]; norm_num
  have q0 := nq.2 fq
  have t0 := nt.2 ft
  have r'0 := nr'.2 fr'
  have x0 := nx.2 fx
  have cu0 := ncu.2 fcu
  have UF0 := nUF.2 trivial
  have s00 := ns0.2 fs0
  have s10 := ns1'.2 f1
  -- the whole sum
  have A : (1 - u) ^ 4 * F * (r'.val + q.val) + (1 - u) ^ 3 * F * t.val - h ≤ (M.mul_rn s2' SUM_FACTOR).val := by
    have b1 : (1 - u) * ((1 - u) * (r'.val + q.val) + t.val) ≤ s1'.val :=
      (mul_le_mul_of_nonneg_left (add_le_add e4 le_rfl) um).trans e5
    have b2 : (1 - u) * s1'.val ≤ s2'.val :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right UF0) um).trans e6
    have b3 := (mul_le_mul_of_nonneg_left b1 um).trans b2
    have b4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right b3 F0) um
    have : (1 - u) * ((1 - u) * ((1 - u) * ((1 - u) * (r'.val + q.val) + t.val)) * F) =
        (1 - u) ^ 4 * F * (r'.val + q.val) + (1 - u) ^ 3 * F * t.val := by ring
    linarith
  have B : 1 + u ≤ (1 - u) ^ 4 * F := by rw [hF]; unfold u; norm_num
  have A' : (1 + u) * (r'.val + q.val) + (1 - u) ^ 3 * F * t.val - h ≤ (M.mul_rn s2' SUM_FACTOR).val := by
    have := mul_le_mul_of_nonneg_right B (add_nonneg r'0 q0)
    linarith
  -- the term of the subtractions
  have C : 3 * u ^ 2 * T * (r0.val + (T + 1) * n) - 2 * h ≤ (1 + u) * q.val := by
    have N1v : N1.val = ((T : ℝ) + 1) * n := by rw [vN1.2]; push_cast; ring
    have c1' : (1 - u) * (eta.val * ((1 - u) * (r0.val + N1.val))) - h ≤ q.val := by
      refine le_trans ?_ e3
      exact sub_le_sub_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left e2 (neta.2 feta)) um) _
    have eta4 : eta.val = (T : ℝ) * (4 * u ^ 2) := by
      rw [veta]
      congr 1
      unfold u; norm_num
    have P : 0 ≤ (T : ℝ) * u ^ 2 * (r0.val + N1.val) := by
      have := nN1.2 vN1.1
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (add_nonneg r0_0 this)
    have k : 3 ≤ 4 * ((1 + u) * (1 - u) ^ 2) := by unfold u; norm_num
    have c2 := mul_le_mul_of_nonneg_left c1' (show 0 ≤ 1 + u by linarith)
    have c3 := mul_le_mul_of_nonneg_right k P
    have c4 : (1 + u) * h ≤ 2 * h := mul_le_mul_of_nonneg_right (by unfold u; norm_num) h0
    have id : (1 + u) * ((1 - u) * (eta.val * ((1 - u) * (r0.val + N1.val))) - h) =
        4 * ((1 + u) * (1 - u) ^ 2) * ((T : ℝ) * u ^ 2 * (r0.val + N1.val)) - (1 + u) * h := by
      rw [eta4]; ring
    have lhs : 3 * u ^ 2 * T * (r0.val + (T + 1) * n) = 3 * ((T : ℝ) * u ^ 2 * (r0.val + N1.val)) := by
      rw [N1v]; ring
    rw [lhs]
    linarith
  -- the term of the assembly
  have D : (2 : ℝ) ^ (-104 : ℤ) * N * 2 ^ (-e) * (a.val * SD + SA) - (2 : ℝ) ^ (-650 : ℤ) ≤
      (1 - u) ^ 3 * F * t.val := by
    set Y := a.val * SD + SA with hY
    have Y0 : 0 ≤ Y := add_nonneg (mul_nonneg a_0 SD0) SA0
    have cuv : (2 : ℝ) ^ (-104 : ℤ) * N * 2 ^ (-e) = cu.val := by
      rw [vcu, sub_eq_add_neg, zpow_add₀ (two_ne_zero' ℝ)]; ring
    rw [cuv]
    have yb : (1 - u) ^ n * (a.val * SD) - h ≤ y.val := by
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (s1 fS1) a_0) um
      have e : (1 - u) * (a.val * ((1 - u) ^ (n - 1) * SD)) = (1 - u) ^ n * (a.val * SD) := by
        have : (1 - u) ^ n = (1 - u) * (1 - u) ^ (n - 1) := by
          rw [← pow_succ']; congr 1; omega
        rw [this]; ring
      rw [e] at h1
      linarith
    have vb : (1 - u) ^ (n + 1) * Y - (n + 1) * h ≤ v.val := by
      have h1 := mul_le_mul_of_nonneg_left (add_le_add yb (s2 fS2)) um
      have e : (1 - u) * ((1 - u) ^ n * (a.val * SD) - h + ((1 - u) ^ n * SA - n * h)) =
          (1 - u) ^ (n + 1) * Y - (1 - u) * ((n + 1) * h) := by
        rw [hY, pow_succ]; ring
      rw [e] at h1
      have : (1 - u) * (((n : ℝ) + 1) * h) ≤ (n + 1) * h :=
        mul_le_of_le_one_left (mul_nonneg (by positivity) h0) (by linarith)
      linarith
    have t1b : (1 - u) ^ (n + 2) * (cu.val * Y) - cu.val * ((n + 1) * h) - h ≤ t1.val := by
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left vb cu0) um
      have e : (1 - u) * (cu.val * ((1 - u) ^ (n + 1) * Y - (n + 1) * h)) =
          (1 - u) ^ (n + 2) * (cu.val * Y) - (1 - u) * (cu.val * ((n + 1) * h)) := by
        rw [pow_succ (1 - u) (n + 1)]; ring
      rw [e] at h1
      have : (1 - u) * (cu.val * (((n : ℝ) + 1) * h)) ≤ cu.val * ((n + 1) * h) :=
        mul_le_of_le_one_left (mul_nonneg cu0 (mul_nonneg (by positivity) h0)) (by linarith)
      linarith
    set L := cu.val * ((n + 1) * h) + h with hL
    have L0 : 0 ≤ L := add_nonneg (mul_nonneg cu0 (mul_nonneg (by positivity) h0)) h0
    have tb : (1 - u) ^ (n + 3) * F * (cu.val * Y) - (F * L + h) ≤ t.val := by
      have t1b' : (1 - u) ^ (n + 2) * (cu.val * Y) - L ≤ t1.val := by rw [hL]; linarith
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right t1b' F0) um
      have e : (1 - u) * (((1 - u) ^ (n + 2) * (cu.val * Y) - L) * F) =
          (1 - u) ^ (n + 3) * F * (cu.val * Y) - (1 - u) * (F * L) := by
        rw [pow_succ (1 - u) (n + 2)]; ring
      rw [e] at h1
      have : (1 - u) * (F * L) ≤ F * L := mul_le_of_le_one_left (mul_nonneg F0 L0) (by linarith)
      linarith
    have k1 : 1 ≤ (1 - u) ^ (n + 6) * F ^ 2 := by
      have b := bernoulli_one_sub_u (n + 6)
      have small : ((n + 6 : ℕ) : ℝ) * u ≤ (2 : ℝ) ^ (-30 : ℤ) := by
        have : ((n + 6 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 23 := by exact_mod_cast (show n + 6 ≤ 2 ^ 23 by omega)
        refine (mul_le_mul_of_nonneg_right this u0).trans ?_
        unfold u; norm_num
      have h1 : 1 - (2 : ℝ) ^ (-30 : ℤ) ≤ (1 - u) ^ (n + 6) := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg F)
      refine le_trans ?_ h2
      rw [hF]; norm_num
    have m1 := mul_le_mul_of_nonneg_left tb (mul_nonneg (pow_nonneg um 3) F0)
    have id : (1 - u) ^ 3 * F * ((1 - u) ^ (n + 3) * F * (cu.val * Y) - (F * L + h)) =
        (1 - u) ^ (n + 6) * F ^ 2 * (cu.val * Y) - (1 - u) ^ 3 * (F * (F * L + h)) := by
      rw [show n + 6 = 3 + (n + 3) by omega, pow_add]; ring
    rw [id] at m1
    have m2 := le_mul_of_one_le_left (mul_nonneg cu0 Y0) k1
    have lost : (1 - u) ^ 3 * (F * (F * L + h)) ≤ (2 : ℝ) ^ (-650 : ℤ) := by
      have p1 : (1 - u) ^ 3 ≤ 1 := pow_le_one₀ um (by linarith)
      have cub : cu.val ≤ (2 : ℝ) ^ (399 : ℤ) := by
        rw [vcu]
        have a1 : (N : ℝ) ≤ (2 : ℝ) ^ (53 : ℤ) := by
          have : (N : ℝ) ≤ (2 : ℝ) ^ 53 := by exact_mod_cast N53.le
          simpa using this
        have a2 : (2 : ℝ) ^ (-104 - e) ≤ 2 ^ (346 : ℤ) := zpow_le_zpow_right₀ one_le_two (by omega)
        refine (mul_le_mul a1 a2 (zpow_nonneg zero_le_two _) (zpow_nonneg zero_le_two _)).trans_eq ?_
        rw [← zpow_add₀ (two_ne_zero' ℝ)]; norm_num
      have nh : ((n : ℝ) + 1) * h ≤ (2 : ℝ) ^ (22 : ℤ) * 2 ^ (-1075 : ℤ) := by
        rw [hv']
        refine mul_le_mul_of_nonneg_right ?_ (zpow_nonneg zero_le_two _)
        have : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 22 := by exact_mod_cast (show n + 1 ≤ 2 ^ 22 by omega)
        simpa using this
      have Lb : L ≤ (2 : ℝ) ^ (-653 : ℤ) := by
        rw [hL]
        have a1 := mul_le_mul cub nh (mul_nonneg (by positivity) h0) (zpow_nonneg zero_le_two _)
        have a2 : (2 : ℝ) ^ (399 : ℤ) * (2 ^ (22 : ℤ) * 2 ^ (-1075 : ℤ)) = 2 ^ (-654 : ℤ) := by
          rw [← zpow_add₀ (two_ne_zero' ℝ), ← zpow_add₀ (two_ne_zero' ℝ)]; norm_num
        have a3 : h ≤ (2 : ℝ) ^ (-654 : ℤ) := by
          rw [hv']; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
        have a4 : (2 : ℝ) ^ (-654 : ℤ) + 2 ^ (-654 : ℤ) = 2 ^ (-653 : ℤ) := by
          rw [show (-653 : ℤ) = -654 + 1 by norm_num, zpow_add₀ (two_ne_zero' ℝ), zpow_one]; ring
        exact (add_le_add (a1.trans_eq a2) a3).trans_eq a4
      have hb : h ≤ (2 : ℝ) ^ (-653 : ℤ) := by
        rw [hv']; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
      have inner : F * L + h ≤ 2 * (2 : ℝ) ^ (-653 : ℤ) + (2 : ℝ) ^ (-653 : ℤ) :=
        add_le_add (mul_le_mul F2 Lb L0 zero_le_two) hb
      have inner0 : 0 ≤ F * L + h := add_nonneg (mul_nonneg F0 L0) h0
      have all : F * (F * L + h) ≤ 2 * (2 * (2 : ℝ) ^ (-653 : ℤ) + (2 : ℝ) ^ (-653 : ℤ)) :=
        mul_le_mul F2 inner inner0 zero_le_two
      refine (mul_le_mul p1 all (mul_nonneg F0 inner0) zero_le_one).trans ?_
      rw [one_mul, show (-650 : ℤ) = -653 + 3 by norm_num, zpow_add₀ (two_ne_zero' ℝ) (-653) 3]
      have pos : (0 : ℝ) ≤ 2 ^ (-653 : ℤ) := zpow_nonneg zero_le_two _
      have eight : (2 : ℝ) ^ (3 : ℤ) = 8 := by norm_num
      rw [eight]
      generalize (2 : ℝ) ^ (-653 : ℤ) = P at pos ⊢
      linarith
    generalize (2 : ℝ) ^ (-650 : ℤ) = Q at lost ⊢
    linarith
  refine ⟨fr, fr0, fa, ?_⟩
  have last : 3 * h + (2 : ℝ) ^ (-650 : ℤ) ≤ (2 : ℝ) ^ (-600 : ℤ) := by
    have a1 : h ≤ (2 : ℝ) ^ (-650 : ℤ) := by rw [hv']; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
    have a2 : 4 * (2 : ℝ) ^ (-650 : ℤ) ≤ 2 ^ (-600 : ℤ) := by
      rw [show (-600 : ℤ) = -650 + 50 by norm_num, zpow_add₀ (two_ne_zero' ℝ) (-650) 50, mul_comm]
      refine mul_le_mul_of_nonneg_left (by norm_num) (zpow_nonneg zero_le_two _)
    linarith
  have e1' := mul_le_mul_of_nonneg_left e1 (show 0 ≤ 1 + u by linarith)
  rw [mul_add] at A'
  generalize (2 : ℝ) ^ (-650 : ℤ) = Q at D last
  generalize (2 : ℝ) ^ (-600 : ℤ) = R at last ⊢
  generalize (2 : ℝ) ^ (-104 : ℤ) * N * 2 ^ (-e) * (a.val * SD + SA) = Z at D ⊢
  linarith

/-! ## The inequality -/

private lemma dense_algebra (k m : ℕ) (Mx : Matrix (Fin (k + m)) (Fin (k + m)) ℂ) (hM : Mx.IsHermitian)
    (F : ℕ → ℕ → ℂ) (neg : ℕ → Bool) (e : ℕ → ℤ) (δv : ℝ) (d sv : ℕ → ℝ) (Cm C' : Matrix (Fin m) (Fin m) ℂ)
    (hCm : Cm.IsHermitian) (g : ℕ → ℕ → ℝ)
    (entry : ∀ i j : Fin (k + m), j.val ≤ i.val →
      ‖((2 : ℝ) ^ (-(e i)) : ℝ) * Mx i j * ((2 : ℝ) ^ (-(e j)) : ℝ)
        - ∑ c : Fin k, F i c * signOf neg c * conj (F j c)
        - (if i = j ∧ i.val < k then (d i : ℂ) else 0)
        - ((Matrix.of fun (a : Fin m) (b : Fin (k + m)) => if b = Fin.natAdd k a then (1 : ℂ) else 0)ᴴ * Cm *
            (Matrix.of fun (a : Fin m) (b : Fin (k + m)) => if b = Fin.natAdd k a then (1 : ℂ) else 0)) i j‖
        ≤ g i j)
    (rows : ∀ i : Fin (k + m), ∑ j : Fin (k + m), g (max i.val j.val) (min i.val j.val) ≤ sv i)
    (hd : ∀ i < k, δv ≤ d i) (hC : ∀ y : Fin m → ℂ, qf C' y ≤ qf Cm y - ∑ j : Fin m, sv (k + j) * ‖y j‖ ^ 2)
    (small : ∀ i < k, sv i < δv) :
    ElimIneq Mx (fun (c : Fin k) (i : Fin (k + m)) => if neg c then F i c * (2 : ℂ) ^ (e i) else 0)
      (fun p => (δv - sv p) * (4 : ℝ) ^ (e p)) (Fin.natAdd k)
      (Matrix.diagonal (fun j : Fin m => (2 : ℂ) ^ (e (k + j))) * C' *
        Matrix.diagonal (fun j : Fin m => (2 : ℂ) ^ (e (k + j)))) := by
  set B : Matrix (Fin m) (Fin (k + m)) ℂ :=
    Matrix.of fun a b => if b = Fin.natAdd k a then (1 : ℂ) else 0 with hB
  set D : Matrix (Fin (k + m)) (Fin (k + m)) ℂ :=
    Matrix.diagonal fun i => (((2 : ℝ) ^ (-(e i)) : ℝ) : ℂ) with hD
  set G : Matrix (Fin k) (Fin (k + m)) ℂ := Matrix.of fun c i => conj (F i c) with hG
  set sg : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal fun c : Fin k => signOf neg c with hsg
  set dd : Matrix (Fin (k + m)) (Fin (k + m)) ℂ :=
    Matrix.diagonal fun i => (((if i.val < k then d i else 0 : ℝ)) : ℂ) with hdd
  set E := Dᴴ * Mx * D - Gᴴ * sg * G - dd - Bᴴ * Cm * B with hE
  have DH : Dᴴ = D := by
    rw [hD, Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    simp
  have sgH : sg.IsHermitian := by
    rw [hsg]
    refine Matrix.isHermitian_diagonal_of_self_adjoint _ ?_
    funext c
    change star (signOf neg c) = signOf neg c
    unfold signOf; split <;> simp
  have ddH : dd.IsHermitian := by
    rw [hdd]
    refine Matrix.isHermitian_diagonal_of_self_adjoint _ ?_
    funext i
    change star _ = _
    rw [RCLike.star_def, Complex.conj_ofReal]
  have EH : E.IsHermitian := by
    rw [hE]
    exact (((Matrix.isHermitian_conjTranspose_mul_mul D hM).sub
      (Matrix.isHermitian_conjTranspose_mul_mul G sgH)).sub ddH).sub
      (Matrix.isHermitian_conjTranspose_mul_mul B hCm)
  have Eij : ∀ i j : Fin (k + m), E i j = ((2 : ℝ) ^ (-(e i)) : ℝ) * Mx i j * ((2 : ℝ) ^ (-(e j)) : ℝ)
      - ∑ c : Fin k, F i c * signOf neg c * conj (F j c)
      - (if i = j ∧ i.val < k then (d i : ℂ) else 0) - (Bᴴ * Cm * B) i j := by
    intro i j
    have h1 : (Dᴴ * Mx * D) i j = ((2 : ℝ) ^ (-(e i)) : ℝ) * Mx i j * ((2 : ℝ) ^ (-(e j)) : ℝ) := by
      rw [DH, hD, Matrix.mul_diagonal, Matrix.diagonal_mul]
    have h2 : (Gᴴ * sg * G) i j = ∑ c : Fin k, F i c * signOf neg c * conj (F j c) := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hsg, Matrix.mul_diagonal, Matrix.conjTranspose_apply, hG]
      simp
    have h3 : dd i j = if i = j ∧ i.val < k then (d i : ℂ) else 0 := by
      rw [hdd, Matrix.diagonal_apply]
      by_cases h : i = j
      · subst h
        by_cases h' : i.val < k
        · rw [if_pos rfl, if_pos h', if_pos ⟨rfl, h'⟩]
        · rw [if_pos rfl, if_neg h', if_neg fun q => h' q.2, Complex.ofReal_zero]
      · rw [if_neg h, if_neg fun q => h q.1]
    rw [hE, Matrix.sub_apply, Matrix.sub_apply, Matrix.sub_apply, h1, h2, h3]
  have Erow : ∀ i : Fin (k + m), ∑ j, ‖E i j‖ ≤ sv i := by
    intro i
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) (rows i)
    rcases Nat.le_total j.val i.val with h | h
    · rw [max_eq_left h, min_eq_right h, Eij]
      exact entry i j h
    · rw [max_eq_right h, min_eq_left h]
      have : ‖E i j‖ = ‖E j i‖ := by rw [← EH.apply i j, norm_star]
      rw [this, Eij]
      exact entry j i h
  refine ⟨fun p hp => ?_, fun x => ?_⟩
  · have pk : p.val < k := by
      by_contra h
      refine hp (Finset.mem_image.2 ⟨⟨p.val - k, by omega⟩, Finset.mem_univ _, ?_⟩)
      apply Fin.ext
      simp only [Fin.val_natAdd]
      omega
    exact mul_pos (sub_pos.2 (small _ pk)) (zpow_pos (by norm_num) _)
  · set y : Fin (k + m) → ℂ := fun i => (2 : ℂ) ^ (e i) * x i with hy
    have Dy : D *ᵥ y = x := by
      funext i
      rw [hD, Matrix.mulVec_diagonal, hy]
      dsimp only
      rw [Complex.ofReal_zpow, Complex.ofReal_ofNat, ← mul_assoc, ← zpow_add₀ (two_ne_zero' ℂ), neg_add_cancel,
        zpow_zero, one_mul]
    have By : B *ᵥ y = fun a => y (Fin.natAdd k a) := by
      funext a
      simp [Matrix.mulVec, dotProduct, hB]
    have split : qf Mx x = qf sg (G *ᵥ y) + qf dd y + qf Cm (fun a => y (Fin.natAdd k a)) + qf E y := by
      have h1 : qf Mx x = qf (Dᴴ * Mx * D) y := by rw [qf_conj, Dy]
      have h2 : Dᴴ * Mx * D = Gᴴ * sg * G + dd + Bᴴ * Cm * B + E := by rw [hE]; abel
      rw [h1, h2, qf_add', qf_add', qf_add', qf_conj, qf_conj, By]
    have negpart : ∑ c : Fin k, ‖star (fun i : Fin (k + m) => if neg c then F i c * (2 : ℂ) ^ (e i) else 0) ⬝ᵥ x‖ ^ 2 =
        ∑ c : Fin k, (if neg c then ‖(G *ᵥ y) c‖ ^ 2 else 0) := by
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases h : neg c
      · rw [if_pos h]
        congr 2
        unfold Matrix.mulVec dotProduct
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Pi.star_apply, if_pos h, hG, hy]
        simp only [Matrix.of_apply, star_mul', RCLike.star_def, map_zpow₀, map_ofNat]
        ring
      · rw [if_neg h]
        have : star (fun i : Fin (k + m) => if neg c then F i c * (2 : ℂ) ^ (e i) else 0) = 0 := by
          funext i; simp [h]
        rw [this, zero_dotProduct, norm_zero, zero_pow two_ne_zero]
    have sgpart : 0 ≤ qf sg (G *ᵥ y) + ∑ c : Fin k, (if neg c then ‖(G *ᵥ y) c‖ ^ 2 else 0) := by
      have h1 : sg = Matrix.diagonal fun c : Fin k => (((if neg c then -1 else 1 : ℝ)) : ℂ) := by
        rw [hsg]
        congr 1
        funext c
        unfold signOf
        split <;> simp
      rw [h1, qf_diag, ← Finset.sum_add_distrib]
      refine Finset.sum_nonneg fun c _ => ?_
      split
      · linarith
      · simpa using sq_nonneg ‖(G *ᵥ y) c‖
    have Ebound := abs_qf_le_rows E EH (fun i => sv i) Erow y
    have ddpart : qf dd y = ∑ i : Fin (k + m), (if i.val < k then d i else 0) * ‖y i‖ ^ 2 := by
      rw [hdd, qf_diag]
    have ny : ∀ i : Fin (k + m), ‖y i‖ ^ 2 = (4 : ℝ) ^ (e i) * ‖x i‖ ^ 2 := by
      intro i
      rw [hy]
      dsimp only
      rw [norm_mul, norm_zpow, Complex.norm_ofNat, mul_pow, ← zpow_natCast, ← zpow_mul, mul_comm (e i), zpow_mul]
      norm_num
    have Sq : qf (Matrix.diagonal (fun j : Fin m => (2 : ℂ) ^ (e (k + j))) * C' *
        Matrix.diagonal (fun j : Fin m => (2 : ℂ) ^ (e (k + j)))) (x ∘ Fin.natAdd k) =
        qf C' (fun a => y (Fin.natAdd k a)) := by
      have h1 : (Matrix.diagonal fun j : Fin m => (2 : ℂ) ^ (e (k + j)))ᴴ =
          Matrix.diagonal fun j : Fin m => (2 : ℂ) ^ (e (k + j)) := by
        rw [Matrix.diagonal_conjTranspose]
        congr 1
        funext j
        simp [map_zpow₀, map_ofNat]
      conv_lhs => arg 1; arg 1; arg 1; rw [← h1]
      rw [qf_conj]
      congr 1
      funext a
      rw [Matrix.mulVec_diagonal, hy]
      simp
    have imageAdd : ∀ f : Fin (k + m) → ℝ, ∑ p ∈ (Finset.univ.image (Fin.natAdd k : Fin m → Fin (k + m)))ᶜ, f p =
        ∑ i : Fin k, f (Fin.castAdd m i) := by
      intro f
      have h1 := Finset.sum_compl_add_sum (Finset.univ.image (Fin.natAdd k : Fin m → Fin (k + m))) f
      rw [Finset.sum_image fun a _ b _ h => Fin.natAdd_injective m k h] at h1
      rw [Fin.sum_univ_add] at h1
      linarith
    rw [imageAdd, Sq, negpart]
    have hC' := hC (fun a => y (Fin.natAdd k a))
    have lower := (abs_le.1 Ebound).1
    have total : ∑ i : Fin (k + m), (if i.val < k then d i else 0) * ‖y i‖ ^ 2 - ∑ i : Fin (k + m), sv i * ‖y i‖ ^ 2 =
        (∑ i : Fin k, (d i - sv i) * ‖y (Fin.castAdd m i)‖ ^ 2) -
          ∑ j : Fin m, sv (k + j) * ‖y (Fin.natAdd k j)‖ ^ 2 := by
      rw [Fin.sum_univ_add, Fin.sum_univ_add]
      have a1 : ∑ i : Fin k, (if (Fin.castAdd m i).val < k then d (Fin.castAdd m i) else 0) *
          ‖y (Fin.castAdd m i)‖ ^ 2 = ∑ i : Fin k, d i * ‖y (Fin.castAdd m i)‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ => by rw [Fin.val_castAdd, if_pos i.isLt]
      have a2 : ∑ j : Fin m, (if (Fin.natAdd k j).val < k then d (Fin.natAdd k j) else 0) *
          ‖y (Fin.natAdd k j)‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun j _ => by
          rw [Fin.val_natAdd, if_neg (by omega), zero_mul]
      have a3 : ∑ i : Fin k, (d i - sv i) * ‖y (Fin.castAdd m i)‖ ^ 2 =
          ∑ i : Fin k, d i * ‖y (Fin.castAdd m i)‖ ^ 2 - ∑ i : Fin k, sv i * ‖y (Fin.castAdd m i)‖ ^ 2 := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [a1, a2, a3]
      simp only [Fin.val_castAdd, Fin.val_natAdd]
      ring
    have head : ∑ i : Fin k, (δv - sv (Fin.castAdd m i).val) * (4 : ℝ) ^ (e (Fin.castAdd m i).val) *
        ‖x (Fin.castAdd m i)‖ ^ 2 ≤ ∑ i : Fin k, (d i - sv i) * ‖y (Fin.castAdd m i)‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [ny, Fin.val_castAdd, mul_assoc]
      exact mul_le_mul_of_nonneg_right (sub_le_sub_right (hd _ i.isLt) _)
        (mul_nonneg (zpow_nonneg (by norm_num) _) (sq_nonneg _))
    rw [split, ddpart]
    linarith

private lemma dense_first {κ : Kind} (sub : ℂ → PairOf κ → Prog (PairOf κ)) (cx : Bool)
    (absSame : ℕ → ℕ → (ℕ → ℕ → NumOf κ) → (ℕ → Float64Val) → Prog (ℕ → Float64Val))
    (absRect : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → NumOf κ) → (ℕ → Float64Val) → (ℕ → Float64Val) →
      Prog ((ℕ → Float64Val) × (ℕ → Float64Val)))
    (quant : ℕ → ℕ → ℕ → ℕ → Prog ((ℕ → ℕ → ℂ) × (ℕ → Float64Val))) (good : ℂ → Prop) (good0 : good 0)
    (hsub : OneSub sub) (hreal : OneSubReal sub) (hq : Quantised good quant)
    (habs : AbsSame NumOf.size NumOf.IsFin absSame) (habr : AbsRect NumOf.size NumOf.IsFin absRect)
    (block k : ℕ) (block_pos : 0 < block) (kpos : 0 < k) (U : ℕ × ℕ → PairOf κ) (t : DenseState κ × ℕ)
    (out : t ∈ _Sweep.recurse (dense_leaf sub absSame absRect quant k)
      (dense_upd sub cx true (fun _ _ => 0) (fun _ => false) k) block 0 k (dense_zero U)) :
    DenseFirst sub good block k U t.1 t.2 := by
  set G0 : ℕ → ℕ → ℂ := fun _ _ => 0 with hG
  set neg0 : ℕ → Bool := fun _ => false with hn
  have TR := (_Sweep.recurse.contract (dense_leaf sub absSame absRect quant k) (dense_upd sub cx true G0 neg0 k)
    (dense_seen true G0 neg0) true k k block good block_pos
    (fun x y _ lt _ le _ s u hu => dense_leaf.leaf_spec sub absSame absRect quant good good0 hsub hq G0 neg0 k x y
      lt le s u hu)
    (fun x y z s u hu _ _ _ => (dense_upd_facts sub cx true G0 neg0 k x y z s u hu).1)
    0 k (dvd_zero _) kpos le_rfl (Or.inr rfl) (dense_zero U) t out).1
  have K := dense_recurse_keeps (dense_leaf sub absSame absRect quant k) (dense_upd sub cx true G0 neg0 k)
    (fun a b s t => DenseStep sub a b s t ∧ (∀ i, ImZero (s.work (i, i)) → ImZero (t.work (i, i))) ∧
      ((∀ j c, blockEnd block k j ≤ c → s.F j c = 0) → ∀ j c, blockEnd block k j ≤ c → t.F j c = 0))
    (fun _ _ _ _ _ _ h1 h2 h3 h4 => ⟨dense_step_trans sub h1 h2 h3.1 h4.1, fun i h => h4.2.1 i (h3.2.1 i h),
      fun h => h4.2.2 (h3.2.2 h)⟩)
    block k block_pos
    (fun x y dx lt short le _ s u hu => dense_leaf_step sub absSame absRect quant good good0 hsub hreal hq habs habr
      block k x y block_pos dx lt short le s u hu)
    (fun x y z s u hu => by
      obtain ⟨step, eF⟩ := dense_upd_step sub cx true G0 neg0 k x y z s u hu
      refine ⟨step, fun i h => ?_, fun h j c hc => by rw [eF]; exact h j c hc⟩
      obtain ⟨U', -, -, -, -, -, -, -, -, sb⟩ := dense_upd_facts sub cx true G0 neg0 k x y z s u hu
      by_cases hp : (i, i) ∈ places y z 0 k true
      · obtain ⟨w, hw, -, ew⟩ := U'.subtracted _ hp
        obtain ⟨zs, hz, s1⟩ := sb (i, i)
        have : zs = [w] := List.append_cancel_left (hz.symm.trans hw)
        subst this
        obtain ⟨X, hX, e⟩ := s1
        have e' : u.work (i, i) = X := e
        rw [e']
        refine hreal _ _ ?_ h _ hX
        rw [ew]
        change (update_Z s.F s.F (signOf s.neg) x y (i, i)).im = 0
        unfold update_Z
        rw [Complex.im_sum]
        refine Finset.sum_eq_zero fun c _ => ?_
        unfold signOf
        split <;> simp [Complex.mul_im, Complex.mul_re] <;> ring
      · obtain ⟨zs, hz, s1⟩ := sb (i, i)
        have h0 := (U'.frame _ hp).1
        change u.hist (i, i) = s.hist (i, i) at h0
        have : zs = [] := List.append_cancel_left (as := s.hist (i, i)) (by rw [List.append_nil, ← hz, h0])
        subst this
        have e' : u.work (i, i) = s.work (i, i) := s1
        rw [e']; exact h)
    0 k (dvd_zero _) kpos le_rfl (Or.inr rfl) (dense_zero U) t out
  obtain ⟨⟨⟨chain, len, norms, gains⟩, real, zero⟩, depth⟩ := K
  have start : SumsStart (dense_zero U) := ⟨fun _ => dense_nn_zero, fun _ => dense_nn_zero, fun _ => dense_nn_zero⟩
  obtain ⟨stt, gain⟩ := gains start
  have zeroF := zero fun _ _ _ => rfl
  have T1 := (_Sweep.recurse.contract (dense_leaf sub absSame absRect quant k) (dense_upd sub cx true G0 neg0 k)
    (dense_seen true G0 neg0) true k k block good block_pos
    (fun x y _ lt _ le _ s u hu => dense_leaf.leaf_spec sub absSame absRect quant good good0 hsub hq G0 neg0 k x y
      lt le s u hu)
    (fun x y z s u hu _ _ _ => (dense_upd_facts sub cx true G0 neg0 k x y z s u hu).1)
    0 k (dvd_zero _) kpos le_rfl (Or.inr rfl) (dense_zero U) t out).2
  refine ⟨zeroF, fun i c hc => (TR.grid i c (Finset.mem_Ico.2 ⟨Nat.zero_le _, hc⟩)).1, ?_, ?_, ?_, stt.1, ?_,
    ⟨T1, depth⟩, fun i h => real i h⟩
  · intro a b da lt short le j
    have h := (TR.norms j a (Finset.mem_Ico.2 ⟨Nat.zero_le _, lt_of_lt_of_le lt le⟩)).1
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _) h
    intro c hc
    rw [Finset.mem_Ico] at hc
    refine Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨Nat.zero_le _, lt_of_lt_of_le hc.2 le⟩, ?_⟩
    have e : c / block = a / block := by
      obtain ⟨q, hq'⟩ := da
      have e1 : a / block = q := by rw [hq', Nat.mul_div_cancel_left _ block_pos]
      rw [e1]
      refine Nat.div_eq_of_lt_le ?_ ?_
      · rw [Nat.mul_comm, ← hq']; exact hc.1
      · rw [Nat.add_mul, one_mul, Nat.mul_comm, ← hq']; omega
    change blockEnd block k c = blockEnd block k a
    unfold blockEnd
    rw [e]
  · intro i j ji ik
    have mem : (i, j) ∈ places 0 k 0 k true := by
      rw [mem_places]; simp only [if_true]; omega
    obtain ⟨zs, he, l1, l2, z1, zsum⟩ := TR.total (i, j) mem
    obtain ⟨zs', he', sb⟩ := chain (i, j)
    have h1 : t.1.hist (i, j) = zs := by
      change t.1.hist (i, j) = [] ++ zs at he
      simpa using he
    have h2 : t.1.hist (i, j) = zs' := by
      change t.1.hist (i, j) = [] ++ zs' at he'
      simpa using he'
    obtain rfl : zs = zs' := h1.symm.trans h2
    refine ⟨zs, sb, l1, l2, z1, ?_⟩
    rw [zsum]
    change ∑ c ∈ Finset.Ico 0 (blockEnd block k j), t.1.F i c * signOf t.1.neg c * conj (t.1.F j c) = _
    refine Finset.sum_subset (Finset.Ico_subset_Ico le_rfl (min_le_left _ _)) fun c _ hc => ?_
    rw [Finset.mem_Ico, not_and, not_lt] at hc
    rw [zeroF j c (hc (Nat.zero_le _)), map_zero, mul_zero]
  · intro i ik
    obtain ⟨N, he, le⟩ := TR.squares i ik
    have h1 : (t.1.sq i).map (fun ν => ν.val * (2 : ℝ) ^ (-90 : ℤ)) = N := by
      change (t.1.sq i).map _ = [] ++ N at he
      simpa using he
    rw [← h1, List.map_map] at le
    refine ⟨le, ?_, norms i fun ν h => absurd h List.not_mem_nil⟩
    have := len i
    change (t.1.sq i).length ≤ 0 + (k - 0) at this
    omega
  · intro x xk f
    have S := TR.sumsD rfl x
    change (0 : ℝ) + ∑ p ∈ (places 0 k 0 k true).filter (fun p => p.1 = x ∨ p.2 = x),
      abs1 (lastOf (t.1.work p)).2 ≤ t.1.gD x at S
    rw [zero_add, rowcol_sum (fun p => abs1 (lastOf (t.1.work p)).2) (Nat.zero_le k) le_rfl] at S
    have m1 : x ∈ Finset.Ico 0 k := Finset.mem_Ico.2 ⟨Nat.zero_le _, xk⟩
    have m2 : x ∉ Finset.Ico k k := by simp
    simp only [if_pos m1, Finset.Ico_self, Finset.sum_empty, add_zero, Finset.notMem_empty, if_false] at S
    have G := (gain x).1
    change DenseGain float64Zero (t.1.rD x) (t.1.gD x - 0) at G
    have g := (G.2 f).2
    rw [val_float64Zero, zero_add, sub_zero] at g
    exact S.trans g

/-- Lines 1222-1272, run if `k < n`. The scales `e2` are a proposal (they are not negative, lines 1240-1241); `absRectP`,
`absSameP` are `abs_sums` on pairs. `residues_of` reports at line 1319 unless the rows of each piece of columns have
norm at most 1. -/
noncomputable def dense_rest {κ : Kind} (sub : ℂ → PairOf κ → Prog (PairOf κ)) (cx : Bool)
    (absSameP : ℕ → ℕ → (ℕ → ℕ → PairOf κ) → (ℕ → Float64Val) → Prog (ℕ → Float64Val))
    (absRectP : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → PairOf κ) → (ℕ → Float64Val) → (ℕ → Float64Val) →
      Prog ((ℕ → Float64Val) × (ℕ → Float64Val)))
    (absRect : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → NumOf κ) → (ℕ → Float64Val) → (ℕ → Float64Val) →
      Prog ((ℕ → Float64Val) × (ℕ → Float64Val)))
    (quant : ℕ → ℕ → ℕ → ℕ → Prog ((ℕ → ℕ → ℂ) × (ℕ → Float64Val)))
    (scale : (ℕ → ℤ) → ℕ → ℕ → (ℕ × ℕ → PairOf κ) → Prog (ℕ × ℕ → PairOf κ))
    (block nChan k n : ℕ) (s1 : DenseState κ) (rounds : ℕ) (U : ℕ × ℕ → PairOf κ) (r0a : ℕ → Float64Val) :
    Prog (DenseRest κ) := do
  let e2 ← Prog.any fun _ : ℕ → ℕ => True
  let e2' : ℕ → ℤ := fun i => if i < k then 0 else (e2 i : ℤ)
  let V ← scale e2' k n U
  let o ← absRectP k n 0 k (fun i j => V (i, j)) r0a r0a
  let r0 ← absSameP k n (fun i j => V (i, j)) (fun i => if i < k then o.2 i else o.1 i)
  let st ← (cutRange k n 32768).foldlM
    (fun st q => dense_rest_strip sub cx absRect quant s1.F s1.neg block k q.1 q.2 st) (dense_start s1 rounds V k)
  Prog.require (∀ q ∈ cutRange 0 k (schur_width block nChan k n), ∀ i < n, k ≤ i →
    ∑ c ∈ Finset.Ico q.1 q.2, ‖st.F i c‖ ^ 2 ≤ 1)
  let C ← _dense_schur sub st.F (signOf s1.neg) cx block nChan k n st.work
  pure { e2 := e2', V := V, r0 := r0, st := { st with work := C.1, T := max st.T C.2 } }

private lemma dense_final_rest {κ : Kind} (sub : ℂ → PairOf κ → Prog (PairOf κ)) (cx : Bool)
    (absSameP : ℕ → ℕ → (ℕ → ℕ → PairOf κ) → (ℕ → Float64Val) → Prog (ℕ → Float64Val))
    (absRectP : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → PairOf κ) → (ℕ → Float64Val) → (ℕ → Float64Val) →
      Prog ((ℕ → Float64Val) × (ℕ → Float64Val)))
    (absRect : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → NumOf κ) → (ℕ → Float64Val) → (ℕ → Float64Val) →
      Prog ((ℕ → Float64Val) × (ℕ → Float64Val)))
    (quant : ℕ → ℕ → ℕ → ℕ → Prog ((ℕ → ℕ → ℂ) × (ℕ → Float64Val)))
    (scale : (ℕ → ℤ) → ℕ → ℕ → (ℕ × ℕ → PairOf κ) → Prog (ℕ × ℕ → PairOf κ)) (good : ℂ → Prop) (good0 : good 0)
    (hsub : OneSub sub) (hreal : OneSubReal sub) (hq : Quantised good quant)
    (hsameP : AbsSame pairSize PairOf.IsFin absSameP) (hrectP : AbsRect pairSize PairOf.IsFin absRectP)
    (habr : AbsRect NumOf.size NumOf.IsFin absRect) (hscale : Scales scale)
    (block nChan k n : ℕ) (block_pos : 0 < block) (kpos : 0 < k) (kn : k ≤ n) (s1 : DenseState κ) (rounds : ℕ)
    (U : ℕ × ℕ → PairOf κ) (first : DenseFirst sub good block k U s1 rounds) (r0a : ℕ → Float64Val)
    (nn0 : ∀ i, NonNegOrInf (r0a i)) (zero0 : ∀ i, k ≤ i → r0a i = float64Zero)
    (sum0 : ∀ i < k, (r0a i).IsFin → (∀ j < k, (U (max i j, min i j)).IsFin) ∧
      ∑ j ∈ Finset.Ico 0 k, pairSize (U (max i j, min i j)) ≤ (r0a i).val)
    (R : DenseRest κ)
    (out : R ∈ dense_rest sub cx absSameP absRectP absRect quant scale block nChan k n s1 rounds U r0a) :
    DenseFinal sub good k n s1 rounds U R := by
  unfold dense_rest at out
  dsimp only at out
  simp only [Prog.mem_bind, Prog.mem_pure, Prog.mem_require] at out
  obtain ⟨e2, -, V, hV, o, ho, r0, hr0, st, hst, _, rows, C, hC, eR⟩ := out
  subst eR
  set e2' : ℕ → ℤ := fun i => if i < k then 0 else (e2 i : ℤ) with he2
  obtain ⟨small, keep, keep0, scaled⟩ := hscale _ _ _ _ V hV
  have inv := dense_strips_inv sub cx absRect quant good good0 hsub hq habr block k n block_pos kpos kn s1 rounds V
    first.zeroF first.gridF first.blockF _ st (dense_inv_start sub good block k U s1 rounds first V) hst
  obtain ⟨c1, -, schur, same⟩ := _dense_schur.contract sub st.F (signOf s1.neg) cx block nChan k n C.2 st.work C.1
    kpos block_pos (norm_signOf _) rows hC
  have Ck : C.2 ≤ k := by
    have w : 1 ≤ schur_width block nChan k n := le_trans block_pos (le_max_left _ _)
    rw [c1]
    unfold cutRange ceilDiv
    rw [List.length_map, List.length_range, Nat.sub_zero]
    refine Nat.div_le_of_le_mul ?_
    have := Nat.le_mul_of_pos_left (k - 1) w
    have e : schur_width block nChan k n * k =
        schur_width block nChan k n * (k - 1) + schur_width block nChan k n := by
      rw [← Nat.mul_succ]; congr 1; omega
    omega
  have e2P : ∀ i < k, e2' i = 0 := fun i h => if_pos h
  have e2nn : ∀ i, 0 ≤ e2' i := fun i => by
    rw [he2]
    dsimp only
    split
    · exact le_rfl
    · exact Int.natCast_nonneg _
  have mem : ∀ i j, (i, j) ∈ places k n 0 n true ↔ i < n ∧ k ≤ j ∧ j < n ∧ j ≤ i := fun i j => by
    rw [mem_places]; simp only [if_true, and_assoc]
  have VU : ∀ p, ¬ (k ≤ p.1 ∧ p.1 < n) → V p = U p := keep
  have stWj : ∀ i j, k ≤ i → k ≤ j → st.work (i, j) = V (i, j) := fun i j ki kj => by
    rw [inv.work (i, j) (by simp only; omega)]
    exact if_neg (show ¬ i < k by omega)
  have stWP : ∀ i j, i < k → st.work (i, j) = s1.work (i, j) := fun i j ik => by
    rw [inv.work (i, j) (by simp only; omega)]
    exact if_pos ik
  have CstP : ∀ i j, (j < k ∨ i < j) → C.1 (i, j) = st.work (i, j) := fun i j h => by
    refine same _ fun q => ?_
    rw [mem] at q
    omega
  have CP : ∀ i j, i < k → C.1 (i, j) = s1.work (i, j) := fun i j ik => by
    rw [CstP i j (by omega), stWP i j ik]
  refine
    { e2P := e2P
      e2small := fun i h => ⟨e2nn i, ?_⟩
      keepV := VU
      aboveV := fun i j ij z => keep0 (i, j) ij z
      scaled := fun i j ki h ji => scaled i j ki h ji
      r0 := fun i h => ?_
      chain := fun i j ji h ki => ?_
      real := fun i ki h z => ?_
      above := fun i j ki ij => ?_
      old := fun i ik => ⟨fun j => ⟨?_, CP i j ik⟩, ?_⟩
      rows := fun i ki h => inv.rows i ki h
      rnn := inv.rnn
      rR := fun i ki h f => ?_
      rP := fun i ik f => ?_
      T := ⟨inv.T.1.trans (le_max_left _ _), max_le inv.T.2 Ck⟩ }
  · rcases Nat.lt_or_ge i k with c | c
    · change |2 * e2' i| ≤ 900
      rw [e2P i c]; norm_num
    · exact small i c h
  · obtain ⟨on1, on2, ok1, ok2, og1, og2⟩ := hrectP k n 0 k _ r0a r0a nn0 nn0 o ho
    have nnb : ∀ i, NonNegOrInf (if i < k then o.2 i else o.1 i) := fun i => by
      split
      · exact on2 i
      · exact on1 i
    obtain ⟨sn, sk, sg⟩ := hsameP k n _ _ nnb r0 hr0
    refine ⟨sn i, fun f => ?_⟩
    change (r0 i).IsFin at f
    change (∀ j < n, (V (max i j, min i j)).IsFin) ∧
      ∑ j ∈ Finset.Ico 0 n, pairSize (V (max i j, min i j)) ≤ (r0 i).val
    have low : ∀ a b, a < k → b < k → V (max a b, min a b) = U (max a b, min a b) := fun a b ha hb =>
      VU _ (by simp only; omega)
    rw [← Finset.sum_Ico_consecutive _ (Nat.zero_le k) kn]
    rcases Nat.lt_or_ge i k with c | c
    · have e1 := sk i (by rw [Finset.mem_Ico]; omega)
      rw [e1, if_pos c] at f ⊢
      obtain ⟨f0, fins, le⟩ := og2 i (Finset.mem_Ico.2 ⟨Nat.zero_le _, c⟩) f
      obtain ⟨u1, u2⟩ := sum0 i c f0
      have eq : ∀ j ∈ Finset.Ico k n, V (max i j, min i j) = V (j, i) := fun j hj => by
        have := (Finset.mem_Ico.1 hj).1
        rw [max_eq_right (by omega), min_eq_left (by omega)]
      refine ⟨fun j hj => ?_, ?_⟩
      · rcases Nat.lt_or_ge j k with d | d
        · rw [low i j c d]; exact u1 j d
        · rw [eq j (Finset.mem_Ico.2 ⟨d, hj⟩)]; exact fins j (Finset.mem_Ico.2 ⟨d, hj⟩)
      · have a1 : ∑ j ∈ Finset.Ico 0 k, pairSize (V (max i j, min i j)) =
            ∑ j ∈ Finset.Ico 0 k, pairSize (U (max i j, min i j)) :=
          Finset.sum_congr rfl fun j hj => by rw [low i j c (Finset.mem_Ico.1 hj).2]
        have a2 : ∑ j ∈ Finset.Ico k n, pairSize (V (max i j, min i j)) = ∑ j ∈ Finset.Ico k n, pairSize (V (j, i)) :=
          Finset.sum_congr rfl fun j hj => by rw [eq j hj]
        rw [a1, a2]
        linarith
    · have im : i ∈ Finset.Ico k n := Finset.mem_Ico.2 ⟨c, h⟩
      obtain ⟨f0, fins, le⟩ := sg i im f
      rw [if_neg (by omega)] at f0 le
      obtain ⟨-, fins1, le1⟩ := og1 i im f0
      rw [zero0 i c, val_float64Zero, zero_add] at le1
      have eq : ∀ j ∈ Finset.Ico 0 k, V (max i j, min i j) = V (i, j) := fun j hj => by
        have := (Finset.mem_Ico.1 hj).2
        rw [max_eq_left (by omega), min_eq_right (by omega)]
      refine ⟨fun j hj => ?_, ?_⟩
      · rcases Nat.lt_or_ge j k with d | d
        · rw [eq j (Finset.mem_Ico.2 ⟨Nat.zero_le _, d⟩)]; exact fins1 j (Finset.mem_Ico.2 ⟨Nat.zero_le _, d⟩)
        · exact fins j (Finset.mem_Ico.2 ⟨d, hj⟩)
      · have a1 : ∑ j ∈ Finset.Ico 0 k, pairSize (V (max i j, min i j)) = ∑ j ∈ Finset.Ico 0 k, pairSize (V (i, j)) :=
          Finset.sum_congr rfl fun j hj => by rw [eq j hj]
        rw [a1]
        linarith
  · change ∃ zs, Subtracted sub zs (V (i, j)) (C.1 (i, j)) ∧ 1 ≤ zs.length ∧ zs.length ≤ max st.T C.2 ∧
      (∀ z ∈ zs, ‖z‖ ≤ 1) ∧
      zs.sum = ∑ c ∈ Finset.Ico 0 k, st.F i c * signOf s1.neg c * conj (st.F j c)
    rcases Nat.lt_or_ge j k with c | c
    · obtain ⟨zs, sb, l1, l2, z1, zsum⟩ := inv.chain i j ki h c
      rw [CstP i j (Or.inl c)]
      exact ⟨zs, sb, l1, l2.trans (le_max_left _ _), z1, zsum⟩
    · have m : (i, j) ∈ places k n 0 n true := (mem i j).2 ⟨h, c, by omega, ji⟩
      obtain ⟨zs, sb, len, z1, zsum⟩ := schur _ m
      rw [stWj i j ki c] at sb
      have pos : 1 ≤ C.2 := by
        have := (_dense_schur.contract sub st.F (signOf s1.neg) cx block nChan k n C.2 st.work C.1
          kpos block_pos (norm_signOf _) rows hC).2.1
        exact this
      exact ⟨zs, sb, len ▸ pos, len ▸ le_max_right _ _, z1, zsum⟩
  · change ImZero (C.1 (i, i))
    refine dense_schur_real sub hreal st.F s1.neg cx block nChan k n C.2 st.work C.1 hC i ?_
    rw [stWj i i ki ki]; exact z
  · change C.1 (i, j) = V (i, j)
    rw [CstP i j (Or.inr ij), stWj i j ki (by omega)]
  · change st.F i j = s1.F i j
    rw [(inv.old i (by omega)).1 j]
    exact if_pos ik
  · change st.sq i = s1.sq i
    rw [(inv.old i (by omega)).2.1]
    exact if_pos ik
  · change ∑ j ∈ Finset.Ico 0 k, abs1 (lastOf (C.1 (i, j))).2 ≤ (st.r i).val
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j hj => ?_)) (inv.rR i ki h f)
    rw [CstP i j (Or.inl (Finset.mem_Ico.1 hj).2)]
  · obtain ⟨fd, le⟩ := inv.rP i ik f
    refine ⟨fd, le_trans (le_of_eq ?_) le⟩
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    change abs1 (lastOf (C.1 (j, i))).2 = _
    rw [CstP j i (Or.inl ik)]

/-- `eliminate_front_dense` (lines 1178-1301) with `assembly_term = (a, N)`, `bits = 90`, `n_add = 0` and
`restore_units` off. `V0` is the pair, by places `(row, column)`. Proposals: the exponents `e1` (lines 1196-1201), `e2`
(in `dense_rest`), the factor and the signs (in `quant` and `diagonal`). The vector test (lines 1211-1297 with
`matvec_check`) is left out: it can only stop the call. `scale` is `scale_pow2` with no report, `shift` is
`add_to_diagonal` with the sign `-1`. The two sums of line 1281 are sums of torch. `require` is a report or a raise. -/
noncomputable def eliminate_front_dense (M : ArithModel) {κ : Kind} (cx : Bool)
    (sub : ℂ → PairOf κ → Prog (PairOf κ))
    (absSameP : ℕ → ℕ → (ℕ → ℕ → PairOf κ) → (ℕ → Float64Val) → Prog (ℕ → Float64Val))
    (absRectP : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → PairOf κ) → (ℕ → Float64Val) → (ℕ → Float64Val) →
      Prog ((ℕ → Float64Val) × (ℕ → Float64Val)))
    (absSame : ℕ → ℕ → (ℕ → ℕ → NumOf κ) → (ℕ → Float64Val) → Prog (ℕ → Float64Val))
    (absRect : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → NumOf κ) → (ℕ → Float64Val) → (ℕ → Float64Val) →
      Prog ((ℕ → Float64Val) × (ℕ → Float64Val)))
    (quant : ℕ → ℕ → ℕ → ℕ → Prog ((ℕ → ℕ → ℂ) × (ℕ → Float64Val)))
    (scale : (ℕ → ℤ) → ℕ → ℕ → (ℕ × ℕ → PairOf κ) → Prog (ℕ × ℕ → PairOf κ))
    (shift : ℕ → ℕ → (ℕ → Float64Val) → (ℕ × ℕ → PairOf κ) → Prog (ℕ × ℕ → PairOf κ))
    (block nChan k n : ℕ) (δ : Float64Val) (a : ℕ → Float64Val) (N : ℕ) (V0 : ℕ × ℕ → PairOf κ) :
    Prog (DenseOut κ) := do
  let e1 ← Prog.any fun _ : ℕ → ℤ => True
  let V1 ← scale e1 0 n V0                                                                    -- 1202
  let U ← shift 0 k (fun _ => δ) V1                                                           -- 1209
  let r0a ← absSameP 0 k (fun i j => U (i, j)) (fun _ => float64Zero)                         -- 1210
  let s1 ← _Sweep.recurse (dense_leaf sub absSame absRect quant k)
    (dense_upd sub cx true (fun _ _ => 0) (fun _ => false) k) block 0 k (dense_zero U)        -- 1220
  let R ← (if k < n then
      dense_rest sub cx absSameP absRectP absRect quant scale block nChan k n s1.1 s1.2 U r0a
    else pure { e2 := fun _ => 0, V := U, r0 := r0a, st := dense_start s1.1 s1.2 U k } : Prog (DenseRest κ))
  Prog.require (∀ i < n, Float64Val.le                                                         -- 1274
    (M.mul_rn ((R.st.sq i).foldl (fun q ν => M.add_rn q (M.mul_rn ν ν)) float64Zero) SUM_FACTOR) (lit M (4 ^ 90)))
  let e : ℕ → ℤ := fun i => e1 i + R.e2 i
  let w : ℕ → Float64Val := fun i => exact_pow2 (-(e i))                                       -- 1279
  let S1 ← Prog.any fun r => NSOrbit.OutsideFactsV3.IsSumTreeResult M (fun j : Fin n => w j) r
  let S2 ← Prog.any fun r => NSOrbit.OutsideFactsV3.IsSumTreeResult M (fun j : Fin n => M.mul_rn (a j) (w j)) r
  let sur : ℕ → Float64Val := fun i => dense_loss M R.st.T n N (R.st.r i) (R.r0 i) (a i) (w i) S1 S2
  Prog.require ((∀ i < k, Float64Val.lt (sur i) δ) ∧ ∀ i < n, (sur i).IsFin)                  -- 1292
  let C ← shift k n sur R.st.work                                                             -- 1297
  pure { F := R.st.F, neg := s1.1.neg, e := e, sur := sur, pair := C }

/-- **`eliminate_front_dense`** (lines 1178-1301; page), for the returned call. The order is `n = k + m`; `R` are the
rows from `k` on. With `e` = `expo`, `sur` = the losses, `F` the factor:
2. every loss is finite, and below `δ` on the pivots.
3. Each row of `F` (columns `0 … k-1`) consists of grid numbers and has norm at most 1. On and below the diagonal of
   `R × R` the pair has `|l| ≤ u |h|` if its words are finite, and its diagonal keeps imaginary words 0. An entry above the
   diagonal of `R × R` that came in as 0 is still 0.
1. For every Hermitian `Mx` with `|Mx_ij - (h+l)_ij|_1 ≤ 2^-104 N (a_i + a_j)` (`i ≥ j`): if all words of the lower
   triangle of `C'` = the pair on `R × R` are finite, then
   `x* Mx x + Σ_c |f_c* x|^2 ≥ Σ_{i ∈ P} 4^{e_i} (δ - sur_i) |x_i|^2 + y* C' y`, `y_i = 2^{e_i} x_i`,
   where `f_c = D^-1 F_c` for the columns of sign `-1` and `0` for the others (`Cells.ElimIneq`).
Assumed: the contracts of what is called (`OneSub`, `OneSubReal`: `crt_tile`; `Quantised`: `to_integers` with
`residues_of`; `AbsSame`, `AbsRect`: `abs_sums`; `Scales`: `scale_pow2`; `Shifts`: `add_to_diagonal`); `0 < k ≤ 65536`
(test of line 1189); `n < 2^22` and `N < 2^53` (page, Why, step 4); `a_i ≥ 0`; `δ` a number; the diagonal of the pair
is real (test of lines 1191-1193). -/
theorem eliminate_front_dense.contract (M : ArithModel) {κ : Kind} (cx : Bool)
    (sub : ℂ → PairOf κ → Prog (PairOf κ))
    (absSameP : ℕ → ℕ → (ℕ → ℕ → PairOf κ) → (ℕ → Float64Val) → Prog (ℕ → Float64Val))
    (absRectP : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → PairOf κ) → (ℕ → Float64Val) → (ℕ → Float64Val) →
      Prog ((ℕ → Float64Val) × (ℕ → Float64Val)))
    (absSame : ℕ → ℕ → (ℕ → ℕ → NumOf κ) → (ℕ → Float64Val) → Prog (ℕ → Float64Val))
    (absRect : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → NumOf κ) → (ℕ → Float64Val) → (ℕ → Float64Val) →
      Prog ((ℕ → Float64Val) × (ℕ → Float64Val)))
    (quant : ℕ → ℕ → ℕ → ℕ → Prog ((ℕ → ℕ → ℂ) × (ℕ → Float64Val)))
    (scale : (ℕ → ℤ) → ℕ → ℕ → (ℕ × ℕ → PairOf κ) → Prog (ℕ × ℕ → PairOf κ))
    (shift : ℕ → ℕ → (ℕ → Float64Val) → (ℕ × ℕ → PairOf κ) → Prog (ℕ × ℕ → PairOf κ))
    (good : ℂ → Prop) (good0 : good 0) (hsub : OneSub sub) (hreal : OneSubReal sub) (hq : Quantised good quant)
    (hsameP : AbsSame pairSize PairOf.IsFin absSameP) (hrectP : AbsRect pairSize PairOf.IsFin absRectP)
    (habs : AbsSame NumOf.size NumOf.IsFin absSame) (habr : AbsRect NumOf.size NumOf.IsFin absRect)
    (hscale : Scales scale) (hshift : Shifts shift)
    (block nChan k m : ℕ) (block_pos : 0 < block) (kpos : 0 < k) (k16 : k ≤ 65536) (n22 : k + m < 2 ^ 22)
    (δ : Float64Val) (δfin : δ.IsFin) (a : ℕ → Float64Val) (ha : ∀ i, NonNegOrInf (a i)) (N : ℕ) (N53 : N < 2 ^ 53)
    (V0 : ℕ × ℕ → PairOf κ) (diag : ∀ i < k + m, ImZero (V0 (i, i))) (O : DenseOut κ)
    (out : O ∈ eliminate_front_dense M cx sub absSameP absRectP absSame absRect quant scale shift block nChan k (k + m)
      δ a N V0) :
    ((∀ i < k + m, (O.sur i).IsFin) ∧ ∀ i < k, (O.sur i).val < δ.val) ∧
    (∀ i < k + m, (∀ c < k, good (O.F i c)) ∧ ∑ c ∈ Finset.Ico 0 k, ‖O.F i c‖ ^ 2 ≤ 1) ∧
    (∀ i j, k ≤ j → j ≤ i → i < k + m → ((O.pair (i, j)).IsFin → (O.pair (i, j)).Low u)) ∧
    (∀ i, k ≤ i → i < k + m → ImZero (O.pair (i, i))) ∧
    (∀ i j, k ≤ i → i < j → ZeroPair (V0 (i, j)) → O.pair (i, j) = V0 (i, j)) ∧
    ∀ Mx : Matrix (Fin (k + m)) (Fin (k + m)) ℂ, Mx.IsHermitian →
      (∀ i j : Fin (k + m), j.val ≤ i.val → abs1 (Mx i j - (V0 (i.val, j.val)).val) ≤
        (2 : ℝ) ^ (-104 : ℤ) * N * ((a i.val).val + (a j.val).val)) →
      (∀ i j, k ≤ j → j ≤ i → i < k + m → (O.pair (i, j)).IsFin) →
      ElimIneq Mx (fun (c : Fin k) (i : Fin (k + m)) => if O.neg c then O.F i c * (2 : ℂ) ^ (O.e i) else 0)
        (fun p => (δ.val - (O.sur p).val) * (4 : ℝ) ^ (O.e p)) (Fin.natAdd k)
        (Matrix.diagonal (fun j : Fin m => (2 : ℂ) ^ (O.e (k + j))) *
          herm (Matrix.of fun i j : Fin m => (O.pair (k + i, k + j)).val) *
          Matrix.diagonal (fun j : Fin m => (2 : ℂ) ^ (O.e (k + j)))) := by
  unfold eliminate_front_dense at out
  dsimp only at out
  simp only [Prog.mem_bind, Prog.mem_pure, Prog.mem_require, Prog.mem_any] at out
  obtain ⟨e1, -, V1, hV1, U, hU, r0a, hr0a, s1, hs1, R, hR, _, qtest, S1, hS1, S2, hS2, _, ⟨below, finite⟩, C, hC,
    eO⟩ := out
  subst eO
  dsimp only
  set n := k + m with hn
  set e : ℕ → ℤ := fun i => e1 i + R.e2 i with he
  set w : ℕ → Float64Val := fun i => exact_pow2 (-(e i)) with hw
  set sur : ℕ → Float64Val := fun i => dense_loss M R.st.T n N (R.st.r i) (R.r0 i) (a i) (w i) S1 S2 with hsur
  have kn : k ≤ n := by omega
  -- the scaling, the shift and the first pass
  obtain ⟨small1, keep1, above1, scaled1⟩ := hscale _ _ _ _ V1 hV1
  obtain ⟨keepU, shiftU⟩ := hshift _ _ _ _ U hU
  have first := dense_first sub cx absSame absRect quant good good0 hsub hreal hq habs habr block k block_pos kpos U s1
    hs1
  have z0 : ∀ i : ℕ, NonNegOrInf ((fun _ : ℕ => float64Zero) i) := fun _ => dense_nn_zero
  obtain ⟨nn0, keep0, sums0⟩ := hsameP 0 k _ _ z0 r0a hr0a
  have zero0 : ∀ i, k ≤ i → r0a i = float64Zero := fun i h => keep0 i (by rw [Finset.mem_Ico]; omega)
  have sum0 : ∀ i < k, (r0a i).IsFin → (∀ j < k, (U (max i j, min i j)).IsFin) ∧
      ∑ j ∈ Finset.Ico 0 k, pairSize (U (max i j, min i j)) ≤ (r0a i).val := by
    intro i ik f
    obtain ⟨-, fins, le⟩ := sums0 i (Finset.mem_Ico.2 ⟨Nat.zero_le _, ik⟩) f
    rw [val_float64Zero, zero_add] at le
    exact ⟨fun j hj => fins j (Finset.mem_Ico.2 ⟨Nat.zero_le _, hj⟩), le⟩
  have fin2 : DenseFinal sub good k n s1.1 s1.2 U R := by
    by_cases c : k < n
    · rw [if_pos c] at hR
      exact dense_final_rest sub cx absSameP absRectP absRect quant scale good good0 hsub hreal hq hsameP hrectP habr
        hscale block nChan k n block_pos kpos kn s1.1 s1.2 U first r0a nn0 zero0 sum0 R hR
    · rw [if_neg c] at hR
      have e := Prog.mem_pure.1 hR
      have nk : n = k := by omega
      rw [e, nk]
      exact dense_final_none sub good block k s1.1 s1.2 U first r0a nn0 sum0
  set T := R.st.T with hT
  have T1 : 1 ≤ T := first.T.1.trans fin2.T.1
  have Tk : T ≤ k := fin2.T.2
  have T16 : T ≤ 65536 := Tk.trans k16
  -- the exponents
  have e1small : ∀ i < n, |2 * e1 i| ≤ 900 := fun i h => small1 i (Nat.zero_le _) h
  have erange : ∀ i < n, -450 ≤ e i ∧ e i ≤ 900 := by
    intro i h
    have h1 := abs_le.1 (e1small i h)
    have h2 := abs_le.1 (fin2.e2small i h).2
    have h3 := (fin2.e2small i h).1
    simp only [he]
    omega
  have wval : ∀ i < n, (w i).IsFin ∧ (w i).val = 2 ^ (-(e i)) := by
    intro i h
    have := erange i h
    exact (arith.residue_product.exact_pow2.contract (-(e i))).1 (by omega) (by omega)
  have wnn : ∀ j : Fin n, NonNegOrInf (w j) := fun j =>
    nonNegOrInf_of_fin (wval j j.isLt).1 (by rw [(wval j j.isLt).2]; positivity)
  -- the factor
  have Fold : ∀ i < k, ∀ j, R.st.F i j = s1.1.F i j := fun i h j => ((fin2.old i h).1 j).1
  have Frows : ∀ i < n, (∀ c < k, good (R.st.F i c)) ∧ ∑ c ∈ Finset.Ico 0 k, ‖R.st.F i c‖ ^ 2 ≤ 1 := by
    intro i h
    have facts : (∀ c < k, good (R.st.F i c)) ∧ ∑ c ∈ Finset.Ico 0 k, ‖R.st.F i c‖ ^ 2 ≤
        ((R.st.sq i).map fun ν => (ν.val * (2 : ℝ) ^ (-90 : ℤ)) ^ 2).sum ∧ (R.st.sq i).length ≤ k ∧
        ∀ ν ∈ R.st.sq i, NonNegOrInf ν := by
      rcases Nat.lt_or_ge i k with c | c
      · obtain ⟨le, len, vn⟩ := first.rows i c
        rw [(fin2.old i c).2]
        refine ⟨fun x hx => by rw [Fold i c x]; exact first.gridF i x hx, ?_, len, vn⟩
        rw [Finset.sum_congr rfl fun x _ => by rw [Fold i c x]]
        exact le
      · obtain ⟨g, le, len, vn⟩ := fin2.rows i c h
        exact ⟨fun x hx => g x (Finset.mem_Ico.2 ⟨Nat.zero_le _, hx⟩), le, len, vn⟩
    obtain ⟨g, le, len, vn⟩ := facts
    exact ⟨g, le.trans (dense_row_norm M _ (len.trans (le_trans k16 (by norm_num))) vn (qtest i h))⟩
  -- the pair after the last shift
  obtain ⟨keepC, shiftC⟩ := hshift _ _ _ _ C hC
  have Coff : ∀ i j, i ≠ j → C (i, j) = R.st.work (i, j) := fun i j h => keepC _ fun c => h c.1
  have workLow : ∀ i j, k ≤ j → j < i → i < n → (R.st.work (i, j)).Low u := by
    intro i j kj ji h
    obtain ⟨zs, sb, l1, -, z1, -⟩ := fin2.chain i j ji.le h (by omega)
    exact dense_low sub hsub zs _ _ z1 sb (by intro c; rw [c] at l1; simp at l1)
  have diagV : ∀ i, k ≤ i → i < n → ImZero (R.st.work (i, i)) := by
    intro i ki h
    have a1 : ImZero (V1 (i, i)) := (scaled1 i i (Nat.zero_le _) h le_rfl).1 (diag i h)
    have a2 : U (i, i) = V1 (i, i) := keepU _ (by simp only; omega)
    exact fin2.real i ki h ((fin2.scaled i i ki h le_rfl).1 (a2 ▸ a1))
  refine ⟨⟨finite, fun i ik => ?_⟩, Frows, fun i j kj ji h f => ?_, fun i ki h => ?_, fun i j ki ij => ?_,
    fun Mx hM close Cfin => ?_⟩
  · have h1 : (sur i).lt δ := below i ik
    have h2 : (sur i).IsFin := finite i (by omega)
    change (sur i).val < δ.val
    cases hs : sur i with
    | finite x hx =>
      cases hd : δ with
      | finite y hy =>
        rw [hs, hd] at h1
        exact h1
      | posInf => rw [hd] at δfin; exact absurd δfin (by simp [Float64Val.IsFin])
      | negInf => rw [hd] at δfin; exact absurd δfin (by simp [Float64Val.IsFin])
      | nan => rw [hd] at δfin; exact absurd δfin (by simp [Float64Val.IsFin])
    | posInf => rw [hs] at h2; exact absurd h2 (by simp [Float64Val.IsFin])
    | negInf => rw [hs] at h2; exact absurd h2 (by simp [Float64Val.IsFin])
    | nan => rw [hs] at h2; exact absurd h2 (by simp [Float64Val.IsFin])
  · rcases Nat.lt_or_ge j i with c | c
    · rw [Coff i j (by omega)]
      exact workLow i j kj c h
    · obtain rfl : i = j := by omega
      exact (((shiftC i kj h).2 f).2.2 (diagV i kj h))
  · exact (shiftC i ki h).1 (diagV i ki h)
  · intro z
    have e1' : V1 (i, j) = V0 (i, j) := above1 (i, j) ij z
    have e2' : U (i, j) = V0 (i, j) := (keepU (i, j) (by simp only; omega)).trans e1'
    rw [Coff i j (by omega), fin2.above i j ki ij, fin2.aboveV i j ij (e2' ▸ z), e2']
  -- the inequality
  have surfin : ∀ i < n, (sur i).IsFin := finite
  have Sfacts1 := sum_lower M hS1 wnn
  have terms : ∀ j : Fin n, NonNegOrInf (M.mul_rn (a j) (w j)) := fun j => Common.nonNegOrInf_mul_rn M (ha _) (wnn j)
  have Sfacts2 := sum_lower M hS2 terms
  set D : ℕ → ℝ := fun i => 2 ^ (-(e i)) with hD
  have D0 : ∀ i, 0 < D i := fun i => zpow_pos two_pos _
  have a0 : ∀ i, 0 ≤ (a i).val := fun i => by
    by_cases f : (a i).IsFin
    · exact (ha i).2 f
    · cases h : a i with
      | finite x hx => rw [h] at f; exact absurd trivial f
      | posInf => exact le_refl _
      | negInf => exact le_refl _
      | nan => exact le_refl _
  set SD := ∑ j ∈ Finset.range n, D j with hSD
  set SA := ∑ j ∈ Finset.range n, (a j).val * D j with hSA
  have SD0 : 0 ≤ SD := Finset.sum_nonneg fun j _ => (D0 j).le
  have SA0 : 0 ≤ SA := Finset.sum_nonneg fun j _ => mul_nonneg (a0 j) (D0 j).le
  have s1low : S1.IsFin → (1 - u) ^ (n - 1) * SD ≤ S1.val := by
    intro f
    have h := (Sfacts1.2 f).2
    have e' : ∑ j : Fin n, (w j).val = SD := by
      rw [hSD, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun j _ => (wval j j.isLt).2
    rwa [e'] at h
  have s2low : S2.IsFin → (1 - u) ^ n * SA - n * (etaMin / 2) ≤ S2.val := by
    intro f
    obtain ⟨fins, h⟩ := Sfacts2.2 f
    obtain ⟨hh, hhh⟩ : ∃ x : ℝ, x = etaMin / 2 := ⟨_, rfl⟩
    rw [← hhh]
    have hh0 : 0 ≤ hh := by rw [hhh]; unfold etaMin; positivity
    have each : ∀ j : Fin n, (1 - u) * ((a j).val * D j) - hh ≤ (M.mul_rn (a j) (w j)).val := by
      intro j
      obtain ⟨fa, fw⟩ := mul_rn_isFin_args M (fins j)
      rw [mul_rn_val M (fins j), (wval j j.isLt).2, hhh]
      exact rn_ge M (mul_nonneg (a0 j) (D0 j).le)
    have h2 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => each j
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h2
    have e' : ∑ j : Fin n, (a j).val * D j = SA := by
      rw [hSA, ← Fin.sum_univ_eq_sum_range (fun j => (a j).val * D j)]
    rw [e'] at h2
    have um : (0 : ℝ) ≤ (1 - u) ^ (n - 1) := one_sub_u_pow_nonneg _
    have h3 := (mul_le_mul_of_nonneg_left h2 um).trans h
    have p : (1 - u) ^ n = (1 - u) ^ (n - 1) * (1 - u) := by
      rw [← pow_succ]; congr 1; omega
    have p1 : (1 - u) ^ (n - 1) ≤ 1 := pow_le_one₀ one_sub_u_nonneg (by linarith [u_nonneg])
    have p2 := mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg n) hh0) p1
    rw [p]
    have e2' : (1 - u) ^ (n - 1) * ((1 - u) * SA - n * hh) =
        (1 - u) ^ (n - 1) * (1 - u) * SA - (1 - u) ^ (n - 1) * (n * hh) := by ring
    linarith
  have loss : ∀ i < n, (R.st.r i).IsFin ∧ (R.r0 i).IsFin ∧ (a i).IsFin ∧
      (1 + u) * (R.st.r i).val + 3 * u ^ 2 * T * ((R.r0 i).val + (T + 1) * n) +
        (2 : ℝ) ^ (-104 : ℤ) * N * D i * ((a i).val * SD + SA) ≤ (sur i).val + (2 : ℝ) ^ (-600 : ℤ) := by
    intro i h
    have := erange i h
    exact dense_loss_ge M T n N _ _ _ _ S1 S2 (e i) SD SA T1 T16 (by omega) n22 N53 this.1 this.2 rfl (fin2.rnn i)
      (fin2.r0 i h).1 (ha i) Sfacts1.1 Sfacts2.1 SD0 SA0 s1low s2low (surfin i h)
  -- the last high words
  set L : ℕ → ℕ → ℝ := fun i j => if j < k then abs1 (lastOf (R.st.work (i, j))).2 else 0 with hL
  have L0 : ∀ i j, 0 ≤ L i j := fun i j => by
    simp only [hL]; split
    · exact abs1_nonneg _
    · exact le_rfl
  have rsum : ∀ i < n, ∑ j ∈ Finset.Ico 0 n, L (max i j) (min i j) ≤ (R.st.r i).val := by
    intro i h
    have f := (loss i h).1
    rw [← Finset.sum_Ico_consecutive _ (Nat.zero_le k) kn]
    rcases Nat.lt_or_ge i k with c | c
    · obtain ⟨fd, le⟩ := fin2.rP i c f
      have a1 : ∑ j ∈ Finset.Ico 0 k, L (max i j) (min i j) =
          ∑ j ∈ Finset.Ico 0 k, abs1 (lastOf (s1.1.work (max i j, min i j))).2 := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have jk := (Finset.mem_Ico.1 hj).2
        have m1 : max i j < k := max_lt c jk
        have m2 : min i j < k := lt_of_le_of_lt (min_le_left _ _) c
        simp only [hL, if_pos m2]
        rw [((fin2.old _ m1).1 _).2]
      have a2 : ∑ j ∈ Finset.Ico k n, L (max i j) (min i j) =
          ∑ j ∈ Finset.Ico k n, abs1 (lastOf (R.st.work (j, i))).2 := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have := (Finset.mem_Ico.1 hj).1
        rw [max_eq_right (by omega), min_eq_left (by omega)]
        simp only [hL, if_pos c]
      rw [a1, a2]
      have := first.r i c fd
      linarith
    · have a1 : ∑ j ∈ Finset.Ico 0 k, L (max i j) (min i j) =
          ∑ j ∈ Finset.Ico 0 k, abs1 (lastOf (R.st.work (i, j))).2 := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have jk := (Finset.mem_Ico.1 hj).2
        rw [max_eq_left (by omega), min_eq_right (by omega)]
        simp only [hL, if_pos jk]
      have a2 : ∑ j ∈ Finset.Ico k n, L (max i j) (min i j) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have := (Finset.mem_Ico.1 hj).1
        simp only [hL]
        rw [if_neg (by omega)]
      rw [a1, a2, add_zero]
      exact fin2.rR i c h f
  -- the pair `V` after scaling and shift, and the chain at each place
  have Vfin : ∀ i j, j ≤ i → i < n → (R.V (i, j)).IsFin := by
    intro i j ji h
    have := ((fin2.r0 i h).2 (loss i h).2.1).1 j (by omega)
    rwa [max_eq_left ji, min_eq_right ji] at this
  have chain : ∀ i j, j ≤ i → i < n → ∃ zs, Subtracted sub zs (R.V (i, j)) (R.st.work (i, j)) ∧ 1 ≤ zs.length ∧
      zs.length ≤ T ∧ (∀ z ∈ zs, ‖z‖ ≤ 1) ∧
      zs.sum = ∑ c ∈ Finset.Ico 0 k, R.st.F i c * signOf s1.1.neg c * conj (R.st.F j c) := by
    intro i j ji h
    rcases Nat.lt_or_ge i k with c | c
    · obtain ⟨zs, sb, l1, l2, z1, zsum⟩ := first.chain i j ji c
      refine ⟨zs, ?_, l1, l2.trans fin2.T.1, z1, ?_⟩
      · rw [fin2.keepV (i, j) (by simp only; omega), ((fin2.old i c).1 j).2]
        exact sb
      · rw [zsum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Fold i c x, Fold j (by omega) x]
    · exact fin2.chain i j ji h c
  have workfin : ∀ i j, j ≤ i → i < n → (R.st.work (i, j)).hi.IsFin := by
    intro i j ji h
    rcases Nat.lt_or_ge j k with c | c
    · by_contra bad
      have h1 := rsum i h
      have h2 : L i j ≤ ∑ x ∈ Finset.Ico 0 n, L (max i x) (min i x) := by
        have m : j ∈ Finset.Ico 0 n := Finset.mem_Ico.2 ⟨Nat.zero_le _, by omega⟩
        have := Finset.single_le_sum (f := fun x => L (max i x) (min i x)) (fun x _ => L0 _ _) m
        rwa [max_eq_left ji, min_eq_right ji] at this
      have h3 : L i j = (2 : ℝ) ^ 1100 := by
        simp only [hL, if_pos c]
        unfold lastOf
        rw [if_neg bad]
        simp only [abs1]
        rw [show ((2 : ℂ) ^ 1100) = (((2 : ℝ) ^ 1100 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re,
          Complex.ofReal_im, abs_zero, add_zero, abs_of_nonneg (by positivity)]
      have h4 : (R.st.r i).val < (2 : ℝ) ^ 1100 := by
        refine lt_of_le_of_lt ((le_abs_self _).trans (abs_val_le_omegaMax (loss i h).1)) ?_
        have o : omegaMax < (2 : ℝ) ^ (1024 : ℤ) := by
          unfold omegaMax
          exact sub_lt_self _ (zpow_pos two_pos _)
        refine o.trans_le ?_
        rw [show (1024 : ℤ) = ((1024 : ℕ) : ℤ) by norm_num, zpow_natCast]
        exact pow_le_pow_right₀ one_le_two (by norm_num)
      rw [h3] at h2
      exact absurd (lt_of_le_of_lt (h2.trans h1) h4) (lt_irrefl _)
    · have f := Cfin i j c ji h
      rcases Nat.lt_or_ge j i with d | d
      · rw [Coff i j (by omega)] at f
        exact f.1
      · obtain rfl : i = j := by omega
        exact ((shiftC i c h).2 f).1.1
  -- the shift on the pivots
  have dex : ∀ i, ∃ t : ℝ, i < k → δ.val ≤ t ∧ (U (i, i)).val = (V1 (i, i)).val - t := by
    intro i
    by_cases c : i < k
    · have f : (U (i, i)).IsFin := by
        rw [← fin2.keepV (i, i) (by simp only; omega)]
        exact Vfin i i le_rfl (by omega)
      obtain ⟨-, ⟨t, h1, h2⟩, -⟩ := (shiftU i (Nat.zero_le _) c).2 f
      exact ⟨t, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h c⟩
  choose d hd using dex
  -- the first two steps of the page: the pair after scaling and shift is `D Mx D` up to `Delta`
  have Delta : ∀ i j : Fin n, j.val ≤ i.val →
      abs1 ((R.V (i.val, j.val)).val + (if i = j ∧ i.val < k then (d i : ℂ) else 0)
        - (D i : ℂ) * Mx i j * (D j : ℂ)) ≤
      (2 : ℝ) ^ (-104 : ℤ) * N * D i * D j * ((a i).val + (a j).val) + (2 : ℝ) ^ (-1072 : ℤ) := by
    intro i j ji
    set s1f : ℝ := 2 ^ (-(e1 i + e1 j)) with hs1f
    set s2f : ℝ := 2 ^ (-(R.e2 i + R.e2 j)) with hs2f
    have DD : D i * D j = s2f * s1f := by
      simp only [hD, hs1f, hs2f, he]
      rw [← zpow_add₀ (two_ne_zero' ℝ), ← zpow_add₀ (two_ne_zero' ℝ)]
      congr 1; ring
    have s10 : 0 ≤ s1f := zpow_nonneg zero_le_two _
    have s20 : 0 ≤ s2f := zpow_nonneg zero_le_two _
    have scl : ∀ (c : ℝ), 0 ≤ c → ∀ z : ℂ, abs1 ((c : ℂ) * z) = c * abs1 z := by
      intro c hc z
      unfold abs1
      rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, abs_mul, abs_mul, abs_of_nonneg hc, mul_add]
    have vfin := Vfin i j ji i.isLt
    have small73 : (2 : ℝ) ^ (-1073 : ℤ) + 2 ^ (-1073 : ℤ) = 2 ^ (-1072 : ℤ) := by
      rw [show (-1072 : ℤ) = -1073 + 1 by norm_num, zpow_add₀ (two_ne_zero' ℝ), zpow_one]; ring
    have p73 : (0 : ℝ) ≤ 2 ^ (-1073 : ℤ) := zpow_nonneg zero_le_two _
    have far : abs1 ((D i : ℂ) * (V0 (i.val, j.val)).val * (D j : ℂ) - (D i : ℂ) * Mx i j * (D j : ℂ)) ≤
        (2 : ℝ) ^ (-104 : ℤ) * N * D i * D j * ((a i).val + (a j).val) := by
      have e' : (D i : ℂ) * (V0 (i.val, j.val)).val * (D j : ℂ) - (D i : ℂ) * Mx i j * (D j : ℂ) =
          ((D i * D j : ℝ) : ℂ) * -(Mx i j - (V0 (i.val, j.val)).val) := by push_cast; ring
      rw [e', scl _ (mul_nonneg (D0 _).le (D0 _).le), abs1_neg]
      refine (mul_le_mul_of_nonneg_left (close i j ji) (mul_nonneg (D0 _).le (D0 _).le)).trans_eq ?_
      ring
    have near : abs1 ((R.V (i.val, j.val)).val + (if i = j ∧ i.val < k then (d i : ℂ) else 0)
        - (D i : ℂ) * (V0 (i.val, j.val)).val * (D j : ℂ)) ≤ (2 : ℝ) ^ (-1072 : ℤ) := by
      have dd : (D i : ℂ) * (V0 (i.val, j.val)).val * (D j : ℂ) =
          (s2f : ℂ) * ((s1f : ℂ) * (V0 (i.val, j.val)).val) := by
        have : (D i : ℂ) * (D j : ℂ) = (s2f : ℂ) * (s1f : ℂ) := by exact_mod_cast DD
        linear_combination (V0 (i.val, j.val)).val * this
      rw [dd]
      rcases Nat.lt_or_ge i.val k with c | c
      · have jk : j.val < k := by omega
        have e2z : s2f = 1 := by
          rw [hs2f, fin2.e2P _ c, fin2.e2P _ jk]; norm_num
        have VU : R.V (i.val, j.val) = U (i.val, j.val) := fin2.keepV _ (by simp only; omega)
        rw [VU] at vfin ⊢
        rw [e2z, Complex.ofReal_one, one_mul]
        have le73 : (2 : ℝ) ^ (-1073 : ℤ) ≤ 2 ^ (-1072 : ℤ) := by linarith
        refine le_trans ?_ le73
        by_cases q : i = j
        · rw [if_pos ⟨q, c⟩]
          obtain ⟨V1f, -, -⟩ := (shiftU i.val (Nat.zero_le _) c).2 (by rw [q] at vfin ⊢; exact vfin)
          have sc := ((scaled1 i.val i.val (Nat.zero_le _) i.isLt le_rfl).2 V1f).2
          have h := (hd i.val c).2
          rw [← q] at hs1f ⊢
          rw [← hs1f] at sc
          rw [h, sub_add_cancel]
          exact sc
        · rw [if_neg fun x => q x.1, add_zero]
          have UV : U (i.val, j.val) = V1 (i.val, j.val) :=
            keepU _ (by simp only; exact fun x => q (Fin.ext x.1))
          rw [UV] at vfin ⊢
          exact ((scaled1 i.val j.val (Nat.zero_le _) i.isLt ji).2 vfin).2
      · rw [if_neg fun x => by omega, add_zero]
        obtain ⟨Uf, sc2⟩ := (fin2.scaled i.val j.val c i.isLt ji).2 vfin
        have UV : U (i.val, j.val) = V1 (i.val, j.val) := keepU _ (by simp only; omega)
        rw [UV] at Uf sc2
        have sc1 := ((scaled1 i.val j.val (Nat.zero_le _) i.isLt ji).2 Uf).2
        rw [← hs1f] at sc1
        rw [← hs2f] at sc2
        have s21 : s2f ≤ 1 := by
          rw [hs2f]
          refine zpow_le_one_of_nonpos₀ one_le_two ?_
          have := (fin2.e2small i.val i.isLt).1
          have := (fin2.e2small j.val j.isLt).1
          omega
        have e' : (R.V (i.val, j.val)).val - (s2f : ℂ) * ((s1f : ℂ) * (V0 (i.val, j.val)).val) =
            ((R.V (i.val, j.val)).val - (s2f : ℂ) * (V1 (i.val, j.val)).val) +
              (s2f : ℂ) * ((V1 (i.val, j.val)).val - (s1f : ℂ) * (V0 (i.val, j.val)).val) := by ring
        rw [e', ← small73]
        refine (abs1_add_le _ _).trans (add_le_add sc2 ?_)
        rw [scl _ s20]
        exact (mul_le_of_le_one_left (abs1_nonneg _) s21).trans sc1
    have e' : (R.V (i.val, j.val)).val + (if i = j ∧ i.val < k then (d i : ℂ) else 0) - (D i : ℂ) * Mx i j * (D j : ℂ)
        = ((R.V (i.val, j.val)).val + (if i = j ∧ i.val < k then (d i : ℂ) else 0)
            - (D i : ℂ) * (V0 (i.val, j.val)).val * (D j : ℂ))
          + ((D i : ℂ) * (V0 (i.val, j.val)).val * (D j : ℂ) - (D i : ℂ) * Mx i j * (D j : ℂ)) := by ring
    rw [e']
    refine (abs1_add_le _ _).trans ?_
    rw [add_comm ((2 : ℝ) ^ (-104 : ℤ) * N * D i * D j * ((a i).val + (a j).val))]
    exact add_le_add near far
  -- the bound of one entry of the error
  set g : ℕ → ℕ → ℝ := fun i j => (1 + u) * L i j + 14 / 10 * u ^ 2 * T * (pairSize (R.V (i, j)) + 2 * T + 1)
    + (2 : ℝ) ^ (-104 : ℤ) * N * D i * D j * ((a i).val + (a j).val) + (2 : ℝ) ^ (-1072 : ℤ) with hg
  set Cm : Matrix (Fin m) (Fin m) ℂ := herm (Matrix.of fun i j : Fin m => (R.st.work (k + i, k + j)).val) with hCm
  have u0 := u_nonneg
  have entry : ∀ i j : Fin n, j.val ≤ i.val →
      ‖((2 : ℝ) ^ (-(e i)) : ℝ) * Mx i j * ((2 : ℝ) ^ (-(e j)) : ℝ)
        - ∑ c : Fin k, R.st.F i c * signOf s1.1.neg c * conj (R.st.F j c)
        - (if i = j ∧ i.val < k then (d i : ℂ) else 0)
        - ((Matrix.of fun (a : Fin m) (b : Fin n) => if b = Fin.natAdd k a then (1 : ℂ) else 0)ᴴ * Cm *
            (Matrix.of fun (a : Fin m) (b : Fin n) => if b = Fin.natAdd k a then (1 : ℂ) else 0)) i j‖
        ≤ g i j := by
    intro i j ji
    change ‖(D i : ℂ) * Mx i j * (D j : ℂ) - _ - _ - _‖ ≤ _
    obtain ⟨zs, sb, -, len, z1, zsum⟩ := chain i j ji i.isLt
    have P : ∑ c : Fin k, R.st.F i c * signOf s1.1.neg c * conj (R.st.F j c) = zs.sum := by
      rw [zsum, ← Finset.range_eq_Ico]
      exact Fin.sum_univ_eq_sum_range (fun c => R.st.F i c * signOf s1.1.neg c * conj (R.st.F j c)) k
    have wf := workfin i j ji i.isLt
    have err := dense_chain_total sub hsub zs _ _ z1 sb wf T len T16
    have del := Delta i j ji
    set V := (R.V (i.val, j.val)).val with hV
    set W := (R.st.work (i.val, j.val)).val with hW
    set t : ℂ := if i = j ∧ i.val < k then (d i : ℂ) else 0 with ht
    set Del := V + t - (D i : ℂ) * Mx i j * (D j : ℂ) with hDel
    set Err := W - (V - zs.sum) with hErr
    have B0 : 0 ≤ (1 + u) * L i j := mul_nonneg (by linarith) (L0 _ _)
    obtain ⟨below, atR⟩ := dense_embed k m Cm i j
    have Pn : ∀ x : ℂ, ‖x‖ ≤ abs1 x := norm_le_abs1
    rw [P]
    rcases Nat.lt_or_ge j.val k with c | c
    · rw [below c, sub_zero]
      have e' : (D i : ℂ) * Mx i j * (D j : ℂ) - zs.sum - t = W - Del - Err := by
        rw [hDel, hErr]; ring
      rw [e']
      have Wb : abs1 W ≤ (1 + u) * L i j := by
        have some : (R.st.work (i.val, j.val)).Low u := by
          obtain ⟨zs', sb', l1', -, z1', -⟩ := chain i j ji i.isLt
          exact dense_low sub hsub zs' _ _ z1' sb' (by intro q; rw [q] at l1'; simp at l1')
        simp only [hL, if_pos c, lastOf_fin wf, hW]
        exact low_val _ some wf
      refine (Pn _).trans ((abs1_sub_le _ _).trans ?_)
      refine (add_le_add (abs1_sub_le _ _) le_rfl).trans ?_
      refine (add_le_add (add_le_add Wb del) err).trans (le_of_eq ?_)
      simp only [hg]
      generalize (2 : ℝ) ^ (-1072 : ℤ) = x
      generalize (2 : ℝ) ^ (-104 : ℤ) = y
      ring
    · rw [show t = 0 from if_neg fun x => by omega] at hDel ⊢
      rw [sub_zero]
      have ik : k ≤ i.val := le_trans c ji
      have ai : i = Fin.natAdd k ⟨i.val - k, by omega⟩ := by
        apply Fin.ext; simp only [Fin.val_natAdd]; omega
      have bj : j = Fin.natAdd k ⟨j.val - k, by omega⟩ := by
        apply Fin.ext; simp only [Fin.val_natAdd]; omega
      rw [atR _ _ ai bj]
      have ek : k + (i.val - k) = i.val := by omega
      have el : k + (j.val - k) = j.val := by omega
      have bound : abs1 (-Del - Err) ≤ g i j := by
        refine (abs1_sub_le _ _).trans ?_
        rw [abs1_neg]
        refine (add_le_add del err).trans ?_
        simp only [hg]
        generalize (2 : ℝ) ^ (-1072 : ℤ) = x
        generalize (2 : ℝ) ^ (-104 : ℤ) = y
        linarith only [B0]
      rcases Nat.lt_or_ge j.val i.val with q | q
      · have Cv : Cm ⟨i.val - k, by omega⟩ ⟨j.val - k, by omega⟩ = W := by
          have lt : (⟨j.val - k, by omega⟩ : Fin m) < ⟨i.val - k, by omega⟩ := by
            change j.val - k < i.val - k
            omega
          rw [hCm]
          unfold Cells.herm
          rw [if_pos lt, Matrix.of_apply]
          simp only [ek, el, hW]
        rw [Cv]
        have e' : (D i : ℂ) * Mx i j * (D j : ℂ) - zs.sum - W = -Del - Err := by
          rw [hDel, hErr]; ring
        rw [e']
        exact (Pn _).trans bound
      · have ij : i = j := Fin.ext (by omega)
        have Cv : Cm ⟨i.val - k, by omega⟩ ⟨j.val - k, by omega⟩ = (W.re : ℂ) := by
          have eq : (⟨j.val - k, by omega⟩ : Fin m) = ⟨i.val - k, by omega⟩ := by rw [Fin.ext_iff]; simp [ij]
          rw [hCm, eq]
          unfold Cells.herm
          rw [if_neg (lt_irrefl _), if_neg (lt_irrefl _), Matrix.of_apply]
          simp only [el, hW, ij]
        rw [Cv]
        set X := (D i : ℂ) * Mx i j * (D j : ℂ) - zs.sum with hX
        have Xim : X.im = 0 := by
          have h1 : (Mx i i).im = 0 := by
            have := congrArg Complex.im (hM.apply i i)
            rw [Complex.star_def, Complex.conj_im] at this
            linarith
          have h2 : zs.sum.im = 0 := by
            rw [← P, ← ij, Complex.im_sum]
            refine Finset.sum_eq_zero fun x _ => ?_
            unfold signOf
            split <;> simp [Complex.mul_im, Complex.mul_re] <;> ring
          rw [hX, ← ij, Complex.sub_im, Complex.mul_im, Complex.mul_im, Complex.ofReal_im, h1, h2]
          ring
        have e' : X - (W.re : ℂ) = (((-Del - Err).re : ℝ) : ℂ) := by
          have h1 : -Del - Err = X - W := by rw [hX, hDel, hErr]; ring
          rw [h1]
          apply Complex.ext
          · simp
          · simp [Xim]
        rw [e', Complex.norm_real, Real.norm_eq_abs]
        exact (Complex.abs_re_le_norm _).trans ((Pn _).trans bound)
  have rows : ∀ i : Fin n, ∑ j : Fin n, g (max i.val j.val) (min i.val j.val) ≤ (sur i).val := by
    intro i
    rw [Fin.sum_univ_eq_sum_range (fun j => g (max i.val j) (min i.val j)) n, Finset.range_eq_Ico]
    have sym : ∀ j, (2 : ℝ) ^ (-104 : ℤ) * N * D (max i.val j) * D (min i.val j) *
          ((a (max i.val j)).val + (a (min i.val j)).val) =
        (2 : ℝ) ^ (-104 : ℤ) * N * D i.val * ((a i.val).val * D j + (a j).val * D j) := by
      intro j
      rcases Nat.le_total j i.val with c | c
      · rw [max_eq_left c, min_eq_right c]; ring
      · rw [max_eq_right c, min_eq_left c]; ring
    have total : ∑ j ∈ Finset.Ico 0 n, g (max i.val j) (min i.val j) =
        (1 + u) * ∑ j ∈ Finset.Ico 0 n, L (max i.val j) (min i.val j)
        + 14 / 10 * u ^ 2 * T * (∑ j ∈ Finset.Ico 0 n, pairSize (R.V (max i.val j, min i.val j))
            + n * (2 * T + 1))
        + (2 : ℝ) ^ (-104 : ℤ) * N * D i.val * ((a i.val).val * SD + SA) + n * (2 : ℝ) ^ (-1072 : ℤ) := by
      have card : ∀ c : ℝ, ∑ _j ∈ Finset.Ico 0 n, c = n * c := fun c => by
        rw [Finset.sum_const, Nat.card_Ico, Nat.sub_zero, nsmul_eq_mul]
      have s3 : ∑ j ∈ Finset.Ico 0 n, (2 : ℝ) ^ (-104 : ℤ) * N * D i.val * ((a i.val).val * D j + (a j).val * D j) =
          (2 : ℝ) ^ (-104 : ℤ) * N * D i.val * ((a i.val).val * SD + SA) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hSD, hSA, Finset.range_eq_Ico]
      simp only [hg]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, card, Finset.sum_congr rfl fun j _ => sym j, s3]
      congr 3
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, card, card]
      ring_nf
    rw [total]
    obtain ⟨-, -, -, low⟩ := loss i i.isLt
    have r1 := rsum i i.isLt
    have r2 := ((fin2.r0 i i.isLt).2 (loss i i.isLt).2.1).2
    have r20 : 0 ≤ (R.r0 i.val).val := (fin2.r0 i i.isLt).1.2 (loss i i.isLt).2.1
    have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have Tr : (1 : ℝ) ≤ T := by exact_mod_cast T1
    have a1 := mul_le_mul_of_nonneg_left r1 (show 0 ≤ 1 + u by linarith)
    have a2 := mul_le_mul_of_nonneg_left (add_le_add r2 (le_refl ((n : ℝ) * (2 * T + 1))))
      (show 0 ≤ 14 / 10 * u ^ 2 * T by positivity)
    have spare : 14 / 10 * u ^ 2 * T * ((R.r0 i.val).val + n * (2 * T + 1)) + n * (2 : ℝ) ^ (-1072 : ℤ)
        + (2 : ℝ) ^ (-600 : ℤ) ≤ 3 * u ^ 2 * T * ((R.r0 i.val).val + (T + 1) * n) := by
      have p1 : (2 : ℝ) ^ (-1072 : ℤ) ≤ u ^ 2 / 2 := by
        have e : u ^ 2 = (2 : ℝ) ^ (-106 : ℤ) := by unfold u; norm_num
        rw [e]
        have : (2 : ℝ) ^ (-106 : ℤ) / 2 = 2 ^ (-107 : ℤ) := by
          rw [show (-106 : ℤ) = -107 + 1 by norm_num, zpow_add₀ (two_ne_zero' ℝ), zpow_one]; ring
        rw [this]
        exact zpow_le_zpow_right₀ one_le_two (by norm_num)
      have p2 : (2 : ℝ) ^ (-600 : ℤ) ≤ u ^ 2 / 2 := by
        have e : u ^ 2 = (2 : ℝ) ^ (-106 : ℤ) := by unfold u; norm_num
        rw [e]
        have : (2 : ℝ) ^ (-106 : ℤ) / 2 = 2 ^ (-107 : ℤ) := by
          rw [show (-106 : ℤ) = -107 + 1 by norm_num, zpow_add₀ (two_ne_zero' ℝ), zpow_one]; ring
        rw [this]
        exact zpow_le_zpow_right₀ one_le_two (by norm_num)
      have q1 := mul_le_mul_of_nonneg_left p1 (Nat.cast_nonneg (α := ℝ) n)
      have q2 : u ^ 2 / 2 ≤ n * (u ^ 2 / 2) := le_mul_of_one_le_left (by positivity) n1
      have q3 : u ^ 2 * n ≤ u ^ 2 * T * n := by
        refine mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg _) Tr) (Nat.cast_nonneg _)
      have q4 : 0 ≤ u ^ 2 * T * (R.r0 i.val).val := mul_nonneg (by positivity) r20
      have q5 : u ^ 2 * T * n ≤ u ^ 2 * T * n * T := le_mul_of_one_le_right (by positivity) Tr
      generalize (2 : ℝ) ^ (-1072 : ℤ) = x at q1 ⊢
      generalize (2 : ℝ) ^ (-600 : ℤ) = y at p2 ⊢
      nlinarith [q1, q2, q3, q4, q5, p2]
    generalize (2 : ℝ) ^ (-104 : ℤ) * N * D i.val * ((a i.val).val * SD + SA) = Z at low ⊢
    generalize (2 : ℝ) ^ (-1072 : ℤ) = x at spare ⊢
    generalize (2 : ℝ) ^ (-600 : ℤ) = y at spare low
    linarith
  -- the two matrices on `R`
  have Cle : ∀ y : Fin m → ℂ,
      qf (herm (Matrix.of fun i j : Fin m => (C (k + i, k + j)).val)) y ≤
        qf Cm y - ∑ j : Fin m, (sur (k + j)).val * ‖y j‖ ^ 2 := by
    intro y
    have ex : ∀ j : Fin m, ∃ t : ℝ, (sur (k + j)).val ≤ t ∧
        (C (k + j, k + j)).val = (R.st.work (k + j, k + j)).val - t := by
      intro j
      have h : k + j.val < n := by omega
      exact ((shiftC (k + j) (by omega) h).2 (Cfin _ _ (by omega) le_rfl h)).2.1
    choose t ht using ex
    have eq : herm (Matrix.of fun i j : Fin m => (C (k + i, k + j)).val) =
        Cm - Matrix.diagonal fun j => (t j : ℂ) := by
      ext i j
      rw [hCm, Matrix.sub_apply]
      unfold Cells.herm
      by_cases q : i = j
      · subst q
        simp only [lt_irrefl, if_false, Matrix.diagonal_apply_eq, Matrix.of_apply]
        rw [(ht i).2, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_sub]
      · rw [Matrix.diagonal_apply_ne _ q, sub_zero]
        have ne : ∀ a b : Fin m, a ≠ b → C (k + a, k + b) = R.st.work (k + a, k + b) := fun a b h =>
          Coff _ _ fun c => h (Fin.ext (by omega))
        simp only [Matrix.of_apply, ne i j q, ne j i (Ne.symm q)]
        split_ifs with h1 h2
        · rfl
        · rfl
        · exact absurd (le_antisymm (not_lt.1 h1) (not_lt.1 h2)) q
    rw [eq, qf_sub', qf_diag]
    exact sub_le_sub_left (Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (ht j).1 (sq_nonneg _)) _
  refine dense_algebra k m Mx hM R.st.F s1.1.neg e δ.val d (fun i => (sur i).val) Cm _ ?_ g entry rows
    (fun i c => (hd i c).1) Cle fun i c => ?_
  · rw [hCm]; exact Cells.herm_isHermitian _
  · have h1 : (sur i).lt δ := below i c
    have h2 : (sur i).IsFin := finite i (by omega)
    change (sur i).val < δ.val
    cases hs : sur i with
    | finite x hx =>
      cases hdd : δ with
      | finite y hy =>
        rw [hs, hdd] at h1
        exact h1
      | posInf => rw [hdd] at δfin; exact absurd δfin (by simp [Float64Val.IsFin])
      | negInf => rw [hdd] at δfin; exact absurd δfin (by simp [Float64Val.IsFin])
      | nan => rw [hdd] at δfin; exact absurd δfin (by simp [Float64Val.IsFin])
    | posInf => rw [hs] at h2; exact absurd h2 (by simp [Float64Val.IsFin])
    | negInf => rw [hs] at h2; exact absurd h2 (by simp [Float64Val.IsFin])
    | nan => rw [hs] at h2; exact absurd h2 (by simp [Float64Val.IsFin])

/-- **A dense front that is accepted had a finite diagonal.** The losses are finite (test of line 1292), each loss
contains the sum of the sizes of its row, and a sum that is finite has finite terms; scaling and shifting do not make a
number that is not finite into a finite one. The assumptions are those of the contract that this needs. -/
theorem eliminate_front_dense.diag_fin (M : ArithModel) {κ : Kind} (cx : Bool)
    (sub : ℂ → PairOf κ → Prog (PairOf κ))
    (absSameP : ℕ → ℕ → (ℕ → ℕ → PairOf κ) → (ℕ → Float64Val) → Prog (ℕ → Float64Val))
    (absRectP : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → PairOf κ) → (ℕ → Float64Val) → (ℕ → Float64Val) →
      Prog ((ℕ → Float64Val) × (ℕ → Float64Val)))
    (absSame : ℕ → ℕ → (ℕ → ℕ → NumOf κ) → (ℕ → Float64Val) → Prog (ℕ → Float64Val))
    (absRect : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → NumOf κ) → (ℕ → Float64Val) → (ℕ → Float64Val) →
      Prog ((ℕ → Float64Val) × (ℕ → Float64Val)))
    (quant : ℕ → ℕ → ℕ → ℕ → Prog ((ℕ → ℕ → ℂ) × (ℕ → Float64Val)))
    (scale : (ℕ → ℤ) → ℕ → ℕ → (ℕ × ℕ → PairOf κ) → Prog (ℕ × ℕ → PairOf κ))
    (shift : ℕ → ℕ → (ℕ → Float64Val) → (ℕ × ℕ → PairOf κ) → Prog (ℕ × ℕ → PairOf κ))
    (good : ℂ → Prop) (good0 : good 0) (hsub : OneSub sub) (hreal : OneSubReal sub) (hq : Quantised good quant)
    (hsameP : AbsSame pairSize PairOf.IsFin absSameP) (hrectP : AbsRect pairSize PairOf.IsFin absRectP)
    (habs : AbsSame NumOf.size NumOf.IsFin absSame) (habr : AbsRect NumOf.size NumOf.IsFin absRect)
    (hscale : Scales scale) (hshift : Shifts shift)
    (block nChan k m : ℕ) (block_pos : 0 < block) (kpos : 0 < k)
    (δ : Float64Val) (a : ℕ → Float64Val) (N : ℕ) (V0 : ℕ × ℕ → PairOf κ) (O : DenseOut κ)
    (out : O ∈ eliminate_front_dense M cx sub absSameP absRectP absSame absRect quant scale shift block nChan k (k + m)
      δ a N V0) :
    ∀ i < k + m, (V0 (i, i)).IsFin := by
  unfold eliminate_front_dense at out
  dsimp only at out
  simp only [Prog.mem_bind, Prog.mem_pure, Prog.mem_require, Prog.mem_any] at out
  obtain ⟨e1, -, V1, hV1, U, hU, r0a, hr0a, s1, hs1, R, hR, _, qtest, S1, hS1, S2, hS2, _, ⟨below, finite⟩, C, hC,
    eO⟩ := out
  clear eO C hC
  set n := k + m with hn
  have kn : k ≤ n := by omega
  obtain ⟨-, -, -, scaled1⟩ := hscale _ _ _ _ V1 hV1
  obtain ⟨keepU, shiftU⟩ := hshift _ _ _ _ U hU
  have first := dense_first sub cx absSame absRect quant good good0 hsub hreal hq habs habr block k block_pos kpos U s1
    hs1
  have z0 : ∀ i : ℕ, NonNegOrInf ((fun _ : ℕ => float64Zero) i) := fun _ => dense_nn_zero
  obtain ⟨nn0, keep0, sums0⟩ := hsameP 0 k _ _ z0 r0a hr0a
  have zero0 : ∀ i, k ≤ i → r0a i = float64Zero := fun i h => keep0 i (by rw [Finset.mem_Ico]; omega)
  have sum0 : ∀ i < k, (r0a i).IsFin → (∀ j < k, (U (max i j, min i j)).IsFin) ∧
      ∑ j ∈ Finset.Ico 0 k, pairSize (U (max i j, min i j)) ≤ (r0a i).val := by
    intro i ik f
    obtain ⟨-, fins, le⟩ := sums0 i (Finset.mem_Ico.2 ⟨Nat.zero_le _, ik⟩) f
    rw [val_float64Zero, zero_add] at le
    exact ⟨fun j hj => fins j (Finset.mem_Ico.2 ⟨Nat.zero_le _, hj⟩), le⟩
  have fin2 : DenseFinal sub good k n s1.1 s1.2 U R := by
    by_cases c : k < n
    · rw [if_pos c] at hR
      exact dense_final_rest sub cx absSameP absRectP absRect quant scale good good0 hsub hreal hq hsameP hrectP habr
        hscale block nChan k n block_pos kpos kn s1.1 s1.2 U first r0a nn0 zero0 sum0 R hR
    · rw [if_neg c] at hR
      have e := Prog.mem_pure.1 hR
      have nk : n = k := by omega
      rw [e, nk]
      exact dense_final_none sub good block k s1.1 s1.2 U first r0a nn0 sum0
  intro i hi
  have r0fin : (R.r0 i).IsFin := by
    have f := finite i hi
    unfold dense_loss at f
    have f1 := (add_rn_isFin_args M (mul_rn_isFin_args M f).1).1
    have f2 := (add_rn_isFin_args M f1).1
    have f3 := (add_rn_isFin_args M f2).2
    exact (add_rn_isFin_args M (mul_rn_isFin_args M f3).2).1
  have Rfin : (R.V (i, i)).IsFin := by
    have h := ((fin2.r0 i hi).2 r0fin).1 i hi
    simpa using h
  have Ufin : (U (i, i)).IsFin := by
    rcases Nat.lt_or_ge i k with c | c
    · have e : R.V (i, i) = U (i, i) := fin2.keepV _ (by simp only; omega)
      rwa [e] at Rfin
    · exact ((fin2.scaled i i c hi le_rfl).2 Rfin).1
  have V1fin : (V1 (i, i)).IsFin := by
    rcases Nat.lt_or_ge i k with c | c
    · exact ((shiftU i (Nat.zero_le _) c).2 Ufin).1
    · have e : U (i, i) = V1 (i, i) := keepU _ (by simp only; omega)
      rwa [e] at Ufin
  exact ((scaled1 i i (Nat.zero_le _) hi le_rfl).2 V1fin).1

/-- All assumptions of `eliminate_front_dense.contract` hold together, and the call can return: one pivot, no rows in
`R`, the pair `(1, 0)`, the shift 1. The called functions are given at the one input at which they are called. -/
example (M : ArithModel) : ∃ (sub : ℂ → PairOf .real → Prog (PairOf .real))
    (absSameP : ℕ → ℕ → (ℕ → ℕ → PairOf .real) → (ℕ → Float64Val) → Prog (ℕ → Float64Val))
    (absRectP : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → PairOf .real) → (ℕ → Float64Val) → (ℕ → Float64Val) →
      Prog ((ℕ → Float64Val) × (ℕ → Float64Val)))
    (absSame : ℕ → ℕ → (ℕ → ℕ → NumOf .real) → (ℕ → Float64Val) → Prog (ℕ → Float64Val))
    (absRect : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → NumOf .real) → (ℕ → Float64Val) → (ℕ → Float64Val) →
      Prog ((ℕ → Float64Val) × (ℕ → Float64Val)))
    (quant : ℕ → ℕ → ℕ → ℕ → Prog ((ℕ → ℕ → ℂ) × (ℕ → Float64Val)))
    (scale : (ℕ → ℤ) → ℕ → ℕ → (ℕ × ℕ → PairOf .real) → Prog (ℕ × ℕ → PairOf .real))
    (shift : ℕ → ℕ → (ℕ → Float64Val) → (ℕ × ℕ → PairOf .real) → Prog (ℕ × ℕ → PairOf .real))
    (good : ℂ → Prop),
    good 0 ∧ OneSub sub ∧ OneSubReal sub ∧ Quantised good quant ∧ AbsSame pairSize PairOf.IsFin absSameP ∧
    AbsRect pairSize PairOf.IsFin absRectP ∧ AbsSame NumOf.size NumOf.IsFin absSame ∧
    AbsRect NumOf.size NumOf.IsFin absRect ∧ Scales scale ∧ Shifts shift ∧
    ∃ O, O ∈ eliminate_front_dense M false sub absSameP absRectP absSame absRect quant scale shift 1 1 1 (1 + 0)
      float64One (fun _ => float64Zero) 0 (fun _ => ⟨float64One, float64Zero⟩) := by
  set zp : PairOf .real := ⟨float64Zero, float64Zero⟩ with hzp
  set op : PairOf .real := ⟨float64One, float64Zero⟩ with hop
  set U0 : ℕ × ℕ → PairOf .real := fun p => if p.1 = p.2 ∧ p.1 < 1 then zp else op with hU0
  set z0 : ℕ → Float64Val := fun _ => float64Zero with hz0
  have zpf : zp.IsFin := ⟨trivial, trivial⟩
  have zpv : zp.val = 0 := by
    change ((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) = 0
    simp
  have opv : op.val = 1 := by
    change ((1 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) = 1
    simp
  have zps : pairSize zp = 0 := by
    change |(0 : ℝ)| + |(0 : ℝ)| = 0
    simp
  have zplow : zp.Low u := fun _ => ⟨trivial, by
    change |(0 : ℝ)| ≤ u * |(0 : ℝ)|
    simp⟩
  have nn : ∀ i, NonNegOrInf (z0 i) := fun _ => dense_nn_zero
  set sub : ℂ → PairOf .real → Prog (PairOf .real) := fun Z V => Prog.any fun W => Z = 0 ∧ V = zp ∧ W = zp with hsub
  set absSameP : ℕ → ℕ → (ℕ → ℕ → PairOf .real) → (ℕ → Float64Val) → Prog (ℕ → Float64Val) := fun a b X old =>
    Prog.any fun new => a = 0 ∧ b = 1 ∧ X = (fun i j => U0 (i, j)) ∧ old = z0 ∧ new = z0 with hsP
  set absRectP : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → PairOf .real) → (ℕ → Float64Val) → (ℕ → Float64Val) →
      Prog ((ℕ → Float64Val) × (ℕ → Float64Val)) := fun _ _ _ _ _ _ _ => Prog.any fun _ => False with hrP
  set absSame : ℕ → ℕ → (ℕ → ℕ → NumOf .real) → (ℕ → Float64Val) → Prog (ℕ → Float64Val) := fun a b X old =>
    Prog.any fun new => a = 0 ∧ b = 1 ∧ X = (fun i j => (U0 (i, j)).hi) ∧ old = z0 ∧ new = z0 with hsS
  set absRect : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → NumOf .real) → (ℕ → Float64Val) → (ℕ → Float64Val) →
      Prog ((ℕ → Float64Val) × (ℕ → Float64Val)) := fun _ _ _ _ _ _ _ => Prog.any fun _ => False with hrS
  set quant : ℕ → ℕ → ℕ → ℕ → Prog ((ℕ → ℕ → ℂ) × (ℕ → Float64Val)) := fun _ _ _ _ =>
    Prog.any fun q => q = (fun _ _ => 0, z0) with hq
  set scale : (ℕ → ℤ) → ℕ → ℕ → (ℕ × ℕ → PairOf .real) → Prog (ℕ × ℕ → PairOf .real) := fun e n0 n V =>
    Prog.any fun W => e = (fun _ => 0) ∧ n0 = 0 ∧ n = 1 ∧ V = (fun _ => op) ∧ W = V with hsc
  set shift : ℕ → ℕ → (ℕ → Float64Val) → (ℕ × ℕ → PairOf .real) → Prog (ℕ × ℕ → PairOf .real) := fun n0 n d V =>
    Prog.any fun W => (n0 = 0 ∧ n = 1 ∧ d = (fun _ => float64One) ∧ V = (fun _ => op) ∧ W = U0) ∨
      (n0 = 1 ∧ n = 1 ∧ W = V) with hsh
  refine ⟨sub, absSameP, absRectP, absSame, absRect, quant, scale, shift, fun z => z = 0, rfl, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro Z V _ W hW
    obtain ⟨rfl, rfl, rfl⟩ := hW
    refine ⟨zplow, fun _ => ⟨zpf, ?_⟩⟩
    rw [zpv, sub_zero, sub_zero]
    have h0 : abs1 (0 : ℂ) = 0 := by simp [abs1]
    rw [h0]
    have a : (0 : ℝ) ≤ NumOf.size zp.hi := NumOf.size_nonneg _
    have b : (0 : ℝ) ≤ NumOf.size zp.lo := NumOf.size_nonneg _
    have p : (0 : ℝ) ≤ 2 ^ (-151 : ℤ) := zpow_nonneg zero_le_two _
    refine add_nonneg (mul_nonneg (by positivity) a) (mul_nonneg p (add_nonneg (add_nonneg (by simp) a) b))
  · intro _ _ _ _ _ _
    trivial
  · intro _ _ _ _ q hq' i _
    obtain rfl := hq'
    refine ⟨fun _ _ => rfl, by simp, trivial, le_refl _, by simp [hz0, float64Zero, Float64Val.val]⟩
  · intro a b X old _ new hn
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hn
    refine ⟨nn, fun _ _ => rfl, fun i hi _ => ?_⟩
    have i0 : i = 0 := by rw [Finset.mem_Ico] at hi; omega
    have c : ∀ j ∈ Finset.Ico 0 1, U0 (max i j, min i j) = zp := fun j hj => by
      have j0 : j = 0 := by rw [Finset.mem_Ico] at hj; omega
      rw [i0, j0]; exact if_pos (by simp)
    refine ⟨trivial, fun j hj => by dsimp only; rw [c j hj]; exact zpf, ?_⟩
    rw [Finset.sum_congr rfl fun j hj => show pairSize (U0 (max i j, min i j)) = 0 by rw [c j hj, zps]]
    simp [hz0, float64Zero, Float64Val.val]
  · intro _ _ _ _ _ _ _ _ _ _ h
    exact h.elim
  · intro a b X old _ new hn
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hn
    refine ⟨nn, fun _ _ => rfl, fun i hi _ => ?_⟩
    have i0 : i = 0 := by rw [Finset.mem_Ico] at hi; omega
    have c : ∀ j ∈ Finset.Ico 0 1, U0 (max i j, min i j) = zp := fun j hj => by
      have j0 : j = 0 := by rw [Finset.mem_Ico] at hj; omega
      rw [i0, j0]; exact if_pos (by simp)
    refine ⟨trivial, fun j hj => by dsimp only; rw [c j hj]; exact zpf.1, ?_⟩
    rw [Finset.sum_congr rfl fun j hj => show NumOf.size (k := .real) (U0 (max i j, min i j)).hi = 0 by
      rw [c j hj]; change |(0 : ℝ)| = 0; simp]
    simp [hz0, float64Zero, Float64Val.val]
  · intro _ _ _ _ _ _ _ _ _ _ h
    exact h.elim
  · intro e n0 n V W hW
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hW
    refine ⟨fun i _ _ => by norm_num, fun _ _ => rfl, fun _ _ _ => rfl, fun i j _ _ _ => ⟨fun h => h, fun f => ⟨f, ?_⟩⟩⟩
    have e : ((2 : ℝ) ^ (-((0 : ℤ) + 0)) : ℝ) = 1 := by norm_num
    rw [e, Complex.ofReal_one, one_mul, sub_self]
    have h0 : abs1 (0 : ℂ) = 0 := by simp [abs1]
    rw [h0]
    exact zpow_nonneg zero_le_two _
  · intro n0 n d V W hW
    rcases hW with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · refine ⟨fun p hp => if_neg fun c => hp ⟨c.1, Nat.zero_le _, c.2⟩, fun i _ i1 => ⟨fun _ => trivial, fun _ => ?_⟩⟩
      have i0 : i = 0 := by omega
      have c : U0 (i, i) = zp := by rw [i0]; exact if_pos (by simp)
      rw [c]
      refine ⟨⟨trivial, trivial⟩, ⟨1, le_refl _, ?_⟩, fun _ => zplow⟩
      rw [zpv, opv, Complex.ofReal_one, sub_self]
    · exact ⟨fun _ _ => rfl, fun i a b => absurd a (by omega)⟩
  -- the run
  unfold eliminate_front_dense
  dsimp only
  refine dense_ex_step (fun _ => 0) trivial ?_
  refine dense_ex_step (fun _ => op) ⟨rfl, rfl, rfl, rfl, rfl⟩ ?_
  refine dense_ex_step U0 (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩) ?_
  refine dense_ex_step z0 ⟨rfl, rfl, rfl, rfl, rfl⟩ ?_
  -- the pass over the one pivot
  have pass : ∃ s : DenseState .real, (s, 1) ∈ _Sweep.recurse (dense_leaf sub absSame absRect quant 1)
      (dense_upd sub false true (fun _ _ => 0) (fun _ => false) 1) 1 0 1 (dense_zero U0) ∧
      s.rD 0 = float64Zero ∧ s.sq 0 = [float64Zero] := by
    set F1 : ℕ → ℕ → ℂ := fun i c =>
      if c ∈ Finset.Ico 0 1 then (if i ∈ Finset.Ico 0 1 then 0 else 0) else (dense_zero U0).F i c with hF1
    set neg1 : ℕ → Bool := fun c =>
      if c ∈ Finset.Ico 0 1 then decide (1 - 0 ≤ c) else (dense_zero U0).neg c with hneg1
    set t : DenseState .real := { dense_zero U0 with
      F := F1, neg := neg1, work := U0, rD := z0
      sq := fun i => if i ∈ Finset.Ico 0 1 then (dense_zero U0).sq i ++ [z0 i] else (dense_zero U0).sq i } with ht
    have F0 : ∀ i c, F1 i c = 0 := fun i c => by
      rw [hF1]
      dsimp only
      split
      · split <;> rfl
      · rfl
    have diag : t ∈ _Sweep.diagonal sub absSame quant 0 1 (dense_zero U0) := by
      unfold _Sweep.diagonal
      refine Prog.mem_bind.2 ⟨0, Nat.zero_le _, Prog.mem_bind.2 ⟨(fun _ _ => 0, z0), rfl,
        Prog.mem_bind.2 ⟨U0, fun p => ?_, Prog.mem_bind.2 ⟨z0, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩⟩⟩⟩
      dsimp only
      split
      · rename_i hp
        have p0 : p.1 = 0 ∧ p.2 = 0 := by
          rw [arith.front.mem_places] at hp
          simp only [if_true] at hp
          omega
        have up : U0 p = zp := if_pos ⟨by omega, by omega⟩
        refine ⟨?_, up, up⟩
        change update_Z F1 F1 (signOf neg1) 0 1 p = 0
        unfold update_Z
        exact Finset.sum_eq_zero fun c _ => by rw [F0, zero_mul, zero_mul]
      · rfl
    refine ⟨dense_ghost (places 0 1 0 1 true) true (update_Z t.F t.F (signOf t.neg) 0 1) (dense_zero U0) t, ?_, rfl,
      rfl⟩
    unfold _Sweep.recurse
    rw [dif_pos (show 1 - 0 ≤ 1 by omega)]
    refine Prog.mem_bind.2 ⟨_, ?_, rfl⟩
    unfold dense_leaf
    refine Prog.mem_bind.2 ⟨t, diag, Prog.mem_bind.2 ⟨t, ?_, rfl⟩⟩
    rw [if_neg (lt_irrefl 1)]
    rfl
  obtain ⟨s, run, rd, sq⟩ := pass
  refine dense_ex_step (s, 1) run ?_
  dsimp only
  refine dense_ex_step { e2 := fun _ => 0, V := U0, r0 := z0, st := dense_start s 1 U0 1 }
    (by rw [if_neg (show ¬ 1 < 1 + 0 by omega)]; rfl) ?_
  dsimp only
  have sq0 : (dense_start s 1 U0 1).sq 0 = [float64Zero] := by
    change (if 0 < 1 then s.sq 0 else []) = _
    rw [if_pos Nat.one_pos, sq]
  have r0 : (dense_start s 1 U0 1).r 0 = float64Zero := by
    change (if 0 < 1 then s.rD 0 else float64Zero) = _
    rw [if_pos Nat.one_pos, rd]
  have f0 : float64Zero.IsFin := trivial
  have v0 : float64Zero.val = 0 := rfl
  have zz : M.mul_rn float64Zero float64Zero = float64Zero := dense_ex_mul M _ _ _ f0 f0 f0 (by rw [v0, zero_mul])
  have za : M.add_rn float64Zero float64Zero = float64Zero := dense_ex_add M _ _ _ f0 f0 f0 (by rw [v0, zero_add])
  have zs : M.mul_rn float64Zero SUM_FACTOR = float64Zero :=
    dense_ex_mul M _ _ _ f0 trivial f0 (by rw [v0, zero_mul])
  refine dense_ex_step () (Prog.mem_require.2 fun i hi => ?_) ?_
  · have i0 : i = 0 := by omega
    rw [i0, sq0, List.foldl_cons, List.foldl_nil, zz, za, zs]
    have four : IsFloat64 ((4 : ℝ) ^ 90) := by
      have e : (4 : ℝ) ^ 90 = (2 : ℝ) ^ (180 : ℤ) := by norm_num
      rw [e]; exact isFloat64_zpow (by norm_num) (by norm_num)
    have l4 : lit M (4 ^ 90) = .finite (4 ^ 90) four := roundRNVal_eq_self M four
    rw [l4]
    change (0 : ℝ) ≤ 4 ^ 90
    positivity
  have w0 : exact_pow2 (-((0 : ℤ) + 0)) = float64One := by
    have h := (arith.residue_product.exact_pow2.contract (-((0 : ℤ) + 0))).1 (by norm_num) (by norm_num)
    have v : (exact_pow2 (-((0 : ℤ) + 0))).val = 1 := by rw [h.2]; norm_num
    cases hx : exact_pow2 (-((0 : ℤ) + 0)) with
    | finite x hx' =>
      rw [hx] at v
      change x = 1 at v
      subst v
      rfl
    | posInf => rw [hx] at h; exact absurd h.1 (by simp [Float64Val.IsFin])
    | negInf => rw [hx] at h; exact absurd h.1 (by simp [Float64Val.IsFin])
    | nan => rw [hx] at h; exact absurd h.1 (by simp [Float64Val.IsFin])
  refine dense_ex_step float64One ⟨NSOrbit.OutsideFactsV2.SumTree.leaf float64One, ?_, rfl⟩ ?_
  · simp only [NSOrbit.OutsideFactsV2.SumTree.leafVals, List.ofFn_succ, List.ofFn_zero, Fin.val_zero, w0]
    exact List.Perm.refl _
  have pz : M.mul_rn (z0 0) float64One = float64Zero := dense_ex_mul M _ _ _ f0 trivial f0 (by rw [v0, zero_mul])
  refine dense_ex_step float64Zero ⟨NSOrbit.OutsideFactsV2.SumTree.leaf float64Zero, ?_, rfl⟩ ?_
  · simp only [NSOrbit.OutsideFactsV2.SumTree.leafVals, List.ofFn_succ, List.ofFn_zero, Fin.val_zero, w0, pz]
    exact List.Perm.refl _
  have L := dense_ex_loss M float64One float64Zero float64One rfl rfl rfl
  have T1 : (dense_start s 1 U0 1).T = 1 := rfl
  refine dense_ex_step () (Prog.mem_require.2 ⟨fun i hi => ?_, fun i hi => ?_⟩) ?_
  · have i0 : i = 0 := by omega
    rw [i0, T1, r0, w0]
    change Float64Val.lt (dense_loss M 1 1 0 float64Zero float64Zero float64Zero float64One float64One float64Zero)
      float64One
    cases h : dense_loss M 1 1 0 float64Zero float64Zero float64Zero float64One float64One float64Zero with
    | finite x hx =>
      rw [h] at L
      exact L.2
    | posInf => rw [h] at L; exact absurd L.1 (by simp [Float64Val.IsFin])
    | negInf => rw [h] at L; exact absurd L.1 (by simp [Float64Val.IsFin])
    | nan => rw [h] at L; exact absurd L.1 (by simp [Float64Val.IsFin])
  · have i0 : i = 0 := by omega
    rw [i0, T1, r0, w0]
    exact L.1
  exact ⟨_, Prog.mem_bind.2 ⟨_, Or.inr ⟨rfl, rfl, rfl⟩, rfl⟩⟩

end Dense

section Packed

open NSOrbit NSOrbit.KitFloat Common
open scoped BigOperators ComplexConjugate Matrix
open Cells (qf herm scatter sel ElimIneq)


open elimination.stored_forms (SUM_FACTOR)

open arith.residue_product (exact_pow2)

open arith.kernels.residue_product (parts pow2i pow2i_val rintZ word_int nearest_int128 ModPlan CrtTables BytesGood
  plan_product digit38 exactly)

open elimination.kernels.factor (reconstruct pack_rows)

open arith.kernels.front_kernels (Scaled)

open NSOrbit.LapRnd121Sums (Chain chain_le chain_sum)

/-! ## Line 814, 943, 1064: `reconstruct` is one subtraction -/

/-- The supplier of `Sub1`: `reconstruct.contract` with `alpha = -1` and `bits = 90`. `X + i Y` is the exact sum of the
products in units of `2^-180` (`ResidueSum.accumulate`), `z` the number subtracted, `|z| <= 1` by the row norms. -/
theorem reconstruct_sub (M : ArithModel) {L B V v : ℕ} {cx : Bool} {res : ℤ → BitVec 8} {p chan_stride : ℤ}
    {basis : ModPlan} {root : ℕ → ℕ} {X Y : ℤ} (c_hi c_lo : Fin (parts cx) → Float64Val)
    (tables : CrtTables cx L basis root) (size : V * parts cx ≤ 4) (v_lt : v < V)
    (bytes : ∀ m < basis.n_mod, BytesGood cx res p chan_stride basis root m v X Y) (two_digits : 2 ≤ L)
    (size_P : (2 : ℝ) ^ (B + 9) * (1 + (2 : ℝ) ^ (-20 : ℤ)) ≤ plan_product basis)
    (prod : ∀ l < L, basis.prod_digits l = exactly (digit38 (plan_product basis) l))
    (quot : (basis.quot1.IsFin ∧ 0 ≤ basis.quot1.val) ∧ (basis.quot2.IsFin ∧ 0 ≤ basis.quot2.val) ∧
      (basis.quot3.IsFin ∧ 0 ≤ basis.quot3.val))
    (b_plan : 180 ≤ B) (z : ℂ) (hz : ‖z‖ ≤ 1) (hX : (X : ℝ) = z.re * 2 ^ 180) (hY : (Y : ℝ) = z.im * 2 ^ 180)
    (good : ¬ (reconstruct M L cx V res p chan_stride basis 90 float64One.neg v c_hi c_lo).bad) :
    ∀ c : Fin (parts cx), Sub1 (part c z) (c_hi c, c_lo c)
      ((reconstruct M L cx V res p chan_stride basis 90 float64One.neg v c_hi c_lo).hi c,
        (reconstruct M L cx V res p chan_stride basis 90 float64One.neg v c_hi c_lo).lo c) := by
  intro c
  have size_of : ∀ (N : ℤ) (t : ℝ), |t| ≤ 1 → (N : ℝ) = t * 2 ^ 180 → |N| ≤ 2 ^ (2 * (90 : ℤ)).toNat := by
    intro N t ht hN
    have h : |(N : ℝ)| ≤ 2 ^ 180 := by
      rw [hN, abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ 180 by positivity)]
      exact mul_le_of_le_one_left (by positivity) ht
    have e : (2 * (90 : ℤ)).toNat = 180 := rfl
    rw [e]
    exact_mod_cast h
  have size_N : |X| ≤ 2 ^ (2 * (90 : ℤ)).toNat ∧ |Y| ≤ 2 ^ (2 * (90 : ℤ)).toNat :=
    ⟨size_of X z.re ((Complex.abs_re_le_norm z).trans hz) hX,
      size_of Y z.im ((Complex.abs_im_le_norm z).trans hz) hY⟩
  have neg1 : float64One.neg.IsFin ∧ float64One.neg.val = -1 := ⟨trivial, rfl⟩
  have h := elimination.kernels.factor.reconstruct.contract M (b := 90) (g := 0) (alpha := float64One.neg) c_hi c_lo
    tables size v_lt bytes two_digits size_P prod quot (by norm_num) (by omega)
    ⟨neg1.1, by rw [neg1.2]; norm_num⟩ (by norm_num) (by norm_num) size_N good c
  obtain ⟨h1, -, h3⟩ := h
  have hN : (((if c.val = 0 then X else Y : ℤ)) : ℝ) = part c z * 2 ^ 180 := by
    unfold part; split_ifs <;> assumption
  have hZ : float64One.neg.val * (((if c.val = 0 then X else Y : ℤ)) : ℝ) * (2 : ℝ) ^ (-(2 * (90 : ℤ)))
      = -part c z := by
    have e : (2 : ℝ) ^ (-(2 * (90 : ℤ))) = (2 ^ 180)⁻¹ := by norm_num
    rw [neg1.2, hN, e]
    field_simp
  refine ⟨fun f => ?_, fun z0 v0 => ?_⟩
  · obtain ⟨a, b, l, err, low⟩ := h1 f
    rw [hZ, abs_neg, ← sub_eq_add_neg] at err
    exact ⟨a, b, l, err, low⟩
  · have N0 : (if c.val = 0 then X else Y : ℤ) = 0 := by
      have : (((if c.val = 0 then X else Y : ℤ)) : ℝ) = 0 := by rw [hN, z0, zero_mul]
      exact_mod_cast this
    obtain ⟨e1, e2⟩ := Prod.mk.inj v0
    obtain ⟨a, b⟩ := h3 N0 e1 e2
    exact Prod.ext a b

/-! ## Line 796 and 1062: the shift of one diagonal entry -/

/-- `diag_shift` on a pair with one entry. -/
noncomputable def shiftEntry (M : ArithModel) {d : ℕ} (s : Float64Val) (V : DPair d) : Prog (DPair d) := do
  let r ← PackedFront.diag_shift M d 1 0 1 (fun _ => 0) (fun _ => s) float64One.neg
    (fun _ _ c => if h : c < d then (V ⟨c, h⟩).1 else float64Zero)
    (fun _ _ c => if h : c < d then (V ⟨c, h⟩).2 else float64Zero)
  pure fun c => (r.1 0 0 c.val, r.2 0 0 c.val)

private lemma shiftEntry_spec (M : ArithModel) {d : ℕ} (d0 : 0 < d) {s : Float64Val} {V W : DPair d}
    (out : W ∈ shiftEntry M s V) :
    (∀ c : Fin d, c.val = 0 → (W c).2.IsFin →
      s.IsFin ∧ val2 (W c) ≤ val2 (V c) - s.val ∧ |(W c).2.val| ≤ u * |(W c).1.val|) ∧
    (∀ c : Fin d, c.val ≠ 0 → W c = V c) := by
  unfold shiftEntry at out
  obtain ⟨⟨H', L'⟩, hr, e⟩ := Prog.mem_bind.1 out
  have e' := Prog.mem_pure.1 e
  subst e'
  have con := PackedFront.diag_shift.contract M d 1 0 1 (fun _ => 0) (fun _ => s)
    (fun _ _ c => if h : c < d then (V ⟨c, h⟩).1 else float64Zero)
    (fun _ _ c => if h : c < d then (V ⟨c, h⟩).2 else float64Zero) H' L' d0 hr
  refine ⟨fun c c0 f => ?_, fun c c1 => ?_⟩
  · have h1 := con.1 0 Nat.one_pos (le_refl 0) Nat.one_pos
    change (L' 0 0 0).IsFin → (if h : 0 < d then (V ⟨0, h⟩).1 else float64Zero).IsFin ∧
      (if h : 0 < d then (V ⟨0, h⟩).2 else float64Zero).IsFin ∧ s.IsFin ∧ (H' 0 0 0).IsFin ∧
      (H' 0 0 0).val + (L' 0 0 0).val ≤ (if h : 0 < d then (V ⟨0, h⟩).1 else float64Zero).val
        + (if h : 0 < d then (V ⟨0, h⟩).2 else float64Zero).val - s.val ∧
      |(L' 0 0 0).val| ≤ u * |(H' 0 0 0).val| at h1
    have ec : c = ⟨0, d0⟩ := Fin.ext c0
    subst ec
    obtain ⟨-, -, sf, -, le, low⟩ := h1 f
    rw [dif_pos d0, dif_pos d0] at le
    exact ⟨sf, le, low⟩
  · have h2 := con.2 0 0 c.val (by rintro ⟨-, -, -, -, h⟩; exact c1 h)
    simp only [c.isLt, dif_pos, Fin.eta] at h2
    exact Prod.ext h2.1 h2.2

/-- One chunk: lines 796, 814, 826-841. `C.elim` gets `r` of the row in the tile; below the tile it gets zeros, since
`rl` is new for every chunk (837). The model has one chain of `r`, as on one card. With several cards the sums of one
row stand in the `r` of several cards (for a tile row `elim` gives those of card 0, lines 827-830), and their sum over
the cards (line 1136) is not modelled. -/
noncomputable def PackedFront.pivot_tiles.chunk (M : ArithModel) {d : ℕ} (shift : Float64Val) (C : RowChunk d)
    (s : RowSums) : Prog (RowSums × (Fin C.nj → DPair d)) := do
  let V1 ← Prog.each (β := fun _ => DPair d) fun j =>
    if C.diag = some j then shiftEntry M shift (C.loaded j) else pure (C.loaded j)              -- 796
  let V2 ← Prog.each (β := fun _ => DPair d) fun j =>
    if 0 < C.j0 then C.sub j (V1 j) else pure (V1 j)                                           -- 814
  let o ← C.elim V2 (if C.tile then s.r else float64Zero) s.q                                  -- 828, 838
  let r ← C.cols (if C.tile then o.r else M.add_rn s.r o.r)                                    -- 841
  pure (⟨r, if C.tile then M.add_rn s.q o.q else o.q, max s.rounds (1 + o.rho)⟩, o.W)          -- 829, 834

noncomputable def PackedFront.pivot_tiles.loop (M : ArithModel) {d : ℕ} (shift : Float64Val) :
    List (RowChunk d) → RowSums → Prog (RowSums × List ((C : RowChunk d) × (Fin C.nj → DPair d)))
  | [], s => pure (s, [])
  | C :: Cs, s => do
    let o ← PackedFront.pivot_tiles.chunk M shift C s
    let rest ← PackedFront.pivot_tiles.loop M shift Cs o.1
    pure (rest.1, ⟨C, o.2⟩ :: rest.2)

/-- `PackedFront.pivot_tiles`, ONE STEP: one own row through all chunks, then the norm test. -/
noncomputable def PackedFront.pivot_tiles (M : ArithModel) {d : ℕ} (pending delta : Float64Val)
    (Cs : List (RowChunk d)) (r q : Float64Val) (rounds : ℕ) :
    Prog (RowSums × List ((C : RowChunk d) × (Fin C.nj → DPair d))) := do
  let o ← PackedFront.pivot_tiles.loop M (M.add_rn pending delta) Cs ⟨r, q, rounds⟩          -- 773
  Prog.require (Float64Val.le (M.mul_rn o.1.q SUM_FACTOR) (lit M (4 ^ 90)))                    -- 847
  pure o

/-- What the loop leaves at a place: the pair after the shift, the subtracted runs of columns and the last pair. -/
def Traced (M : ArithModel) {d : ℕ} (F : ℕ → ℕ → ℂ) (σ : ℕ → ℂ) (i : ℕ) (shift : Float64Val) (rounds : ℕ)
    (e : (C : RowChunk d) × (Fin C.nj → DPair d)) (j : Fin e.1.nj) : Prop :=
  ∃ (V1 : DPair d) (cuts : List (ℕ × ℕ)),
    (if e.1.diag = some j then V1 ∈ shiftEntry M shift (e.1.loaded j) else V1 = e.1.loaded j) ∧
    Chain cuts 0 (e.1.eb j) ∧ cuts ≠ [] ∧ cuts.length ≤ rounds ∧
    Subs (cuts.map fun x => update_Z F F σ x.1 x.2 (i, e.1.col j)) V1 (e.2 j)

private lemma chunk_step (M : ArithModel) {d : ℕ} {F : ℕ → ℕ → ℂ} {σ : ℕ → ℂ} {i : ℕ} {C : RowChunk d}
    (callees : Callees F σ i C) {shift : Float64Val} {s t : RowSums} {W : Fin C.nj → DPair d}
    (out : (t, W) ∈ PackedFront.pivot_tiles.chunk M shift C s) (few : s.rounds ≤ 2 ^ 21) :
    s.rounds ≤ t.rounds ∧ t.rounds ≤ 2 ^ 21 ∧
    (t.r.IsFin → s.r.IsFin ∧ ∀ j c, (W j c).1.IsFin) ∧
    (∀ n a S, Low n 0 S s.r → Up a S s.r → Low (n + 1) 0 (S + ((∑ j, absHi (W j)) + C.inT + C.colT)) t.r ∧
      Up (a + 2 ^ 32) (S + ((∑ j, absHi (W j)) + C.inT + C.colT)) t.r) ∧
    (∀ m l Q, Low m l Q s.q → Low (m + (C.nb + 1)) (l + C.nb) (Q + chunkSq F i C.j0 C.j1) t.q) ∧
    (∀ j, Traced M F σ i shift t.rounds ⟨C, W⟩ j) := by
  unfold PackedFront.pivot_tiles.chunk at out
  obtain ⟨V1, h1, out⟩ := Prog.mem_bind.1 out
  obtain ⟨V2, h2, out⟩ := Prog.mem_bind.1 out
  obtain ⟨o, ho, out⟩ := Prog.mem_bind.1 out
  obtain ⟨r, hr, out⟩ := Prog.mem_bind.1 out
  obtain ⟨et, eW⟩ := Prod.mk.inj (Prog.mem_pure.1 out)
  subst eW
  have tr : t.r = r := by rw [et]
  have tq : t.q = if C.tile then M.add_rn s.q o.q else o.q := by rw [et]
  have tn : t.rounds = max s.rounds (1 + o.rho) := by rw [et]
  have rho := callees.rho _ _ _ _ ho
  have col := callees.columns _ _ hr
  refine ⟨by rw [tn]; exact le_max_left _ _, by rw [tn]; exact max_le few (by omega), ?_, ?_, ?_, ?_⟩
  · intro f
    rw [tr] at f
    have f1 := col.1 f
    cases ht : C.tile
    · simp only [ht, Bool.false_eq_true, if_false] at f1 ho
      obtain ⟨a, b⟩ := add_rn_isFin_args M f1
      exact ⟨a, (callees.finite _ _ _ _ ho b).1⟩
    · simp only [ht, if_true] at f1 ho
      obtain ⟨g, gr⟩ := callees.finite _ _ _ _ ho f1
      exact ⟨gr, g⟩
  · intro n a S low up
    rw [tr]
    cases ht : C.tile
    · simp only [ht, Bool.false_eq_true, if_false] at ho col
      obtain ⟨l1, u1⟩ := callees.sums _ _ _ _ ho 0 0 0 Low.zero Up.zero
      simp only [zero_add] at l1 u1
      have l2 := Low.add_rn M low l1
      have u2 := Up.add_rn M low.1 l1.1 low.2.1 l1.2.1 up u1
      obtain ⟨c1, c2⟩ := col.2 (n + 1) (a + 2 ^ 24 + 1) _ l2 u2
      rw [add_assoc S] at c1 c2
      exact ⟨c1, c2.mono (by omega) c1.2.1⟩
    · simp only [ht, if_true] at ho col
      obtain ⟨l1, u1⟩ := callees.sums _ _ _ _ ho n a S low up
      obtain ⟨c1, c2⟩ := col.2 n (a + 2 ^ 24) _ l1 u1
      rw [add_assoc S] at c1 c2
      exact ⟨c1.mono (by omega) le_rfl, c2.mono (by omega) c1.2.1⟩
  · intro m l Q low
    rw [tq]
    cases ht : C.tile
    · exact (callees.restSq ht _ _ _ _ ho m l Q low).mono (by omega) le_rfl
    · exact Low.add_rn M low (callees.tileSq ht _ _ _ _ ho)
  · intro j
    obtain ⟨cuts, ch, len1, lenr, S⟩ := callees.subtracted _ _ _ _ ho j
    have first : if C.diag = some j then V1 j ∈ shiftEntry M shift (C.loaded j) else V1 j = C.loaded j := by
      have h := h1 j
      dsimp only at h
      by_cases hd : C.diag = some j
      · rw [if_pos hd] at h ⊢; exact h
      · rw [if_neg hd] at h ⊢; exact Prog.mem_pure.1 h
    have rounds : 1 + o.rho ≤ t.rounds := by rw [tn]; exact le_max_right _ _
    have sec := h2 j
    dsimp only at sec
    by_cases hj : 0 < C.j0
    · rw [if_pos hj] at sec
      refine ⟨V1 j, (0, C.j0) :: cuts, first, ⟨rfl, Nat.zero_le _, ch⟩, by simp, ?_, ?_⟩
      · rw [List.length_cons]; omega
      · exact ⟨V2 j, callees.sub hj _ _ _ sec, S⟩
    · rw [if_neg hj] at sec
      have j00 : C.j0 = 0 := by omega
      have e2 := Prog.mem_pure.1 sec
      refine ⟨V1 j, cuts, first, j00 ▸ ch, ?_, ?_, e2 ▸ S⟩
      · intro h; rw [h] at len1; simp at len1
      · change cuts.length ≤ t.rounds; omega

private lemma loop_step (M : ArithModel) {d : ℕ} {F : ℕ → ℕ → ℂ} {σ : ℕ → ℂ} {i : ℕ} (shift : Float64Val) :
    ∀ (Cs : List (RowChunk d)) (s t : RowSums) (res : List ((C : RowChunk d) × (Fin C.nj → DPair d))),
      (∀ C ∈ Cs, Callees F σ i C) → (t, res) ∈ PackedFront.pivot_tiles.loop M shift Cs s → s.rounds ≤ 2 ^ 21 →
      res.map Sigma.fst = Cs ∧ s.rounds ≤ t.rounds ∧ t.rounds ≤ 2 ^ 21 ∧
      (t.r.IsFin → s.r.IsFin ∧ ∀ e ∈ res, ∀ j c, (e.2 j c).1.IsFin) ∧
      (∀ n a S, Low n 0 S s.r → Up a S s.r → Low (n + Cs.length) 0 (S + rowSum res) t.r ∧
        Up (a + Cs.length * 2 ^ 32) (S + rowSum res) t.r) ∧
      (∀ m l Q, Low m l Q s.q → Low (m + (Cs.map fun C => C.nb + 1).sum) (l + (Cs.map fun C => C.nb).sum)
        (Q + (Cs.map fun C => chunkSq F i C.j0 C.j1).sum) t.q) ∧
      (∀ e ∈ res, ∀ j, Traced M F σ i shift t.rounds e j) := by
  intro Cs
  induction Cs with
  | nil =>
    intro s t res _ out few
    obtain ⟨et, er⟩ := Prod.mk.inj (Prog.mem_pure.1 out)
    subst et er
    refine ⟨rfl, le_rfl, few, fun f => ⟨f, by simp⟩, fun n a S l p => ?_, fun m l Q h => ?_, by simp⟩
    · simpa [rowSum] using And.intro l p
    · simpa using h
  | cons C Cs ih =>
    intro s t res callees out few
    unfold PackedFront.pivot_tiles.loop at out
    obtain ⟨⟨s1, W⟩, ho, out⟩ := Prog.mem_bind.1 out
    obtain ⟨⟨s2, rest⟩, hrest, out⟩ := Prog.mem_bind.1 out
    obtain ⟨et, er⟩ := Prod.mk.inj (Prog.mem_pure.1 out)
    subst et er
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := chunk_step M (callees C (by simp)) ho few
    obtain ⟨b0, b1, b2, b3, b4, b5, b6⟩ := ih s1 t rest (fun C' h => callees C' (List.mem_cons_of_mem _ h)) hrest a2
    have rs : rowSum (⟨C, W⟩ :: rest) = ((∑ j, absHi (W j)) + C.inT + C.colT) + rowSum rest := by
      unfold rowSum; rw [List.map_cons, List.sum_cons]
    refine ⟨by rw [List.map_cons, b0], a1.trans b1, b2, fun f => ?_, fun n a S l p => ?_, fun m l Q h => ?_,
      fun e he j => ?_⟩
    · obtain ⟨f1, g⟩ := b3 f
      obtain ⟨f0, g0⟩ := a3 f1
      refine ⟨f0, fun e he => ?_⟩
      rcases List.mem_cons.1 he with rfl | he
      · exact g0
      · exact g e he
    · obtain ⟨l1, p1⟩ := a4 n a S l p
      obtain ⟨l2, p2⟩ := b4 _ _ _ l1 p1
      rw [rs, List.length_cons, ← add_assoc S]
      exact ⟨l2.mono (by omega) le_rfl, p2.mono (by rw [add_mul, one_mul]; omega) l2.2.1⟩
    · have h2 := b5 _ _ _ (a5 m l Q h)
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
        ← add_assoc m, ← add_assoc l, ← add_assoc Q]
      exact h2
    · rcases List.mem_cons.1 he with rfl | he
      · obtain ⟨V1, cuts, c1, c2, c3, c4, c5⟩ := a6 j
        exact ⟨V1, cuts, c1, c2, c3, c4.trans b1, c5⟩
      · exact b6 e he j

/-- A result exists if every chunk step has one and the norm test passes. -/
theorem PackedFront.pivot_tiles.exists_result (M : ArithModel) {d : ℕ} (pending delta : Float64Val)
    (Cs : List (RowChunk d)) (r q : Float64Val) (rounds : ℕ)
    (loop : ∃ o, o ∈ PackedFront.pivot_tiles.loop M (M.add_rn pending delta) Cs ⟨r, q, rounds⟩)
    (test : ∀ o ∈ PackedFront.pivot_tiles.loop M (M.add_rn pending delta) Cs ⟨r, q, rounds⟩,
      Float64Val.le (M.mul_rn o.1.q SUM_FACTOR) (lit M (4 ^ 90))) :
    ∃ o, o ∈ PackedFront.pivot_tiles M pending delta Cs r q rounds :=
  Prog.exists_bind loop fun o h => Prog.exists_bind (Prog.exists_require (test o h)) fun _ _ => Prog.exists_pure _

/-- **`PackedFront.pivot_tiles`** (lines 761-848; page), one own row `i`, `K` pivot columns, `d = cx + 1`.
1. The row of `F` has Euclidean norm at most 1 (line 847).
2. `r` has the exact amount `rowSum` added, with at most one rounding to nearest for each chunk (`Low`, `Up`): for
every chunk the sum of `|W.hi|_1` of the row, `inT` (a tile row: its column of the tile below the diagonal) and `colT`
(the column sums of the passes below the tile). The column sums that `rows_of_x` adds into `r` of a pivot row later
(line 948) are in no theorem of this file.
3. `rounds` only grows.
4. For every place: with `x` the exact entry, `N` parts, the pair as loaded and `z` the whole product of the two rows
(columns up to the end of the block of the place), `x - [diagonal] v' - z` is the last pair up to
`d u^2 (25 N + 11 rounds)`, with `v' >= RN(pending + delta)`. The diagonal bound needs `|W| <= 4.01`.
Suppliers. `callees`: see `Callees`; `sub` from `reconstruct_sub` (`elimination.packed_front.callees_sub`), `inRest`
and `inT` from the two calls of `abs_sums` in the sweep (`factor.py:266, 279-280, 293`), the other fields of `elim` from
`eliminate`, `columns` from the passes below the tile. For the model of the sweep the files `Audit/Common/SweepLink*`
prove the fields, but `sub`. `cover`: the chunks. `qin`, counts: the squares of earlier calls; blocks plus
chunks are at most `2^20`. At a place: the norm of the partner row (conclusion 1 of its row), the load bound and the
word bound (`_Prefetch._load`, and `amax <= 8 d`, tested by `conclude`), `t.r.IsFin` (`conclude`, line 1148). -/
theorem PackedFront.pivot_tiles.contract (M : ArithModel) {d : ℕ} (d1 : 1 ≤ d) (d2 : d ≤ 2) (F : ℕ → ℕ → ℂ)
    (σ : ℕ → ℂ) (i K : ℕ) (signs : ∀ c, ‖σ c‖ ≤ 1 ∧ (σ c).im = 0) (pending delta r q : Float64Val) (rounds : ℕ)
    (Cs : List (RowChunk d)) (callees : ∀ C ∈ Cs, Callees F σ i C)
    (cover : Chain (Cs.map fun C => (C.j0, C.j1)) 0 K) (few : rounds ≤ 2 ^ 21) {n0 l0 : ℕ} {Q : ℝ}
    (qin : Low n0 l0 Q q) (ncount : n0 + (Cs.map fun C => C.nb + 1).sum ≤ 2 ^ 20)
    (lcount : l0 + (Cs.map fun C => C.nb).sum ≤ 2 ^ 20) (t : RowSums)
    (res : List ((C : RowChunk d) × (Fin C.nj → DPair d)))
    (out : (t, res) ∈ PackedFront.pivot_tiles M pending delta Cs r q rounds) :
    ∑ c ∈ Finset.range K, ‖F i c‖ ^ 2 ≤ 1 ∧
    res.map Sigma.fst = Cs ∧ rounds ≤ t.rounds ∧ t.rounds ≤ 2 ^ 21 ∧
    (∀ n a S, Low n 0 S r → Up a S r → Low (n + Cs.length) 0 (S + rowSum res) t.r ∧
      Up (a + Cs.length * 2 ^ 32) (S + rowSum res) t.r) ∧
    (∀ e ∈ res, ∀ j : Fin e.1.nj, ∀ (x : Fin d → ℝ) (N : ℕ),
      ∑ c ∈ Finset.range K, ‖F (e.1.col j) c‖ ^ 2 ≤ 1 →
      ∑ c, |x c - val2 (e.1.loaded j c)| ≤ d * u ^ 2 * (25 * N) →
      ∑ c, (|(e.1.loaded j c).1.val| + |(e.1.loaded j c).2.val|) ≤ 8 * d * (1 + 2 ^ (-50 : ℤ)) →
      t.r.IsFin →
      (e.1.diag ≠ some j → OffPlace x (update_Z F F σ 0 (e.1.eb j) (i, e.1.col j)) (e.2 j)
        (d * u ^ 2 * (25 * N + 11 * t.rounds))) ∧
      (e.1.diag = some j → e.1.col j = i →
        (∀ c : Fin d, c.val ≠ 0 → e.1.loaded j c = (float64Zero, float64Zero) ∧ x c = 0) →
        DiagPlace x (update_Z F F σ 0 (e.1.eb j) (i, e.1.col j)) (M.add_rn pending delta) (e.2 j)
          (d * u ^ 2 * (25 * N + 11 * t.rounds)))) := by
  unfold PackedFront.pivot_tiles at out
  obtain ⟨⟨t', res'⟩, hl, out⟩ := Prog.mem_bind.1 out
  obtain ⟨_, test, out⟩ := Prog.mem_bind.1 out
  obtain ⟨et, er⟩ := Prod.mk.inj (Prog.mem_pure.1 out)
  subst et er
  have test' : Float64Val.le (M.mul_rn t.q SUM_FACTOR) (lit M (4 ^ 90)) := test
  obtain ⟨a0, a1, a2, a3, a4, a5, a6⟩ := loop_step M _ Cs ⟨r, q, rounds⟩ t res callees hl few
  have norm := row_norm M cover qin.2.1 (a5 _ _ _ qin) ncount lcount test'
  refine ⟨norm, a0, a1, a2, a4, fun e he j x N partner load words rf => ?_⟩
  obtain ⟨V1, cuts, first, ch, ne, len, S⟩ := a6 e he j
  have wf := (a3 rf).2 e he j
  have eC : e.1 ∈ Cs := by rw [← a0]; exact List.mem_map_of_mem he
  have eK : e.1.eb j ≤ K :=
    ((callees _ eC).ends j).trans (chain_mem_le cover (e.1.j0, e.1.j1) (List.mem_map.2 ⟨e.1, eC, rfl⟩))
  have small := small_update (j := e.1.col j) (fun c => (signs c).1) norm partner eK ch
  have len' : (cuts.map fun x => update_Z F F σ x.1 x.2 (i, e.1.col j)).length ≤ 2 ^ 22 := by
    rw [List.length_map]; omega
  have ne' : (cuts.map fun x => update_Z F F σ x.1 x.2 (i, e.1.col j)) ≠ [] := by simpa using ne
  have total := update_sum (F := F) (σ := σ) (p := (i, e.1.col j)) ch
  have B : d * u ^ 2 * (25 * N) + d * u ^ 2 * (11 * ((cuts.map fun x => update_Z F F σ x.1 x.2 (i, e.1.col j)).length))
      ≤ d * u ^ 2 * (25 * N + 11 * t.rounds) := by
    rw [List.length_map, mul_add (d * u ^ 2 : ℝ)]
    have l : (cuts.length : ℝ) ≤ t.rounds := by exact_mod_cast len
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left l (by norm_num)) (by positivity))
  refine ⟨fun nd => ?_, fun dg ci imag => ?_⟩
  · rw [if_neg nd] at first
    subst first
    rw [← total]
    exact place_off d1 d2 S ne' small len' wf words x load B
  · rw [if_pos dg] at first
    have sp := shiftEntry_spec M (show 0 < d by omega) first
    rw [← total]
    refine place_diag d1 d2 S ne' small len' wf _ sp.1 sp.2 x imag (fun z hz => ?_) load B
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hz
    rw [ci]
    exact update_im (fun c => (signs c).2) _ _

/-! ## `rows_of_x`, lines 893-969 -/

/-- Line 925 for the places of every chunk. -/
noncomputable def PackedFront.rows_of_x.scaled {d : ℕ} (scale : DPair d → Prog (DPair d)) :
    List (RowChunk d) → Prog (List (RowChunk d))
  | [] => pure []
  | C :: Cs => do
    let V ← Prog.each (β := fun _ => DPair d) fun j => scale (C.loaded j)
    let rest ← PackedFront.rows_of_x.scaled scale Cs
    pure ({ C with loaded := V } :: rest)

/-- The chunks of one own row of `R`: lines 943 and 947. `s.r` is the running sum `rl` (928), which goes through all
chunks. No shift and no column sums: at this step no row further down adds into a row of `R`. -/
noncomputable def PackedFront.rows_of_x.loop (M : ArithModel) {d : ℕ} :
    List (RowChunk d) → RowSums → Prog (RowSums × List ((C : RowChunk d) × (Fin C.nj → DPair d)))
  | [], s => pure (s, [])
  | C :: Cs, s => do
    let V ← Prog.each (β := fun _ => DPair d) fun j =>
      if 0 < C.j0 then C.sub j (C.loaded j) else pure (C.loaded j)                             -- 943
    let o ← C.elim V s.r s.q                                                                   -- 947
    let rest ← PackedFront.rows_of_x.loop M Cs ⟨o.r, o.q, max s.rounds (1 + o.rho)⟩
    pure (rest.1, ⟨C, o.W⟩ :: rest.2)

/-- `PackedFront.rows_of_x`, ONE STEP: one own row `i` of `R`. `p` is the proposed exponent; `scale` is `scale_pow2`
with `2^-e2` on one entry; `addends`: `expo` and `pos_d` of each part. `rl` starts at 0 (928) and is added to `r` once,
after the last chunk (951). -/
noncomputable def PackedFront.rows_of_x (M : ArithModel) {d : ℕ}
    (forms : List (ℕ → Option (Float64Val × ℤ))) (e : ℕ → ℤ) (i : ℕ) (p : ℤ) (amax : Float64Val)
    (scale : DPair d → Prog (DPair d)) (addends : List ((ℕ → ℤ) × (ℕ → ℕ))) (Cs : List (RowChunk d))
    (r q : Float64Val) (rounds : ℕ) : Prog (XOut d) := do
  let e2 : ℤ := max p 0                                                                          -- 922-923
  let Cs' ← PackedFront.rows_of_x.scaled scale Cs                                                -- 925
  let amax' := M.mul_rn amax (exact_pow2 (-e2))                                                  -- 926
  let o ← PackedFront.rows_of_x.loop M Cs' ⟨float64Zero, q, rounds⟩                             -- 928-949
  let r' := M.add_rn r o.1.r                                                                     -- 951
  let pending := pending_surplus M forms (fun k => if k = i then e k + e2 else e k) i            -- 963, 967
  Prog.require (Float64Val.le (M.mul_rn o.1.q SUM_FACTOR) (lit M (4 ^ 90)))                    -- 968
  pure ⟨⟨r', o.1.q, o.1.rounds⟩, o.2, amax', e i + e2, pending,
    addends.map fun S x => S.1 x - (if S.2 x = i then e (S.2 x) + e2 else e (S.2 x))⟩                     -- 966

private lemma rows_loop_step (M : ArithModel) {d : ℕ} {F : ℕ → ℕ → ℂ} {σ : ℕ → ℂ} {i : ℕ} :
    ∀ (Cs : List (RowChunk d)) (s t : RowSums) (res : List ((C : RowChunk d) × (Fin C.nj → DPair d))),
      (∀ C ∈ Cs, Callees F σ i C) → (∀ C ∈ Cs, C.tile = false) → (∀ C ∈ Cs, C.colT = 0) →
      (∀ C ∈ Cs, C.diag = none) → (t, res) ∈ PackedFront.rows_of_x.loop M Cs s → s.rounds ≤ 2 ^ 21 →
      res.map Sigma.fst = Cs ∧ s.rounds ≤ t.rounds ∧ t.rounds ≤ 2 ^ 21 ∧
      (t.r.IsFin → s.r.IsFin ∧ ∀ e ∈ res, ∀ j c, (e.2 j c).1.IsFin) ∧
      (∀ n a S, Low n 0 S s.r → Up a S s.r → Low n 0 (S + rowSum res) t.r ∧
        Up (a + Cs.length * 2 ^ 24) (S + rowSum res) t.r) ∧
      (∀ m l Q, Low m l Q s.q → Low (m + (Cs.map fun C => C.nb + 1).sum) (l + (Cs.map fun C => C.nb).sum)
        (Q + (Cs.map fun C => chunkSq F i C.j0 C.j1).sum) t.q) ∧
      (∀ e ∈ res, ∀ j, Traced M F σ i float64Zero t.rounds e j) := by
  intro Cs
  induction Cs with
  | nil =>
    intro s t res _ _ _ _ out few
    obtain ⟨et, er⟩ := Prod.mk.inj (Prog.mem_pure.1 out)
    subst et er
    refine ⟨rfl, le_rfl, few, fun f => ⟨f, by simp⟩, fun n a S l p => ?_, fun m l Q h => ?_, by simp⟩
    · simpa [rowSum] using And.intro l p
    · simpa using h
  | cons C Cs ih =>
    intro s t res callees below nocol nodiag out few
    unfold PackedFront.rows_of_x.loop at out
    obtain ⟨V, hV, out⟩ := Prog.mem_bind.1 out
    obtain ⟨o, ho, out⟩ := Prog.mem_bind.1 out
    obtain ⟨⟨s2, rest⟩, hrest, out⟩ := Prog.mem_bind.1 out
    obtain ⟨et, er⟩ := Prod.mk.inj (Prog.mem_pure.1 out)
    subst et er
    have g := callees C (by simp)
    have rho := g.rho _ _ _ _ ho
    obtain ⟨b0, b1, b2, b3, b4, b5, b6⟩ := ih ⟨o.r, o.q, max s.rounds (1 + o.rho)⟩ t rest
      (fun C' h => callees C' (List.mem_cons_of_mem _ h)) (fun C' h => below C' (List.mem_cons_of_mem _ h))
      (fun C' h => nocol C' (List.mem_cons_of_mem _ h)) (fun C' h => nodiag C' (List.mem_cons_of_mem _ h)) hrest
      (max_le few (by omega))
    have rs : rowSum (⟨C, o.W⟩ :: rest) = ((∑ j, absHi (o.W j)) + C.inT + C.colT) + rowSum rest := by
      unfold rowSum; rw [List.map_cons, List.sum_cons]
    rw [nocol C (by simp), add_zero] at rs
    refine ⟨by rw [List.map_cons, b0], (le_max_left _ _).trans b1, b2, fun f => ?_, fun n a S l p => ?_,
      fun m l Q h => ?_, fun e he j => ?_⟩
    · obtain ⟨f1, gr⟩ := b3 f
      obtain ⟨gW, f0⟩ := g.finite _ _ _ _ ho f1
      refine ⟨f0, fun e he => ?_⟩
      rcases List.mem_cons.1 he with rfl | he
      · exact gW
      · exact gr e he
    · obtain ⟨l1, p1⟩ := g.sums _ _ _ _ ho n a S l p
      obtain ⟨l2, p2⟩ := b4 _ _ _ l1 p1
      rw [rs, List.length_cons, ← add_assoc S]
      exact ⟨l2, p2.mono (by rw [add_mul, one_mul]; omega) l2.2.1⟩
    · have g2 := g.restSq (below C (by simp)) _ _ _ _ ho m l Q h
      have h2 := b5 _ _ _ (g2.mono (show m + C.nb ≤ m + (C.nb + 1) by omega) le_rfl)
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
        ← add_assoc m, ← add_assoc l, ← add_assoc Q]
      exact h2
    · rcases List.mem_cons.1 he with rfl | he
      · have nd : C.diag ≠ some j := by rw [nodiag C (by simp)]; simp
        have first : if C.diag = some j then C.loaded j ∈ shiftEntry M float64Zero (C.loaded j)
            else C.loaded j = C.loaded j := by rw [if_neg nd]
        obtain ⟨cuts, ch, len1, lenr, S⟩ := g.subtracted _ _ _ _ ho j
        have rounds : 1 + o.rho ≤ t.rounds := (le_max_right _ _).trans b1
        have sec := hV j
        dsimp only at sec
        by_cases hj : 0 < C.j0
        · rw [if_pos hj] at sec
          refine ⟨C.loaded j, (0, C.j0) :: cuts, first, ⟨rfl, Nat.zero_le _, ch⟩, by simp, ?_, ?_⟩
          · rw [List.length_cons]; omega
          · exact ⟨V j, g.sub hj _ _ _ sec, S⟩
        · rw [if_neg hj] at sec
          have j00 : C.j0 = 0 := by omega
          have e2 := Prog.mem_pure.1 sec
          refine ⟨C.loaded j, cuts, first, j00 ▸ ch, ?_, ?_, e2 ▸ S⟩
          · intro h; rw [h] at len1; simp at len1
          · omega
      · exact b6 e he j

private lemma scaled_spec {d : ℕ} (scale : DPair d → Prog (DPair d)) :
    ∀ (Cs Cs' : List (RowChunk d)), Cs' ∈ PackedFront.rows_of_x.scaled scale Cs →
      (∀ C' ∈ Cs', ∃ C ∈ Cs, ∃ V : Fin C.nj → DPair d, (∀ j, V j ∈ scale (C.loaded j)) ∧
        C' = { C with loaded := V }) ∧
      Cs'.map (fun C => (C.j0, C.j1)) = Cs.map (fun C => (C.j0, C.j1)) ∧
      Cs'.map (fun C => C.nb) = Cs.map (fun C => C.nb) := by
  intro Cs
  induction Cs with
  | nil =>
    intro Cs' h
    have e := Prog.mem_pure.1 h
    subst e
    simp
  | cons C Cs ih =>
    intro Cs' h
    unfold PackedFront.rows_of_x.scaled at h
    obtain ⟨V, hV, h⟩ := Prog.mem_bind.1 h
    obtain ⟨rest, hr, h⟩ := Prog.mem_bind.1 h
    have e := Prog.mem_pure.1 h
    subst e
    obtain ⟨a, b, c⟩ := ih rest hr
    refine ⟨fun C' hC' => ?_, by rw [List.map_cons, List.map_cons, b], by rw [List.map_cons, List.map_cons, c]⟩
    rcases List.mem_cons.1 hC' with rfl | hC'
    · exact ⟨C, by simp, V, hV, rfl⟩
    · obtain ⟨C0, m, V0, h0, e0⟩ := a C' hC'
      exact ⟨C0, List.mem_cons_of_mem _ m, V0, h0, e0⟩

/-- The scaling of one row (conclusion 5 of the page): the loaded pair in the final scale. -/
private lemma scaled_entry (M : ArithModel) {d : ℕ} (d1 : 1 ≤ d) (d2 : d ≤ 2) {e2 : ℤ} {V V' W : DPair d}
    (e0 : 0 ≤ e2) (e900 : e2 ≤ 900)
    (sc : ∀ c, Scaled M false (-e2) (V c).1 (V' c).1 ∧ Scaled M false (-e2) (V c).2 (V' c).2)
    {zs : List ℂ} (S : Subs zs V' W) (ne : zs ≠ []) (wf : ∀ c, (W c).1.IsFin) (x : Fin d → ℝ) (N : ℕ)
    {amax : Float64Val} (af : amax.IsFin) (a0 : 0 ≤ amax.val)
    (load : ∑ c, |x c - val2 (V c)| ≤ N * (3 * u ^ 2 * (1 + 4 * u)) * amax.val)
    (words : ∑ c, (|(V c).1.val| + |(V c).2.val|) ≤ (1 + 2 ^ (-51 : ℤ)) * amax.val)
    (test : Float64Val.le (M.mul_rn amax (exact_pow2 (-e2))) (lit M (8 * (d : ℝ)))) :
    ∑ c, |x c * (2 : ℝ) ^ (-e2) - val2 (V' c)| ≤ d * u ^ 2 * (25 * N) + d * (2 : ℝ) ^ (-1074 : ℤ) ∧
    ∑ c, (|(V' c).1.val| + |(V' c).2.val|) ≤ 8 * d * (1 + 2 ^ (-50 : ℤ)) := by
  have dr1 : (1 : ℝ) ≤ d := by exact_mod_cast d1
  have dr2 : (d : ℝ) ≤ 2 := by exact_mod_cast d2
  have pw : (0 : ℝ) < (2 : ℝ) ^ (-e2) := by positivity
  have each : ∀ c, |(V' c).1.val - (V c).1.val * (2 : ℝ) ^ (-e2)| ≤ (2 : ℝ) ^ (-1075 : ℤ) ∧
      |(V' c).2.val - (V c).2.val * (2 : ℝ) ^ (-e2)| ≤ (2 : ℝ) ^ (-1075 : ℤ) := by
    intro c
    have ends := Subs1.ends (wf c) (show zs.map (part c) ≠ [] by simpa using ne) (S.parts c)
    have one : ∀ x y : Float64Val, Scaled M false (-e2) x y → y.IsFin →
        |y.val - x.val * (2 : ℝ) ^ (-e2)| ≤ (2 : ℝ) ^ (-1075 : ℤ) := by
      intro x y h yf
      have yf' := yf
      rw [h.1] at yf'
      obtain ⟨-, -, h2⟩ := h.2 (mul_rn_isFin_args M yf').1
      rcases h2 with h2 | ⟨-, -, -, -, h2⟩
      · rw [h2, sub_self, abs_zero]; positivity
      · exact h2
    exact ⟨one _ _ (sc c).1 ends.1, one _ _ (sc c).2 ends.2.1⟩
  have half : (2 : ℝ) ^ (-1075 : ℤ) + 2 ^ (-1075 : ℤ) = 2 ^ (-1074 : ℤ) := by
    rw [show (-1074 : ℤ) = -1075 + 1 by norm_num, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
  -- the tested product
  have pe := (arith.residue_product.exact_pow2.contract (-e2)).1 (by omega) (by omega)
  have eight : IsFloat64 (8 * (d : ℝ)) := by
    have : d = 1 ∨ d = 2 := by omega
    rcases this with rfl | rfl
    · rw [show (8 : ℝ) * ((1 : ℕ) : ℝ) = 2 ^ (3 : ℤ) by norm_num]
      exact isFloat64_zpow (by norm_num) (by norm_num)
    · rw [show (8 : ℝ) * ((2 : ℕ) : ℝ) = 2 ^ (4 : ℤ) by norm_num]
      exact isFloat64_zpow (by norm_num) (by norm_num)
  have lv : lit M (8 * (d : ℝ)) = .finite (8 * (d : ℝ)) eight := roundRNVal_eq_self M eight
  have pn : NonNegOrInf (M.mul_rn amax (exact_pow2 (-e2))) :=
    nonNegOrInf_mul_rn M (nonNegOrInf_of_fin af a0) (arith.residue_product.exact_pow2.contract (-e2)).2.2.2.1
  rw [lv] at test
  obtain ⟨mf, mv⟩ := le_fin test trivial pn
  have mv' : (M.mul_rn amax (exact_pow2 (-e2))).val ≤ 8 * (d : ℝ) := mv
  rw [mul_rn_val M mf, pe.2] at mv'
  have A0 : 0 ≤ amax.val * (2 : ℝ) ^ (-e2) := mul_nonneg a0 pw.le
  have r := rn_ge M A0
  have eta : etaMin / 2 ≤ (2 : ℝ) ^ (-1000 : ℤ) := by
    have h : etaMin ≤ (2 : ℝ) ^ (-1000 : ℤ) := by
      unfold etaMin
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have : 0 ≤ etaMin := by unfold etaMin; positivity
    linarith
  obtain ⟨A, hA⟩ : ∃ A, A = amax.val * (2 : ℝ) ^ (-e2) := ⟨_, rfl⟩
  rw [← hA] at A0 r mv'
  have u0 : (0 : ℝ) ≤ u := u_nonneg
  have u1 : u ≤ 1 / 2 := by unfold u; norm_num
  have tiny : ∀ z : ℤ, z ≤ -106 → (2 : ℝ) ^ z ≤ u ^ 2 := by
    intro z hz
    have e : u ^ 2 = (2 : ℝ) ^ (-106 : ℤ) := by unfold u; norm_num
    rw [e]; exact zpow_le_zpow_right₀ (by norm_num) hz
  have big : A ≤ 8 * (d : ℝ) * (1 + 3 * u) := by
    have h : (1 - u) * A ≤ 8 * (d : ℝ) + u ^ 2 := by
      have := tiny (-1000) (by norm_num)
      linarith
    have a := mul_le_mul_of_nonneg_right h (show (0 : ℝ) ≤ 1 + 2 * u by linarith)
    have b := mul_nonneg (mul_nonneg u0 (show (0 : ℝ) ≤ 1 - 2 * u by linarith)) A0
    have c : u ^ 2 * (1 + 2 * u) ≤ 8 * (d : ℝ) * u := by
      have h1 : u * (1 + 2 * u) ≤ 8 * (d : ℝ) := by
        have : u * (1 + 2 * u) ≤ 1 / 2 * 2 := mul_le_mul u1 (by linarith) (by linarith) (by norm_num)
        linarith
      have := mul_le_mul_of_nonneg_left h1 u0
      nlinarith
    have d2u : 0 ≤ (d : ℝ) * u ^ 2 := by positivity
    nlinarith
  refine ⟨?_, ?_⟩
  · have t : ∀ c, |x c * (2 : ℝ) ^ (-e2) - val2 (V' c)|
        ≤ |x c - val2 (V c)| * (2 : ℝ) ^ (-e2) + (2 : ℝ) ^ (-1074 : ℤ) := by
      intro c
      have e : x c * (2 : ℝ) ^ (-e2) - val2 (V' c)
          = (x c - val2 (V c)) * (2 : ℝ) ^ (-e2)
            - (((V' c).1.val - (V c).1.val * (2 : ℝ) ^ (-e2))
              + ((V' c).2.val - (V c).2.val * (2 : ℝ) ^ (-e2))) := by unfold val2; ring
      rw [e, ← half]
      refine (abs_sub _ _).trans (add_le_add (by rw [abs_mul, abs_of_pos pw]) ?_)
      exact (abs_add_le _ _).trans (add_le_add (each c).1 (each c).2)
    refine (Finset.sum_le_sum fun c _ => t c).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine add_le_add ?_ le_rfl
    refine (mul_le_mul_of_nonneg_right load pw.le).trans ?_
    rw [mul_assoc, ← hA]
    have h : 3 * (1 + 4 * u) * A ≤ 25 * d := by
      refine (mul_le_mul_of_nonneg_left big (show (0 : ℝ) ≤ 3 * (1 + 4 * u) by linarith)).trans ?_
      have n : 24 * (1 + 4 * u) * (1 + 3 * u) ≤ 25 := by norm_num [u]
      have := mul_le_mul_of_nonneg_left n (show (0 : ℝ) ≤ d by positivity)
      linarith
    have := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ (N : ℝ) * u ^ 2 by positivity)
    linarith
  · have t : ∀ c, |(V' c).1.val| + |(V' c).2.val|
        ≤ (|(V c).1.val| + |(V c).2.val|) * (2 : ℝ) ^ (-e2) + (2 : ℝ) ^ (-1074 : ℤ) := by
      intro c
      have one : ∀ a b : ℝ, |a - b * (2 : ℝ) ^ (-e2)| ≤ (2 : ℝ) ^ (-1075 : ℤ) →
          |a| ≤ |b| * (2 : ℝ) ^ (-e2) + (2 : ℝ) ^ (-1075 : ℤ) := by
        intro a b h
        have s := abs_sub_abs_le_abs_sub a (b * (2 : ℝ) ^ (-e2))
        rw [abs_mul, abs_of_pos pw] at s
        linarith
      have h1 := one _ _ (each c).1
      have h2 := one _ _ (each c).2
      linarith
    refine (Finset.sum_le_sum fun c _ => t c).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_right words pw.le
    rw [mul_assoc, ← hA] at h1
    have h2 := mul_le_mul_of_nonneg_left big (show (0 : ℝ) ≤ 1 + 2 ^ (-51 : ℤ) by positivity)
    have h3 : (d : ℝ) * (2 : ℝ) ^ (-1074 : ℤ) ≤ d * u ^ 2 :=
      mul_le_mul_of_nonneg_left (tiny (-1074) (by norm_num)) (by positivity)
    refine (add_le_add (h1.trans h2) h3).trans ?_
    have n : (1 + (2 : ℝ) ^ (-51 : ℤ)) * (8 * (1 + 3 * u)) + u ^ 2 ≤ 8 * (1 + 2 ^ (-50 : ℤ)) := by norm_num [u]
    have := mul_le_mul_of_nonneg_left n (show (0 : ℝ) ≤ d by positivity)
    linarith

/-- **`PackedFront.rows_of_x`** (lines 893-969; page), one own row `i` of `R`, any proposal `p`.
1. The exponent grows by `e2 = max p 0 >= 0` (lines 923, 963), and the units of the parts belong to it (line 966).
2. The row of `F` has Euclidean norm at most 1 over all `K` columns (line 968).
3. `pending` is the bound of `pending_surplus` for the new exponent (line 967).
4. `r` has the exact amount `rowSum` added (the sums of `|W.hi|_1` of the row over all chunks) with ONE rounding to
nearest for the whole call (951); the other additions go upwards, at most `2^24` for each chunk.
5. For every place: the exact entry in the final scale, `x 2^-e2`, minus the whole product of the two rows is the last
pair up to `d u^2 (25 N + 11 rounds) + 2^-1073`.
Suppliers. `callees`: see `Callees` (`sub`: `reconstruct_sub`; the fields of `elim`: `eliminate`, proved for the model
of the sweep in `Audit/Common/SweepLinkRest.lean`). `nodiag`: a row of `R` meets no diagonal place in the pivot columns.
`below`: the rows of `R` stand below every tile (`factor.py:947-949`, second pass). `nocol`: at this step the column
sums go to the pivot rows (`self.r[j0:j1]`), none to a row of `R`. `inT = 0` follows from `below` by `inRest`.
`scaled`: `scale_pow2_kernel.contract` (no report). At a place: the load bound and the word bound (`_Prefetch._load`),
`amax <= 8 d` for the scaled `amax` (`conclude`, line 1135), `o.sums.r.IsFin` (line 1148). -/
theorem PackedFront.rows_of_x.contract (M : ArithModel) {d : ℕ} (d1 : 1 ≤ d) (d2 : d ≤ 2) (F : ℕ → ℕ → ℂ)
    (σ : ℕ → ℂ) (i K : ℕ) (signs : ∀ c, ‖σ c‖ ≤ 1) (forms : List (ℕ → Option (Float64Val × ℤ))) (e : ℕ → ℤ)
    (p : ℤ) (amax : Float64Val) (scale : DPair d → Prog (DPair d)) (addends : List ((ℕ → ℤ) × (ℕ → ℕ)))
    (Cs : List (RowChunk d)) (r q : Float64Val) (rounds : ℕ) (callees : ∀ C ∈ Cs, Callees F σ i C)
    (nodiag : ∀ C ∈ Cs, C.diag = none) (below : ∀ C ∈ Cs, C.tile = false) (nocol : ∀ C ∈ Cs, C.colT = 0)
    (scaled : ∀ V V', V' ∈ scale V → max p 0 ≤ 900 ∧ ∀ c,
      Scaled M false (-(max p 0)) (V c).1 (V' c).1 ∧ Scaled M false (-(max p 0)) (V c).2 (V' c).2)
    (cover : Chain (Cs.map fun C => (C.j0, C.j1)) 0 K) (few : rounds ≤ 2 ^ 21) {n0 l0 : ℕ} {Q : ℝ}
    (qin : Low n0 l0 Q q) (ncount : n0 + (Cs.map fun C => C.nb + 1).sum ≤ 2 ^ 20)
    (lcount : l0 + (Cs.map fun C => C.nb).sum ≤ 2 ^ 20) (o : XOut d)
    (out : o ∈ PackedFront.rows_of_x M forms e i p amax scale addends Cs r q rounds) :
    (o.e = e i + max p 0 ∧ e i ≤ o.e ∧
      o.units = addends.map fun S x => S.1 x - (if S.2 x = i then e (S.2 x) + max p 0 else e (S.2 x))) ∧
    ∑ c ∈ Finset.range K, ‖F i c‖ ^ 2 ≤ 1 ∧
    (o.pending = pending_surplus M forms (fun k => if k = i then e k + max p 0 else e k) i ∧
      ((∀ S ∈ forms, ∀ t, S i = some t → NonNegOrInf t.1) →
        (∀ S ∈ forms, ∀ t, S i = some t → -304 ≤ t.2 - (e i + max p 0) ∨ t.1.val ≤ 2 ^ (150 : ℤ)) →
        forms.length ≤ 2 ^ 20 → o.pending.IsFin →
        (1 + 2 ^ (-31 : ℤ)) * ((forms.filterMap fun S => S i).map
          fun t => t.1.val * (4 : ℝ) ^ (t.2 - (e i + max p 0))).sum ≤ o.pending.val)) ∧
    (rounds ≤ o.sums.rounds ∧ o.sums.rounds ≤ 2 ^ 21) ∧
    (∀ n a S, Low n 0 S r → Up a S r → Low (n + 1) 0 (S + rowSum o.res) o.sums.r ∧
      Up (a + Cs.length * 2 ^ 24 + 1) (S + rowSum o.res) o.sums.r) ∧
    (∀ entry ∈ o.res, ∃ C ∈ Cs, ∃ (V W : Fin C.nj → DPair d), entry = ⟨{ C with loaded := V }, W⟩ ∧
      ∀ j : Fin C.nj, ∀ (x : Fin d → ℝ) (N : ℕ),
        ∑ c ∈ Finset.range K, ‖F (C.col j) c‖ ^ 2 ≤ 1 →
        amax.IsFin → 0 ≤ amax.val →
        ∑ c, |x c - val2 (C.loaded j c)| ≤ N * (3 * u ^ 2 * (1 + 4 * u)) * amax.val →
        ∑ c, (|(C.loaded j c).1.val| + |(C.loaded j c).2.val|) ≤ (1 + 2 ^ (-51 : ℤ)) * amax.val →
        Float64Val.le o.amax (lit M (8 * (d : ℝ))) → o.sums.r.IsFin →
        OffPlace (fun c => x c * (2 : ℝ) ^ (-(max p 0))) (update_Z F F σ 0 (C.eb j) (i, C.col j)) (W j)
          (d * u ^ 2 * (25 * N + 11 * o.sums.rounds) + 2 ^ (-1073 : ℤ))) := by
  unfold PackedFront.rows_of_x at out
  obtain ⟨Cs', hs, out⟩ := Prog.mem_bind.1 out
  obtain ⟨⟨t, res⟩, hl, out⟩ := Prog.mem_bind.1 out
  obtain ⟨_, test, out⟩ := Prog.mem_bind.1 out
  have eo := Prog.mem_pure.1 out
  subst eo
  have test' : Float64Val.le (M.mul_rn t.q SUM_FACTOR) (lit M (4 ^ 90)) := test
  obtain ⟨back, cov, nbs⟩ := scaled_spec scale Cs Cs' hs
  have callees' : ∀ C' ∈ Cs', Callees F σ i C' := by
    intro C' h
    obtain ⟨C, m, V, -, rfl⟩ := back C' h
    have g := callees C m
    exact ⟨g.sub, g.rho, g.subtracted, g.finite, g.inRest, g.sums, g.tileSq, g.restSq, g.columns, g.ends⟩
  have back' : ∀ C' ∈ Cs', C'.tile = false ∧ C'.colT = 0 ∧ C'.diag = none := by
    intro C' h
    obtain ⟨C, m, V, -, rfl⟩ := back C' h
    exact ⟨below C m, nocol C m, nodiag C m⟩
  obtain ⟨a0, a1, a2, a3, a4, a5, a6⟩ := rows_loop_step M Cs' ⟨float64Zero, q, rounds⟩ t res callees'
    (fun C h => (back' C h).1) (fun C h => (back' C h).2.1) (fun C h => (back' C h).2.2) hl few
  have len : Cs'.length = Cs.length := by simpa using congrArg List.length nbs
  have s1 : (Cs'.map fun C => C.nb + 1) = Cs.map fun C => C.nb + 1 := by
    have := congrArg (List.map (· + 1)) nbs
    simpa [List.map_map, Function.comp_def] using this
  have norm : ∑ c ∈ Finset.range K, ‖F i c‖ ^ 2 ≤ 1 := by
    refine row_norm M (Cs := Cs') (by rw [cov]; exact cover) qin.2.1 (a5 _ _ _ qin) (by rw [s1]; exact ncount)
      (by rw [nbs]; exact lcount) test'
  refine ⟨⟨rfl, le_add_of_nonneg_right (le_max_right _ _), rfl⟩, norm, ⟨rfl, fun h1 h2 h3 h4 => ?_⟩, ⟨a1, a2⟩,
    fun n a S l u' => ?_, fun entry he => ?_⟩
  · have h := (pending_surplus.contract M forms (fun k => if k = i then e k + max p 0 else e k) i h1
      (by simpa using h2) h3 h4).2.1
    simpa using h
  · obtain ⟨l1, u1⟩ := a4 0 0 0 Low.zero Up.zero
    rw [len] at u1
    simp only [zero_add] at l1 u1
    exact ⟨Low.add_rn M l l1, Up.add_rn M l.1 l1.1 l.2.1 l1.2.1 u' u1⟩
  · obtain ⟨C', W⟩ := entry
    have eC : C' ∈ Cs' := by rw [← a0]; exact List.mem_map_of_mem he
    obtain ⟨C, m, V, hV, rfl⟩ := back C' eC
    refine ⟨C, m, V, W, rfl, fun j x N partner af am load words big8 rf => ?_⟩
    obtain ⟨V1, cuts, first, ch, ne, clen, S⟩ := a6 _ he j
    rw [if_neg (show ({ C with loaded := V } : RowChunk d).diag ≠ some j by
      change C.diag ≠ some j; rw [nodiag C m]; simp)] at first
    have eV : V1 = V j := first
    subst eV
    have tf : t.r.IsFin := (add_rn_isFin_args M (show (M.add_rn r t.r).IsFin from rf)).2
    have wf : ∀ c, (W j c).1.IsFin := (a3 tf).2 _ he j
    have sc := scaled (C.loaded j) (V j) (hV j)
    have eK : C.eb j ≤ K :=
      ((callees C m).ends j).trans (chain_mem_le cover (C.j0, C.j1) (List.mem_map.2 ⟨C, m, rfl⟩))
    have small := small_update (j := C.col j) signs norm partner eK ch
    have len' : (cuts.map fun x => update_Z F F σ x.1 x.2 (i, C.col j)).length ≤ 2 ^ 22 := by
      have : cuts.length ≤ t.rounds := clen
      rw [List.length_map]; omega
    have ne' : (cuts.map fun x => update_Z F F σ x.1 x.2 (i, C.col j)) ≠ [] := by simpa using ne
    have total := update_sum (F := F) (σ := σ) (p := (i, C.col j)) ch
    have se := scaled_entry M d1 d2 (le_max_right p 0) sc.1 sc.2 S ne' wf x N af am load words big8
    rw [← total]
    refine place_off d1 d2 S ne' small len' wf se.2 _ se.1 ?_
    rw [List.length_map]
    have l : (cuts.length : ℝ) ≤ t.rounds := by exact_mod_cast (show cuts.length ≤ t.rounds from clen)
    have h1 : d * u ^ 2 * (11 * (cuts.length : ℝ)) ≤ d * u ^ 2 * (11 * t.rounds) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left l (by norm_num)) (by positivity)
    have h2 : (d : ℝ) * (2 : ℝ) ^ (-1074 : ℤ) ≤ 2 ^ (-1073 : ℤ) := by
      have dr : (d : ℝ) ≤ 2 := by exact_mod_cast d2
      refine (mul_le_mul_of_nonneg_right dr (by positivity)).trans (le_of_eq ?_)
      rw [show (-1073 : ℤ) = -1074 + 1 by norm_num, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
    change _ ≤ d * u ^ 2 * (25 * N + 11 * t.rounds) + 2 ^ (-1073 : ℤ)
    rw [mul_add (d * u ^ 2 : ℝ)]
    linarith

/-! ## `schur_complement`, lines 971-1104 -/

/-- `PackedFront.schur_complement`, ONE STEP: one place `(i, j)`, `j ≤ i`, of `R × R`. `loaded`: the sum of the parts;
`diag` says `i = j`. The word of `pack_rows` is read at line 1147: here the call gives no result after a report. -/
noncomputable def PackedFront.schur_complement (M : ArithModel) {d : ℕ} (pending : Float64Val) (diag : Bool)
    (loaded : DPair d) (sub : DPair d → Prog (DPair d)) : Prog (DPair d × (Fin d → ℤ)) := do
  let V ← (if diag = true then shiftEntry M pending loaded else pure loaded : Prog (DPair d))    -- 1062
  let W ← sub V                                                                                 -- 1064
  Prog.require (∀ c, ¬ (pack_rows M 92 94 false true (W c).1 (W c).2).bad)                      -- 1093-1095
  pure (W, fun c => word_int 3 (pack_rows M 92 94 false true (W c).1 (W c).2).words)

/-- The range test of `pack_rows` bounds the high word by 4 (and a little). -/
private lemma pack_hi (M : ArithModel) {h l : Float64Val}
    (good : ¬ (pack_rows M 92 94 false true h l).bad) : |h.val| ≤ 4 + 1 / 2 ^ 90 := by
  have test : Float64Val.le (nearest_int128 M h (pow2i 92)).2.2.abs (pow2i 94) := by
    by_contra hc
    exact good ⟨rfl, Or.inl fun a => hc a.1⟩
  have s := pow2i_val (e := 92) (by norm_num) (by norm_num)
  have b := pow2i_val (e := 94) (by norm_num) (by norm_num)
  have fa : ∀ (y L : Float64Val), L.IsFin → Float64Val.le y.abs L → y.IsFin ∧ |y.val| ≤ L.val := by
    intro y L Lf h
    obtain ⟨c, hc, rfl⟩ := exists_finite_of_isFin Lf
    cases y with
    | finite a ha => exact ⟨trivial, h⟩
    | posInf => exact h.elim
    | negInf => exact h.elim
    | nan => exact h.elim
  obtain ⟨yf, yb⟩ := fa _ _ b.1 test
  rw [b.2] at yb
  have big : |(nearest_int128 M h (pow2i 92)).2.2.val| ≤ 2 ^ 124 :=
    yb.trans (le_trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show (94 : ℤ) ≤ 124 by norm_num))
      (le_of_eq (by norm_num)))
  have sa : |(pow2i 92).val| = (2 : ℝ) ^ (92 : ℤ) := by rw [s.2, abs_of_pos (by positivity)]
  obtain ⟨c, -, -⟩ := arith.kernels.residue_product.nearest_int128.contract M (x := h) (t := 92)
    (by norm_num) (by norm_num) s.1 sa rfl
  obtain ⟨-, yv, -, -, close, half, -⟩ := c yf big
  rw [s.2] at close yv
  have r : |h.val * (2 : ℝ) ^ (92 : ℤ)| ≤ 2 ^ (94 : ℤ) + 1 / 2 := by
    have t := abs_add_le (nearest_int128 M h (pow2i 92)).2.2.val
      (h.val * (2 : ℝ) ^ (92 : ℤ) - (nearest_int128 M h (pow2i 92)).2.2.val)
    rw [add_sub_cancel] at t
    refine t.trans (add_le_add yb ?_)
    rw [yv]
    exact close.trans half
  rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ (92 : ℤ) by positivity)] at r
  have e : (2 : ℝ) ^ (94 : ℤ) + 1 / 2 ≤ (4 + 1 / 2 ^ 90) * 2 ^ (92 : ℤ) := by norm_num
  exact le_of_mul_le_mul_right (r.trans e) (by positivity)

/-- **`PackedFront.schur_complement`** (lines 971-1104; page), one place `(i, j)` of `R × R`, `i`, `j` rows of the
factor, `K` pivot columns. `N c 2^-92` is what is stored. If the call returns:
1. both words of the pair `W` are finite, each part of `W` is within one unit `2^-92` of `N c`, and
`|N c| <= 2^94 + 2^93`;
2. off the diagonal: the exact entry `x` minus `(F J F*)_ij` is `W` up to `d u^2 (25 Np + 11)`;
3. on the diagonal: the same with an amount `v' >= pending` taken off, and the imaginary part is 0, in `W` and in `N`.
Suppliers. The norms: conclusion 1 of `pivot_tiles` and of `rows_of_x`. `sub`: `reconstruct_sub` (all chunks in one
subtraction). `load`, `words`: the sum of the parts (`Addend.add_into`, at most `Np` additions) and the test of `amax`
(`conclude`, line 1135). `imag`: diagonals of the parts are real. -/
theorem PackedFront.schur_complement.contract (M : ArithModel) {d : ℕ} (d1 : 1 ≤ d) (d2 : d ≤ 2) (F : ℕ → ℕ → ℂ)
    (σ : ℕ → ℂ) (i j K : ℕ) (signs : ∀ c, ‖σ c‖ ≤ 1 ∧ (σ c).im = 0)
    (row_i : ∑ c ∈ Finset.range K, ‖F i c‖ ^ 2 ≤ 1) (row_j : ∑ c ∈ Finset.range K, ‖F j c‖ ^ 2 ≤ 1)
    (pending : Float64Val) (diag : Bool) (loaded : DPair d) (sub : DPair d → Prog (DPair d))
    (subtracts : ∀ V W, W ∈ sub V → ∀ c, Sub1 (part c (update_Z F F σ 0 K (i, j))) (V c) (W c))
    (x : Fin d → ℝ) (Np : ℕ) (load : ∑ c, |x c - val2 (loaded c)| ≤ d * u ^ 2 * (25 * Np))
    (words : ∑ c, (|(loaded c).1.val| + |(loaded c).2.val|) ≤ 8 * d * (1 + 2 ^ (-50 : ℤ)))
    (imag : diag = true → i = j ∧ ∀ c : Fin d, c.val ≠ 0 → loaded c = (float64Zero, float64Zero) ∧ x c = 0)
    (W : DPair d) (N : Fin d → ℤ) (out : (W, N) ∈ PackedFront.schur_complement M pending diag loaded sub) :
    (∀ c, (W c).1.IsFin ∧ (W c).2.IsFin) ∧
    (∀ c, |val2 (W c) - N c * (2 : ℝ) ^ (-92 : ℤ)| ≤ (2 : ℝ) ^ (-92 : ℤ)) ∧
    (∀ c, |(N c : ℝ)| ≤ 2 ^ 94 + 2 ^ 93) ∧
    (diag = false →
      ∑ c, |x c - part c (update_Z F F σ 0 K (i, j)) - val2 (W c)| ≤ d * u ^ 2 * (25 * Np + 11)) ∧
    (diag = true → (∀ c : Fin d, c.val ≠ 0 → val2 (W c) = 0 ∧ N c = 0) ∧ ∃ v' : ℝ, pending.IsFin ∧
      pending.val ≤ v' ∧
      ∑ c, |x c - part c (update_Z F F σ 0 K (i, j)) - (if c.val = 0 then v' else 0) - val2 (W c)|
        ≤ d * u ^ 2 * (25 * Np + 11)) := by
  unfold PackedFront.schur_complement at out
  obtain ⟨V, hV, out⟩ := Prog.mem_bind.1 out
  obtain ⟨W', hW, out⟩ := Prog.mem_bind.1 out
  obtain ⟨_, test, out⟩ := Prog.mem_bind.1 out
  obtain ⟨eW, eN⟩ := Prod.mk.inj (Prog.mem_pure.1 out)
  subst eW eN
  have good : ∀ c, ¬ (pack_rows M 92 94 false true (W c).1 (W c).2).bad := test
  set z := update_Z F F σ 0 K (i, j) with hz
  have z1 : ‖z‖ ≤ 1 := update_norm (fun c => (signs c).1) row_i row_j 0 K le_rfl
  have pk := fun c => (elimination.kernels.factor.pack_rows.contract M (s := 92) (bits := 94) (by norm_num)
    (by norm_num) (by norm_num) le_rfl false true (W c).1 (W c).2).2 rfl (good c)
  have fins : ∀ c, (W c).1.IsFin ∧ (W c).2.IsFin := fun c => ⟨(pk c).1, (pk c).2.1⟩
  have wf : ∀ c, (W c).1.IsFin := fun c => (fins c).1
  have S : Subs [z] V W := ⟨W, subtracts V W hW, rfl⟩
  have small : Small [z] := Small.single z1
  have unit : (2 : ℝ) ^ (-92 : ℤ) * 2 ^ (92 : ℤ) = 1 := by norm_num
  have close : ∀ c, |val2 (W c) - (word_int 3 (pack_rows M 92 94 false true (W c).1 (W c).2).words : ℝ)
      * (2 : ℝ) ^ (-92 : ℤ)| ≤ (2 : ℝ) ^ (-92 : ℤ) := by
    intro c
    have h := (pk c).2.2.2.2.1
    have e : val2 (W c) - (word_int 3 (pack_rows M 92 94 false true (W c).1 (W c).2).words : ℝ) * (2 : ℝ) ^ (-92 : ℤ)
        = (((W c).1.val + (W c).2.val) * (2 : ℝ) ^ (92 : ℤ)
            - (word_int 3 (pack_rows M 92 94 false true (W c).1 (W c).2).words : ℝ)) * (2 : ℝ) ^ (-92 : ℤ) := by
      unfold val2
      linear_combination (-(((W c).1.val + (W c).2.val))) * unit
    rw [e, abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ (-92 : ℤ) by positivity)]
    exact mul_le_of_le_one_left (by positivity) h
  refine ⟨fins, close, fun c => ?_, fun nd => ?_, fun dg => ?_⟩
  · have h := (pk c).2.2.2.1
    refine h.trans (le_of_eq ?_)
    norm_num
  · rw [nd] at hV
    have eV : V = loaded := Prog.mem_pure.1 hV
    subst eV
    have p := place_off d1 d2 S (List.cons_ne_nil _ _) small (by simp) wf words x load
      (B := d * u ^ 2 * (25 * Np + 11)) (by rw [mul_add (d * u ^ 2 : ℝ)]; simp)
    simpa using p.1
  · obtain ⟨ij, im0⟩ := imag dg
    rw [dg] at hV
    have sp := shiftEntry_spec M (show 0 < d by omega) (show V ∈ shiftEntry M pending loaded from hV)
    have zim : z.im = 0 := by rw [hz, ← ij]; exact update_im (fun c => (signs c).2) _ _
    have zeros : ∀ c : Fin d, c.val ≠ 0 → W c = (float64Zero, float64Zero) := by
      intro c c1
      have s := subtracts V W hW c
      have pz : part c z = 0 := by simp [part, c1, zim]
      exact s.2 pz (by rw [sp.2 c c1, (im0 c c1).1])
    have p := place_diag d1 d2 S (List.cons_ne_nil _ _) small (by simp) wf pending sp.1 sp.2 x im0
      (fun y hy => by rw [List.mem_singleton.1 hy]; exact zim) load
      (B := d * u ^ 2 * (25 * Np + 11)) (by rw [mul_add (d * u ^ 2 : ℝ)]; simp)
    refine ⟨fun c c1 => ?_, ?_⟩
    · have w0 := zeros c c1
      refine ⟨by simp [val2, w0, val_float64Zero], ?_⟩
      exact (pk c).2.2.2.2.2.2 (by rw [w0]) (by rw [w0])
    · obtain ⟨v', sf, le, -, h⟩ := p
      refine ⟨v', sf, le, ?_⟩
      have h' := h fun c _ => by
        have hi := pack_hi M (good c)
        have low := ((subtracts V W hW c).1 (wf c)).2.2.2.2
        have u1 : u ≤ 1 / 2 ^ 50 := by unfold u; norm_num
        have l2 : |(W c).2.val| ≤ 1 / 2 ^ 50 * (4 + 1 / 2 ^ 90) :=
          low.trans (mul_le_mul u1 hi (abs_nonneg _) (by positivity))
        refine (abs_add_le _ _).trans ((add_le_add hi l2).trans ?_)
        norm_num
      simpa using h'

/-- **The packed way gives what `conclude` asks for.** `x i j` is the exact entry of the lower triangle, `w i j` the
last pair there (on `R × R` the pair that is packed), `wh i j` its `|W.hi|_1`, `v i` what was taken off the diagonal,
`p i` the exact loss of the parts. `places`: conclusion 5 of `pivot_tiles` and of `rows_of_x`, conclusions 2 and 3 of
`schur_complement` (by `abs1_parts`). `sums`: conclusion 2 and 4 of the first two, with `Low.add_rn` and `Up.add_rn`
for `reduce_sum`; for a pivot row also the column sums that `rows_of_x` adds in line 948, by hand (page). `small_loss`: the residual bound and `|W.hi|_1 <= 19`. `kpos`: the test `0 < k <= n` of line 670.
`delta >= 2^-1000`, which `conclude.contract` asks for, is tested by no line of its own; it follows from the loss test of
line 1148 at a pivot, whose loss is above `2^-101`. `dsmall`: `elimination/numeric.py:108` and the repetition at 346-354.
The condition `|W_ii| <= 4.01` of the diagonal bound of `pivot_tiles` is proved here from the same loss test. -/
theorem PackedFront.conclude_packed (M : ArithModel) (cx : Bool) {k m K : ℕ} (T N rounds : ℕ)
    (count : T = rounds + N + 1) (few : T ≤ 2 ^ 22) (small : k + m < 2 ^ 30)
    (r q amax : Fin (k + m) → Float64Val) (delta : Float64Val) (deltafin : delta.IsFin)
    (sur s : Fin (k + m) → Float64Val)
    (out : (sur, s) ∈ PackedFront.conclude M cx (k + m) k T r q amax 90 delta)
    (Mx : Matrix (Fin (k + m)) (Fin (k + m)) ℂ) (Mh : Mx.IsHermitian) (F : Matrix (Fin (k + m)) (Fin K) ℂ)
    (σ : Fin K → ℝ) (signs : ∀ c, σ c = 1 ∨ σ c = -1) (e : Fin (k + m) → ℤ) (ids : Fin m → ℕ)
    (Ns : Fin m → Fin m → ℤ × ℤ) (x w : Fin (k + m) → Fin (k + m) → ℂ) (wh : Fin (k + m) → Fin (k + m) → ℝ)
    (v p : Fin (k + m) → ℝ) (wh0 : ∀ i j, 0 ≤ wh i j)
    (entry : ∀ i j, j ≤ i → (Matrix.diagonal (fun i => (2 : ℂ) ^ (-e i)) * Mx *
      Matrix.diagonal (fun i => (2 : ℂ) ^ (-e i))) i j = x i j - (if i = j then (p i : ℂ) else 0))
    (places : ∀ i j : Fin (k + m), j ≤ i → (i = j → (i : ℕ) < k → abs1 (w i j) ≤ 401 / 100) →
      abs1 (x i j - (F * Matrix.diagonal (fun c => (σ c : ℂ)) * Fᴴ) i j - (if i = j then (v i : ℂ) else 0) - w i j)
        ≤ (cx.toNat + 1 : ℕ) * u ^ 2 * (25 * N + 11 * rounds) + 2 ^ (-1073 : ℤ))
    (wdiag : ∀ i, (w i i).im = 0)
    (small_loss : ∀ i j : Fin (k + m), j ≤ i → (j : ℕ) < k → abs1 (w i j) ≤ (1 + u) * wh i j ∧ (k ≤ (i : ℕ) → wh i j ≤ 19))
    (sums : ∀ i : Fin (k + m), ∃ n a : ℕ, n ≤ 2 ^ 20 ∧ a ≤ 2 ^ 52 ∧
      Low n 0 (∑ j : Fin (k + m), if k ≤ (i : ℕ) ∧ k ≤ (j : ℕ) then 0 else wh (max i j) (min i j)) (r i) ∧
      Up a (∑ j : Fin (k + m), if k ≤ (i : ℕ) ∧ k ≤ (j : ℕ) then 0 else wh (max i j) (min i j)) (r i))
    (kpos : 0 < k) (dsmall : delta.val ≤ 1)
    (shifted : ∀ i : Fin (k + m), (i : ℕ) < k → ∃ pend : Float64Val, pend.IsFin ∧ (M.add_rn pend delta).IsFin ∧
      0 ≤ p i ∧ (1 + 2 ^ (-31 : ℤ)) * p i ≤ pend.val ∧ (M.add_rn pend delta).val ≤ v i)
    (kept : ∀ i : Fin m, p (Fin.natAdd k i) ≤ v (Fin.natAdd k i))
    (pack : ∀ i j : Fin m, j ≤ i → abs1 (w (Fin.natAdd k i) (Fin.natAdd k j)
      - (2 : ℂ) ^ (-92 : ℤ) * ⟨(Ns i j).1, (Ns i j).2⟩) ≤ (cx.toNat + 1 : ℕ) * 2 ^ (-92 : ℤ)) :
    (∀ i : Fin m, (s (Fin.natAdd k i)).IsFin ∧ 0 < (s (Fin.natAdd k i)).val) ∧
    ElimIneq Mx (fun c i => if σ c < 0 then F i c * (2 : ℂ) ^ (e i) else 0)
      (fun i => (v i - p i - (sur i).val) * (4 : ℝ) ^ (e i)) (Fin.natAdd k)
      (Cells.StoredForm.value ⟨ids, Ns, fun i => e (Fin.natAdd k i), fun i => s (Fin.natAdd k i)⟩) := by
  obtain ⟨rstar, hrstar⟩ : ∃ rstar : Fin (k + m) → ℝ, rstar = fun i : Fin (k + m) =>
      ∑ j : Fin (k + m), if k ≤ (i : ℕ) ∧ k ≤ (j : ℕ) then 0 else wh (max i j) (min i j) := ⟨_, rfl⟩
  have sums' : ∀ i, ∃ n a : ℕ, n ≤ 2 ^ 20 ∧ a ≤ 2 ^ 52 ∧ Low n 0 (rstar i) (r i) ∧ Up a (rstar i) (r i) := by
    rw [hrstar]; exact sums
  have rstar0 : ∀ i, 0 ≤ rstar i := fun i => by
    obtain ⟨n, a, -, -, l, -⟩ := sums' i; exact l.2.1
  have held : ∀ i, (r i).IsFin → (1 - 2 ^ (-33 : ℤ)) * rstar i ≤ (r i).val := fun i f => by
    obtain ⟨n, a, hn, -, l, -⟩ := sums' i; exact l.held hn f
  -- `conclude` with `q = 0`: its norm conclusion is not used, the norms come from the three contracts
  have out0 : (sur, s) ∈ PackedFront.conclude M cx (k + m) k T r (fun _ => float64Zero) amax 90 delta := by
    unfold PackedFront.conclude at out ⊢
    obtain ⟨_, t1, out⟩ := Prog.mem_bind.1 out
    refine Prog.mem_bind.2 ⟨(), fun i => ⟨?_, (t1 i).2⟩, out⟩
    have z : M.mul_rn float64Zero SUM_FACTOR = float64Zero := by
      have e0 : float64Zero.val * SUM_FACTOR.val = 0 := by rw [val_float64Zero, zero_mul]
      have sf : SUM_FACTOR.IsFin := by unfold SUM_FACTOR; trivial
      have h := mul_rn_of_exact M isFin_float64Zero sf (show IsFloat64 (float64Zero.val * SUM_FACTOR.val) by
        rw [e0]; exact isFloat64_zero)
      refine eq_of_isFin_val (by rw [h]; trivial) isFin_float64Zero ?_
      rw [h]
      change float64Zero.val * SUM_FACTOR.val = float64Zero.val
      rw [e0, val_float64Zero]
    have big : IsFloat64 ((4 : ℝ) ^ 90) := by
      have e : (4 : ℝ) ^ 90 = 2 ^ (180 : ℤ) := by norm_num
      rw [e]; exact isFloat64_zpow (by norm_num) (by norm_num)
    have lv : lit M (4 ^ 90) = .finite ((4 : ℝ) ^ 90) big := roundRNVal_eq_self M big
    rw [z, lv]
    change float64Zero.val ≤ (4 : ℝ) ^ 90
    rw [val_float64Zero]; positivity
  have con := PackedFront.conclude.contract M cx T N rounds count few small r (fun _ => float64Zero) amax delta deltafin
    sur s rstar rstar0 held (fun _ => []) (fun _ => rfl) (fun _ => by simp) (fun _ _ h => by simp at h) out0
  have dbig : (2 : ℝ) ^ (-1000 : ℤ) ≤ delta.val := by
    obtain ⟨i0, h0⟩ : ∃ i0 : Fin (k + m), (i0 : ℕ) = 0 := ⟨⟨0, by omega⟩, rfl⟩
    have a := (con.2.1 i0).2
    have b := con.2.2.1 i0 (by omega)
    have d1 : 1 ≤ cx.toNat + 1 := by omega
    have n1 : 1 ≤ k + m := by omega
    have T1 : 1 ≤ T := by omega
    have h1 : (1 : ℝ) ≤ ((cx.toNat + 1 : ℕ) : ℝ) * ((k + m : ℕ) : ℝ) * T := by
      have : 1 ≤ (cx.toNat + 1) * (k + m) * T := Nat.mul_pos (Nat.mul_pos d1 n1) T1
      exact_mod_cast this
    have h2 : (2 : ℝ) ^ (-1000 : ℤ) ≤ 40 * u ^ 2 := by
      refine le_trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show (-1000 : ℤ) ≤ -101 by norm_num)) ?_
      norm_num [u]
    have A0 : (0 : ℝ) ≤ 40 * u ^ 2 * ((cx.toNat + 1 : ℕ) : ℝ) * ((k + m : ℕ) : ℝ) * T := by positivity
    have h3 : 40 * u ^ 2 * 1 ≤ 40 * u ^ 2 * (((cx.toNat + 1 : ℕ) : ℝ) * ((k + m : ℕ) : ℝ) * T) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have e : 40 * u ^ 2 * (((cx.toNat + 1 : ℕ) : ℝ) * ((k + m : ℕ) : ℝ) * T)
        = 40 * u ^ 2 * ((cx.toNat + 1 : ℕ) : ℝ) * ((k + m : ℕ) : ℝ) * T := by ring
    have h4 : rstar i0 + 40 * u ^ 2 * ((cx.toNat + 1 : ℕ) : ℝ) * ((k + m : ℕ) : ℝ) * T
        ≤ (1 + 2 ^ (-31 : ℤ)) * (rstar i0 + 40 * u ^ 2 * ((cx.toNat + 1 : ℕ) : ℝ) * ((k + m : ℕ) : ℝ) * T) :=
      le_mul_of_one_le_left (add_nonneg (rstar0 i0) A0) (le_add_of_nonneg_right (by positivity))
    have := rstar0 i0
    linarith
  set C : Matrix (Fin m) (Fin m) ℂ := herm (fun i j => w (Fin.natAdd k i) (Fin.natAdd k j)) with hC
  set t : Fin (k + m) → ℝ := fun i => v i - p i with ht
  set D : Matrix (Fin (k + m)) (Fin (k + m)) ℂ := Matrix.diagonal (fun i => (2 : ℂ) ^ (-e i)) with hD
  set G : Matrix (Fin (k + m)) (Fin (k + m)) ℂ := F * Matrix.diagonal (fun c => (σ c : ℂ)) * Fᴴ with hG
  set E : Matrix (Fin (k + m)) (Fin (k + m)) ℂ := D * Mx * D - G - scatter (Fin.natAdd k) (Fin.natAdd k) C
    - Matrix.diagonal (fun i => (t i : ℂ)) with hE
  have Ch : C.IsHermitian := Cells.herm_isHermitian _
  have Eh : E.IsHermitian := by
    have dh : Dᴴ = D := by
      rw [hD, Matrix.diagonal_conjTranspose]
      congr 1; funext i
      simp [Pi.star_apply, map_zpow₀, map_ofNat]
    have a : (D * Mx * D).IsHermitian := by
      have := Matrix.isHermitian_mul_mul_conjTranspose D Mh
      rwa [dh] at this
    have b : G.IsHermitian := by
      refine Matrix.isHermitian_mul_mul_conjTranspose F ?_
      refine Matrix.isHermitian_diagonal_of_self_adjoint _ ?_
      funext c; simp [Pi.star_apply]
    have c : (scatter (Fin.natAdd k) (Fin.natAdd k) C).IsHermitian :=
      Matrix.isHermitian_conjTranspose_mul_mul _ Ch
    have d' : (Matrix.diagonal (fun i => (t i : ℂ))).IsHermitian := by
      refine Matrix.isHermitian_diagonal_of_self_adjoint _ ?_
      funext i; simp [Pi.star_apply]
    exact ((a.sub b).sub c).sub d'
  have eq : D * Mx * D = G + scatter (Fin.natAdd k) (Fin.natAdd k) C + Matrix.diagonal (fun i => (t i : ℂ)) + E := by
    rw [hE]; abel
  have inR : ∀ i : Fin (k + m), k ≤ (i : ℕ) → ∃ i' : Fin m, Fin.natAdd k i' = i := fun i h =>
    ⟨⟨(i : ℕ) - k, by omega⟩, Fin.ext (by simp; omega)⟩
  have low : ∀ i j : Fin (k + m), j ≤ i →
      abs1 (E i j) ≤ ((cx.toNat + 1 : ℕ) * u ^ 2 * (25 * N + 11 * rounds) + 2 ^ (-1073 : ℤ))
        + (1 + u) * (if k ≤ (i : ℕ) ∧ k ≤ (j : ℕ) then 0 else wh i j) := by
    intro i j ji
    have Ei : E i j = (x i j - G i j - (if i = j then (v i : ℂ) else 0) - w i j)
        + (if k ≤ (i : ℕ) ∧ k ≤ (j : ℕ) then 0 else w i j) := by
      have main : E i j = x i j - G i j - (if i = j then (v i : ℂ) else 0)
          - scatter (Fin.natAdd k) (Fin.natAdd k) C i j := by
        rw [hE]
        simp only [Matrix.sub_apply]
        rw [entry i j ji, Matrix.diagonal_apply]
        split_ifs with h
        · simp only [ht]; push_cast; ring
        · ring
      rw [main]
      by_cases h : k ≤ (i : ℕ) ∧ k ≤ (j : ℕ)
      · obtain ⟨i', hi'⟩ := inR i h.1
        obtain ⟨j', hj'⟩ := inR j h.2
        have S : scatter (Fin.natAdd k) (Fin.natAdd k) C i j = w i j := by
          rw [← hi', ← hj', scatter_in (Fin.natAdd_injective m k), hC]
          have ji' : j' ≤ i' := by
            rw [← hi', ← hj'] at ji
            exact (Fin.natAdd_le_natAdd_iff k).1 ji
          unfold herm
          rcases lt_or_eq_of_le ji' with lt | rfl
          · rw [if_pos lt]
          · rw [if_neg (lt_irrefl _), if_neg (lt_irrefl _)]
            exact Complex.ext (by simp) (by simp [wdiag])
        rw [S, if_pos h]; ring
      · have S : scatter (Fin.natAdd k) (Fin.natAdd k) C i j = 0 := by
          refine scatter_out _ _ ?_
          rcases not_and_or.1 h with h | h
          · exact Or.inl fun q e => h (by rw [← e]; simp)
          · exact Or.inr fun q e => h (by rw [← e]; simp)
        rw [S, if_neg h]; ring
    rw [Ei]
    have tri : ∀ a b : ℂ, abs1 (a + b) ≤ abs1 a + abs1 b := by
      intro a b
      unfold abs1
      rw [Complex.add_re, Complex.add_im]
      have h1 := abs_add_le a.re b.re
      have h2 := abs_add_le a.im b.im
      linarith
    have diagonal : i = j → (i : ℕ) < k → abs1 (w i j) ≤ 401 / 100 := by
      intro ij ik
      subst ij
      have a := (con.2.1 i).2
      have b := con.2.2.1 i ik
      have one : wh i i ≤ rstar i := by
        rw [hrstar]
        have nonneg : ∀ j : Fin (k + m), j ∈ Finset.univ → (0 : ℝ) ≤ if k ≤ (i : ℕ) ∧ k ≤ (j : ℕ) then 0 else wh (max i j) (min i j) := by
          intro j _
          split_ifs
          · exact le_rfl
          · exact wh0 _ _
        have h := Finset.single_le_sum nonneg (Finset.mem_univ i)
        rwa [if_neg (by omega), max_self, min_self] at h
      have A0 : (0 : ℝ) ≤ 40 * u ^ 2 * ((cx.toNat + 1 : ℕ) : ℝ) * ((k + m : ℕ) : ℝ) * T := by positivity
      have h4 : rstar i + 40 * u ^ 2 * ((cx.toNat + 1 : ℕ) : ℝ) * ((k + m : ℕ) : ℝ) * T
          ≤ (1 + 2 ^ (-31 : ℤ)) * (rstar i + 40 * u ^ 2 * ((cx.toNat + 1 : ℕ) : ℝ) * ((k + m : ℕ) : ℝ) * T) :=
        le_mul_of_one_le_left (add_nonneg (rstar0 i) A0) (le_add_of_nonneg_right (by positivity))
      have wh1 : wh i i ≤ 1 := by linarith
      have u1 : u ≤ 1 := by unfold u; norm_num
      have u0 : (0 : ℝ) ≤ u := u_nonneg
      refine ((small_loss i i le_rfl ik).1).trans ?_
      refine (mul_le_mul (show 1 + u ≤ 2 by linarith) wh1 (wh0 _ _) (by norm_num)).trans (by norm_num)
    refine (tri _ _).trans (add_le_add (places i j ji diagonal) ?_)
    split_ifs with h
    · simp [abs1]
    · have jk : (j : ℕ) < k := by
        rcases not_and_or.1 h with h | h
        · exact lt_of_le_of_lt (Fin.le_def.1 ji) (by omega)
        · omega
      exact (small_loss i j ji jk).1
  have Eerr : ∀ i, ∑ j, abs1 (E i j) ≤ (1 + u) * rstar i
      + (k + m : ℕ) * (cx.toNat + 1 : ℕ) * u ^ 2 * (25 * N + 11 * rounds) + (k + m : ℕ) * 2 ^ (-1073 : ℤ) := by
    intro i
    have each : ∀ j, abs1 (E i j) ≤ ((cx.toNat + 1 : ℕ) * u ^ 2 * (25 * N + 11 * rounds) + 2 ^ (-1073 : ℤ))
        + (1 + u) * (if k ≤ (i : ℕ) ∧ k ≤ (j : ℕ) then 0 else wh (max i j) (min i j)) := by
      intro j
      rcases le_total j i with h | h
      · rw [max_eq_left h, min_eq_right h]; exact low i j h
      · rw [max_eq_right h, min_eq_left h]
        have c : abs1 (E i j) = abs1 (E j i) := by
          rw [← Eh.apply i j]
          simp [abs1]
        rw [c]
        have l := low j i h
        simp only [and_comm (a := k ≤ (j : ℕ))] at l
        exact l
    refine (Finset.sum_le_sum fun j _ => each j).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hrstar]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have rR : ∀ i : Fin m, (r (Fin.natAdd k i)).val ≤ 2 ^ (40 : ℤ) := by
    intro i
    by_cases f : (r (Fin.natAdd k i)).IsFin
    · obtain ⟨n, a, -, ha, -, up⟩ := sums' (Fin.natAdd k i)
      have three := up.three ha (rstar0 _) f
      have bound : rstar (Fin.natAdd k i) ≤ (k + m : ℕ) * 19 := by
        rw [hrstar]
        have each : ∀ j : Fin (k + m), (if k ≤ (Fin.natAdd k i : ℕ) ∧ k ≤ (j : ℕ) then (0 : ℝ)
            else wh (max (Fin.natAdd k i) j) (min (Fin.natAdd k i) j)) ≤ 19 := by
          intro j
          split_ifs with h
          · norm_num
          · have jk : (j : ℕ) < k := by
              by_contra c
              exact h ⟨by simp, by omega⟩
            have ji : j ≤ Fin.natAdd k i := by
              rw [Fin.le_def, Fin.val_natAdd]; omega
            rw [max_eq_left ji, min_eq_right ji]
            exact (small_loss _ _ ji jk).2 (by simp)
        refine (Finset.sum_le_sum fun j _ => each j).trans (le_of_eq ?_)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have n30 : ((k + m : ℕ) : ℝ) ≤ 2 ^ 30 := by exact_mod_cast small.le
      have e40 : (2 : ℝ) ^ (40 : ℤ) = 2 ^ 30 * 1024 := by norm_num
      rw [e40]
      linarith
    · have z : (r (Fin.natAdd k i)).val = 0 := by
        revert f
        cases r (Fin.natAdd k i) <;> simp [Float64Val.IsFin, Float64Val.val]
      rw [z]; positivity
  have tR : ∀ i : Fin m, 0 ≤ t (Fin.natAdd k i) := fun i => sub_nonneg.2 (kept i)
  have shifted' : ∀ i : Fin (k + m), (i : ℕ) < k → ∃ (pend : Float64Val) (p' : ℝ), pend.IsFin ∧
      (M.add_rn pend delta).IsFin ∧ 0 ≤ p' ∧ (1 + 2 ^ (-31 : ℤ)) * p' ≤ pend.val ∧
      (M.add_rn pend delta).val - p' ≤ t i := by
    intro i hi
    obtain ⟨pend, pf, af, p0, hp, hv⟩ := shifted i hi
    exact ⟨pend, p i, pf, af, p0, hp, sub_le_sub_right hv _⟩
  have packC : ∀ i j, ‖C i j - herm (fun i j => (2 : ℂ) ^ (-92 : ℤ) * ⟨(Ns i j).1, (Ns i j).2⟩) i j‖
      ≤ (cx.toNat + 1 : ℕ) * 2 ^ (-92 : ℤ) := by
    intro i j
    have n1 : ∀ z : ℂ, ‖z‖ ≤ abs1 z := fun z => Complex.norm_le_abs_re_add_abs_im z
    rw [hC]
    unfold herm
    rcases lt_trichotomy j i with h | h | h
    · rw [if_pos h, if_pos h]
      exact (n1 _).trans (pack i j h.le)
    · subst h
      simp only [lt_irrefl, if_false]
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← Complex.sub_re]
      refine le_trans ?_ (pack j j le_rfl)
      unfold abs1
      exact le_add_of_nonneg_right (abs_nonneg _)
    · rw [if_neg (not_lt.2 h.le), if_neg (not_lt.2 h.le), if_pos h, if_pos h, ← star_sub, norm_star]
      exact (n1 _).trans (pack j i h.le)
  exact con.2.2.2.2 Mx E F σ C t e ids Ns signs Eh Ch eq Eerr dbig shifted' tR packC rR

/-! ## The assumptions of the three contracts can hold -/

private lemma sub1_zero : Sub1 0 (float64Zero, float64Zero) (float64Zero, float64Zero) := by
  refine ⟨fun _ => ⟨trivial, trivial, trivial, ?_, ?_⟩, fun _ _ => rfl⟩
  · simp [val_float64Zero]
  · simp [val_float64Zero]

/-- One chunk of one column, for a real row with nothing in it: `F = 0`, the pair 0, the column in the tile or not. -/
private noncomputable def zeroChunk (tile : Bool) : RowChunk 1 where
  j0 := 0
  j1 := 1
  nb := 1
  nj := 1
  col := fun _ => 0
  eb := fun _ => 1
  diag := none
  tile := tile
  loaded := fun _ _ => (float64Zero, float64Zero)
  sub := fun _ V => pure V
  elim := fun V r q => Prog.any fun o =>
    V = (fun _ _ => (float64Zero, float64Zero)) ∧ o = ⟨V, r, if tile then float64Zero else q, 1⟩
  inT := 0
  cols := fun r => pure r
  colT := 0

private lemma zeroChunk_callees (tile : Bool) : Callees (fun _ _ => 0) (fun _ => 1) 0 (zeroChunk tile) := by
  have z : ∀ a b p, update_Z (fun _ _ => (0 : ℂ)) (fun _ _ => 0) (fun _ => 1) a b p = 0 := fun a b p => by
    simp [update_Z]
  have absz : absHi (fun _ : Fin 1 => (float64Zero, float64Zero)) = 0 := by simp [absHi, val_float64Zero]
  have sq : chunkSq (fun _ _ => 0) 0 0 1 = 0 := by simp [chunkSq]
  have low : Low 1 1 0 float64Zero := Low.zero.mono (by omega) (by omega)
  refine ⟨fun h => absurd h (Nat.lt_irrefl 0), fun V r q o h => ?_, fun V r q o h j => ?_, fun V r q o h f => ?_,
    fun _ => rfl, fun V r q o h n a S l u' => ?_, fun t V r q o h => ?_, fun t V r q o h n l S low' => ?_,
    fun r r' h => ?_, fun _ => le_rfl⟩
  · obtain ⟨-, rfl⟩ := h
    change 1 ≤ 2 ^ 20
    norm_num
  · obtain ⟨rfl, rfl⟩ := h
    refine ⟨[(0, 1)], ⟨rfl, Nat.zero_le _, rfl⟩, le_rfl, le_rfl, ?_⟩
    change ∃ V' : DPair 1, (∀ c, Sub1 (part c (update_Z (fun _ _ => 0) (fun _ _ => 0) (fun _ => 1) 0 1 (0, 0)))
      (float64Zero, float64Zero) (V' c)) ∧ (fun _ : Fin 1 => (float64Zero, float64Zero)) = V'
    refine ⟨fun _ => (float64Zero, float64Zero), fun c => ?_, rfl⟩
    have p : part c (update_Z (fun _ _ => (0 : ℂ)) (fun _ _ => 0) (fun _ => 1) 0 1 (0, 0)) = 0 := by
      rw [z]; simp [part]
    rw [p]
    exact sub1_zero
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun _ _ => trivial, f⟩
  · obtain ⟨rfl, rfl⟩ := h
    change Low n 0 (S + ((∑ _j : Fin 1, absHi (fun _ : Fin 1 => (float64Zero, float64Zero))) + 0)) r ∧
      Up (a + 2 ^ 24) (S + ((∑ _j : Fin 1, absHi (fun _ : Fin 1 => (float64Zero, float64Zero))) + 0)) r
    rw [Finset.sum_congr rfl fun _ _ => absz, Finset.sum_const_zero, add_zero, add_zero]
    exact ⟨l, u'.mono (by omega) l.2.1⟩
  · obtain ⟨rfl, rfl⟩ := h
    have t' : tile = true := t
    subst t'
    change Low 1 1 (chunkSq (fun _ _ => 0) 0 0 1) float64Zero
    rw [sq]
    exact low
  · obtain ⟨rfl, rfl⟩ := h
    have t' : tile = false := t
    subst t'
    change Low (n + 1) (l + 1) (S + chunkSq (fun _ _ => 0) 0 0 1) q
    rw [sq, add_zero]
    exact low'.mono (by omega) (by omega)
  · obtain rfl := Prog.mem_pure.1 h
    refine ⟨id, fun n a S l u' => ?_⟩
    change Low n 0 (S + 0) r' ∧ Up (a + 2 ^ 31) (S + 0) r'
    rw [add_zero]
    exact ⟨l, u'.mono (by omega) l.2.1⟩

/-- The norm test on `q = 0` passes. -/
private lemma zero_test (M : ArithModel) :
    Float64Val.le (M.mul_rn float64Zero SUM_FACTOR) (lit M (4 ^ 90)) := by
  have v0 : float64Zero.val = 0 := val_float64Zero
  rw [dense_ex_mul M float64Zero SUM_FACTOR float64Zero isFin_float64Zero trivial isFin_float64Zero
    (by rw [v0, zero_mul])]
  have four : IsFloat64 ((4 : ℝ) ^ 90) := by
    have e : (4 : ℝ) ^ 90 = (2 : ℝ) ^ (180 : ℤ) := by norm_num
    rw [e]; exact isFloat64_zpow (by norm_num) (by norm_num)
  have l4 : lit M (4 ^ 90) = .finite (4 ^ 90) four := roundRNVal_eq_self M four
  rw [l4]
  change (0 : ℝ) ≤ 4 ^ 90
  positivity

/-- The one chunk can be run, and it leaves `q = 0`. -/
private lemma zero_loop (M : ArithModel) (shift : Float64Val) (tile : Bool) (s : RowSums) (q0 : s.q = float64Zero) :
    (∃ o, o ∈ PackedFront.pivot_tiles.loop M shift [zeroChunk tile] s) ∧
      ∀ o ∈ PackedFront.pivot_tiles.loop M shift [zeroChunk tile] s, o.1.q = float64Zero := by
  have az : M.add_rn float64Zero float64Zero = float64Zero :=
    dense_ex_add M _ _ _ isFin_float64Zero isFin_float64Zero isFin_float64Zero (by rw [val_float64Zero, zero_add])
  have run : (∃ o, o ∈ PackedFront.pivot_tiles.chunk M shift (zeroChunk tile) s) ∧
      ∀ o ∈ PackedFront.pivot_tiles.chunk M shift (zeroChunk tile) s, o.1.q = float64Zero := by
    constructor
    · unfold PackedFront.pivot_tiles.chunk
      refine Prog.exists_bind (Prog.exists_each fun j => ?_) fun V1 h1 => ?_
      · rw [if_neg (by simp [zeroChunk])]
        exact Prog.exists_pure _
      refine Prog.exists_bind (Prog.exists_each fun j => ?_) fun V2 h2 => ?_
      · rw [if_neg (by simp [zeroChunk])]
        exact Prog.exists_pure _
      have z2 : V2 = fun _ _ => (float64Zero, float64Zero) := by
        funext j
        have a := h2 j
        dsimp only at a
        rw [if_neg (by simp [zeroChunk])] at a
        have a' : V2 j = V1 j := Prog.mem_pure.1 a
        have b := h1 j
        dsimp only at b
        rw [if_neg (by simp [zeroChunk])] at b
        have b' : V1 j = (zeroChunk tile).loaded j := Prog.mem_pure.1 b
        rw [a', b']
        rfl
      refine Prog.exists_bind ⟨_, z2, rfl⟩ fun o _ => ?_
      exact Prog.exists_bind (Prog.exists_pure _) fun _ _ => Prog.exists_pure _
    · intro o h
      unfold PackedFront.pivot_tiles.chunk at h
      obtain ⟨V1, -, h⟩ := Prog.mem_bind.1 h
      obtain ⟨V2, -, h⟩ := Prog.mem_bind.1 h
      obtain ⟨e, he, h⟩ := Prog.mem_bind.1 h
      obtain ⟨r, -, h⟩ := Prog.mem_bind.1 h
      obtain rfl := Prog.mem_pure.1 h
      obtain ⟨-, rfl⟩ := he
      cases tile
      · exact q0
      · change M.add_rn s.q float64Zero = float64Zero
        rw [q0, az]
  constructor
  · unfold PackedFront.pivot_tiles.loop
    refine Prog.exists_bind run.1 fun o _ => ?_
    unfold PackedFront.pivot_tiles.loop
    exact Prog.exists_bind (Prog.exists_pure _) fun _ _ => Prog.exists_pure _
  · intro o h
    unfold PackedFront.pivot_tiles.loop at h
    obtain ⟨o1, h1, h⟩ := Prog.mem_bind.1 h
    obtain ⟨rest, h2, h⟩ := Prog.mem_bind.1 h
    obtain rfl := Prog.mem_pure.1 h
    unfold PackedFront.pivot_tiles.loop at h2
    obtain rfl := Prog.mem_pure.1 h2
    exact run.2 o1 h1

/-- The same for the loop of `rows_of_x`. -/
private lemma zero_rows (M : ArithModel) (s : RowSums) (q0 : s.q = float64Zero) :
    (∃ o, o ∈ PackedFront.rows_of_x.loop M [zeroChunk false] s) ∧
      ∀ o ∈ PackedFront.rows_of_x.loop M [zeroChunk false] s, o.1.q = float64Zero := by
  constructor
  · unfold PackedFront.rows_of_x.loop
    refine Prog.exists_bind (Prog.exists_each fun j => ?_) fun V hV => ?_
    · rw [if_neg (by simp [zeroChunk])]
      exact Prog.exists_pure _
    have z : V = fun _ _ => (float64Zero, float64Zero) := by
      funext j
      have a := hV j
      dsimp only at a
      rw [if_neg (by simp [zeroChunk])] at a
      have a' : V j = (zeroChunk false).loaded j := Prog.mem_pure.1 a
      rw [a']
      rfl
    refine Prog.exists_bind ⟨_, z, rfl⟩ fun o _ => ?_
    unfold PackedFront.rows_of_x.loop
    exact Prog.exists_bind (Prog.exists_pure _) fun _ _ => Prog.exists_pure _
  · intro o h
    unfold PackedFront.rows_of_x.loop at h
    obtain ⟨V, -, h⟩ := Prog.mem_bind.1 h
    obtain ⟨e, he, h⟩ := Prog.mem_bind.1 h
    obtain ⟨rest, h2, h⟩ := Prog.mem_bind.1 h
    obtain rfl := Prog.mem_pure.1 h
    unfold PackedFront.rows_of_x.loop at h2
    obtain rfl := Prog.mem_pure.1 h2
    obtain ⟨-, rfl⟩ := he
    exact q0

/-- All assumptions of `pivot_tiles.contract` hold together and the call can return. -/
example (M : ArithModel) : ∃ Cs : List (RowChunk 1),
    (∀ C ∈ Cs, Callees (fun _ _ => 0) (fun _ => 1) 0 C) ∧ Chain (Cs.map fun C => (C.j0, C.j1)) 0 1 ∧
    Low 0 0 0 float64Zero ∧ 0 + (Cs.map fun C => C.nb + 1).sum ≤ 2 ^ 20 ∧ 0 + (Cs.map fun C => C.nb).sum ≤ 2 ^ 20 ∧
    ∃ o, o ∈ PackedFront.pivot_tiles M float64Zero float64Zero Cs float64Zero float64Zero 0 := by
  refine ⟨[zeroChunk true], fun C h => ?_, ⟨rfl, Nat.zero_le _, rfl⟩, Low.zero, by simp [zeroChunk],
    by simp [zeroChunk], ?_⟩
  · obtain rfl := List.mem_singleton.1 h
    exact zeroChunk_callees true
  · unfold PackedFront.pivot_tiles
    have run := zero_loop M (M.add_rn float64Zero float64Zero) true ⟨float64Zero, float64Zero, 0⟩ rfl
    refine Prog.exists_bind run.1 fun o h => ?_
    refine Prog.exists_bind ⟨(), Prog.mem_require.2 ?_⟩ fun _ _ => Prog.exists_pure _
    rw [run.2 o h]
    exact zero_test M

/-- All assumptions of `rows_of_x.contract` hold together and the call can return. -/
example (M : ArithModel) : ∃ (Cs : List (RowChunk 1)) (scale : DPair 1 → Prog (DPair 1)),
    (∀ C ∈ Cs, Callees (fun _ _ => 0) (fun _ => 1) 0 C) ∧ (∀ C ∈ Cs, C.diag = none) ∧
    (∀ C ∈ Cs, C.tile = false) ∧ (∀ C ∈ Cs, C.colT = 0) ∧
    (∀ V V', V' ∈ scale V → max (0 : ℤ) 0 ≤ 900 ∧ ∀ c,
      Scaled M false (-(max (0 : ℤ) 0)) (V c).1 (V' c).1 ∧ Scaled M false (-(max (0 : ℤ) 0)) (V c).2 (V' c).2) ∧
    Chain (Cs.map fun C => (C.j0, C.j1)) 0 1 ∧
    Low 0 0 0 float64Zero ∧ 0 + (Cs.map fun C => C.nb + 1).sum ≤ 2 ^ 20 ∧ 0 + (Cs.map fun C => C.nb).sum ≤ 2 ^ 20 ∧
    ∃ o, o ∈ PackedFront.rows_of_x M [] (fun _ => 0) 0 0 float64Zero scale [] Cs float64Zero float64Zero 0 := by
  have zs : Scaled M false 0 float64Zero float64Zero := by
    have p := NSOrbit.Rnd2aDefs.pow2i_eq 0 (by norm_num) (by norm_num)
    have pf : (NSOrbit.Rnd2aDefs.pow2i 0).IsFin := by rw [p]; trivial
    have pv : (NSOrbit.Rnd2aDefs.pow2i 0).val = (2 : ℝ) ^ (0 : ℤ) := by rw [p]; rfl
    refine ⟨(dense_ex_mul M _ _ _ isFin_float64Zero pf isFin_float64Zero (by rw [val_float64Zero, zero_mul])).symm,
      fun _ => ⟨isFin_float64Zero, ?_, Or.inl ?_⟩⟩
    · rw [val_float64Zero, zero_mul, rn_of_isFloat64 M isFloat64_zero]
    · rw [val_float64Zero, zero_mul]
  refine ⟨[zeroChunk false], fun V => Prog.any fun V' =>
    V = (fun _ => (float64Zero, float64Zero)) ∧ V' = (fun _ => (float64Zero, float64Zero)), fun C h => ?_,
    fun C h => ?_, fun C h => ?_, fun C h => ?_, fun V V' h => ?_, ⟨rfl, Nat.zero_le _, rfl⟩, Low.zero,
    by simp [zeroChunk],
    by simp [zeroChunk], ?_⟩
  · obtain rfl := List.mem_singleton.1 h
    exact zeroChunk_callees false
  · obtain rfl := List.mem_singleton.1 h
    rfl
  · obtain rfl := List.mem_singleton.1 h
    rfl
  · obtain rfl := List.mem_singleton.1 h
    rfl
  · obtain ⟨rfl, rfl⟩ := h
    have m : -(max (0 : ℤ) 0) = 0 := by norm_num
    rw [m]
    exact ⟨by norm_num, fun _ => ⟨zs, zs⟩⟩
  · unfold PackedFront.rows_of_x
    have out : [zeroChunk false] ∈ PackedFront.rows_of_x.scaled (fun V : DPair 1 => Prog.any fun V' =>
        V = (fun _ => (float64Zero, float64Zero)) ∧ V' = (fun _ => (float64Zero, float64Zero))) [zeroChunk false] := by
      unfold PackedFront.rows_of_x.scaled
      refine Prog.mem_bind.2 ⟨fun _ _ => (float64Zero, float64Zero), fun _ => ⟨rfl, rfl⟩, ?_⟩
      unfold PackedFront.rows_of_x.scaled
      exact Prog.mem_bind.2 ⟨[], rfl, rfl⟩
    have only : ∀ Cs' ∈ PackedFront.rows_of_x.scaled (fun V : DPair 1 => Prog.any fun V' =>
        V = (fun _ => (float64Zero, float64Zero)) ∧ V' = (fun _ => (float64Zero, float64Zero))) [zeroChunk false],
        Cs' = [zeroChunk false] := by
      intro Cs' h
      unfold PackedFront.rows_of_x.scaled at h
      obtain ⟨V, hV, h⟩ := Prog.mem_bind.1 h
      obtain ⟨rest, hr, h⟩ := Prog.mem_bind.1 h
      obtain rfl := Prog.mem_pure.1 h
      unfold PackedFront.rows_of_x.scaled at hr
      obtain rfl := Prog.mem_pure.1 hr
      have e : V = (zeroChunk false).loaded := funext fun j => (hV j).2
      rw [e]
    refine Prog.exists_bind ⟨_, out⟩ fun Cs' h => ?_
    rw [only Cs' h]
    have run := zero_rows M ⟨float64Zero, float64Zero, 0⟩ rfl
    refine Prog.exists_bind run.1 fun o ho => ?_
    refine Prog.exists_bind ⟨(), Prog.mem_require.2 ?_⟩ fun _ _ => Prog.exists_pure _
    rw [run.2 o ho]
    exact zero_test M

/-- `pack_rows` does not report on the pair 0. -/
private lemma pack_zero (M : ArithModel) : ¬ (pack_rows M 92 94 false true float64Zero float64Zero).bad := by
  have s := pow2i_val (e := 92) (by norm_num) (by norm_num)
  have b := pow2i_val (e := 94) (by norm_num) (by norm_num)
  have sa : |(pow2i 92).val| = (2 : ℝ) ^ (92 : ℤ) := by rw [s.2, abs_of_pos (by positivity)]
  obtain ⟨c1, c2, -⟩ := arith.kernels.residue_product.nearest_int128.contract M (x := float64Zero) (t := 92)
    (by norm_num) (by norm_num) s.1 sa rfl
  have small : |float64Zero.val * (pow2i 92).val| ≤ 2 ^ 124 := by
    rw [val_float64Zero, zero_mul, abs_zero]; positivity
  obtain ⟨yf, yb⟩ := c2 isFin_float64Zero small
  have y0 := (c1 yf yb).2.1
  rw [val_float64Zero, zero_mul] at y0
  have y0' : (nearest_int128 M float64Zero (pow2i 92)).2.2.val = 0 := by
    rw [y0]
    have h := arith.kernels.residue_product.rintZ_intCast 0
    rw [Int.cast_zero] at h
    rw [h, Int.cast_zero]
  have le0 : ∀ (y L : Float64Val), y.IsFin → y.val = 0 → L.IsFin → 0 ≤ L.val → Float64Val.le y.abs L := by
    intro y L yf y0 Lf L0
    cases y with
    | finite a ha =>
      cases L with
      | finite c hc =>
        change |a| ≤ c
        change a = 0 at y0
        rw [y0, abs_zero]
        exact L0
      | posInf => exact absurd Lf (by simp [Float64Val.IsFin])
      | negInf => exact absurd Lf (by simp [Float64Val.IsFin])
      | nan => exact absurd Lf (by simp [Float64Val.IsFin])
    | posInf => exact absurd yf (by simp [Float64Val.IsFin])
    | negInf => exact absurd yf (by simp [Float64Val.IsFin])
    | nan => exact absurd yf (by simp [Float64Val.IsFin])
  have half : IsFloat64 (1 / 2 : ℝ) := by
    rw [show (1 / 2 : ℝ) = 2 ^ (-1 : ℤ) by norm_num]
    exact isFloat64_zpow (by norm_num) (by norm_num)
  have l2 : lit M (1 / 2) = .finite (1 / 2) half := roundRNVal_eq_self M half
  have h93 : IsFloat64 ((2 : ℝ) ^ (93 : ℤ)) := isFloat64_zpow (by norm_num) (by norm_num)
  have lo : M.mul_rn (pow2i 94) (lit M (1 / 2)) = .finite (2 ^ (93 : ℤ)) h93 := by
    refine dense_ex_mul M _ _ _ b.1 (by rw [l2]; trivial) trivial ?_
    rw [b.2, l2]
    change (2 : ℝ) ^ (94 : ℤ) * (1 / 2) = 2 ^ (93 : ℤ)
    norm_num
  rintro ⟨-, bad | ⟨h, -⟩⟩
  · refine bad ⟨le0 _ _ yf y0' b.1 (by rw [b.2]; positivity), le0 _ _ yf y0' (by rw [lo]; trivial) ?_⟩
    rw [lo]
    change (0 : ℝ) ≤ 2 ^ (93 : ℤ)
    positivity
  · exact Bool.false_ne_true h

/-- All assumptions of `schur_complement.contract` hold together and the call can return (a place off the diagonal, no
pivot columns, the entry 0). -/
example (M : ArithModel) : ∃ (sub : DPair 1 → Prog (DPair 1)) (loaded : DPair 1),
    (∑ c ∈ Finset.range 0, ‖(fun _ _ => (0 : ℂ)) 0 c‖ ^ 2 ≤ 1) ∧
    (∀ V W, W ∈ sub V → ∀ c, Sub1 (part c (update_Z (fun _ _ => 0) (fun _ _ => 0) (fun _ => 1) 0 0 (1, 0)))
      (V c) (W c)) ∧
    ∑ c, |(fun _ : Fin 1 => (0 : ℝ)) c - val2 (loaded c)| ≤ 1 * u ^ 2 * (25 * 0) ∧
    ∑ c, (|(loaded c).1.val| + |(loaded c).2.val|) ≤ 8 * 1 * (1 + 2 ^ (-50 : ℤ)) ∧
    ∃ o, o ∈ PackedFront.schur_complement M float64Zero false loaded sub := by
  set z : DPair 1 := fun _ => (float64Zero, float64Zero) with hz
  refine ⟨fun V => Prog.any fun W => V = z ∧ W = z, z, by simp, fun V W h c => ?_, ?_, ?_, ?_⟩
  · obtain ⟨rfl, rfl⟩ := h
    have p : part c (update_Z (fun _ _ => (0 : ℂ)) (fun _ _ => 0) (fun _ => 1) 0 0 (1, 0)) = 0 := by
      simp [update_Z, part]
    rw [p]
    exact sub1_zero
  · simp [hz, val2, val_float64Zero]
  · simp only [hz, val_float64Zero, abs_zero, add_zero, Finset.sum_const_zero]
    positivity
  · unfold PackedFront.schur_complement
    rw [if_neg Bool.false_ne_true]
    refine Prog.exists_bind (Prog.exists_pure _) fun V h => ?_
    obtain rfl := Prog.mem_pure.1 h
    refine Prog.exists_bind ⟨z, rfl, rfl⟩ fun W hW => ?_
    obtain ⟨-, rfl⟩ := hW
    exact Prog.exists_bind ⟨(), Prog.mem_require.2 fun _ => pack_zero M⟩ fun _ _ => Prog.exists_pure _

end Packed

end elimination.factor
