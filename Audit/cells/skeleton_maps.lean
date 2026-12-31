import Audit.Common.Library

/-!
# `cells/skeleton_maps.py`: `GaugedNumbering._cell_map`, lines 135-163

Page: `skeleton_maps.md`, section `_cell_map`. Here:
* lines 135-144: the entries of one row for one half of a divided side, and what they are as a map of the data;
* lines 146-150: the sum of the entries of one place in Arb;
* lines 157-161: the conversion of a place to three doubles (high part, low part, radius);
* line 163: what the test of a map without balls says.

An entry is a whole number or a ball of Arb (`Entry`). The coefficients `C[l][k]` (`_half_side_table`) and the
entries of the flux moment (`_flux`) are taken as given: balls that contain the exact numbers.

Library (`Assumptions.md`, section 8, L3): a double made from an Arb midpoint is the nearest one; the midpoint of
`v - head` is `mid(v) - head` exactly (it needs no more digits than `mid(v)`); `upper` gives a number at least the
exact bound, taken here at most `2 (|mid| + rad) + 1`.

Outside Lean: the numbering (which number a datum has, which data are marked -1, the columns of the dictionary),
the order of the rows, the exact entries 1 of corners and undivided sides.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace cells.skeleton_maps

/-- A value in the dictionary `total`: a Python `int` or an Arb ball. -/
inductive Entry
  | whole (m : ℤ)
  | ball (a : Arb)

/-- The entry stands for the exact number `x`. -/
def Entry.Holds : Entry → ℝ → Prop
  | .whole m, x => x = m
  | .ball a, x => a.Contains x

/-- Line 150, `total[at] + v`: a sum of `int`s is exact, a sum with a ball is a ball that contains all the sums. -/
def Entry.add : Entry → Entry → Prog Entry
  | .whole a, .whole b => pure (.whole (a + b))
  | a, b => Prog.any fun c => ∃ z : Arb, c = .ball z ∧ ∀ x y, a.Holds x → b.Holds y → z.Contains (x + y)

/-- Lines 146-150 for one place: the first entry, then the further ones added one by one. -/
def GaugedNumbering._cell_map.total (first : Entry) (rest : List Entry) : Prog Entry :=
  rest.foldlM Entry.add first

/-- Lines 155-161 for one place: `(T[0], T[1], T[2])`. -/
noncomputable def GaugedNumbering._cell_map.layers (M : ArithModel) : Entry → Prog (Float64Val × Float64Val × Float64Val)
  | .whole m => pure (lit M m, float64Zero, float64Zero)
  | .ball v => do
      let head ← Arb.toNearest M v.mid
      let tail ← Arb.toNearest M (v.mid - head.val)
      let y ← Prog.any fun y : ℝ => (∀ t, v.Contains t → |t - head.val - tail.val| ≤ y) ∧
        y ≤ 2 * (|v.mid - head.val - tail.val| + v.rad) + 1
      let err ← Arb.toDouble y
      pure (head, tail, M.add_rn (M.mul_rn err (lit M (1 + 2 ^ (-50 : ℤ)))) (lit M (1 / 10 ^ 320)))

/-- **`_cell_map`, lines 146-161, for one place of the matrix**: the sum of its entries, then the three layers. -/
noncomputable def GaugedNumbering._cell_map (M : ArithModel) (first : Entry) (rest : List Entry) :
    Prog (Float64Val × Float64Val × Float64Val) := do
  let t ← GaugedNumbering._cell_map.total first rest
  GaugedNumbering._cell_map.layers M t

/-- A run of `_cell_map` for one place is a run of the sum followed by a run of the three layers, so what
`_cell_map.contract` says of the two steps holds of it. -/
theorem GaugedNumbering._cell_map.mem_iff (M : ArithModel) (first : Entry) (rest : List Entry)
    (out : Float64Val × Float64Val × Float64Val) :
    out ∈ GaugedNumbering._cell_map M first rest ↔
      ∃ t ∈ GaugedNumbering._cell_map.total first rest, out ∈ GaugedNumbering._cell_map.layers M t := by
  unfold GaugedNumbering._cell_map
  simp only [Prog.mem_bind]

/-- The entry is of moderate size: a whole number below `2^52`, or a ball with midpoint and radius below `10^300`
(the page says that all lengths and the factors `1/r` are finite). -/
def Entry.Moderate : Entry → Prop
  | .whole m => |m| ≤ 2 ^ 52
  | .ball a => |a.mid| ≤ 10 ^ 300 ∧ a.rad ≤ 10 ^ 300

/-- Lines 135-144: the entries (number of the datum, value) of row `l` for one half of a side. `ids k` is the number
of the moment `k` on the half (negative: marked -1), `C k` is `C_h[l][k]` (`none`: the integral is 0), and `flux` holds
the entries of `_flux` if this is the flux block and `j = 0`. -/
def GaugedNumbering._cell_map.row_terms (l : ℕ) (ids : ℕ → ℤ) (C : ℕ → Option Arb)
    (flux : Option (List (ℤ × Entry))) : List (ℤ × Entry) :=
  (List.range (l + 1)).flatMap fun k =>
    match C k with
    | none => []
    | some c => if 0 ≤ ids k then [(ids k, .ball c)] else if k = 0 then flux.getD [] else []

/-- **`_cell_map`, lines 135-163.**
1. Lines 135-144. Let `c k` be the exact coefficient `C_h[l][k]` and `phi` the exact coefficients of the flux moment
   through the data `x` (the balls of `_flux` hold `phi` times `c 0`). Then the entries of the row, applied to the data,
   give `sum_{k ≤ l} c k z_k`, where `z_k` is the moment `k` of the half: the datum `ids k`, or the flux formula, or 0.
2. Lines 146-154. The entries of one column, added over the entries of the row and applied to the data, give the same
   number as the entries one by one.
3. Lines 146-161. For one place with the entries `first :: rest` of exact values `x0 :: xs`: the three layers are
   finite, the radius is not negative, the low part is at most `2 u` times the high part, and the sum of the exact
   values is within the radius of high part plus low part.
4. A place of whole numbers only gives `(m, 0, 0)` with the exact sum `m`.
5. Line 163. A matrix of numbers `≥ 0` with column sums 1 and row sums at most 1 has entries 0 and 1, one 1 in each
   column and at most one in each row. -/
def GaugedNumbering._cell_map.Contract (M : ArithModel) : Prop :=
  (∀ (l : ℕ) (ids : ℕ → ℤ) (C : ℕ → Option Arb) (flux : Option (List (ℤ × Entry))) (c : ℕ → ℝ)
    (phi : List (ℤ × ℝ)) (x : ℤ → ℝ),
    (∀ k ≤ l, C k = none → c k = 0) → (∀ k ≤ l, ∀ a, C k = some a → a.Contains (c k)) →
    List.Forall₂ (fun (e : ℤ × Entry) (p : ℤ × ℝ) => e.1 = p.1 ∧ e.2.Holds (p.2 * c 0)) (flux.getD []) phi →
    ∃ values : List (ℤ × ℝ),
      List.Forall₂ (fun (e : ℤ × Entry) (p : ℤ × ℝ) => e.1 = p.1 ∧ e.2.Holds p.2)
        (GaugedNumbering._cell_map.row_terms l ids C flux) values ∧
      (values.map fun v => v.2 * x v.1).sum = ∑ k ∈ Finset.range (l + 1),
        c k * (if 0 ≤ ids k then x (ids k)
          else if k = 0 then (phi.map fun p => p.2 * x p.1).sum else 0)) ∧
  (∀ (values : List (ℤ × ℝ)) (S : Finset ℤ) (x : ℤ → ℝ), (∀ v ∈ values, v.1 ∈ S) →
    ∑ g ∈ S, ((values.filter fun v => v.1 = g).map Prod.snd).sum * x g = (values.map fun v => v.2 * x v.1).sum) ∧
  (∀ (first : Entry) (rest : List Entry) (x0 : ℝ) (xs : List ℝ), first.Holds x0 → List.Forall₂ Entry.Holds rest xs →
    ∀ t ∈ GaugedNumbering._cell_map.total first rest, t.Moderate →
    ∀ out ∈ GaugedNumbering._cell_map.layers M t,
      out.1.IsFin ∧ out.2.1.IsFin ∧ out.2.2.IsFin ∧ 0 ≤ out.2.2.val ∧ |out.2.1.val| ≤ 2 * u * |out.1.val| ∧
      |x0 + xs.sum - (out.1.val + out.2.1.val)| ≤ out.2.2.val) ∧
  (∀ (m : ℤ), |m| ≤ 2 ^ 52 → ∀ out ∈ GaugedNumbering._cell_map.layers M (.whole m),
    out.1.val = m ∧ out.2.1 = float64Zero ∧ out.2.2 = float64Zero) ∧
  (∀ (rows columns : ℕ) (T : Fin rows → Fin columns → ℕ), (∀ j, ∑ i, T i j = 1) → (∀ i, ∑ j, T i j ≤ 1) →
    (∀ i j, T i j ≤ 1) ∧ (∀ j, ∃! i, T i j = 1) ∧ (∀ i j j', T i j = 1 → T i j' = 1 → j = j'))

/-! ### Lines 135-154 -/

private lemma forall2_flatMap {α β γ : Type} {R : β → γ → Prop} {f : α → List β} {g : α → List γ} (ks : List α)
    (h : ∀ k ∈ ks, List.Forall₂ R (f k) (g k)) : List.Forall₂ R (ks.flatMap f) (ks.flatMap g) := by
  induction ks with
  | nil => exact List.Forall₂.nil
  | cons a ks ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact List.rel_append (h a (List.mem_cons_self ..)) (ih fun k hk => h k (List.mem_cons_of_mem _ hk))

private lemma sum_range_flatMap {γ : Type} (g : ℕ → List γ) (h : γ → ℝ) (n : ℕ) :
    (((List.range n).flatMap g).map h).sum = ∑ k ∈ Finset.range n, ((g k).map h).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

private lemma terms_spec (l : ℕ) (ids : ℕ → ℤ) (C : ℕ → Option Arb) (flux : Option (List (ℤ × Entry))) (c : ℕ → ℝ)
    (phi : List (ℤ × ℝ)) (x : ℤ → ℝ) (zero : ∀ k ≤ l, C k = none → c k = 0)
    (balls : ∀ k ≤ l, ∀ a, C k = some a → a.Contains (c k))
    (hflux : List.Forall₂ (fun (e : ℤ × Entry) (p : ℤ × ℝ) => e.1 = p.1 ∧ e.2.Holds (p.2 * c 0)) (flux.getD []) phi) :
    ∃ values : List (ℤ × ℝ),
      List.Forall₂ (fun (e : ℤ × Entry) (p : ℤ × ℝ) => e.1 = p.1 ∧ e.2.Holds p.2)
        (GaugedNumbering._cell_map.row_terms l ids C flux) values ∧
      (values.map fun v => v.2 * x v.1).sum = ∑ k ∈ Finset.range (l + 1),
        c k * (if 0 ≤ ids k then x (ids k)
          else if k = 0 then (phi.map fun p => p.2 * x p.1).sum else 0) := by
  set g : ℕ → List (ℤ × ℝ) := fun k =>
    match C k with
    | none => []
    | some _ => if 0 ≤ ids k then [(ids k, c k)] else if k = 0 then phi.map (fun p => (p.1, p.2 * c 0)) else []
    with hg
  refine ⟨(List.range (l + 1)).flatMap g, ?_, ?_⟩
  · refine forall2_flatMap _ fun k hk => ?_
    have kl : k ≤ l := Nat.lt_succ_iff.1 (List.mem_range.1 hk)
    simp only [hg]
    rcases hC : C k with _ | a
    · exact List.Forall₂.nil
    dsimp only
    split_ifs with pos k0
    · exact List.Forall₂.cons ⟨rfl, balls k kl a hC⟩ List.Forall₂.nil
    · rw [List.forall₂_map_right_iff]
      exact hflux
    · exact List.Forall₂.nil
  · rw [sum_range_flatMap]
    refine Finset.sum_congr rfl fun k hk => ?_
    have kl : k ≤ l := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    simp only [hg]
    rcases hC : C k with _ | a
    · rw [zero k kl hC]; simp
    dsimp only
    split_ifs with pos k0
    · simp
    · rw [List.map_map, k0, ← List.sum_map_mul_left]
      refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
      simp only [Function.comp]; ring
    · simp

private lemma group_sum (values : List (ℤ × ℝ)) (S : Finset ℤ) (x : ℤ → ℝ) (h : ∀ v ∈ values, v.1 ∈ S) :
    ∑ g ∈ S, ((values.filter fun v => v.1 = g).map Prod.snd).sum * x g = (values.map fun v => v.2 * x v.1).sum := by
  induction values with
  | nil => simp
  | cons a l ih =>
    have split : ∀ g, (((a :: l).filter fun v => v.1 = g).map Prod.snd).sum * x g =
        (if a.1 = g then a.2 * x g else 0) + ((l.filter fun v => v.1 = g).map Prod.snd).sum * x g := by
      intro g
      by_cases e : a.1 = g
      · rw [List.filter_cons_of_pos (by simpa using e), if_pos e, List.map_cons, List.sum_cons, add_mul]
      · rw [List.filter_cons_of_neg (by simpa using e), if_neg e, zero_add]
    rw [Finset.sum_congr rfl fun g _ => split g, Finset.sum_add_distrib, Finset.sum_ite_eq,
      if_pos (h a (List.mem_cons_self ..)), ih fun v hv => h v (List.mem_cons_of_mem _ hv), List.map_cons,
      List.sum_cons]

private lemma add_holds {a b c : Entry} {x y : ℝ} (ha : a.Holds x) (hb : b.Holds y) (h : c ∈ Entry.add a b) :
    c.Holds (x + y) := by
  have gen : (∃ z : Arb, c = .ball z ∧ ∀ x y, a.Holds x → b.Holds y → z.Contains (x + y)) → c.Holds (x + y) := by
    rintro ⟨z, rfl, hz⟩
    exact hz x y ha hb
  cases a with
  | whole a =>
    cases b with
    | whole b =>
      have e : c = .whole (a + b) := h
      subst e
      change x + y = ((a + b : ℤ) : ℝ)
      rw [show x = (a : ℝ) from ha, show y = (b : ℝ) from hb, Int.cast_add]
    | ball b => exact gen h
  | ball a =>
    cases b with
    | whole b => exact gen h
    | ball b => exact gen h

private lemma total_holds {rest : List Entry} {xs : List ℝ} (h : List.Forall₂ Entry.Holds rest xs) :
    ∀ (first : Entry) (x0 : ℝ), first.Holds x0 → ∀ t ∈ GaugedNumbering._cell_map.total first rest,
      t.Holds (x0 + xs.sum) := by
  unfold GaugedNumbering._cell_map.total
  induction h with
  | nil =>
    intro first x0 h0 t ht
    rw [List.foldlM_nil, Prog.mem_pure] at ht
    subst ht
    simpa using h0
  | cons hab _ ih =>
    intro first x0 h0 t ht
    rw [List.foldlM_cons, Prog.mem_bind] at ht
    obtain ⟨s, hs, ht⟩ := ht
    have := ih s _ (add_holds h0 hab hs) t ht
    rwa [List.sum_cons, ← add_assoc]

/-! ### Lines 155-161 -/

/-- A number of size at most half of `eta` is rounded to 0 (a tie goes to the even number). -/
private lemma rn_small (M : ArithModel) {x : ℝ} (h : |x| ≤ etaMin / 2) : M.rn x = 0 := by
  by_contra ne
  have z : IsFloat64Unbounded 0 := isFloat64Unbounded_zero
  have near := M.rn_nearest x 0 z
  rw [zero_sub, abs_neg] at near
  obtain ⟨n, hn⟩ := exists_int_mul_etaMin (M.rn_mem x)
  have n0 : n ≠ 0 := by
    rintro rfl
    rw [Int.cast_zero, zero_mul] at hn
    exact ne hn
  have one : etaMin ≤ |M.rn x| := by
    rw [hn, abs_mul, abs_of_pos etaMin_pos]
    exact le_mul_of_one_le_left etaMin_nonneg (by exact_mod_cast Int.one_le_abs n0)
  have tri := abs_sub_abs_le_abs_sub (M.rn x) x
  have tie : |0 - x| = |M.rn x - x| := by
    rw [zero_sub, abs_neg]
    linarith only [near, tri, one, h]
  rcases M.rn_tie_even x 0 z tie (Ne.symm ne) with h0 | ⟨P, e, Pe, -, he, -, hx⟩
  · exact ne h0
  have P0 : P ≠ 0 := by
    rintro rfl
    rw [Int.cast_zero, zero_mul] at hx
    exact ne hx
  have P2 : 2 ≤ |P| := by
    obtain ⟨q, rfl⟩ := Pe
    rcases abs_cases (q + q) with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
  have pw : etaMin ≤ (2 : ℝ) ^ e := by
    rw [etaMin_eq]; exact zpow_le_zpow_right₀ (by norm_num) he
  have two : 2 * etaMin ≤ |M.rn x| := by
    rw [hx, abs_mul, abs_of_pos (zpow_pos (two_pos : (0 : ℝ) < 2) e)]
    exact mul_le_mul (by exact_mod_cast P2) pw etaMin_nonneg (abs_nonneg _)
  linarith only [two, tri, near, h, tie, etaMin_pos, show |M.rn x - x| = |x| by rw [← tie, zero_sub, abs_neg]]

/-- The nearest double of what the nearest double `h` of `m` leaves over is at most `2 u |h|`. -/
private lemma low_of_nearest (M : ArithModel) (m : ℝ) : |M.rn (m - M.rn m)| ≤ 2 * u * |M.rn m| := by
  set h := M.rn m with hh
  set d := m - h with hd
  have u0 := u_nonneg
  have usmall : u ≤ 1 / 100 := by rw [u_eq]; norm_num
  have f22 : IsFloat64Unbounded ((2 : ℝ) ^ (-1022 : ℤ)) := (isFloat64_zpow (by norm_num) (by norm_num)).1
  have f21 : IsFloat64Unbounded ((2 : ℝ) ^ (-1021 : ℤ)) := (isFloat64_zpow (by norm_num) (by norm_num)).1
  by_cases big : (2 : ℝ) ^ (-1021 : ℤ) ≤ |h|
  · have mbig : (2 : ℝ) ^ (-1022 : ℤ) ≤ |m| := by
      by_contra c
      have c' := abs_lt.1 (not_le.1 c)
      have up : h ≤ (2 : ℝ) ^ (-1022 : ℤ) := rn_le_of_le M f22 c'.2.le
      have lo : -((2 : ℝ) ^ (-1022 : ℤ)) ≤ h := le_rn_of_le M (isFloat64Unbounded_neg f22) c'.1.le
      have lt : (2 : ℝ) ^ (-1022 : ℤ) < 2 ^ (-1021 : ℤ) := zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
      exact absurd (big.trans (abs_le.2 ⟨lo, up⟩)) (not_le.2 lt)
    have e1 : |h - m| ≤ u * |m| := rn_rel_err_of_ge M mbig
    have dh : |d| = |h - m| := by rw [hd, abs_sub_comm]
    have mh : |m| ≤ |h| + |d| := by
      have := abs_add_le h d
      rwa [show h + d = m by rw [hd]; ring] at this
    have d1 : (1 - u) * |d| ≤ u * |h| := by
      have a : |d| ≤ u * (|h| + |d|) := by
        refine le_trans (le_of_eq dh) (e1.trans (mul_le_mul_of_nonneg_left mh u0))
      linarith only [a]
    have r1 : |M.rn d| ≤ (1 + u) * |d| + etaMin / 2 := by
      have r := abs_rn_sub_le M d
      have := abs_sub_abs_le_abs_sub (M.rn d) d
      linarith only [this, r]
    have etah : etaMin / 2 ≤ u * |h| / 2 := by
      have e2 : (2 : ℝ) ^ (-1022 : ℤ) = 2 ^ (-1021 : ℤ) / 2 := by
        rw [show (-1021 : ℤ) = -1022 + 1 from rfl, zpow_add_one₀ two_ne_zero]; ring
      rw [etaMin_half_eq_u_mul, e2, mul_div_assoc']
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left big u0) zero_le_two
    have uh0 : 0 ≤ u * |h| := mul_nonneg u0 (abs_nonneg _)
    have A : (1 + u) * ((1 - u) * |d|) ≤ (1 + u) * (u * |h|) := mul_le_mul_of_nonneg_left d1 (by linarith only [u0])
    have B : (1 - u) * |M.rn d| ≤ (1 - u) * ((1 + u) * |d| + etaMin / 2) :=
      mul_le_mul_of_nonneg_left r1 (by linarith only [usmall])
    have C : (1 - u) * (etaMin / 2) ≤ u * |h| / 2 :=
      le_trans (mul_le_of_le_one_left (div_nonneg etaMin_nonneg zero_le_two) (by linarith only [u0])) etah
    have D : (1 - u) * |M.rn d| ≤ (1 - u) * (2 * u * |h|) := by
      have k : (1 + u) + 1 / 2 ≤ (1 - u) * 2 := by linarith only [usmall]
      have K := mul_le_mul_of_nonneg_right k uh0
      calc (1 - u) * |M.rn d| ≤ (1 - u) * ((1 + u) * |d| + etaMin / 2) := B
        _ = (1 + u) * ((1 - u) * |d|) + (1 - u) * (etaMin / 2) := by ring
        _ ≤ (1 + u) * (u * |h|) + u * |h| / 2 := add_le_add A C
        _ ≤ (1 - u) * (2 * u * |h|) := by linarith only [K]
    exact le_of_mul_le_mul_left D (by linarith only [usmall])
  · have big' : |h| < (2 : ℝ) ^ (-1021 : ℤ) := not_le.1 big
    have mlt : |m| < (2 : ℝ) ^ (-1021 : ℤ) := by
      by_contra c
      rcases le_abs.1 (not_lt.1 c) with p | n
      · have : (2 : ℝ) ^ (-1021 : ℤ) ≤ h := le_rn_of_le M f21 p
        exact absurd (this.trans (le_abs_self _)) (not_le.2 big')
      · have : h ≤ -((2 : ℝ) ^ (-1021 : ℤ)) := rn_le_of_le M (isFloat64Unbounded_neg f21) (by linarith only [n])
        have : (2 : ℝ) ^ (-1021 : ℤ) ≤ |h| := le_trans (by linarith only [this]) (neg_le_abs h)
        exact absurd this (not_le.2 big')
    have e0 := etaMin_pos
    -- the nearest multiple of `eta` is a double
    set k := round (m / etaMin) with hk
    have rk := abs_sub_round (m / etaMin)
    rw [← hk] at rk
    have near : |(k : ℝ) * etaMin - m| ≤ etaMin / 2 := by
      have e : (k : ℝ) * etaMin - m = -((m / etaMin - k) * etaMin) := by
        rw [sub_mul, div_mul_cancel₀ m e0.ne']; ring
      rw [e, abs_neg, abs_mul, abs_of_pos e0]
      refine le_trans (mul_le_mul_of_nonneg_right rk e0.le) (le_of_eq ?_)
      ring
    have kbz : |k| ≤ 2 ^ 53 := by
      have mk : |m / etaMin| < 2 ^ 53 := by
        rw [abs_div, abs_of_pos e0, div_lt_iff₀ e0]
        have e : (2 : ℝ) ^ 53 * etaMin = 2 ^ (-1021 : ℤ) := by
          rw [etaMin_eq, ← zpow_natCast, ← zpow_add₀ two_ne_zero]; rfl
        rw [e]; exact mlt
      have kb : |(k : ℝ)| < 2 ^ 53 + 1 := by
        have := abs_sub_abs_le_abs_sub (k : ℝ) (m / etaMin)
        rw [abs_sub_comm (k : ℝ)] at this
        linarith only [this, rk, mk]
      have : |k| < 2 ^ 53 + 1 := by exact_mod_cast kb
      omega
    have fk : IsFloat64Unbounded ((k : ℝ) * etaMin) := by
      rcases lt_or_eq_of_le kbz with lt | eq
      · exact ⟨k, -1074, by omega, le_rfl, by rw [etaMin_eq]⟩
      · have two : k = 2 * (k / 2) ∧ |k / 2| ≤ 2 ^ 53 - 1 := by
          rcases abs_cases k with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases abs_cases (k / 2) with ⟨c, d⟩ | ⟨c, d⟩ <;> omega
        refine ⟨k / 2, -1073, two.2, by norm_num, ?_⟩
        have e : (k : ℝ) = 2 * ((k / 2 : ℤ) : ℝ) := by exact_mod_cast two.1
        rw [etaMin_eq, show (-1073 : ℤ) = -1074 + 1 from rfl, zpow_add_one₀ two_ne_zero, e]
        ring
    have dle : |d| ≤ etaMin / 2 := by
      have := M.rn_nearest m _ fk
      rw [← hh] at this
      rw [hd, abs_sub_comm]
      exact this.trans near
    rw [rn_small M dle, abs_zero]
    exact mul_nonneg (mul_nonneg zero_le_two u0) (abs_nonneg _)

private lemma lit_fin (M : ArithModel) {x : ℝ} (k : ℤ) (k1 : -1074 ≤ k) (k2 : k ≤ 1023) (h : |x| ≤ 2 ^ k) :
    (lit M x).IsFin ∧ (lit M x).val = M.rn x ∧ |M.rn x| ≤ 2 ^ k := by
  have hf := isFloat64_zpow k1 k2
  have b := abs_le.1 h
  have le : |M.rn x| ≤ 2 ^ k :=
    abs_le.2 ⟨le_rn_of_le M (isFloat64Unbounded_neg hf.1) b.1, rn_le_of_le M hf.1 b.2⟩
  have om : |x| ≤ omegaMax := h.trans ((le_abs_self _).trans hf.2)
  obtain ⟨f, v⟩ := lit_val M om
  exact ⟨f, v, le⟩

private lemma big300 : (10 : ℝ) ^ 300 ≤ 2 ^ (1000 : ℤ) := by
  rw [show (1000 : ℤ) = ((1000 : ℕ) : ℤ) from rfl, zpow_natCast, show (300 : ℕ) = 3 * 100 from rfl,
    show (1000 : ℕ) = 10 * 100 from rfl, pow_mul, pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

private lemma pow_step (k : ℤ) : (2 : ℝ) ^ (k + 1) = 2 ^ k + 2 ^ k := by
  rw [zpow_add_one₀ two_ne_zero, mul_two]

private lemma tiny_radius (M : ArithModel) : (lit M (1 / 10 ^ 320)).IsFin ∧ 90 * etaMin ≤ (lit M (1 / 10 ^ 320)).val ∧
    (lit M (1 / 10 ^ 320)).val ≤ 1 := by
  have hx : (0 : ℝ) ≤ 1 / 10 ^ 320 := by positivity
  have x1 : (1 : ℝ) / 10 ^ 320 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have h := lit_fin M (x := 1 / 10 ^ 320) 0 (by norm_num) (by norm_num) (by rw [abs_of_nonneg hx, zpow_zero]; exact x1)
  obtain ⟨f, v, b⟩ := h
  refine ⟨f, ?_, by rw [v]; exact (le_abs_self _).trans (by rwa [zpow_zero] at b)⟩
  have big : 100 * etaMin ≤ 1 / 10 ^ 320 := by
    have n : (100 : ℝ) * 10 ^ 320 ≤ 2 ^ 1074 := by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← pow_add, show 2 + 320 = 3 * 107 + 1 from rfl, pow_add, pow_mul,
        pow_one, show (1074 : ℕ) = 10 * 107 + 4 from rfl, pow_add (2 : ℝ), pow_mul (2 : ℝ)]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by norm_num) _) (by norm_num) (by positivity)
        (by positivity)
    rw [etaMin_eq, show (-1074 : ℤ) = -((1074 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, ← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact n
  have r := rn_ge M hx
  have u0 := u_nonneg
  have us : u ≤ 1 / 100 := by rw [u_eq]; norm_num
  have e0 := etaMin_nonneg
  have m := mul_le_mul_of_nonneg_left big (show 0 ≤ 1 - u by linarith only [us])
  have m2 : 99 / 100 * (100 * etaMin) ≤ (1 - u) * (100 * etaMin) :=
    mul_le_mul_of_nonneg_right (by linarith only [us]) (by linarith only [e0])
  rw [v]
  linarith only [r, m, m2, e0]

private lemma ball_layers (M : ArithModel) {v : Arb} {x : ℝ} (hx : v.Contains x) (mb : |v.mid| ≤ 10 ^ 300)
    (rb : v.rad ≤ 10 ^ 300) {out : Float64Val × Float64Val × Float64Val}
    (ran : out ∈ GaugedNumbering._cell_map.layers M (.ball v)) :
    out.1.IsFin ∧ out.2.1.IsFin ∧ out.2.2.IsFin ∧ 0 ≤ out.2.2.val ∧ |out.2.1.val| ≤ 2 * u * |out.1.val| ∧
      |x - (out.1.val + out.2.1.val)| ≤ out.2.2.val := by
  change out ∈ (Arb.toNearest M v.mid >>= fun head => Arb.toNearest M (v.mid - head.val) >>= fun tail =>
    (Prog.any fun y : ℝ => (∀ t, v.Contains t → |t - head.val - tail.val| ≤ y) ∧
      y ≤ 2 * (|v.mid - head.val - tail.val| + v.rad) + 1) >>= fun y => Arb.toDouble y >>= fun err =>
    pure (head, tail, M.add_rn (M.mul_rn err (lit M (1 + 2 ^ (-50 : ℤ)))) (lit M (1 / 10 ^ 320)))) at ran
  simp only [Prog.mem_bind, Prog.mem_pure] at ran
  obtain ⟨head, hhead, tail, htail, y, hy, err, herr, rfl⟩ := ran
  have u0 := u_nonneg
  have us : u ≤ 1 / 100 := by rw [u_eq]; norm_num
  have e0 := etaMin_nonneg
  have mid2 : |v.mid| ≤ 2 ^ (1000 : ℤ) := mb.trans big300
  have rad2 : v.rad ≤ 2 ^ (1000 : ℤ) := rb.trans big300
  -- the high part
  have H := lit_fin M (x := v.mid) 1000 (by norm_num) (by norm_num) mid2
  have om1 : |v.mid| ≤ omegaMax :=
    mid2.trans ((le_abs_self _).trans (isFloat64_zpow (by norm_num) (by norm_num)).2)
  have eh : head = lit M v.mid := hhead om1
  have hf : head.IsFin := by rw [eh]; exact H.1
  have hv : head.val = M.rn v.mid := by rw [eh]; exact H.2.1
  have hb : |head.val| ≤ 2 ^ (1000 : ℤ) := by rw [hv]; exact H.2.2
  -- the low part
  have p1001 : (2 : ℝ) ^ (1001 : ℤ) = 2 ^ (1000 : ℤ) + 2 ^ (1000 : ℤ) := by
    rw [show (1001 : ℤ) = 1000 + 1 from rfl]; exact pow_step 1000
  have db : |v.mid - head.val| ≤ 2 ^ (1001 : ℤ) := by
    rw [p1001]; exact (abs_sub _ _).trans (add_le_add mid2 hb)
  have T := lit_fin M (x := v.mid - head.val) 1001 (by norm_num) (by norm_num) db
  have om2 : |v.mid - head.val| ≤ omegaMax :=
    db.trans ((le_abs_self _).trans (isFloat64_zpow (by norm_num) (by norm_num)).2)
  have et : tail = lit M (v.mid - head.val) := htail om2
  have tf : tail.IsFin := by rw [et]; exact T.1
  have tv : tail.val = M.rn (v.mid - head.val) := by rw [et]; exact T.2.1
  have tb : |tail.val| ≤ 2 ^ (1001 : ℤ) := by rw [tv]; exact T.2.2
  have low : |tail.val| ≤ 2 * u * |head.val| := by
    rw [tv, hv]; exact low_of_nearest M v.mid
  -- the bound of the rest
  have hxy : |x - head.val - tail.val| ≤ y := hy.1 x hx
  have y0 : 0 ≤ y := le_trans (abs_nonneg _) hxy
  have yB : y ≤ 2 ^ (1005 : ℤ) := by
    have a : |v.mid - head.val - tail.val| ≤ 2 ^ (1001 : ℤ) + 2 ^ (1001 : ℤ) :=
      (abs_sub _ _).trans (add_le_add db tb)
    have one : (1 : ℝ) ≤ 2 ^ (1000 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
    have e : (2 : ℝ) ^ (1005 : ℤ) = 32 * 2 ^ (1000 : ℤ) := by
      rw [show (1005 : ℤ) = 5 + 1000 from rfl, zpow_add₀ two_ne_zero]; norm_num
    rw [e]
    have := hy.2
    rw [p1001] at a
    revert this a rad2 one
    generalize (2 : ℝ) ^ (1000 : ℤ) = P
    intro this a rad2 one
    linarith only [this, a, rad2, one]
  have p1006 : (2 : ℝ) ^ (1006 : ℤ) = 2 ^ (1005 : ℤ) + 2 ^ (1005 : ℤ) := by
    rw [show (1006 : ℤ) = 1005 + 1 from rfl]; exact pow_step 1005
  have half : |y| ≤ omegaMax / 2 := by
    rw [abs_of_nonneg y0, le_div_iff₀ two_pos]
    have f := (isFloat64_zpow (e := 1006) (by norm_num) (by norm_num)).2
    rw [abs_of_nonneg (by positivity)] at f
    rw [p1006] at f
    linarith only [f, yB]
  obtain ⟨ef, ee, e00⟩ := herr half
  have err0 : 0 ≤ err.val := e00 y0
  rw [abs_of_nonneg y0] at ee
  have one5 : (2 : ℝ) ≤ 2 ^ (1005 : ℤ) :=
    le_trans (by norm_num : (2 : ℝ) ≤ 2 ^ (1 : ℤ)) (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have eta1 : etaMin ≤ 1 := by
    rw [etaMin_eq]; exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have maxb : max (2 * u * y) etaMin ≤ 2 * u * y + etaMin :=
    max_le (le_add_of_nonneg_right e0) (le_add_of_nonneg_left (mul_nonneg (mul_nonneg zero_le_two u0) y0))
  have ee' := abs_le.1 (ee.trans maxb)
  have uy : u * y ≤ y / 100 := by
    have := mul_le_mul_of_nonneg_right us y0
    linarith only [this]
  have errB : err.val ≤ 2 ^ (1006 : ℤ) := by
    rw [p1006]
    have e2 := ee'.2
    revert e2 uy yB one5
    generalize (2 : ℝ) ^ (1005 : ℤ) = Q
    intro e2 uy yB one5
    linarith only [e2, uy, eta1, yB, one5, y0]
  -- the factor
  set cc := lit M (1 + 2 ^ (-50 : ℤ)) with hcc
  have c50u : IsFloat64Unbounded (1 + (2 : ℝ) ^ (-50 : ℤ)) :=
    ⟨2 ^ 50 + 1, -50, by norm_num, by norm_num, by norm_num [zpow_neg]⟩
  have c8 : (1 : ℝ) + 2 ^ (-50 : ℤ) = 1 + 8 * u := by rw [u_eq]; norm_num
  have cO : |1 + (2 : ℝ) ^ (-50 : ℤ)| ≤ omegaMax := by
    rw [abs_of_nonneg (by positivity)]
    exact le_trans (by norm_num) two_le_omegaMax
  obtain ⟨cf, cv⟩ := lit_val M cO
  rw [← hcc] at cf cv
  rw [rn_of_unbounded M c50u, c8] at cv
  have c1 : 1 ≤ cc.val := by rw [cv]; linarith only [u0]
  have c2 : cc.val ≤ 2 := by rw [cv]; linarith only [us]
  have p1007 : (2 : ℝ) ^ (1007 : ℤ) = 2 ^ (1006 : ℤ) * 2 := by
    rw [show (1007 : ℤ) = 1006 + 1 from rfl, zpow_add_one₀ two_ne_zero]
  have z0 : 0 ≤ err.val * cc.val := mul_nonneg err0 (le_trans zero_le_one c1)
  have zB : |err.val * cc.val| ≤ 2 ^ (1007 : ℤ) := by
    rw [abs_of_nonneg z0, p1007]
    exact mul_le_mul errB c2 (le_trans zero_le_one c1) (by positivity)
  have A := lit_fin M (x := err.val * cc.val) 1007 (by norm_num) (by norm_num) zB
  have am : M.mul_rn err cc = lit M (err.val * cc.val) := by
    obtain ⟨a, ha, ea⟩ := exists_finite_of_isFin ef
    obtain ⟨b, hb', eb⟩ := exists_finite_of_isFin cf
    rw [ea, eb, M.mul_rn_eq]; rfl
  rw [← am] at A
  set a := M.mul_rn err cc with ha
  obtain ⟨af, av, aB⟩ := A
  rw [← av] at aB
  have erra : err.val ≤ a.val := by
    rw [av]; exact le_rn_of_le M (isFloat64Unbounded_val ef) (le_mul_of_one_le_right err0 c1)
  have al : (1 - u) * (err.val * cc.val) - etaMin / 2 ≤ a.val := by rw [av]; exact rn_ge M z0
  have a0 : 0 ≤ a.val := le_trans err0 erra
  -- the radius
  obtain ⟨tif, til, tih⟩ := tiny_radius M
  set ti := lit M (1 / 10 ^ 320) with hti
  have ti0 : 0 ≤ ti.val := le_trans (mul_nonneg (by norm_num) e0) til
  have s0 : 0 ≤ a.val + ti.val := add_nonneg a0 ti0
  have p1008 : (2 : ℝ) ^ (1008 : ℤ) = 2 ^ (1007 : ℤ) + 2 ^ (1007 : ℤ) := by
    rw [show (1008 : ℤ) = 1007 + 1 from rfl]; exact pow_step 1007
  have sB : |a.val + ti.val| ≤ 2 ^ (1008 : ℤ) := by
    rw [abs_of_nonneg s0, p1008]
    have : (1 : ℝ) ≤ 2 ^ (1007 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
    exact add_le_add ((le_abs_self _).trans aB) (tih.trans this)
  have R := lit_fin M (x := a.val + ti.val) 1008 (by norm_num) (by norm_num) sB
  have rm : M.add_rn a ti = lit M (a.val + ti.val) := by
    obtain ⟨p, hp, ep⟩ := exists_finite_of_isFin af
    obtain ⟨q, hq, eq⟩ := exists_finite_of_isFin tif
    rw [ep, eq, M.add_rn_eq]; rfl
  rw [← rm] at R
  set r := M.add_rn a ti with hr
  obtain ⟨rf, rv, -⟩ := R
  have rl : (1 - u) * (a.val + ti.val) ≤ r.val := by
    rw [rv]; exact rn_add_ge M (isFloat64Unbounded_val af) (isFloat64Unbounded_val tif) s0
  have big : y ≤ r.val := by
    have v0 : 0 ≤ 1 - u := by linarith only [us]
    have h1 := mul_le_mul_of_nonneg_left (add_le_add al (le_refl ti.val)) v0
    have h2 := h1.trans rl
    have k1 : 1 + 5 * u ≤ (1 - u) * (1 - u) * cc.val := by
      rw [cv, u_eq]; norm_num
    have k2 := mul_le_mul_of_nonneg_right k1 err0
    have k3 : 3 * etaMin ≤ (1 - u) * (ti.val - etaMin / 2) := by
      have t1 : 80 * etaMin ≤ ti.val - etaMin / 2 := by linarith only [til, e0]
      have t2 := mul_le_mul_of_nonneg_left t1 v0
      have t3 : 99 / 100 * (80 * etaMin) ≤ (1 - u) * (80 * etaMin) :=
        mul_le_mul_of_nonneg_right (by linarith only [us]) (by linarith only [e0])
      linarith only [t2, t3, e0]
    have e : (1 - u) * ((1 - u) * (err.val * cc.val) - etaMin / 2 + ti.val) =
        (1 - u) * (1 - u) * cc.val * err.val + (1 - u) * (ti.val - etaMin / 2) := by ring
    rw [e] at h2
    have low_r : (1 + 5 * u) * err.val + 3 * etaMin ≤ r.val := le_trans (add_le_add k2 k3) h2
    -- `y (1 - 2u) ≤ err + eta`
    have q : (1 - 2 * u) * y ≤ err.val + etaMin := by linarith only [ee'.1]
    have q2 : (1 - 2 * u) * y ≤ (1 - 2 * u) * ((1 + 3 * u) * err.val + 2 * etaMin) := by
      have k4 : 1 ≤ (1 - 2 * u) * (1 + 3 * u) := by rw [u_eq]; norm_num
      have k5 : 1 ≤ (1 - 2 * u) * 2 := by linarith only [us]
      have m1 := mul_le_mul_of_nonneg_right k4 err0
      have m2 := mul_le_mul_of_nonneg_right k5 e0
      have m4 : err.val + etaMin ≤ (1 - 2 * u) * (1 + 3 * u) * err.val + (1 - 2 * u) * 2 * etaMin := by
        linarith only [m1, m2]
      exact q.trans (m4.trans (le_of_eq (by ring)))
    have q3 : y ≤ (1 + 3 * u) * err.val + 2 * etaMin :=
      le_of_mul_le_mul_left q2 (by linarith only [us])
    have m3 := mul_le_mul_of_nonneg_right (show 1 + 3 * u ≤ 1 + 5 * u by linarith only [u0]) err0
    linarith only [q3, m3, low_r, e0]
  refine ⟨hf, tf, rf, le_trans y0 big, low, ?_⟩
  rw [show x - (head.val + tail.val) = x - head.val - tail.val by ring]
  exact hxy.trans big

private lemma whole_layers (M : ArithModel) {m : ℤ} (hm : |m| ≤ 2 ^ 52) {out : Float64Val × Float64Val × Float64Val}
    (ran : out ∈ GaugedNumbering._cell_map.layers M (.whole m)) :
    out.1.IsFin ∧ out.1.val = m ∧ out.2.1 = float64Zero ∧ out.2.2 = float64Zero := by
  have e : out = (lit M m, float64Zero, float64Zero) := ran
  subst e
  have mr : |(m : ℝ)| ≤ 2 ^ 52 := by exact_mod_cast hm
  have f : IsFloat64 (m : ℝ) := by
    refine ⟨⟨m, 0, hm.trans (by norm_num), by norm_num, by simp⟩, mr.trans ?_⟩
    have h := (isFloat64_zpow (e := 52) (by norm_num) (by norm_num)).2
    rw [abs_of_nonneg (by positivity)] at h
    exact_mod_cast h
  obtain ⟨lf, lv⟩ := lit_val M f.2
  exact ⟨lf, by rw [lv]; exact rn_of_unbounded M f.1, rfl, rfl⟩

/-! ### Line 163 -/

private lemma selection {rows columns : ℕ} (T : Fin rows → Fin columns → ℕ) (col : ∀ j, ∑ i, T i j = 1)
    (row : ∀ i, ∑ j, T i j ≤ 1) :
    (∀ i j, T i j ≤ 1) ∧ (∀ j, ∃! i, T i j = 1) ∧ (∀ i j j', T i j = 1 → T i j' = 1 → j = j') := by
  have le : ∀ i j, T i j ≤ 1 := fun i j =>
    le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) (row i)
  have two : ∀ {n : ℕ} (f : Fin n → ℕ), ∑ i, f i ≤ 1 → ∀ a b, f a = 1 → f b = 1 → a = b := by
    intro n f h a b fa fb
    by_contra ne
    have s := Finset.sum_le_sum_of_subset (f := f) (Finset.subset_univ {a, b})
    rw [Finset.sum_pair ne, fa, fb] at s
    omega
  refine ⟨le, fun j => ?_, fun i j j' a b => two (T i) (row i) j j' a b⟩
  have ex : ∃ i, T i j = 1 := by
    by_contra none
    have z : ∑ i, T i j = 0 := Finset.sum_eq_zero fun i _ => by
      have h1 := le i j
      have h2 : T i j ≠ 1 := fun h => none ⟨i, h⟩
      omega
    rw [col j] at z
    exact one_ne_zero z
  obtain ⟨i, hi⟩ := ex
  exact ⟨i, hi, fun i' hi' => two (fun i => T i j) (col j).le i' i hi' hi⟩

/-! ### The contract -/

theorem GaugedNumbering._cell_map.contract (M : ArithModel) : GaugedNumbering._cell_map.Contract M := by
  refine ⟨fun l ids C flux c phi x h1 h2 h3 => terms_spec l ids C flux c phi x h1 h2 h3,
    fun values S x h => group_sum values S x h, ?_, ?_, fun rows columns T col row => selection T col row⟩
  · intro first rest x0 xs h0 hrest t ht mod out ran
    have held := total_holds hrest first x0 h0 t ht
    cases t with
    | ball v => exact ball_layers M held mod.1 mod.2 ran
    | whole m =>
      obtain ⟨f, v, l, r⟩ := whole_layers M mod ran
      have e : x0 + xs.sum = m := held
      rw [l, r]
      refine ⟨f, trivial, trivial, le_rfl, ?_, ?_⟩
      · change |(0 : ℝ)| ≤ 2 * u * |out.1.val|
        rw [abs_zero]
        exact mul_nonneg (mul_nonneg zero_le_two u_nonneg) (abs_nonneg _)
      · change |x0 + xs.sum - (out.1.val + 0)| ≤ 0
        rw [e, v, add_zero, sub_self, abs_zero]
  · intro m hm out ran
    obtain ⟨-, v, l, r⟩ := whole_layers M hm ran
    exact ⟨v, l, r⟩

/-- A result exists for a ball: the ball of radius 0 about 1. -/
example (M : ArithModel) : ∃ (v : Arb) (x : ℝ) (out : Float64Val × Float64Val × Float64Val),
    (Entry.ball v).Holds x ∧ (Entry.ball v).Moderate ∧ out ∈ GaugedNumbering._cell_map.layers M (.ball v) := by
  obtain ⟨err, herr⟩ := Arb.exists_toDouble
    (|1 - (lit M 1).val - (lit M (1 - (lit M 1).val)).val|)
  set h := lit M 1 with hh
  set l := lit M (1 - h.val) with hl
  refine ⟨⟨1, 0, le_rfl⟩, 1, (h, l, M.add_rn (M.mul_rn err (lit M (1 + 2 ^ (-50 : ℤ)))) (lit M (1 / 10 ^ 320))),
    ?_, ?_, ?_⟩
  · change |(1 : ℝ) - 1| ≤ 0
    simp
  · refine ⟨?_, by positivity⟩
    change |(1 : ℝ)| ≤ 10 ^ 300
    rw [abs_one]
    exact one_le_pow₀ (by norm_num)
  · change (h, l, _) ∈ (Arb.toNearest M 1 >>= fun head => Arb.toNearest M (1 - head.val) >>= fun tail =>
      (Prog.any fun y : ℝ => (∀ t, (⟨1, 0, le_rfl⟩ : Arb).Contains t → |t - head.val - tail.val| ≤ y) ∧
        y ≤ 2 * (|1 - head.val - tail.val| + 0) + 1) >>= fun y => Arb.toDouble y >>= fun err =>
      pure (head, tail, M.add_rn (M.mul_rn err (lit M (1 + 2 ^ (-50 : ℤ)))) (lit M (1 / 10 ^ 320))))
    simp only [Prog.mem_bind, Prog.mem_pure]
    refine ⟨h, fun _ => hh, l, fun _ => hl, |1 - h.val - l.val|, ⟨fun t ht => ?_, ?_⟩, err, herr, rfl⟩
    · have : t = 1 := by
        have h0 : |t - 1| ≤ 0 := ht
        have := abs_nonpos_iff.1 h0
        linarith only [this]
      rw [this]
    · have := abs_nonneg (1 - h.val - l.val)
      linarith only [this]

end cells.skeleton_maps

#print axioms cells.skeleton_maps.GaugedNumbering._cell_map.contract
