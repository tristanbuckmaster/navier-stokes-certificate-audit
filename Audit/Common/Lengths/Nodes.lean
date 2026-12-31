import Audit.Common.Lengths.GaussNodes

/-!
# The cells of the grid and the nodes

Page: `Common/Lengths.md`, section 2, "The cells of the grid" and "The nodes".

The tests of the data (section 2, j and k), the test on the class of the last cell and what `orbit/polynomials.md`
says about `refine_breaks` (it has no Lean) are the fields of `Tested`. The number of nodes (section 2, m) and the range
of `L₀` (a) are hypotheses of the theorem. The rule of Gauss is `orbit.tables.GaussRule01`.
-/

namespace Common.Lengths

open orbit.tables

/-- A cell of a mesh: two of its points with no point of the mesh between them. -/
def IsCell (mesh : Finset ℝ) (a b : ℝ) : Prop := a ∈ mesh ∧ b ∈ mesh ∧ a < b ∧ ∀ t ∈ mesh, ¬ (a < t ∧ t < b)

/-- The meshes. `common_t`, `common_x`: the common mesh of the passes. `fields_t`, `fields_x`: all breaks of all the
families from which the grid is built. The passes give the grid the common mesh as one more family
(`defect/defect.py:414, 464`), so there these two are `common_t`, `common_x` themselves; with the breaks of the fields
alone, `last_whole`, `steps` and the cells in `x` would not be those of the program. `knots`: the knots of `χ`.
`grid_t`: `t_breaks` of the grid (`orbit/cell_grid.py:89`); in `x` the grid is `fields_x` itself (line 92).
`cls a b`: the class of the cell `(a, b)`. -/
structure Meshes where
  common_t : Finset ℝ
  common_x : Finset ℝ
  fields_t : Finset ℝ
  fields_x : Finset ℝ
  knots : Finset ℝ
  grid_t : Finset ℝ
  cls : ℝ → ℝ → ℕ

/-- What the tests and `refine_breaks` give. -/
structure Tested (m : Meshes) : Prop where
  /-- j, `defect/ranges.py:170`: first inner break in `t` at least `10⁻³`. -/
  first_t : ∀ t ∈ m.common_t, t ≠ 0 → 1e-3 ≤ t
  /-- j: last inner break in `t` at most `1 - 10⁻⁵`. -/
  last_t : ∀ t ∈ m.common_t, t ≠ 1 → t ≤ 1 - 1e-5
  /-- j: last inner break in `x` at most `1 - 4·10⁻⁴`. -/
  last_x : ∀ x ∈ m.common_x, x ≠ 1 → x ≤ 1 - 4e-4
  /-- The common mesh runs from 0 to 1 (`defect/ranges.py:167-169`). -/
  range_t : ∀ t ∈ m.common_t, 0 ≤ t ∧ t ≤ 1
  range_x : ∀ x ∈ m.common_x, 0 ≤ x ∧ x ≤ 1
  /-- The common mesh contains the breaks of the fields (`defect/defect.py:412-413`). -/
  sub_t : m.fields_t ⊆ m.common_t
  sub_x : m.fields_x ⊆ m.common_x
  /-- The meshes of the fields run from 0 to 1. -/
  ends_t : 0 ∈ m.fields_t ∧ 1 ∈ m.fields_t
  ends_x : 0 ∈ m.fields_x ∧ 1 ∈ m.fields_x
  /-- The knots are in `[0, 1]` (`orbit/cell_grid.py:110-117`). -/
  range_knots : ∀ κ ∈ m.knots, 0 ≤ κ ∧ κ ≤ 1
  /-- k, `checks/side_conditions.py:632-637`: the first inner knot of `χ` is a break of the common mesh. -/
  knot_first : ∃ κ₁ ∈ m.common_t, κ₁ ≠ 0 ∧ ∀ κ ∈ m.knots, κ ≠ 0 → κ₁ ≤ κ
  /-- k: no inner knot is larger than the last inner break. -/
  knot_last : ∀ κ ∈ m.knots, κ ≠ 1 → ∃ c ∈ m.common_t, c ≠ 1 ∧ κ ≤ c
  /-- `refine_breaks`, conclusion 1: the result contains every old break. -/
  keeps : m.fields_t ∪ m.knots ⊆ m.grid_t
  range_grid : ∀ t ∈ m.grid_t, 0 ≤ t ∧ t ≤ 1
  /-- `refine_breaks`, conclusion 2: the last old cell is not divided. -/
  last_whole : ∀ t ∈ m.grid_t, t ≠ 1 → ∃ b ∈ m.fields_t ∪ m.knots, b ≠ 1 ∧ t ≤ b
  /-- `refine_breaks`, conclusion 2: the first point after 0 is the first old one, or it is larger than 0.087. -/
  first_point : ∀ t ∈ m.grid_t, t ≠ 0 → (∃ b ∈ m.fields_t ∪ m.knots, b ≠ 0 ∧ b ≤ t) ∨ 0.087 < t
  /-- `refine_breaks`, *Computes* and *Why* 4. Each old cell `(l, r)` but the last gets the points that divide `1 - t`
  in `k` equal ratios, `k = ⌈ln((1-l)/(1-r)) / ln 1.5⌉`. Held: `ln((1-l)/(1-r)) ≤ 1.003 k ln 1.5` (the logarithm has a
  relative error below `10⁻³`), and each held point has `1 - p` within the relative error `2·10⁻³`.
  If `l` and `r` are so close that the held quotient `(1-l)/(1-r)` is 1, the program's `k` is 0 and it adds no point;
  the clause then holds with `k = 1`. -/
  steps : ∀ l r, IsCell (m.fields_t ∪ m.knots) l r → r ≠ 1 → ∃ k : ℕ, 1 ≤ k ∧ ∃ p : ℕ → ℝ, p 0 = l ∧ p k = r ∧
    (∀ i ≤ k, p i ∈ m.grid_t) ∧ Real.log ((1 - l) / (1 - r)) ≤ 1.003 * k * Real.log 1.5 ∧
    ∀ i, 0 < i → i < k → |(1 - p i) - (1 - l) * ((1 - r) / (1 - l)) ^ ((i : ℝ) / k)| ≤
      2e-3 * ((1 - l) * ((1 - r) / (1 - l)) ^ ((i : ℝ) / k))
  /-- The last cell has class 1 (`orbit/cell_grid.py:126-131`; there is a cut-off, `defect/defect.py:398`). -/
  last_class : ∀ a b, IsCell m.grid_t a b → b = 1 → m.cls a b = 1

/-- From j and k: every inner old break in `t` lies in `[10⁻³, 1 - 10⁻⁵]`. -/
private lemma old_inner {m : Meshes} (h : Tested m) {t : ℝ} (ht : t ∈ m.fields_t ∪ m.knots) :
    0 ≤ t ∧ t ≤ 1 ∧ (t ≠ 0 → 1e-3 ≤ t) ∧ (t ≠ 1 → t ≤ 1 - 1e-5) := by
  rcases Finset.mem_union.1 ht with f | κ
  · have c := h.sub_t f
    exact ⟨(h.range_t t c).1, (h.range_t t c).2, h.first_t t c, h.last_t t c⟩
  refine ⟨(h.range_knots t κ).1, (h.range_knots t κ).2, fun t0 => ?_, fun t1 => ?_⟩
  · obtain ⟨κ₁, c, c0, le⟩ := h.knot_first
    exact (h.first_t κ₁ c c0).trans (le t κ t0)
  · obtain ⟨c, cm, c1, le⟩ := h.knot_last t κ t1
    exact le.trans (h.last_t c cm c1)

/-- In a cell of the grid that does not end at 1, `1 - t` changes at most by the factor `1.51`. -/
private lemma ratio {m : Meshes} (h : Tested m) {a b : ℝ} (cell : IsCell m.grid_t a b) (b1 : b < 1) :
    1 - a ≤ 1.51 * (1 - b) := by
  classical
  obtain ⟨am, bm, ab, none⟩ := cell
  have a0 := (h.range_grid a am).1
  set old := m.fields_t ∪ m.knots with hold
  have zero : (0 : ℝ) ∈ old := Finset.mem_union_left _ h.ends_t.1
  have one : (1 : ℝ) ∈ old := Finset.mem_union_left _ h.ends_t.2
  have ne1 : (old.filter (· ≤ a)).Nonempty := ⟨0, Finset.mem_filter.2 ⟨zero, a0⟩⟩
  have ne2 : (old.filter (b ≤ ·)).Nonempty := ⟨1, Finset.mem_filter.2 ⟨one, b1.le⟩⟩
  set l := (old.filter (· ≤ a)).max' ne1 with hl
  set r := (old.filter (b ≤ ·)).min' ne2 with hr
  have lm := Finset.mem_filter.1 ((old.filter (· ≤ a)).max'_mem ne1)
  have rm := Finset.mem_filter.1 ((old.filter (b ≤ ·)).min'_mem ne2)
  rw [← hl] at lm
  rw [← hr] at rm
  have r1 : r < 1 := by
    obtain ⟨o, om, o1, bo⟩ := h.last_whole b bm b1.ne
    have : r ≤ o := Finset.min'_le _ _ (Finset.mem_filter.2 ⟨om, bo⟩)
    exact this.trans_lt (lt_of_le_of_ne (old_inner h om).2.1 o1)
  have cellold : IsCell old l r := by
    refine ⟨lm.1, rm.1, lm.2.trans_lt (ab.trans_le rm.2), fun t ht ⟨lt, tr⟩ => ?_⟩
    rcases le_or_gt t a with ta | ta
    · exact absurd (Finset.le_max' (old.filter (· ≤ a)) t (Finset.mem_filter.2 ⟨ht, ta⟩)) (not_le.2 lt)
    rcases lt_or_ge t b with tb | tb
    · exact none t (h.keeps ht) ⟨ta, tb⟩
    · exact absurd (Finset.min'_le (old.filter (b ≤ ·)) t (Finset.mem_filter.2 ⟨ht, tb⟩)) (not_le.2 tr)
  obtain ⟨k, k1, p, p0, pk, pm, lg, near⟩ := h.steps l r cellold r1.ne
  set q := (1 - r) / (1 - l) with hq
  have l1 : 0 < 1 - l := by linarith [lm.2, ab, b1]
  have r1' : 0 < 1 - r := by linarith
  have q0 : 0 < q := div_pos r1' l1
  have kR : (0 : ℝ) < k := by exact_mod_cast k1
  -- every point, the two ends included, is near the exact one
  have all : ∀ i ≤ k, 0.998 * ((1 - l) * q ^ ((i : ℝ) / k)) ≤ 1 - p i ∧
      1 - p i ≤ 1.002 * ((1 - l) * q ^ ((i : ℝ) / k)) := by
    intro i ik
    have pos : 0 < (1 - l) * q ^ ((i : ℝ) / k) := mul_pos l1 (Real.rpow_pos_of_pos q0 _)
    rcases Nat.eq_zero_or_pos i with rfl | i0
    · rw [p0, Nat.cast_zero, zero_div, Real.rpow_zero, mul_one]
      constructor <;> linarith
    rcases ik.lt_or_eq with lt | rfl
    · have := abs_le.1 (near i i0 lt)
      constructor <;> linarith [this.1, this.2]
    · have e : (1 - l) * q ^ ((i : ℝ) / i) = 1 - r := by
        rw [div_self kR.ne', Real.rpow_one, hq, mul_div_cancel₀ _ l1.ne']
      rw [pk, e]
      constructor <;> linarith
  -- the piece that contains the cell
  have ne3 : ((Finset.range (k + 1)).filter fun i => p i ≤ a).Nonempty :=
    ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by rw [p0]; exact lm.2⟩⟩
  set i := ((Finset.range (k + 1)).filter fun i => p i ≤ a).max' ne3 with hi
  have im := Finset.mem_filter.1 (((Finset.range (k + 1)).filter fun i => p i ≤ a).max'_mem ne3)
  rw [← hi, Finset.mem_range] at im
  have ik : i < k := by
    refine lt_of_le_of_ne (Nat.lt_succ_iff.1 im.1) fun e => ?_
    have := im.2
    rw [e, pk] at this
    linarith [rm.2]
  have next : b ≤ p (i + 1) := by
    have gt : a < p (i + 1) := by
      by_contra c
      have : i + 1 ≤ i := Finset.le_max' ((Finset.range (k + 1)).filter fun i => p i ≤ a) (i + 1)
        (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), not_lt.1 c⟩)
      omega
    exact not_lt.1 fun c => none _ (pm (i + 1) ik) ⟨gt, c⟩
  have lower := (all (i + 1) ik).1
  have upper := (all i ik.le).2
  have step : q ^ ((i : ℝ) / k) ≤ 1.502 * q ^ (((i + 1 : ℕ) : ℝ) / k) := by
    have e : (((i + 1 : ℕ) : ℝ) / k) = (i : ℝ) / k + 1 / k := by push_cast; ring
    have inv : 1 ≤ 1.502 * q ^ (1 / (k : ℝ)) := by
      set x : ℝ := 1.003 * Real.log 1.5 with hx
      have lg15 : Real.log 1.5 ≤ 0.406 := by
        have h1 : Real.log 1.5 = Real.log 3 - Real.log 2 := by
          rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
        have h2 : Real.log 1.5 ≤ 0.4055 := by
          rw [Real.log_le_iff_le_exp (by norm_num)]
          refine le_trans ?_ (Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.4055 by norm_num) 7)
          norm_num [Finset.sum_range_succ, Nat.factorial]
        linarith
      have ex : Real.exp x ≤ 1.502 := by
        have e1 : Real.exp x = 1.5 * Real.exp (0.003 * Real.log 1.5) := by
          rw [show x = Real.log 1.5 + 0.003 * Real.log 1.5 by rw [hx]; ring, Real.exp_add,
            Real.exp_log (by norm_num)]
        have s0 : 0 ≤ Real.log 1.5 := Real.log_nonneg (by norm_num)
        have s1 : (0.003 : ℝ) * Real.log 1.5 ≤ 0.00122 := by linarith
        have b1 : Real.exp (0.003 * Real.log 1.5) ≤ 1 / (1 - 0.003 * Real.log 1.5) :=
          Real.exp_bound_div_one_sub_of_interval (by positivity) (by linarith)
        have b2 : 1 / (1 - 0.003 * Real.log 1.5) ≤ 1 / (1 - 0.00122) :=
          one_div_le_one_div_of_le (by norm_num) (by linarith)
        rw [e1]
        calc 1.5 * Real.exp (0.003 * Real.log 1.5) ≤ 1.5 * (1 / (1 - 0.00122)) :=
              mul_le_mul_of_nonneg_left (b1.trans b2) (by norm_num)
          _ ≤ 1.502 := by norm_num
      have lq : -x ≤ Real.log q * (1 / k) := by
        have e2 : Real.log q = -Real.log ((1 - l) / (1 - r)) := by rw [hq, ← Real.log_inv, inv_div]
        rw [e2, mul_one_div, le_div_iff₀ kR]
        have : 1.003 * (k : ℝ) * Real.log 1.5 = x * k := by rw [hx]; ring
        linarith
      have : Real.exp (-x) ≤ q ^ (1 / (k : ℝ)) := by
        rw [Real.rpow_def_of_pos q0]; exact Real.exp_le_exp.2 lq
      calc (1 : ℝ) = Real.exp x * Real.exp (-x) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        _ ≤ 1.502 * q ^ (1 / (k : ℝ)) := mul_le_mul ex this (Real.exp_pos _).le (by norm_num)
    rw [e, Real.rpow_add q0]
    have := mul_le_mul_of_nonneg_left inv (Real.rpow_pos_of_pos q0 ((i : ℝ) / k)).le
    linarith
  have Q0 : 0 ≤ (1 - l) * q ^ (((i + 1 : ℕ) : ℝ) / k) := (mul_pos l1 (Real.rpow_pos_of_pos q0 _)).le
  have s := mul_le_mul_of_nonneg_left step l1.le
  have pa : 1 - a ≤ 1 - p i := by linarith [im.2]
  have pb : 1 - p (i + 1) ≤ 1 - b := by linarith
  nlinarith

/-- **Section 2, the cells of the grid and the nodes.** `(a, b)` is a cell of class 0 of the grid in `t`, `(c, d)` a
cell in `x`; `yt`, `yx` are the nodes on `(0, 1)` of the two rules. Conclusions:

1. The cell: `b ≤ 1 - 10⁻⁵`, `b ≥ 10⁻³`, its width is at most `0.34` (half width `≤ 0.17`) and at most `0.51 s` for
   each `s = 1 - t` of the cell.
2. Each node `t`: `t ≥ 10⁻³/289²`, `s ≥ 10⁻⁵` (so `1/s ≤ 10⁵`), and `R = L₀ t / s` has `1/R ≤ 8.4·10⁶ s` and
   `R ≤ 100/s`.
3. Each node `x`: `0 ≤ x < 1`, and `q = 1 - x²` has `1/q ≤ 1.66·10⁸`. -/
theorem nodes (m : Meshes) (h : Tested m) {a b c d : ℝ} (cell_t : IsCell m.grid_t a b) (inner : m.cls a b = 0)
    (cell_x : IsCell m.fields_x c d) {N K : ℕ} {yt ct : Fin N → ℝ} {yx cx : Fin K → ℝ}
    (gauss_t : GaussRule01 N yt ct) (gauss_x : GaussRule01 K yx cx) (Nm : N ≤ 144) (Km : K ≤ 128)
    {L0 : ℝ} (L0lo : 10 ≤ L0) (L0hi : L0 ≤ 100) :
    (b ≤ 1 - 1e-5 ∧ 1e-3 ≤ b ∧ b - a ≤ 0.34 ∧ ∀ t ∈ Set.Icc a b, b - a ≤ 0.51 * (1 - t)) ∧
    (∀ i, let t := nodeOn a b yt i
      1e-3 / 289 ^ 2 ≤ t ∧ 1e-5 ≤ 1 - t ∧ 1 / (1 - t) ≤ 1e5 ∧ 0 < L0 * t / (1 - t) ∧
        1 / (L0 * t / (1 - t)) ≤ 8.4e6 * (1 - t) ∧ L0 * t / (1 - t) ≤ 100 / (1 - t)) ∧
    (∀ j, let x := nodeOn c d yx j
      0 ≤ x ∧ x < 1 ∧ 0 < 1 - x ^ 2 ∧ 1 / (1 - x ^ 2) ≤ 1.66e8) := by
  have am := cell_t.1
  have bm := cell_t.2.1
  have ab := cell_t.2.2.1
  have a0 := (h.range_grid a am).1
  have b1 : b < 1 := by
    refine lt_of_le_of_ne (h.range_grid b bm).2 fun e => ?_
    have := h.last_class a b cell_t e
    omega
  have b_hi : b ≤ 1 - 1e-5 := by
    obtain ⟨o, om, o1, bo⟩ := h.last_whole b bm b1.ne
    exact bo.trans ((old_inner h om).2.2.2 o1)
  have first : ∀ t ∈ m.grid_t, t ≠ 0 → 1e-3 ≤ t := by
    intro t tm t0
    rcases h.first_point t tm t0 with ⟨o, om, o0, ot⟩ | big
    · exact ((old_inner h om).2.2.1 o0).trans ot
    · exact le_trans (by norm_num) big.le
  have b_lo : 1e-3 ≤ b := first b bm (by linarith : (0 : ℝ) < b).ne'
  have rat := ratio h cell_t b1
  have width : b - a ≤ 0.34 := by linarith
  refine ⟨⟨b_hi, b_lo, width, fun t ht => by linarith [ht.2]⟩, fun i => ?_, fun j => ?_⟩
  · intro t
    have ends := gauss_node_ends gauss_t i
    have y := gauss_t.mem i
    have NN : (N : ℝ) * (N + 1) ≤ 20880 := by
      have : (N : ℝ) ≤ 144 := by exact_mod_cast Nm
      calc (N : ℝ) * (N + 1) ≤ 144 * (144 + 1) :=
            mul_le_mul this (by linarith) (by positivity) (by norm_num)
        _ = 20880 := by norm_num
    have ylo : 1 ≤ 20880 * yt i := ends.1.trans (mul_le_mul_of_nonneg_right NN y.1.le)
    have tdef : t = a + (b - a) * yt i := rfl
    have tlt : t < b := by
      have := mul_lt_mul_of_pos_left y.2 (sub_pos.2 ab)
      linarith
    have t_lo : 1e-3 / 289 ^ 2 ≤ t := by
      have prod : 0 ≤ (b - a) * yt i := mul_nonneg (sub_pos.2 ab).le y.1.le
      by_cases za : a = 0
      · rw [tdef, za, zero_add, sub_zero]
        have h1 : (1e-3 : ℝ) * (1 / 20880) ≤ b * yt i :=
          mul_le_mul b_lo (by linarith) (by norm_num) (by linarith)
        exact le_trans (by norm_num) h1
      · have := first a am za
        have e : (1e-3 : ℝ) / 289 ^ 2 ≤ 1e-3 := by norm_num
        linarith
    have t0 : 0 < t := lt_of_lt_of_le (by norm_num) t_lo
    have s_lo : 1e-5 ≤ 1 - t := by linarith
    have s0 : 0 < 1 - t := lt_of_lt_of_le (by norm_num) s_lo
    have L00 : 0 < L0 := by linarith
    have prodL : 10 * (1e-3 / 289 ^ 2) ≤ L0 * t := mul_le_mul L0lo t_lo (by norm_num) L00.le
    refine ⟨t_lo, s_lo, ?_, div_pos (mul_pos L00 t0) s0, ?_, ?_⟩
    · rw [div_le_iff₀ s0]; linarith
    · rw [one_div_div, div_le_iff₀ (mul_pos L00 t0)]
      have key : (1 : ℝ) ≤ 8.4e6 * (L0 * t) :=
        le_trans (by norm_num) (mul_le_mul_of_nonneg_left prodL (by norm_num : (0 : ℝ) ≤ 8.4e6))
      calc 1 - t = (1 - t) * 1 := (mul_one _).symm
        _ ≤ (1 - t) * (8.4e6 * (L0 * t)) := mul_le_mul_of_nonneg_left key s0.le
        _ = 8.4e6 * (1 - t) * (L0 * t) := by ring
    · refine div_le_div_of_nonneg_right ?_ s0.le
      calc L0 * t ≤ 100 * 1 := mul_le_mul L0hi (by linarith) t0.le (by norm_num)
        _ = 100 := mul_one _
  · intro x
    have cm := cell_x.1
    have dm := cell_x.2.1
    have cd := cell_x.2.2.1
    have crange := h.range_x c (h.sub_x cm)
    have drange := h.range_x d (h.sub_x dm)
    have ends := gauss_node_ends gauss_x j
    have y := gauss_x.mem j
    have NN : (K : ℝ) * (K + 1) ≤ 16512 := by
      have : (K : ℝ) ≤ 128 := by exact_mod_cast Km
      calc (K : ℝ) * (K + 1) ≤ 128 * (128 + 1) :=
            mul_le_mul this (by linarith) (by positivity) (by norm_num)
        _ = 16512 := by norm_num
    have yhi : 1 ≤ 16512 * (1 - yx j) :=
      ends.2.trans (mul_le_mul_of_nonneg_right NN (by linarith [y.2]))
    have xdef : x = c + (d - c) * yx j := rfl
    have prod : 0 ≤ (d - c) * yx j := mul_nonneg (sub_pos.2 cd).le y.1.le
    have x0 : 0 ≤ x := by linarith [crange.1]
    have xd : x < d := by
      have := mul_lt_mul_of_pos_left y.2 (sub_pos.2 cd)
      linarith
    have gap : 4e-4 / 16512 ≤ 1 - x := by
      by_cases d1 : d = 1
      · have c1 : c ≠ 1 := by linarith
        have hc := h.last_x c (h.sub_x cm) c1
        have e : 1 - x = (1 - c) * (1 - yx j) := by rw [xdef, d1]; ring
        rw [e]
        have h1 : (4e-4 : ℝ) * (1 / 16512) ≤ (1 - c) * (1 - yx j) :=
          mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
        exact le_trans (by norm_num) h1
      · have := h.last_x d (h.sub_x dm) d1
        have e : (4e-4 : ℝ) / 16512 ≤ 4e-4 := by norm_num
        linarith
    have x1 : x < 1 := by linarith [drange.2]
    have q_lo : 4e-4 / 16512 ≤ 1 - x ^ 2 := by
      have : 1 - x ≤ 1 - x ^ 2 := by
        have := mul_le_of_le_one_left x0 x1.le
        rw [sq]; linarith
      exact gap.trans this
    have q0 : 0 < 1 - x ^ 2 := lt_of_lt_of_le (by norm_num) q_lo
    refine ⟨x0, x1, q0, ?_⟩
    exact (one_div_le_one_div_of_le (by norm_num) q_lo).trans (by norm_num)

/-! ### The assumptions can all hold -/

/-- A grid with the cells `(0, 0.2929)`, `(0.2929, 1/2)`, `(1/2, 1)` in `t` and one cell in `x`. -/
noncomputable def exampleMeshes : Meshes where
  common_t := {0, 1 / 2, 1}
  common_x := {0, 1}
  fields_t := {0, 1 / 2, 1}
  fields_x := {0, 1}
  knots := {0, 1 / 2, 1}
  grid_t := {0, 0.2929, 1 / 2, 1}
  cls := fun _ b => if b = 1 then 1 else 0

lemma exampleMeshes_tested : Tested exampleMeshes := by
  have union : exampleMeshes.fields_t ∪ exampleMeshes.knots = {0, 1 / 2, 1} := Finset.union_self _
  refine ⟨?_, ?_, ?_, ?_, ?_, Finset.Subset.refl _, Finset.Subset.refl _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun a b _ e => if_pos e⟩
  all_goals try rw [union]
  all_goals simp only [exampleMeshes, Finset.mem_insert, Finset.mem_singleton]
  · rintro t (rfl | rfl | rfl) <;> norm_num
  · rintro t (rfl | rfl | rfl) <;> norm_num
  · rintro t (rfl | rfl) <;> norm_num
  · rintro t (rfl | rfl | rfl) <;> norm_num
  · rintro t (rfl | rfl) <;> norm_num
  · simp
  · simp
  · rintro t (rfl | rfl | rfl) <;> norm_num
  · refine ⟨1 / 2, by simp, by norm_num, ?_⟩
    rintro t (rfl | rfl | rfl) <;> norm_num
  · rintro t (rfl | rfl | rfl) h
    · exact ⟨0, by simp, by norm_num, le_rfl⟩
    · exact ⟨1 / 2, by simp, by norm_num, le_rfl⟩
    · exact absurd rfl h
  · intro t
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl) <;> simp
  · rintro t (rfl | rfl | rfl | rfl) <;> norm_num
  · rintro t (rfl | rfl | rfl | rfl) h
    · exact ⟨0, by simp, by norm_num, le_rfl⟩
    · exact ⟨1 / 2, by simp, by norm_num, by norm_num⟩
    · exact ⟨1 / 2, by simp, by norm_num, le_rfl⟩
    · exact absurd rfl h
  · rintro t (rfl | rfl | rfl | rfl) h
    · exact absurd rfl h
    · exact Or.inr (by norm_num)
    · exact Or.inl ⟨1 / 2, by simp, by norm_num, le_rfl⟩
    · exact Or.inl ⟨1, by simp, by norm_num, le_rfl⟩
  · rintro l r ⟨lm, rm, lr, none⟩ r1
    simp only [Finset.mem_insert, Finset.mem_singleton] at lm rm
    have h0 : l = 0 ∧ r = 1 / 2 := by
      rcases rm with rfl | rfl | rfl
      · rcases lm with rfl | rfl | rfl <;> norm_num at lr
      · rcases lm with rfl | rfl | rfl
        · exact ⟨rfl, rfl⟩
        · norm_num at lr
        · norm_num at lr
      · exact absurd rfl r1
    obtain ⟨rfl, rfl⟩ := h0
    refine ⟨2, by norm_num, fun i => if i = 0 then 0 else if i = 1 then 0.2929 else 1 / 2, rfl, rfl, ?_, ?_, ?_⟩
    · intro i hi
      interval_cases i <;> simp
    · have e : ((1 : ℝ) - 0) / (1 - 1 / 2) = 2 := by norm_num
      rw [e]
      have : Real.log 2 ≤ Real.log (1.5 ^ 2) := Real.log_le_log (by norm_num) (by norm_num)
      rw [Real.log_pow] at this
      have l0 : 0 ≤ Real.log 1.5 := Real.log_nonneg (by norm_num)
      push_cast at this ⊢
      linarith
    · intro i i0 i2
      obtain rfl : i = 1 := by omega
      have e : ((1 : ℝ) - 1 / 2) / (1 - 0) = 1 / 2 := by norm_num
      rw [e]
      have e2 : (((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = 1 / 2 := by norm_num
      rw [e2, ← Real.sqrt_eq_rpow]
      have lo : (0.707 : ℝ) ≤ Real.sqrt (1 / 2) := Real.le_sqrt_of_sq_le (by norm_num)
      have hi : Real.sqrt (1 / 2) ≤ 0.7072 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      simp only [one_ne_zero, if_false, if_true]
      rw [abs_le]
      constructor <;> linarith

lemma exampleMeshes_cell_t : IsCell exampleMeshes.grid_t 0 0.2929 := by
  refine ⟨by simp [exampleMeshes], by simp [exampleMeshes], by norm_num, fun t ht => ?_⟩
  simp only [exampleMeshes, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> norm_num

lemma exampleMeshes_cell_x : IsCell exampleMeshes.fields_x 0 1 := by
  refine ⟨by simp [exampleMeshes], by simp [exampleMeshes], by norm_num, fun t ht => ?_⟩
  simp only [exampleMeshes, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;> norm_num

/-- The hypotheses of `nodes` can all hold. -/
example : (0.2929 : ℝ) ≤ 1 - 1e-5 :=
  (nodes exampleMeshes exampleMeshes_tested exampleMeshes_cell_t (by norm_num [exampleMeshes])
    exampleMeshes_cell_x gaussRule01_one gaussRule01_one (by norm_num) (by norm_num) (L0 := 10) le_rfl
    (by norm_num)).1.1

end Common.Lengths
