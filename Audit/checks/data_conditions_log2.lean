import Audit.Common.Float
import NSOrbit.Proofs.KitFloat

/-!
# Helper for `data_conditions.lean`: rounded logarithms and the end nodes

The facts that `finite_log2_bounds.contract` needs: bounds for single rounded operations, the end nodes
`finite_node_ends` (lines 1554-1558), and pairs (low, high) that hold a number up to an error.
-/

open NSOrbit NSOrbit.KitFloat Common
open scoped Classical

namespace checks.data_conditions

/-! ## Small facts on rounded numbers -/

/-- A real of size at most `10^30` rounds to a finite number. -/
lemma fin (M : ArithModel) {x : ℝ} (hx : |x| ≤ 10 ^ 30) :
    (roundRNVal M.rn M.rn_mem x).IsFin ∧ (roundRNVal M.rn M.rn_mem x).val = M.rn x := by
  have h : (roundRNVal M.rn M.rn_mem x).IsFin := (roundRNVal_isFin_iff M).2 (abs_rn_le_omegaMax M
    (le_trans hx (le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num : 30 ≤ 100))
      ten_pow_100_le_omegaMax)))
  exact ⟨h, roundRNVal_val M h⟩

lemma add_fin (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin)
    (h : |a.val + b.val| ≤ 10 ^ 30) : (M.add_rn a b).IsFin ∧ (M.add_rn a b).val = M.rn (a.val + b.val) := by
  rw [add_rn_finite M ha hb]; exact fin M h

lemma sub_fin (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin)
    (h : |a.val - b.val| ≤ 10 ^ 30) : (M.sub_rn a b).IsFin ∧ (M.sub_rn a b).val = M.rn (a.val - b.val) := by
  rw [sub_rn_finite M ha hb]; exact fin M h

lemma mul_fin (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin)
    (h : |a.val * b.val| ≤ 10 ^ 30) : (M.mul_rn a b).IsFin ∧ (M.mul_rn a b).val = M.rn (a.val * b.val) := by
  rw [mul_rn_finite M ha hb]; exact fin M h

lemma div_fin (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) (hb0 : b.val ≠ 0)
    (h : |a.val / b.val| ≤ 10 ^ 30) : (M.div_rn a b).IsFin ∧ (M.div_rn a b).val = M.rn (a.val / b.val) := by
  rw [div_rn_finite M ha hb hb0]; exact fin M h

lemma pow10 : (10 : ℝ) ^ 250 ≤ 2 ^ 840 := by
  have a : (10 : ℝ) ^ 250 ≤ (10 ^ 3) ^ 84 := by
    rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have b : ((10 : ℝ) ^ 3) ^ 84 ≤ (2 ^ 10) ^ 84 := pow_le_pow_left₀ (by positivity) (by norm_num) 84
  rw [← pow_mul (2 : ℝ)] at b
  exact a.trans b

lemma eta_split : etaMin ≤ u * (2 : ℝ) ^ (-1000 : ℤ) := by
  have e : u = (2 : ℝ) ^ (-53 : ℤ) := by unfold u; norm_num
  rw [e, ← zpow_add₀ (two_ne_zero' ℝ)]
  unfold etaMin
  exact zpow_le_zpow_right₀ one_le_two (by norm_num)

lemma two_small : (2 : ℝ) ^ (-999 : ℤ) ≤ 1 / 10 ^ 250 := by
  rw [show (-999 : ℤ) = -((999 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, one_div]
  exact inv_anti₀ (by positivity) (pow10.trans (pow_le_pow_right₀ one_le_two (by norm_num)))

lemma eta_tiny : etaMin ≤ u * (1 / 10 ^ 250) :=
  eta_split.trans (mul_le_mul_of_nonneg_left
    ((zpow_le_zpow_right₀ one_le_two (by norm_num : (-1000 : ℤ) ≤ -999)).trans two_small) u_nonneg)

/-- The rounding error with an absolute part, for bounds: `|x| ≤ X` gives `|rn x - x| ≤ u X + etaMin`. -/
lemma err (M : ArithModel) {x X : ℝ} (h : |x| ≤ X) : |M.rn x - x| ≤ u * X + etaMin := by
  refine le_trans (abs_rn_sub_le M x) ?_
  have := mul_le_mul_of_nonneg_left h u_nonneg
  have := etaMin_pos
  linarith

lemma half_exact (M : ArithModel) {d : ℝ} (hd : IsFloat64Unbounded d) :
    |M.rn (d / 2) - d / 2| ≤ u * (1 / 10 ^ 250) := by
  by_cases c : (2 : ℝ) ^ (-1000 : ℤ) ≤ |d|
  · obtain ⟨n, e, hn, he, rfl⟩ := hd
    have e1 : -1073 ≤ e := by
      by_contra h
      have h1 : (2 : ℝ) ^ e ≤ (2 : ℝ) ^ (-1074 : ℤ) := zpow_le_zpow_right₀ one_le_two (by omega)
      have h2 : |(n : ℝ)| ≤ (2 : ℝ) ^ (53 : ℤ) := by
        have : |n| ≤ 2 ^ 53 := le_trans hn (by norm_num)
        exact_mod_cast this
      rw [abs_mul, abs_of_pos (zpow_pos two_pos e : (0 : ℝ) < 2 ^ e)] at c
      have h3 := mul_le_mul h2 h1 (by positivity) (by positivity)
      rw [← zpow_add₀ (two_ne_zero' ℝ)] at h3
      have h4 : (2 : ℝ) ^ ((53 : ℤ) + -1074) < (2 : ℝ) ^ (-1000 : ℤ) :=
        zpow_lt_zpow_right₀ one_lt_two (by norm_num)
      exact lt_irrefl _ (lt_of_le_of_lt (c.trans h3) h4)
    have half : IsFloat64Unbounded ((n : ℝ) * (2 : ℝ) ^ e / 2) := by
      have eq : (n : ℝ) * (2 : ℝ) ^ e / 2 = (n : ℝ) * (2 : ℝ) ^ (e - 1) := by
        rw [zpow_sub_one₀ (two_ne_zero' ℝ)]; ring
      rw [eq]
      exact isFloat64Unbounded_dyadic hn (by omega)
    rw [rn_of_unbounded M half, sub_self, abs_zero]
    exact mul_nonneg u_nonneg (by positivity)
  · have h : |d / 2| ≤ (2 : ℝ) ^ (-1000 : ℤ) := by
      rw [abs_div, abs_two]
      have := not_le.1 c
      have := abs_nonneg d
      linarith
    refine le_trans (err M h) ?_
    have e : (2 : ℝ) ^ (-999 : ℤ) = (2 : ℝ) ^ (-1000 : ℤ) * 2 := by
      rw [show (-999 : ℤ) = -1000 + 1 by norm_num, zpow_add_one₀ (two_ne_zero' ℝ)]
    have a := mul_le_mul_of_nonneg_left two_small u_nonneg
    rw [e] at a
    have b := eta_split
    linarith

/-- If `rn x ≤ h` and there is a double `g` above `h`, then `x` is at most half way. -/
lemma le_mid (M : ArithModel) {x h g : ℝ} (hx : M.rn x ≤ h) (hg : IsFloat64Unbounded g) (hgt : h < g) :
    x ≤ (h + g) / 2 := by
  by_contra c
  rw [not_le] at c
  have near := M.rn_nearest x g hg
  have a : M.rn x - x < 0 := by linarith
  rw [abs_of_neg a] at near
  have : |g - x| < -(M.rn x - x) := by
    rw [abs_lt]; constructor <;> linarith
  linarith

/-! ## `finite_log2_bounds` (lines 1523-1543) -/

/-- `np.minimum` and `np.maximum` of two entries ("not a number" wins). -/
noncomputable def npmin (a b : Float64Val) : Float64Val :=
  if a = .nan ∨ b = .nan then .nan else if a.le b then a else b

noncomputable def npmax (a b : Float64Val) : Float64Val :=
  if a = .nan ∨ b = .nan then .nan else if a.le b then b else a

lemma minmax_fin {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) :
    (npmin a b).IsFin ∧ (npmax a b).IsFin ∧ (npmin a b).val = min a.val b.val ∧
      (npmax a b).val = max a.val b.val := by
  obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin ha
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin hb
  have n : ¬ ((Float64Val.finite x hx) = .nan ∨ (Float64Val.finite y hy) = .nan) := by simp
  unfold npmin npmax
  rw [if_neg n, if_neg n]
  by_cases h : x ≤ y
  · have h' : (Float64Val.finite x hx).le (.finite y hy) := h
    rw [if_pos h', if_pos h']
    exact ⟨trivial, trivial, (min_eq_left h).symm, (max_eq_right h).symm⟩
  · have h' : ¬ (Float64Val.finite x hx).le (.finite y hy) := h
    rw [if_neg h', if_neg h']
    exact ⟨trivial, trivial, (min_eq_right (not_le.1 h).le).symm, (max_eq_left (not_le.1 h).le).symm⟩

/-- `finite_node_ends`, lines 1554-1558: the first and the last node of a cell `[a, b]` with `n` nodes. `cos` is the
cosine of the C library. -/
noncomputable def finite_node_ends (M : ArithModel) (cos : Float64Val → Float64Val) (a b : Float64Val) (n : ℕ) :
    Fin 2 → Float64Val :=
  let mid := M.div_rn (M.add_rn a b) float64Two
  let half := M.div_rn (M.sub_rn b a) float64Two
  let c := cos (M.div_rn (lit M Real.pi) (lit M ((2 * n : ℕ) : ℝ)))
  ![M.sub_rn mid (M.mul_rn half c), M.add_rn mid (M.mul_rn half c)]

/-- The cosine of the C library: absolute error at most `8u` (`Assumptions.md`, section 8, L10). -/
def CosSpec (cos : Float64Val → Float64Val) : Prop :=
  ∀ y : Float64Val, y.IsFin → 0 ≤ y.val → y.val ≤ 2 → (cos y).IsFin ∧ |(cos y).val - Real.cos y.val| ≤ 8 * u

/-- Half of a rounded sum of size at most 2. -/
lemma halved (M : ArithModel) {s : Float64Val} (sf : s.IsFin) {y m : ℝ} (sv : s.val = M.rn y)
    (ym : y = 2 * m) (m0 : 0 ≤ m) (m1 : m ≤ 1) :
    (M.div_rn s float64Two).IsFin ∧ |(M.div_rn s float64Two).val - m| ≤ u * m + u * (1 / 100) ∧
      (M.div_rn s float64Two).val = M.rn (M.rn y / 2) := by
  have u0 := u_nonneg
  have us : u ≤ 1 / 10 ^ 15 := u_le
  have es : etaMin ≤ u * (1 / 1000) :=
    le_trans eta_tiny (mul_le_mul_of_nonneg_left (by norm_num) u0)
  have y0 : 0 ≤ y := by rw [ym]; linarith
  have se : |M.rn y - y| ≤ u * (2 * m) + etaMin := err M (by rw [abs_of_nonneg y0, ym])
  have s0 : 0 ≤ M.rn y := rn_nonneg M y0
  have sle : M.rn y ≤ 3 := by
    have h1 := (abs_le.1 se).2
    have h2 : u * (2 * m) ≤ u * 2 := mul_le_mul_of_nonneg_left (by linarith) u0
    linarith
  have two : float64Two.val ≠ 0 := by rw [val_float64Two]; norm_num
  obtain ⟨f, v⟩ := div_fin M sf isFin_float64Two two (by
    rw [sv, val_float64Two, abs_of_nonneg (by positivity)]
    exact le_trans (by linarith : M.rn y / 2 ≤ 10) (by norm_num))
  rw [sv, val_float64Two] at v
  refine ⟨f, ?_, v⟩
  rw [v]
  have h := half_exact M (M.rn_mem y)
  have h' : u * (1 / 10 ^ 250) ≤ u * (1 / 1000) := mul_le_mul_of_nonneg_left (by norm_num) u0
  have a := abs_le.1 (h.trans h')
  have b := abs_le.1 se
  rw [abs_le]
  constructor <;> linarith [a.1, a.2, b.1, b.2]

/-- **The end nodes** (page, `finite_log2_bounds`, Why, "Nodes"): each held end node is within `9u` of the exact node
`(a+b)/2 ∓ (b-a)/2 · cos(π/(2n))`. -/
theorem finite_node_ends.contract (M : ArithModel) (cos : Float64Val → Float64Val) (hcos : CosSpec cos)
    {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) (a0 : 0 ≤ a.val) (ab : a.val ≤ b.val) (b1 : b.val ≤ 1)
    {n : ℕ} (n1 : 1 ≤ n) (nn : n ≤ 1000000) :
    let m := (a.val + b.val) / 2
    let h := (b.val - a.val) / 2
    let c := Real.cos (Real.pi / (2 * n))
    (finite_node_ends M cos a b n 0).IsFin ∧ (finite_node_ends M cos a b n 1).IsFin ∧
    |(finite_node_ends M cos a b n 0).val - (m - h * c)| ≤ 9 * u ∧
    |(finite_node_ends M cos a b n 1).val - (m + h * c)| ≤ 9 * u := by
  intro m h c
  have u0 := u_nonneg
  have us : u ≤ 1 / 10 ^ 15 := u_le
  have es : etaMin ≤ u * (1 / 1000) :=
    le_trans eta_tiny (mul_le_mul_of_nonneg_left (by norm_num) u0)
  have uu : u * u ≤ u * (1 / 100000) := mul_le_mul_of_nonneg_left (le_trans us (by norm_num)) u0
  have m0 : 0 ≤ m := by simp only [m]; linarith
  have h0 : 0 ≤ h := by simp only [h]; linarith
  have mh : m + h ≤ 1 := by simp only [m, h]; linarith
  have hm : h ≤ m := by simp only [m, h]; linarith
  have h2 : h ≤ 1 / 2 := by simp only [h]; linarith
  have um : u * m ≤ u := mul_le_of_le_one_right u0 (by linarith)
  have uh : u * h ≤ u := mul_le_of_le_one_right u0 (by linarith)
  have uh0 : 0 ≤ u * h := mul_nonneg u0 h0
  have um0 : 0 ≤ u * m := mul_nonneg u0 m0
  -- mid and half
  obtain ⟨sf, sv⟩ := add_fin M ha hb (le_trans (show |a.val + b.val| ≤ 2 by
    rw [abs_of_nonneg (by linarith)]; linarith) (by norm_num))
  obtain ⟨midf, mide, -⟩ := halved M sf sv (m := m) (by simp only [m]; ring) m0 (by linarith)
  obtain ⟨df, dv⟩ := sub_fin M hb ha (le_trans (show |b.val - a.val| ≤ 1 by
    rw [abs_of_nonneg (by linarith)]; linarith) (by norm_num))
  obtain ⟨hf, he, -⟩ := halved M df dv (m := h) (by simp only [h]; ring) h0 (by linarith)
  set mid := M.div_rn (M.add_rn a b) float64Two with hmid
  set half := M.div_rn (M.sub_rn b a) float64Two with hhalf
  -- the cosine
  have pi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have pi4 : Real.pi < 3.1416 := Real.pi_lt_d4
  have big4 : |Real.pi| ≤ omegaMax := by
    rw [abs_of_pos Real.pi_pos]
    exact le_trans (by linarith : Real.pi ≤ 10 ^ 100) ten_pow_100_le_omegaMax
  obtain ⟨pf, pv⟩ := lit_val M big4
  have pe : |M.rn Real.pi - Real.pi| ≤ u * 3.1416 + etaMin :=
    err M (by rw [abs_of_pos Real.pi_pos]; exact pi4.le)
  have p0 : 0 ≤ M.rn Real.pi := rn_nonneg M Real.pi_pos.le
  have nR : (1 : ℝ) ≤ n := by exact_mod_cast n1
  have nb : (n : ℝ) ≤ 1000000 := by exact_mod_cast nn
  have two_n : IsFloat64 ((2 * n : ℕ) : ℝ) := isFloat64_natCast (by omega)
  have ne : ((2 * n : ℕ) : ℝ) = 2 * n := by push_cast; ring
  obtain ⟨nf, nv⟩ := lit_val M (x := ((2 * n : ℕ) : ℝ)) (by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact two_n.2 |> fun q => by
      rwa [abs_of_nonneg (Nat.cast_nonneg _)] at q)
  have nv' : (lit M ((2 * n : ℕ) : ℝ)).val = 2 * n := by rw [nv, rn_of_isFloat64 M two_n, ne]
  have n2 : (2 : ℝ) ≤ 2 * n := by linarith
  have qx : M.rn Real.pi / (2 * n) ≤ 1.5709 := by
    rw [div_le_iff₀ (by linarith)]
    have h1 := (abs_le.1 pe).2
    have h2 : (1.5709 : ℝ) * 2 ≤ 1.5709 * (2 * n) := mul_le_mul_of_nonneg_left n2 (by norm_num)
    have h3 : u * 3.1416 ≤ 1 / 10 ^ 14 := by linarith
    have h4 : etaMin ≤ 1 / 10 ^ 14 := le_trans es (by linarith)
    linarith
  have qx0 : 0 ≤ M.rn Real.pi / (2 * n) := div_nonneg p0 (by linarith)
  obtain ⟨qf, qv⟩ := div_fin M pf nf (by rw [nv']; positivity) (by
    rw [pv, nv', abs_of_nonneg qx0]; exact le_trans qx (by norm_num))
  rw [pv, nv'] at qv
  have qe : |M.rn (M.rn Real.pi / (2 * n)) - Real.pi / (2 * n)| ≤ u * 3.15 := by
    have r : |M.rn (M.rn Real.pi / (2 * n)) - M.rn Real.pi / (2 * n)| ≤ u * 1.5709 + etaMin :=
      err M (by rw [abs_of_nonneg qx0]; exact qx)
    have d : |M.rn Real.pi / (2 * n) - Real.pi / (2 * n)| ≤ (u * 3.1416 + etaMin) / 2 := by
      rw [← sub_div, abs_div, abs_of_pos (show (0 : ℝ) < 2 * n by linarith)]
      exact div_le_div₀ (by have := etaMin_pos; linarith) pe two_pos n2
    have a1 := abs_le.1 r
    have a2 := abs_le.1 d
    rw [abs_le]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  set q := M.div_rn (lit M Real.pi) (lit M ((2 * n : ℕ) : ℝ)) with hq
  have q0 : 0 ≤ q.val := by rw [qv]; exact rn_nonneg M qx0
  have q2 : q.val ≤ 2 := by
    rw [qv]
    exact le_trans (rn_le_of_le M (isFloat64Unbounded_zpow (e := 1) (by norm_num))
      (le_trans qx (by norm_num))) (by norm_num)
  obtain ⟨cf, ce⟩ := hcos q qf q0 q2
  have cc : |(cos q).val - c| ≤ u * 11.2 := by
    show |(cos q).val - Real.cos (Real.pi / (2 * n))| ≤ u * 11.2
    have l := Real.abs_cos_sub_cos_le q.val (Real.pi / (2 * n))
    rw [qv] at l ce
    have a1 := abs_le.1 ce
    have a2 := abs_le.1 (l.trans qe)
    rw [abs_le]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  have c0 : 0 ≤ c := by
    refine Real.cos_nonneg_of_mem_Icc ⟨le_trans (show -(Real.pi / 2) ≤ 0 by linarith [Real.pi_pos]) (by positivity), ?_⟩
    exact div_le_div_of_nonneg_left Real.pi_pos.le two_pos n2
  have c1 : c ≤ 1 := Real.cos_le_one _
  set ch := (cos q).val with hch
  have chb : |ch| ≤ 1.001 := by
    have a1 := abs_le.1 cc
    rw [abs_le]
    constructor <;> linarith [a1.1, a1.2]
  -- the product
  have hcb : |half.val * ch - h * c| ≤ u * h * 12.3 + u * (2 / 100) := by
    have e : half.val * ch - h * c = (half.val - h) * ch + h * (ch - c) := by ring
    rw [e]
    have t1 : |(half.val - h) * ch| ≤ (u * h + u * (1 / 100)) * 1.001 := by
      rw [abs_mul]
      exact mul_le_mul he chb (abs_nonneg _) (by linarith)
    have t2 : |h * (ch - c)| ≤ h * (u * 11.2) := by
      rw [abs_mul, abs_of_nonneg h0]
      exact mul_le_mul_of_nonneg_left cc h0
    refine le_trans (abs_add_le _ _) ?_
    linarith
  have hc1 : h * c ≤ h := mul_le_of_le_one_right h0 c1
  have hc0 : 0 ≤ h * c := mul_nonneg h0 c0
  have hcs : |half.val * ch| ≤ h + u * 13 := by
    have a1 := abs_le.1 hcb
    rw [abs_le]
    constructor <;> linarith [a1.1, a1.2]
  obtain ⟨mf, mv⟩ := mul_fin M hf cf (le_trans hcs (le_trans (show h + u * 13 ≤ 10 by linarith) (by norm_num)))
  have pe' : |(M.mul_rn half (cos q)).val - h * c| ≤ u * h * 13.4 + u * (4 / 100) := by
    rw [mv]
    have r : |M.rn (half.val * ch) - half.val * ch| ≤ u * (h + u * 13) + etaMin := err M hcs
    have a1 := abs_le.1 r
    have a2 := abs_le.1 hcb
    have e : u * (h + u * 13) = u * h + u * u * 13 := by ring
    rw [abs_le]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  set p := M.mul_rn half (cos q) with hp
  -- the two nodes
  have midr := abs_le.1 mide
  have pr := abs_le.1 pe'
  have diff : |mid.val - p.val| ≤ m + u * 20 := by
    rw [abs_le]
    constructor <;> linarith [midr.1, midr.2, pr.1, pr.2]
  have summ : |mid.val + p.val| ≤ m + h + u * 20 := by
    rw [abs_le]
    constructor <;> linarith [midr.1, midr.2, pr.1, pr.2]
  obtain ⟨lf, lv⟩ := sub_fin M midf mf (le_trans diff (le_trans (show m + u * 20 ≤ 10 by linarith) (by norm_num)))
  obtain ⟨rf, rv⟩ := add_fin M midf mf (le_trans summ (le_trans (show m + h + u * 20 ≤ 10 by linarith) (by norm_num)))
  have e0 : finite_node_ends M cos a b n 0 = M.sub_rn mid p := rfl
  have e1 : finite_node_ends M cos a b n 1 = M.add_rn mid p := rfl
  rw [e0, e1]
  refine ⟨lf, rf, ?_, ?_⟩
  · rw [lv]
    have r : |M.rn (mid.val - p.val) - (mid.val - p.val)| ≤ u * (m + u * 20) + etaMin := err M diff
    have a1 := abs_le.1 r
    have e : u * (m + u * 20) = u * m + u * u * 20 := by ring
    have um2 : u * m ≤ u - u * h := by
      have := mul_le_mul_of_nonneg_left (show m ≤ 1 - h by linarith) u0
      linarith
    have uh2 : u * h ≤ u / 2 := by
      have := mul_le_mul_of_nonneg_left h2 u0
      linarith
    rw [abs_le]
    constructor <;> linarith [a1.1, a1.2, midr.1, midr.2, pr.1, pr.2]
  · rw [rv]
    have r : |M.rn (mid.val + p.val) - (mid.val + p.val)| ≤ u * (m + h + u * 20) + etaMin := err M summ
    have a1 := abs_le.1 r
    have e : u * (m + h + u * 20) = u * m + u * h + u * u * 20 := by ring
    have um2 : u * m ≤ u - u * h := by
      have := mul_le_mul_of_nonneg_left (show m ≤ 1 - h by linarith) u0
      linarith
    have uh2 : u * h ≤ u / 2 := by
      have := mul_le_mul_of_nonneg_left h2 u0
      linarith
    rw [abs_le]
    constructor <;> linarith [a1.1, a1.2, midr.1, midr.2, pr.1, pr.2]

/-- The logarithm to base 2 of NumPy and of the C library: absolute error at most `10^-3` (`Assumptions.md`,
section 8, L7 and L10 give much less). -/
def LogSpec (lg : Float64Val → Float64Val) : Prop :=
  ∀ y : Float64Val, y.IsFin → 0 < y.val → (lg y).IsFin ∧ |(lg y).val - Real.logb 2 y.val| ≤ 1 / 1000

/-- `y ** 2` of a Python number (the power function of the C library), line 1531: relative error at most `8u`. -/
def SquareSpec (sqr : Float64Val → Float64Val) : Prop :=
  ∀ y : Float64Val, y.IsFin → 1 / 1000 ≤ y.val → y.val ≤ 1 →
    (sqr y).IsFin ∧ |(sqr y).val - y.val ^ 2| ≤ 8 * u * y.val ^ 2

/-- `np.round` leaves a whole number of moderate size unchanged. -/
def RintSpec (rint : Float64Val → Float64Val) : Prop :=
  ∀ y : Float64Val, y.IsFin → (∃ k : ℤ, y.val = k) → |y.val| ≤ 100 → rint y = y

/-- `D(t) = L0^2 t^2 + rc^2 (1-t)^2`. -/
def Den (L r t : ℝ) : ℝ := L ^ 2 * t ^ 2 + r ^ 2 * (1 - t) ^ 2

lemma log_near {y z : ℝ} (hz : 0 < z) (low : z * (1 - 1 / 28) ≤ y) (high : y ≤ z * (1 + 1 / 28)) :
    |Real.logb 2 y - Real.logb 2 z| ≤ 54 / 1000 := by
  have y0 : 0 < y := lt_of_lt_of_le (by positivity) low
  have e : Real.logb 2 y - Real.logb 2 z = Real.log (y / z) / Real.log 2 := by
    rw [← Real.logb_div y0.ne' hz.ne', Real.logb]
  have r0 : 0 < y / z := div_pos y0 hz
  have r1 : y / z ≤ 1 + 1 / 28 := by rw [div_le_iff₀ hz]; linarith
  have r2 : 1 - 1 / 28 ≤ y / z := by rw [le_div_iff₀ hz]; linarith
  have a : Real.log (y / z) ≤ 1 / 27 := le_trans (Real.log_le_sub_one_of_pos r0) (by linarith)
  have b : -(1 / 27) ≤ Real.log (y / z) := by
    have h := Real.one_sub_inv_le_log_of_pos r0
    have i : (y / z)⁻¹ ≤ (1 - 1 / 28)⁻¹ := inv_anti₀ (by norm_num) r2
    have : ((1 : ℝ) - 1 / 28)⁻¹ = 28 / 27 := by norm_num
    linarith
  have l2 := Real.log_two_gt_d9
  have l0 : (0 : ℝ) < Real.log 2 := by linarith
  rw [e, abs_div, abs_of_pos l0, div_le_iff₀ l0]
  refine le_trans (abs_le.2 ⟨b, a⟩) ?_
  linarith

/-- A held logarithm of a number that is at most a little above `z` is not much above `log2 z`. -/
lemma lg_le {lg : Float64Val → Float64Val} (h : LogSpec lg) {y : Float64Val} (yf : y.IsFin) (y0 : 0 < y.val)
    {z : ℝ} (hz : 0 < z) (high : y.val ≤ z * (1 + 1 / 28)) : (lg y).val - 55 / 1000 ≤ Real.logb 2 z := by
  obtain ⟨-, e⟩ := h y yf y0
  have a := (abs_le.1 e).2
  have m : y.val ≤ max y.val z := le_max_left _ _
  have b := (abs_le.1 (log_near (y := max y.val z) hz
    (le_trans (by linarith) (le_max_right _ _)) (max_le high (by linarith)))).2
  have c : Real.logb 2 y.val ≤ Real.logb 2 (max y.val z) := Real.logb_le_logb_of_le one_lt_two y0 m
  linarith

lemma lg_ge {lg : Float64Val → Float64Val} (h : LogSpec lg) {y : Float64Val} (yf : y.IsFin) (y0 : 0 < y.val)
    {z : ℝ} (hz : 0 < z) (low : z * (1 - 1 / 28) ≤ y.val) : Real.logb 2 z ≤ (lg y).val + 55 / 1000 := by
  obtain ⟨-, e⟩ := h y yf y0
  have a := (abs_le.1 e).1
  have m : min y.val z ≤ y.val := min_le_left _ _
  have m0 : 0 < min y.val z := lt_min y0 hz
  have b := (abs_le.1 (log_near (y := min y.val z) hz
    (le_min low (by linarith)) (le_trans (min_le_right _ _) (by linarith)))).1
  have c : Real.logb 2 (min y.val z) ≤ Real.logb 2 y.val := Real.logb_le_logb_of_le one_lt_two m0 m
  linarith

lemma logb_size {y : ℝ} (low : (2 : ℝ) ^ (-45 : ℤ) ≤ y) (high : y ≤ 2 ^ (45 : ℤ)) :
    |Real.logb 2 y| ≤ 45 := by
  have y0 : 0 < y := lt_of_lt_of_le (by positivity) low
  rw [abs_le]
  constructor
  · rw [Real.le_logb_iff_rpow_le one_lt_two y0, show (-45 : ℝ) = ((-45 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    exact low
  · rw [Real.logb_le_iff_le_rpow one_lt_two y0, show (45 : ℝ) = ((45 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    exact high

/-- A held logarithm of a number near `z`: finite, close to `log2 z`, and of moderate size. -/
lemma lg_both {lg : Float64Val → Float64Val} (h : LogSpec lg) {y : Float64Val} (yf : y.IsFin) {z : ℝ}
    (low : (2 : ℝ) ^ (-45 : ℤ) ≤ z) (high : z ≤ 2 ^ (45 : ℤ)) (e : |y.val - z| ≤ z / 28) :
    (lg y).IsFin ∧ (lg y).val - 55 / 1000 ≤ Real.logb 2 z ∧ Real.logb 2 z ≤ (lg y).val + 55 / 1000 ∧
      |(lg y).val| ≤ 60 := by
  have z0 : 0 < z := lt_of_lt_of_le (by positivity) low
  have a := abs_le.1 e
  have y0 : 0 < y.val := by linarith [a.1]
  have l := lg_le h yf y0 z0 (by linarith [a.2])
  have r := lg_ge h yf y0 z0 (by linarith [a.1])
  have s := abs_le.1 (logb_size low high)
  refine ⟨(h y yf y0).1, l, r, ?_⟩
  rw [abs_le]
  constructor <;> linarith [s.1, s.2]

/-- A pair (low, high) that holds `g` up to `e`. -/
structure Around (lo hi : Float64Val) (g e B : ℝ) : Prop where
  lof : lo.IsFin
  hif : hi.IsFin
  low : lo.val - e ≤ g
  high : g ≤ hi.val + e
  lob : |lo.val| ≤ B
  hib : |hi.val| ≤ B

lemma range2 {f0 f1 : Float64Val} (h0 : f0.IsFin) (h1 : f1.IsFin) {p v0 v1 G E ε B : ℝ}
    (e0 : |f0.val - p * v0| ≤ ε) (e1 : |f1.val - p * v1| ≤ ε) (low : v0 - E ≤ G ∨ v1 - E ≤ G)
    (high : G ≤ v0 + E ∨ G ≤ v1 + E) (b0 : |f0.val| ≤ B) (b1 : |f1.val| ≤ B) :
    Around (npmin f0 f1) (npmax f0 f1) (p * G) (|p| * E + ε) B := by
  obtain ⟨mf, xf, mv, xv⟩ := minmax_fin h0 h1
  have a0 := abs_le.1 e0
  have a1 := abs_le.1 e1
  have l0 := min_le_left f0.val f1.val
  have l1 := min_le_right f0.val f1.val
  have r0 := le_max_left f0.val f1.val
  have r1 := le_max_right f0.val f1.val
  refine ⟨mf, xf, ?_, ?_, ?_, ?_⟩
  · rw [mv]
    rcases le_total 0 p with s | s
    · rw [abs_of_nonneg s]
      rcases low with h | h
      · have := mul_le_mul_of_nonneg_left h s
        linarith [a0.2]
      · have := mul_le_mul_of_nonneg_left h s
        linarith [a1.2]
    · rw [abs_of_nonpos s]
      rcases high with h | h
      · have := mul_le_mul_of_nonpos_left h s
        linarith [a0.2]
      · have := mul_le_mul_of_nonpos_left h s
        linarith [a1.2]
  · rw [xv]
    rcases le_total 0 p with s | s
    · rw [abs_of_nonneg s]
      rcases high with h | h
      · have := mul_le_mul_of_nonneg_left h s
        linarith [a0.1]
      · have := mul_le_mul_of_nonneg_left h s
        linarith [a1.1]
    · rw [abs_of_nonpos s]
      rcases low with h | h
      · have := mul_le_mul_of_nonpos_left h s
        linarith [a0.1]
      · have := mul_le_mul_of_nonpos_left h s
        linarith [a1.1]
  · rw [mv]
    exact abs_le.2 ⟨le_min (abs_le.1 b0).1 (abs_le.1 b1).1, le_trans l0 (abs_le.1 b0).2⟩
  · rw [xv]
    exact abs_le.2 ⟨le_trans (abs_le.1 b0).1 r0, max_le (abs_le.1 b0).2 (abs_le.1 b1).2⟩

lemma eta_le_u : etaMin ≤ u :=
  eta_tiny.trans (mul_le_of_le_one_right u_nonneg (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)))

lemma crude' (M : ArithModel) {x : ℝ} (hx : |x| ≤ 10000) : |M.rn x - x| ≤ 1 / 10 ^ 11 := by
  refine le_trans (err M hx) ?_
  have a : u = 1 / 9007199254740992 := by unfold u; norm_num
  have b := eta_le_u
  rw [a] at b ⊢
  linarith

lemma crude2 (M : ArithModel) {x : ℝ} (hx : |x| ≤ 10000) : |M.rn x - x| ≤ 1 / (2 * 10 ^ 11) := by
  refine le_trans (err M hx) ?_
  have a : u = 1 / 9007199254740992 := by unfold u; norm_num
  have b := eta_le_u
  rw [a] at b ⊢
  linarith

lemma eps_small : u * 10000 + etaMin ≤ 1 / 10 ^ 11 := by
  have a : u = 1 / 9007199254740992 := by unfold u; norm_num
  have b := eta_le_u
  rw [a] at b ⊢
  linarith

/-- The term `p * v` of two held logarithms. -/
lemma term (M : ArithModel) {p v0 v1 : Float64Val} (pf : p.IsFin) (h0 : v0.IsFin) (h1 : v1.IsFin)
    {G E : ℝ} (pb : |p.val| ≤ 20) (b0 : |v0.val| ≤ 60) (b1 : |v1.val| ≤ 60)
    (low : v0.val - E ≤ G ∨ v1.val - E ≤ G) (high : G ≤ v0.val + E ∨ G ≤ v1.val + E) :
    Around (npmin (M.mul_rn p v0) (M.mul_rn p v1)) (npmax (M.mul_rn p v0) (M.mul_rn p v1))
      (p.val * G) (|p.val| * E + 1 / 10 ^ 11) 1300 := by
  have one : ∀ v : Float64Val, v.IsFin → |v.val| ≤ 60 → (M.mul_rn p v).IsFin ∧
      |(M.mul_rn p v).val - p.val * v.val| ≤ 1 / 10 ^ 11 ∧ |(M.mul_rn p v).val| ≤ 1300 := by
    intro v vf vb
    have s : |p.val * v.val| ≤ 1200 := by
      rw [abs_mul]
      exact le_trans (mul_le_mul pb vb (abs_nonneg _) (by norm_num)) (by norm_num)
    obtain ⟨f, e⟩ := mul_fin M pf vf (le_trans s (by norm_num))
    have r : |(M.mul_rn p v).val - p.val * v.val| ≤ 1 / 10 ^ 11 := by
      rw [e]
      exact le_trans (err M (le_trans s (by norm_num : (1200 : ℝ) ≤ 10000))) eps_small
    refine ⟨f, r, ?_⟩
    have a := abs_le.1 r
    have b := abs_le.1 s
    have t : (1 : ℝ) / 10 ^ 11 ≤ 1 := by norm_num
    rw [abs_le]
    constructor <;> linarith [a.1, a.2, b.1, b.2]
  obtain ⟨f0, e0, c0⟩ := one v0 h0 b0
  obtain ⟨f1, e1, c1⟩ := one v1 h1 b1
  exact range2 f0 f1 e0 e1 low high c0 c1

lemma Around.add (M : ArithModel) {a b c d : Float64Val} {g g' e e' B B' : ℝ} (h : Around a b g e B)
    (h' : Around c d g' e' B') (size : B + B' ≤ 10000) :
    Around (M.add_rn a c) (M.add_rn b d) (g + g') (e + e' + 1 / 10 ^ 11) (B + B' + 1 / 10 ^ 11) := by
  have one : ∀ x y : Float64Val, x.IsFin → y.IsFin → |x.val| ≤ B → |y.val| ≤ B' → (M.add_rn x y).IsFin ∧
      |(M.add_rn x y).val - (x.val + y.val)| ≤ 1 / 10 ^ 11 ∧ |(M.add_rn x y).val| ≤ B + B' + 1 / 10 ^ 11 := by
    intro x y xf yf xb yb
    have s : |x.val + y.val| ≤ B + B' := le_trans (abs_add_le _ _) (add_le_add xb yb)
    obtain ⟨f, ev⟩ := add_fin M xf yf (le_trans s (le_trans size (by norm_num)))
    have r : |(M.add_rn x y).val - (x.val + y.val)| ≤ 1 / 10 ^ 11 := by
      rw [ev]
      exact le_trans (err M (le_trans s size)) eps_small
    refine ⟨f, r, ?_⟩
    have p := abs_le.1 r
    have q := abs_le.1 s
    rw [abs_le]
    constructor <;> linarith [p.1, p.2, q.1, q.2]
  obtain ⟨f1, e1, c1⟩ := one a c h.lof h'.lof h.lob h'.lob
  obtain ⟨f2, e2, c2⟩ := one b d h.hif h'.hif h.hib h'.hib
  have a1 := abs_le.1 e1
  have a2 := abs_le.1 e2
  refine ⟨f1, f2, ?_, ?_, c1, c2⟩
  · linarith [h.low, h'.low, a1.2]
  · linarith [h.high, h'.high, a2.1]

lemma Around.out {a b : Float64Val} {g e B : ℝ} (h : Around a b g e B) (he : e ≤ 6 / 5) :
    a.IsFin ∧ b.IsFin ∧ a.val - 6 / 5 ≤ g ∧ g ≤ b.val + 6 / 5 :=
  ⟨h.lof, h.hif, by linarith [h.low], by linarith [h.high]⟩

lemma crude (M : ArithModel) {x : ℝ} (hx : |x| ≤ 100000) : |M.rn x - x| ≤ 1 / 10 ^ 10 := by
  refine le_trans (err M hx) ?_
  have a : u = 1 / 9007199254740992 := by unfold u; norm_num
  have b := eta_le_u
  rw [a] at b ⊢
  linarith

/-- A product of two held numbers, each close to the exact one: again close. -/
lemma prod_near (M : ArithModel) {a b : Float64Val} (af : a.IsFin) (bf : b.IsFin) {x y δ ε X Y : ℝ}
    (ea : |a.val - x| ≤ δ) (eb : |b.val - y| ≤ ε) (xb : |x| ≤ X) (yb : |y| ≤ Y) (δ1 : δ ≤ 1) (ε1 : ε ≤ 1)
    (size : (X + 1) * (Y + 1) ≤ 100000) :
    (M.mul_rn a b).IsFin ∧ |(M.mul_rn a b).val - x * y| ≤ δ * (Y + 1) + X * ε + 1 / 10 ^ 10 := by
  have δ0 : 0 ≤ δ := le_trans (abs_nonneg _) ea
  have ε0 : 0 ≤ ε := le_trans (abs_nonneg _) eb
  have X0 : 0 ≤ X := le_trans (abs_nonneg _) xb
  have av : |a.val| ≤ X + 1 := by
    have h := abs_add_le (a.val - x) x
    rw [sub_add_cancel] at h
    linarith
  have bv : |b.val| ≤ Y + 1 := by
    have h := abs_add_le (b.val - y) y
    rw [sub_add_cancel] at h
    linarith
  have s : |a.val * b.val| ≤ 100000 := by
    rw [abs_mul]
    exact le_trans (mul_le_mul av bv (abs_nonneg _) (by linarith)) size
  obtain ⟨f, e⟩ := mul_fin M af bf (le_trans s (by norm_num))
  refine ⟨f, ?_⟩
  have r := crude M s
  rw [← e] at r
  have d : |a.val * b.val - x * y| ≤ δ * (Y + 1) + X * ε := by
    have eq : a.val * b.val - x * y = (a.val - x) * b.val + x * (b.val - y) := by ring
    rw [eq]
    refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul ea bv (abs_nonneg _) δ0
    · rw [abs_mul]; exact mul_le_mul xb eb (abs_nonneg _) X0
  have t := abs_sub_le (M.mul_rn a b).val (a.val * b.val) (x * y)
  linarith

lemma sum_near (M : ArithModel) {a b : Float64Val} (af : a.IsFin) (bf : b.IsFin) {x y δ ε : ℝ}
    (ea : |a.val - x| ≤ δ) (eb : |b.val - y| ≤ ε) (size : |a.val + b.val| ≤ 100000) :
    (M.add_rn a b).IsFin ∧ |(M.add_rn a b).val - (x + y)| ≤ δ + ε + 1 / 10 ^ 10 := by
  obtain ⟨f, e⟩ := add_fin M af bf (le_trans size (by norm_num))
  refine ⟨f, ?_⟩
  have r := crude M size
  rw [← e] at r
  have d : |a.val + b.val - (x + y)| ≤ δ + ε := by
    have eq : a.val + b.val - (x + y) = (a.val - x) + (b.val - y) := by ring
    rw [eq]
    exact le_trans (abs_add_le _ _) (add_le_add ea eb)
  have t := abs_sub_le (M.add_rn a b).val (a.val + b.val) (x + y)
  linarith

end checks.data_conditions
