import Audit.defect.ProjectedPiecesTouch
import Audit.defect.ProjectedFloat

/-!
# `defect/projected.py`, `ring_pieces`: the set of radii at one angle

Page: `projected.md`, `ring_pieces`, *Why*, steps 4 and 5. `len B inner' outer' θ` is the length of the set of radii of
the cell at the angle `θ` between the two radii. The area of the page (measure `dR dθ`) is the integral of `len` over
the angles. Also here: numbers that are `≥ 0` or `+∞`, Python's `max`, and the rounded middle of an interval.
-/

open NSOrbit NSOrbit.KitFloat Common Real MeasureTheory

namespace defect.projected.Pieces

/-! ### The set of radii at one angle -/

noncomputable def LoX (B : Box) (inner' θ : ℝ) : ℝ :=
  max inner' (max (B.r0.val / Real.sin θ) (B.z0.val / Real.cos θ))

noncomputable def HiX (B : Box) (outer' : Option ℝ) (θ : ℝ) : ℝ :=
  outer'.elim (min (B.r1.val / Real.sin θ) (B.z1.val / Real.cos θ))
    fun o => min o (min (B.r1.val / Real.sin θ) (B.z1.val / Real.cos θ))

noncomputable def len (B : Box) (inner' : ℝ) (outer' : Option ℝ) (θ : ℝ) : ℝ :=
  if 0 ≤ θ ∧ θ ≤ π / 2 then max (HiX B outer' θ - LoX B inner' θ) 0 else 0

/-- The diagonal of the cell. -/
noncomputable def Box.diag (B : Box) : ℝ := Real.sqrt ((B.r1.val - B.r0.val) ^ 2 + (B.z1.val - B.z0.val) ^ 2)

lemma len_nonneg (B : Box) (i : ℝ) (o : Option ℝ) (θ : ℝ) : 0 ≤ len B i o θ := by
  unfold len
  split_ifs
  exacts [le_max_right _ _, le_rfl]

lemma HiX_le_side (B : Box) (o : Option ℝ) (θ : ℝ) :
    HiX B o θ ≤ B.r1.val / Real.sin θ ∧ HiX B o θ ≤ B.z1.val / Real.cos θ := by
  unfold HiX
  cases o
  · exact ⟨min_le_left _ _, min_le_right _ _⟩
  · exact ⟨le_trans (min_le_right _ _) (min_le_left _ _), le_trans (min_le_right _ _) (min_le_right _ _)⟩

lemma len_meas (B : Box) (i : ℝ) (o : Option ℝ) : Measurable (len B i o) := by
  have a : ∀ c : ℝ, Measurable fun θ => c / Real.sin θ := fun c => measurable_const.div Real.measurable_sin
  have b : ∀ c : ℝ, Measurable fun θ => c / Real.cos θ := fun c => measurable_const.div Real.measurable_cos
  have hi : Measurable (HiX B o) := by
    unfold HiX
    cases o
    · exact (a _).min (b _)
    · exact measurable_const.min ((a _).min (b _))
  have lo : Measurable (LoX B i) := measurable_const.max ((a _).max (b _))
  exact Measurable.ite (measurableSet_Icc (a := (0 : ℝ)) (b := π / 2)) ((hi.sub lo).max measurable_const)
    measurable_const

lemma len_le_diag {B} (hB : BoxOk B) (i : ℝ) (o : Option ℝ) (θ : ℝ) : len B i o θ ≤ B.diag := by
  have d0 : 0 ≤ B.diag := Real.sqrt_nonneg _
  unfold len
  split_ifs with h
  swap
  · exact d0
  refine max_le ?_ d0
  obtain ⟨h0, h1⟩ := h
  have pi0 := Real.pi_pos
  have s0 : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
  have c0 : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, h1⟩
  by_cases hc : HiX B o θ ≤ LoX B i θ
  · linarith
  have hc' : LoX B i θ < HiX B o θ := lt_of_not_ge hc
  have rz := hB.r0.nonneg
  have zz := hB.z0.nonneg
  have r1 : B.r0.val / Real.sin θ ≤ LoX B i θ := le_trans (le_max_left _ _) (le_max_right _ _)
  have z1 : B.z0.val / Real.cos θ ≤ LoX B i θ := le_trans (le_max_right _ _) (le_max_right _ _)
  have lo0 : 0 ≤ LoX B i θ := le_trans (div_nonneg rz s0) r1
  have hs := (HiX_le_side B o θ).1
  have hz := (HiX_le_side B o θ).2
  have hi0 : 0 < HiX B o θ := lt_of_le_of_lt lo0 hc'
  have sp : 0 < Real.sin θ := by
    refine lt_of_le_of_ne s0 fun e => ?_
    rw [← e, div_zero] at hs
    linarith
  have cp : 0 < Real.cos θ := by
    refine lt_of_le_of_ne c0 fun e => ?_
    rw [← e, div_zero] at hz
    linarith
  have a := (le_div_iff₀ sp).1 hs
  have b := (le_div_iff₀ cp).1 hz
  have c := (div_le_iff₀ sp).1 r1
  have d := (div_le_iff₀ cp).1 z1
  generalize HiX B o θ = H, LoX B i θ = L at *
  unfold Box.diag
  refine Real.le_sqrt_of_sq_le ?_
  have e1 : (H - L) * Real.sin θ ≤ B.r1.val - B.r0.val := by linarith
  have e2 : (H - L) * Real.cos θ ≤ B.z1.val - B.z0.val := by linarith
  have f := add_le_add (pow_le_pow_left₀ (mul_nonneg (by linarith) s0) e1 2)
    (pow_le_pow_left₀ (mul_nonneg (by linarith) c0) e2 2)
  have g : ((H - L) * Real.sin θ) ^ 2 + ((H - L) * Real.cos θ) ^ 2 = (H - L) ^ 2 := by
    rw [mul_pow, mul_pow, ← mul_add, Real.sin_sq_add_cos_sq, mul_one]
  linarith

lemma len_le_ring (B : Box) (i o θ : ℝ) (h : i ≤ o) : len B i (some o) θ ≤ o - i := by
  unfold len
  split_ifs
  swap
  · linarith
  refine max_le ?_ (by linarith)
  have a : HiX B (some o) θ ≤ o := min_le_left _ _
  have b : i ≤ LoX B i θ := le_max_left _ _
  linarith

lemma len_int {B} (hB : BoxOk B) (i : ℝ) (o : Option ℝ) (a b : ℝ) :
    IntervalIntegrable (len B i o) volume a b := by
  refine IntervalIntegrable.mono_fun' (g := fun _ => B.diag) intervalIntegrable_const
    (len_meas B i o).aestronglyMeasurable (Filter.Eventually.of_forall fun θ => ?_)
  show ‖len B i o θ‖ ≤ B.diag
  rw [Real.norm_eq_abs, abs_of_nonneg (len_nonneg _ _ _ _)]
  exact len_le_diag hB i o θ

lemma int_le_const {B} (hB : BoxOk B) (i : ℝ) (o : Option ℝ) {a b C : ℝ} (h : a ≤ b)
    (k : ∀ θ ∈ Set.Ioo a b, len B i o θ ≤ C) : ∫ θ in a..b, len B i o θ ≤ (b - a) * C := by
  have m := intervalIntegral.integral_mono_on_of_le_Ioo h (len_int hB i o a b)
    (intervalIntegrable_const (c := C)) k
  rwa [intervalIntegral.integral_const, smul_eq_mul] at m

/-! ### Numbers that are `≥ 0` and finite, or `+∞` -/

def PosInfty (x : Float64Val) : Prop := (x.IsFin ∧ 0 ≤ x.val) ∨ x = .posInf

lemma pos_lit (M : ArithModel) {x : ℝ} (h : 0 ≤ x) : PosInfty (lit M x) := by
  unfold lit roundRNVal
  split_ifs with h1 h2
  · exact Or.inl ⟨trivial, rn_nonneg M h⟩
  · exact Or.inr rfl
  · have h0 : x = 0 := le_antisymm (le_of_not_gt h2) h
    rw [h0, rn_zero, abs_zero] at h1
    exact absurd omegaMax_nonneg h1

lemma pos_add (M : ArithModel) {a b : Float64Val} (ha : PosInfty a) (hb : PosInfty b) : PosInfty (M.add_rn a b) := by
  rcases ha with ⟨af, a0⟩ | rfl <;> rcases hb with ⟨bf, b0⟩ | rfl
  · rw [add_lit M af bf]
    exact pos_lit M (add_nonneg a0 b0)
  · obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin af
    refine Or.inr ?_
    rw [M.add_rn_eq]
    rfl
  · obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin bf
    refine Or.inr ?_
    rw [M.add_rn_eq]
    rfl
  · refine Or.inr ?_
    rw [M.add_rn_eq]
    rfl

lemma pos_mul (M : ArithModel) {a b : Float64Val} (af : a.IsFin) (a0 : 0 < a.val) (hb : PosInfty b) :
    PosInfty (M.mul_rn a b) ∧ PosInfty (M.mul_rn b a) := by
  rcases hb with ⟨bf, b0⟩ | rfl
  · rw [mul_lit M af bf, mul_lit M bf af]
    exact ⟨pos_lit M (mul_nonneg a0.le b0), pos_lit M (mul_nonneg b0 a0.le)⟩
  · obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin af
    have x0 : x ≠ 0 := a0.ne'
    have x1 : 0 < x := a0
    constructor <;> refine Or.inr ?_ <;> rw [M.mul_rn_eq] <;> simp [ieeeMul, x0, x1]

lemma pos_div (M : ArithModel) {a b : Float64Val} (bf : b.IsFin) (b0 : 0 < b.val) (ha : PosInfty a) :
    PosInfty (M.div_rn a b) := by
  rcases ha with ⟨af, a0⟩ | rfl
  · rw [div_lit M af bf b0.ne']
    exact pos_lit M (div_nonneg a0 b0.le)
  · obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin bf
    have x1 : 0 < x := b0
    refine Or.inr ?_
    rw [M.div_rn_posInf_fin_ne x hx x1.ne', if_pos x1]

/-- Finite or `-∞`. -/
def FinNeg (x : Float64Val) : Prop := x.IsFin ∨ x = .negInf

lemma pymax_spec {a b : Float64Val} (ha : FinNeg a) (hb : FinNeg b) :
    FinNeg (pymax a b) ∧ (a.IsFin → (pymax a b).IsFin ∧ a.val ≤ (pymax a b).val) ∧
      (b.IsFin → (pymax a b).IsFin ∧ b.val ≤ (pymax a b).val) := by
  unfold pymax
  rcases ha with af | rfl <;> rcases hb with bf | rfl
  · obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin af
    obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin bf
    split_ifs with h
    · have h' : x < y := h
      exact ⟨Or.inl trivial, fun _ => ⟨trivial, h'.le⟩, fun _ => ⟨trivial, le_rfl⟩⟩
    · have h' : y ≤ x := le_of_not_gt h
      exact ⟨Or.inl trivial, fun _ => ⟨trivial, le_rfl⟩, fun _ => ⟨trivial, h'⟩⟩
  · obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin af
    rw [if_neg (show ¬ Float64Val.lt (.finite x hx) .negInf from id)]
    exact ⟨Or.inl trivial, fun _ => ⟨trivial, le_rfl⟩, fun h => h.elim⟩
  · obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin bf
    rw [if_pos (show Float64Val.lt .negInf (.finite y hy) from trivial)]
    exact ⟨Or.inl trivial, fun h => h.elim, fun _ => ⟨trivial, le_rfl⟩⟩
  · rw [ite_self]
    exact ⟨Or.inr rfl, fun h => h.elim, fun h => h.elim⟩

/-- `max(drop, x)` of line 122. -/
lemma pymax_drop {d c : Float64Val} (hd : PosInfty d) (hc : PosInfty c) :
    PosInfty (pymax d c) ∧ d.le (pymax d c) ∧ ((pymax d c).IsFin → c.IsFin ∧ c.val ≤ (pymax d c).val) := by
  unfold pymax
  rcases hd with ⟨df, d0⟩ | rfl <;> rcases hc with ⟨cf, c0⟩ | rfl
  · obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin df
    obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin cf
    split_ifs with h
    · have h' : x < y := h
      exact ⟨Or.inl ⟨trivial, c0⟩, h'.le, fun _ => ⟨trivial, le_rfl⟩⟩
    · have h' : y ≤ x := le_of_not_gt h
      exact ⟨Or.inl ⟨trivial, d0⟩, le_refl x, fun _ => ⟨trivial, h'⟩⟩
  · obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin df
    rw [if_pos (show Float64Val.lt (.finite x hx) .posInf from trivial)]
    exact ⟨Or.inr rfl, trivial, fun h => h.elim⟩
  · obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin cf
    rw [if_neg (show ¬ Float64Val.lt .posInf (.finite y hy) from id)]
    exact ⟨Or.inr rfl, trivial, fun h => h.elim⟩
  · rw [ite_self]
    exact ⟨Or.inr rfl, trivial, fun h => h.elim⟩

/-! ### The middle of an interval -/

/-- Rounding a number of `[0, 7/2]` moves it by at most `2u`. -/
lemma rn_abs_small (M : ArithModel) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 7 / 2) : |M.rn s - s| ≤ 2 * u := by
  have e2 : (2 : ℝ) ^ (-51 : ℤ) = 4 * u := by unfold u; norm_num
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = (2 : ℝ) ^ (-51 : ℤ) := ⟨_, rfl⟩
  have e4 : g = 4 * u := hg.trans e2
  have g0 : 0 < g := by rw [hg]; exact zpow_pos two_pos _
  set k : ℤ := round (s / g) with hk
  have r := abs_sub_round (s / g)
  rw [← hk] at r
  have gs : g * (s / g) = s := mul_div_cancel₀ s g0.ne'
  have q : s / g ≤ 7 / 2 * 2 ^ 51 := by
    have e : (2 : ℝ) ^ (-51 : ℤ) = 1 / 2 ^ 51 := by norm_num
    rw [hg, e, div_div_eq_mul_div, div_one]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have q0 : 0 ≤ s / g := div_nonneg h0 g0.le
  have km : |k| ≤ 2 ^ 53 - 1 := by
    have a := (abs_le.1 r).1
    have b := (abs_le.1 r).2
    rw [abs_le]
    constructor
    · have : (-1 : ℝ) < (k : ℝ) := by linarith
      have : (-1 : ℤ) < k := by exact_mod_cast this
      omega
    · have c : (7 : ℝ) / 2 * 2 ^ 51 + 1 / 2 < 2 ^ 53 := by norm_num
      have : (k : ℝ) < 2 ^ 53 := by linarith
      have : k < 2 ^ 53 := by exact_mod_cast this
      omega
  have f : IsFloat64Unbounded ((k : ℝ) * g) := ⟨k, -51, km, by norm_num, by rw [hg]⟩
  have d : |(k : ℝ) * g - s| ≤ 2 * u := by
    have e : (k : ℝ) * g - s = -(g * (s / g - k)) := by rw [mul_sub, gs]; ring
    rw [e, abs_neg, abs_mul, abs_of_pos g0]
    have := mul_le_mul_of_nonneg_left r g0.le
    linarith
  exact (M.rn_nearest s _ f).trans d

lemma middle_spec (M : ArithModel) {t0 t1 : Float64Val} (f0 : t0.IsFin) (f1 : t1.IsFin) (a0 : 0 ≤ t0.val)
    (w : t0.val + 99 / 10 ^ 16 ≤ t1.val) (a1 : t1.val ≤ 17 / 10) :
    |(middle M t0 t1).val - (t0.val + t1.val) / 2| ≤ u := by
  have hu := u_nonneg
  have hu1 := u_hi
  have s0 : 0 ≤ t0.val + t1.val := by
    have : (0 : ℝ) ≤ 99 / 10 ^ 16 := by positivity
    linarith
  have s1 : t0.val + t1.val ≤ 7 / 2 := by
    have : (0 : ℝ) ≤ 99 / 10 ^ 16 := by positivity
    linarith
  have r := rn_abs_small M s0 s1
  have small : |t0.val + t1.val| ≤ 10 ^ 300 := by
    rw [abs_of_nonneg s0]
    exact s1.trans (le_trans (by norm_num : (7 : ℝ) / 2 ≤ 10 ^ 1) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have s := litv M small
  have big : 9 / 10 ^ 15 ≤ M.rn (t0.val + t1.val) := by
    have a := (abs_le.1 r).1
    have b : (99 : ℝ) / 10 ^ 16 - 2 * (1112 / 10 ^ 19) ≥ 9 / 10 ^ 15 := by norm_num
    linarith
  have half : IsFloat64Unbounded (M.rn (t0.val + t1.val) / 2) := by
    refine defect.projected.Rel.half_float (M.rn_mem _) (Or.inr ?_)
    rw [abs_of_nonneg (le_trans (by positivity) big)]
    refine le_trans ?_ big
    refine le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1000 : ℤ) ≤ -50)) ?_
    norm_num
  have two : float64Two.val = 2 := val_float64Two
  have q : M.div_rn (lit M (t0.val + t1.val)) float64Two = lit M (M.rn (t0.val + t1.val) / 2) := by
    rw [div_lit M s.1 isFin_float64Two (by rw [two]; norm_num), s.2, two]
  have v : (middle M t0 t1).val = M.rn (t0.val + t1.val) / 2 := by
    unfold middle
    have up : M.rn (t0.val + t1.val) ≤ 4 := by
      have a := (abs_le.1 r).2
      linarith
    have l := litv M (x := M.rn (t0.val + t1.val) / 2) (by
      rw [abs_of_nonneg (div_nonneg (le_trans (by positivity) big) zero_le_two)]
      refine (div_le_div_of_nonneg_right up zero_le_two).trans ?_
      exact le_trans (by norm_num : (4 : ℝ) / 2 ≤ 10 ^ 1) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    rw [add_lit M f0 f1, q, l.2, rn_of_unbounded M half]
  rw [v]
  have e : M.rn (t0.val + t1.val) / 2 - (t0.val + t1.val) / 2 =
      (M.rn (t0.val + t1.val) - (t0.val + t1.val)) / 2 := by ring
  rw [e, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), div_le_iff₀ two_pos]
  linarith

/-! ### The held radii and the two lengths -/

structure Shift (inner : Float64Val) (outer : Option Float64Val) (inner' : ℝ) (outer' : Option ℝ) : Prop where
  inner : |inner' - inner.val| ≤ 31 / 10 * u * inner.val
  outer : match outer, outer' with
    | some o, some o' => |o' - o.val| ≤ 31 / 10 * u * o.val
    | none, none => True
    | _, _ => False

/-- `ℓ` of the page: the smaller of the width of the ring and the diagonal. -/
noncomputable def ellH (B : Box) (inner : Float64Val) (outer : Option Float64Val) : ℝ :=
  outer.elim B.diag fun o => min (o.val - inner.val) B.diag

/-- The bound of the length at one angle: the width of the ring plus `6.2u · outer`, and the diagonal. -/
noncomputable def ellL (B : Box) (inner : Float64Val) (outer : Option Float64Val) : ℝ :=
  outer.elim B.diag fun o => min (o.val - inner.val + 62 / 10 * u * o.val) B.diag

lemma diag_ge {B} (hB : BoxOk B) : 6 / 5 ≤ B.diag := by
  unfold Box.diag
  refine Real.le_sqrt_of_sq_le ?_
  have a := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 6 / 5) (show 6 / 5 ≤ B.r1.val - B.r0.val by linarith [hB.wr]) 2
  linarith [sq_nonneg (B.z1.val - B.z0.val)]

lemma ellH_pos {B} (hB : BoxOk B) {inner outer} (h : ∀ o, outer = some o → inner.val < o.val) :
    0 < ellH B inner outer := by
  have d : 0 < B.diag := lt_of_lt_of_le (by norm_num) (diag_ge hB)
  cases outer with
  | none => exact d
  | some o => exact lt_min (sub_pos.2 (h o rfl)) d

lemma len_le_ellL {B} (hB : BoxOk B) {inner outer inner' outer'} (hin : RadOk inner)
    (hgap : ∀ o, outer = some o → inner.val < o.val) (sh : Shift inner outer inner' outer') (θ : ℝ) :
    len B inner' outer' θ ≤ ellL B inner outer := by
  have hu := u_nonneg
  have hu1 := u_hi
  have i0 := hin.nonneg
  have d0 : 0 ≤ B.diag := Real.sqrt_nonneg _
  have so := sh.outer
  cases houter : outer with
  | none =>
    exact len_le_diag hB _ _ _
  | some o =>
    cases ho' : outer' with
    | none =>
      rw [houter, ho'] at so
      exact so.elim
    | some o' =>
      rw [houter, ho'] at so
      have g := hgap o houter
      have o0 : 0 ≤ o.val := by linarith
      show len B inner' (some o') θ ≤ min (o.val - inner.val + 62 / 10 * u * o.val) B.diag
      refine le_min ?_ (len_le_diag hB _ _ _)
      have a := (abs_le.1 so).2
      have b := (abs_le.1 sh.inner).1
      have c : u * inner.val ≤ u * o.val := mul_le_mul_of_nonneg_left g.le hu
      by_cases h : inner' ≤ o'
      · exact (len_le_ring B _ _ _ h).trans (by linarith)
      · have z : len B inner' (some o') θ = 0 := by
          unfold len
          split_ifs
          swap
          · rfl
          have x : HiX B (some o') θ ≤ o' := min_le_left _ _
          have y : inner' ≤ LoX B inner' θ := le_max_left _ _
          exact max_eq_right (by linarith [lt_of_not_ge h])
        rw [z]
        have : 0 ≤ u * o.val := mul_nonneg hu o0
        linarith

/-! ### Small facts -/

lemma cos_low {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ π / 2 - 37 * u) : 2 / 10 ^ 15 < Real.cos c := by
  have hu := u_nonneg
  have h := Real.mul_le_sin (x := π / 2 - c) (by linarith) (by linarith)
  rw [Real.sin_pi_div_two_sub] at h
  refine lt_of_lt_of_le ?_ h
  have pi3 := Real.pi_gt_three
  have pi4 := Real.pi_lt_d2
  have a : (37 : ℝ) * (1110 / 10 ^ 19) ≤ π / 2 - c := by
    have := mul_le_mul_of_nonneg_left u_lo (by norm_num : (0 : ℝ) ≤ 37)
    linarith
  have b : (2 : ℝ) / (315 / 100) ≤ 2 / π := div_le_div_of_nonneg_left zero_le_two Real.pi_pos (by linarith)
  refine lt_of_lt_of_le ?_ (mul_le_mul b a (by norm_num) (div_nonneg zero_le_two Real.pi_pos.le))
  norm_num

/-- On `(0, π/2)` no radius beyond `far` belongs to the cell. -/
lemma HiX_le_far {B} (hB : BoxOk B) (o : Option ℝ) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < π / 2) : HiX B o θ ≤ B.far := by
  have sp : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have cp : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩
  by_contra h
  have h := lt_of_not_ge h
  have a := (lt_div_iff₀ sp).1 (lt_of_lt_of_le h (HiX_le_side B o θ).1)
  have b := (lt_div_iff₀ cp).1 (lt_of_lt_of_le h (HiX_le_side B o θ).2)
  have F0 := far_nonneg B
  have c := add_lt_add (pow_lt_pow_left₀ a (mul_nonneg F0 sp.le) two_ne_zero)
    (pow_lt_pow_left₀ b (mul_nonneg F0 cp.le) two_ne_zero)
  have d : (B.far * Real.sin θ) ^ 2 + (B.far * Real.cos θ) ^ 2 = B.far ^ 2 := by
    rw [mul_pow, mul_pow, ← mul_add, Real.sin_sq_add_cos_sq, mul_one]
  rw [d, far_sq] at c
  exact lt_irrefl _ c

lemma sv_anti (s : Side) (hk : s.kind ≠ .zed) (hv : 0 ≤ s.v.val) {x y : ℝ} (hx : s.kind = .rho → 0 < x)
    (xy : x ≤ y) (hy : y ≤ π / 2) : sv s y ≤ sv s x := by
  unfold sv
  cases k : s.kind with
  | const => exact le_rfl
  | zed => exact absurd k hk
  | rho =>
    have x0 := hx k
    have sx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi x0 (by linarith [Real.pi_pos])
    have m : Real.sin x ≤ Real.sin y :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hy xy
    exact div_le_div_of_nonneg_left hv sx m

lemma sv_mono (s : Side) (hk : s.kind ≠ .rho) (hv : 0 ≤ s.v.val) {x y : ℝ} (hx : 0 ≤ x) (xy : x ≤ y)
    (hy : s.kind = .zed → y < π / 2) : sv s x ≤ sv s y := by
  unfold sv
  cases k : s.kind with
  | const => exact le_rfl
  | rho => exact absurd k hk
  | zed =>
    have y1 := hy k
    have cy : 0 < Real.cos y := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], y1⟩
    have m : Real.cos y ≤ Real.cos x :=
      Real.cos_le_cos_of_nonneg_of_le_pi hx (by linarith [Real.pi_pos]) xy
    exact div_le_div_of_nonneg_left hv cy m

/-! ### The kinds of sides -/

lemma below_cases {B inner s} (h : s ∈ below B inner) :
    s = ⟨.const, inner⟩ ∨ (s = ⟨.rho, B.r0⟩) ∨ (s = ⟨.zed, B.z0⟩) := by
  rcases mem_below.1 h with a | ⟨-, a⟩ | ⟨-, a⟩
  exacts [Or.inl a, Or.inr (Or.inl a), Or.inr (Or.inr a)]

lemma above_cases {B outer s} (h : s ∈ above B outer) :
    (∃ o, outer = some o ∧ s = ⟨.const, o⟩) ∨ s = ⟨.rho, B.r1⟩ ∨ s = ⟨.zed, B.z1⟩ := by
  rcases mem_above.1 h with a | a | a
  exacts [Or.inl a, Or.inr (Or.inl a), Or.inr (Or.inr a)]

/-- The held side of the program bounds the radius of the cell. -/
lemma LoX_ge {B inner inner' s} (hin : RadOk inner) (hi' : |inner' - inner.val| ≤ 31 / 10 * u * inner.val)
    (hs : s ∈ below B inner) (θ : ℝ) :
    sv s θ - (if s.kind = .const then 31 / 10 * u * inner.val else 0) ≤ LoX B inner' θ := by
  unfold LoX
  rcases below_cases hs with rfl | rfl | rfl
  · have a := (abs_le.1 hi').1
    refine le_trans ?_ (le_max_left _ _)
    simp [sv]
    linarith
  · refine le_trans ?_ (le_trans (le_max_left _ _) (le_max_right _ _))
    simp [sv]
  · refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_right _ _))
    simp [sv]

lemma HiX_le {B outer inner inner' outer' s} (sh : Shift inner outer inner' outer') (hs : s ∈ above B outer)
    (θ : ℝ) : HiX B outer' θ ≤ sv s θ + (if s.kind = .const then 31 / 10 * u * s.v.val else 0) := by
  rcases above_cases hs with ⟨o, eo, rfl⟩ | rfl | rfl
  · have so := sh.outer
    rw [eo] at so
    cases ho' : outer' with
    | none =>
      rw [ho'] at so
      exact so.elim
    | some o' =>
      rw [ho'] at so
      have a := (abs_le.1 so).2
      have b : HiX B (some o') θ ≤ o' := min_le_left _ _
      simp [sv]
      linarith
  · simpa [sv] using (HiX_le_side B outer' θ).1
  · simpa [sv] using (HiX_le_side B outer' θ).2

/-! ### An interval that is empty at its middle -/

/-- What is assumed of two neighbouring marks and the chosen sides. -/
structure StepOk (B : Box) (inner : Float64Val) (outer : Option Float64Val) : Prop where
  box : BoxOk B
  inner_ok : RadOk inner
  outer_ok : ∀ o, outer = some o → RadOk o
  gap : ∀ o, outer = some o → inner.val < o.val
  /-- supplied by the touch test, `inner_of_hit` -/
  inner_far : inner.val ≤ B.far * (1 + 101 / 10 ^ 14)

structure MarkOk (t : Float64Val) : Prop where
  fin : t.IsFin
  low : t.val = 0 ∨ 1 / 10 ^ 100 ≤ t.val
  high : t.val ≤ π / 2 + 63 / 10 * u

lemma MarkOk.nonneg {t} (h : MarkOk t) : 0 ≤ t.val := by
  rcases h.low with a | a
  · exact a.symm.le
  · exact le_trans (by positivity) a

lemma MarkOk.small {t} (h : MarkOk t) : t.val ≤ π / 2 + 1 / 10 ^ 14 := by
  have k : 63 / 10 * u ≤ 1 / 10 ^ 14 := by
    have := mul_le_mul_of_nonneg_left u_hi (by norm_num : (0 : ℝ) ≤ 63 / 10)
    exact this.trans (by norm_num)
  linarith [h.high]

lemma MarkOk.abs4 {t} (h : MarkOk t) : |t.val| ≤ 4 := by
  rw [abs_of_nonneg h.nonneg]
  have a := h.small
  have pi4 := Real.pi_lt_d2
  have k : (1 : ℝ) / 10 ^ 14 ≤ 1 := by norm_num
  linarith

/-! ### Rings that are not extremely thin -/

lemma ellL_le_ellH {B inner outer} (hin : RadOk inner) (hgap : ∀ o, outer = some o → inner.val < o.val)
    (thick : ∀ o, outer = some o → 1 / 10 ^ 7 * inner.val ≤ o.val - inner.val) :
    ellL B inner outer ≤ ellH B inner outer * (1 + 7 / 10 ^ 9) := by
  have hu := u_nonneg
  have hu1 := u_hi
  have i0 := hin.nonneg
  have d0 : 0 ≤ B.diag := Real.sqrt_nonneg _
  have d1 : B.diag ≤ B.diag * (1 + 7 / 10 ^ 9) := le_mul_of_one_le_right d0 (by norm_num)
  cases h : outer with
  | none => exact d1
  | some o =>
    have g := hgap o h
    have t := thick o h
    show min (o.val - inner.val + 62 / 10 * u * o.val) B.diag ≤
      min (o.val - inner.val) B.diag * (1 + 7 / 10 ^ 9)
    rw [min_mul_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 + 7 / 10 ^ 9)]
    refine min_le_min ?_ d1
    have o1 : o.val ≤ (10 ^ 7 + 1) * (o.val - inner.val) := by linarith
    have a := mul_le_mul_of_nonneg_left o1 (show 0 ≤ 62 / 10 * u from mul_nonneg (by norm_num) hu)
    have k : 62 / 10 * u * (10 ^ 7 + 1) ≤ 7 / 10 ^ 9 := by
      have x := mul_le_mul_of_nonneg_left hu1 (show (0 : ℝ) ≤ 62 / 10 * (10 ^ 7 + 1) by norm_num)
      have y : (62 : ℝ) / 10 * (10 ^ 7 + 1) * (1112 / 10 ^ 19) ≤ 7 / 10 ^ 9 := by norm_num
      linarith
    have b := mul_le_mul_of_nonneg_right k (show 0 ≤ o.val - inner.val by linarith)
    linarith [show 62 / 10 * u * ((10 ^ 7 + 1) * (o.val - inner.val)) =
      62 / 10 * u * (10 ^ 7 + 1) * (o.val - inner.val) by ring]

end defect.projected.Pieces
