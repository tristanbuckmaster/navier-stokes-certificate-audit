import Audit.Common.Prog
import Audit.checks.data_conditions_den
import Audit.checks.data_conditions_holds

/-!
# `checks/data_conditions.py`: `finite_log2_bounds`, `finite_tau_faults`, `holds_piece_verdict`

Page: `data_conditions.md`.

* `finite_log2_bounds` (lines 1523-1543), for one row of exponents. The arrays of the program hold one such row per
  entry. Its end nodes come from `finite_node_ends` (1554-1558), in the helper file, with the bound `9u`.
* `finite_tau_faults` (lines 1604-1628). The doubles `finite_double(v)` are the inputs; that conversion is the one of
  `data/read.py:846-847` and is not repeated here. The faults carry no cell numbers.
* `holds_piece_verdict` (lines 433-481). The record (quotients of the rings, first faults) is left out. Its definition
  and proof are in the helper `data_conditions_holds.lean`. A polar piece with a side of kind 3 or 4
  (`holds/covers.py:66-67`) is not `Made`; that no piece is polar is therefore stated without `Made`.

Outside Lean: how the lists of inputs are put together, and all other functions of the file.
-/

open NSOrbit NSOrbit.KitFloat Common
open scoped Classical

namespace checks.data_conditions

/-! ## `finite_log2_bounds` (lines 1523-1543) -/

/-- `finite_log2_bounds`, lines 1523-1543, for one row of exponents `ex`: the seven pairs (low, high). `t` and `x`
are the held end nodes, `lg` is `np.log2`, `mlg` is `math.log2`, `sqr` is `** 2` of a Python number, `rint` is
`np.round`. -/
noncomputable def finite_log2_bounds (M : ArithModel) (lg mlg sqr rint : Float64Val → Float64Val)
    (ex : Fin 4 → Float64Val) (t x : Fin 2 → Float64Val) (L0 rc : Float64Val) : Fin 7 → Float64Val × Float64Val :=
  let s : Fin 2 → Float64Val := fun i => M.sub_rn float64One (t i)
  let lt : Fin 2 → Float64Val := fun i => lg (t i)
  let ls : Fin 2 → Float64Val := fun i => lg (s i)
  let l2 := M.mul_rn L0 L0
  let r2 := M.mul_rn rc rc
  let ld : Fin 2 → Float64Val := fun i =>
    lg (M.add_rn (M.mul_rn l2 (M.mul_rn (t i) (t i))) (M.mul_rn r2 (M.mul_rn (s i) (s i))))
  let tm := M.div_rn r2 (M.add_rn l2 r2)
  let ldm := mlg (M.add_rn (M.mul_rn (M.mul_rn l2 tm) tm) (M.mul_rn r2 (sqr (M.sub_rn float64One tm))))
  let inside := (t 0).lt tm ∧ tm.lt (t 1)
  let ldmin := if inside then npmin (npmin (ld 0) (ld 1)) ldm else npmin (ld 0) (ld 1)
  let ldmax := if inside then npmax (npmax (ld 0) (ld 1)) ldm else npmax (ld 0) (ld 1)
  let lq : Fin 2 → Float64Val := fun i => lg (M.sub_rn float64One (M.mul_rn (x i) (x i)))
  let p3 := rint (M.mul_rn float64Two (ex 3))
  let term : Float64Val → Float64Val → Float64Val → Float64Val × Float64Val := fun p v w =>
    (npmin (M.mul_rn p v) (M.mul_rn p w), npmax (M.mul_rn p v) (M.mul_rn p w))
  let t0 := term (ex 0) (lt 0) (lt 1)
  let t1 := term (ex 1) (ls 0) (ls 1)
  let t2 := term (ex 2).neg ldmin ldmax
  let part := (M.add_rn t0.1 t1.1, M.add_rn t0.2 t1.2)
  let total := (M.add_rn part.1 t2.1, M.add_rn part.2 t2.2)
  let xf : Fin 2 → Float64Val := fun i => M.div_rn (M.mul_rn p3 (lq i)) float64Two
  let xt := (npmin (xf 0) (xf 1), npmax (xf 0) (xf 1))
  ![t0, t1, t2, part, total, xt, (M.add_rn total.1 xt.1, M.add_rn total.2 xt.2)]

/-- The seven quantities: `t^p0`, `(1-t)^p1`, `D^-p2`, the product of the first two, of the first three,
`(1-x^2)^pq`, and the whole prefactor. -/
noncomputable def quantity (p : Fin 4 → ℝ) (L r t x : ℝ) : Fin 7 → ℝ :=
  ![t ^ p 0, (1 - t) ^ p 1, Den L r t ^ (-p 2), t ^ p 0 * (1 - t) ^ p 1,
    t ^ p 0 * (1 - t) ^ p 1 * Den L r t ^ (-p 2), (1 - x ^ 2) ^ p 3,
    t ^ p 0 * (1 - t) ^ p 1 * Den L r t ^ (-p 2) * (1 - x ^ 2) ^ p 3]

/-- A double between `1/2` and `1` is taken from `1` without error (Sterbenz). -/
private lemma one_sub_exact {d : ℝ} (hd : IsFloat64Unbounded d) (half : 1 / 2 ≤ d) (one : d ≤ 1) :
    IsFloat64Unbounded (1 - d) := by
  obtain ⟨m, e, hm, he, eq⟩ := hd
  have e53 : -53 ≤ e := by
    by_contra c
    have h1 : (m : ℝ) ≤ 9007199254740991 := by
      have : m ≤ 9007199254740991 := le_trans (le_abs_self m) (le_trans hm (by norm_num))
      exact_mod_cast this
    have h2 : (2 : ℝ) ^ e ≤ 2 ^ (-54 : ℤ) := zpow_le_zpow_right₀ one_le_two (by omega)
    have h3 := mul_le_mul h1 h2 (zpow_nonneg zero_le_two e) (by norm_num)
    rw [← eq] at h3
    have h4 : (9007199254740991 : ℝ) * 2 ^ (-54 : ℤ) < 1 / 2 := by norm_num
    exact absurd (lt_of_le_of_lt (le_trans half h3) h4) (lt_irrefl _)
  obtain ⟨k, hk⟩ := Int.le.dest e53
  have d53 : d = ((m * 2 ^ k : ℤ) : ℝ) * (2 : ℝ) ^ (-53 : ℤ) := by
    rw [eq, ← hk, zpow_add₀ (two_ne_zero' ℝ), zpow_natCast]
    push_cast
    ring
  set n : ℤ := m * 2 ^ k with hn
  have unit : (2 : ℝ) ^ (-53 : ℤ) = 1 / 9007199254740992 := by norm_num
  have n1 : (4503599627370496 : ℤ) ≤ n := by
    have : (4503599627370496 : ℝ) ≤ n := by rw [d53, unit] at half; linarith only [half]
    exact_mod_cast this
  have n2 : n ≤ (9007199254740992 : ℤ) := by
    have : (n : ℝ) ≤ 9007199254740992 := by rw [d53, unit] at one; linarith only [one]
    exact_mod_cast this
  have e1 : 1 - d = ((9007199254740992 - n : ℤ) : ℝ) * (2 : ℝ) ^ (-53 : ℤ) := by
    rw [d53, unit]
    push_cast
    ring
  rw [e1]
  refine isFloat64Unbounded_dyadic ?_ (by norm_num)
  rw [abs_of_nonneg (by omega)]
  have : (2 : ℤ) ^ 53 - 1 = 9007199254740991 := by norm_num
  omega

/-! The three logarithms of `D` that the program holds: at the two end nodes and at the middle point. -/

/-- The held logarithm of `D` at an end node. -/
noncomputable def ld_end (M : ArithModel) (lg : Float64Val → Float64Val) (t L0 rc : Float64Val) : Float64Val :=
  lg (M.add_rn (M.mul_rn (M.mul_rn L0 L0) (M.mul_rn t t))
    (M.mul_rn (M.mul_rn rc rc) (M.mul_rn (M.sub_rn float64One t) (M.sub_rn float64One t))))

/-- The held middle point. -/
noncomputable def ld_point (M : ArithModel) (L0 rc : Float64Val) : Float64Val :=
  M.div_rn (M.mul_rn rc rc) (M.add_rn (M.mul_rn L0 L0) (M.mul_rn rc rc))

/-- The held logarithm of `D` at the middle point. -/
noncomputable def ld_mid (M : ArithModel) (mlg sqr : Float64Val → Float64Val) (L0 rc : Float64Val) : Float64Val :=
  mlg (M.add_rn (M.mul_rn (M.mul_rn (M.mul_rn L0 L0) (ld_point M L0 rc)) (ld_point M L0 rc))
    (M.mul_rn (M.mul_rn rc rc) (sqr (M.sub_rn float64One (ld_point M L0 rc)))))

/-- The least of the held logarithms; the middle one counts only if the point lies inside the cell. -/
noncomputable def ld_lo (M : ArithModel) (lg mlg sqr : Float64Val → Float64Val) (t : Fin 2 → Float64Val)
    (L0 rc : Float64Val) : Float64Val :=
  if (t 0).lt (ld_point M L0 rc) ∧ (ld_point M L0 rc).lt (t 1)
  then npmin (npmin (ld_end M lg (t 0) L0 rc) (ld_end M lg (t 1) L0 rc)) (ld_mid M mlg sqr L0 rc)
  else npmin (ld_end M lg (t 0) L0 rc) (ld_end M lg (t 1) L0 rc)

/-- The greatest of the held logarithms. -/
noncomputable def ld_hi (M : ArithModel) (lg mlg sqr : Float64Val → Float64Val) (t : Fin 2 → Float64Val)
    (L0 rc : Float64Val) : Float64Val :=
  if (t 0).lt (ld_point M L0 rc) ∧ (ld_point M L0 rc).lt (t 1)
  then npmax (npmax (ld_end M lg (t 0) L0 rc) (ld_end M lg (t 1) L0 rc)) (ld_mid M mlg sqr L0 rc)
  else npmax (ld_end M lg (t 0) L0 rc) (ld_end M lg (t 1) L0 rc)

/-- The held least and greatest logarithm of `D` are finite, at most 60 in size, and enclose `log2 D(T)` to within
`55/1000` for every `T` of the cell. -/
lemma D_bounds (M : ArithModel) {lg mlg sqr : Float64Val → Float64Val} (hlg : LogSpec lg) (hmlg : LogSpec mlg)
    (hsqr : SquareSpec sqr) {L0 rc : Float64Val} (Lf : L0.IsFin) (rf : rc.IsFin) (sc : Scales L0.val rc.val)
    {t : Fin 2 → Float64Val} (tf : ∀ i, (t i).IsFin) {ta tb : ℝ} (te0 : |(t 0).val - ta| ≤ 9 * u)
    (te1 : |(t 1).val - tb| ≤ 9 * u) (ta45 : 256 * u ≤ ta) (tab : ta ≤ tb) (tb45 : 256 * u ≤ 1 - tb)
    {T : ℝ} (hT : T ∈ Set.Icc ta tb) :
    (ld_lo M lg mlg sqr t L0 rc).IsFin ∧ (ld_hi M lg mlg sqr t L0 rc).IsFin ∧
    |(ld_lo M lg mlg sqr t L0 rc).val| ≤ 60 ∧ |(ld_hi M lg mlg sqr t L0 rc).val| ≤ 60 ∧
    (ld_lo M lg mlg sqr t L0 rc).val - 55 / 1000 ≤ Real.logb 2 (Den L0.val rc.val T) ∧
    Real.logb 2 (Den L0.val rc.val T) ≤ (ld_hi M lg mlg sqr t L0 rc).val + 55 / 1000 := by
  have u0 := u_nonneg
  obtain ⟨l2f, l2e⟩ := square_near M Lf (show 0 ≤ L0.val by linarith only [sc.L10])
    (show L0.val ≤ 200 by linarith only [sc.L100])
  obtain ⟨r2f, r2e⟩ := square_near M rf (show 0 ≤ rc.val by linarith only [sc.r10])
    (show rc.val ≤ 200 by linarith only [sc.r200])
  set L := L0.val with hL
  set r := rc.val with hr
  set τ : Fin 2 → ℝ := ![ta, tb] with hτ
  have te : ∀ i, |(t i).val - τ i| ≤ 9 * u := Fin.forall_fin_two.2 ⟨te0, te1⟩
  have t_lo : ∀ i, 256 * u ≤ τ i := Fin.forall_fin_two.2 ⟨ta45, le_trans ta45 tab⟩
  have t_hi : ∀ i, 256 * u ≤ 1 - τ i :=
    Fin.forall_fin_two.2 ⟨show 256 * u ≤ 1 - ta by linarith only [tab, tb45], tb45⟩
  have t1' : ∀ i, τ i ≤ 1 := fun i => by linarith only [t_hi i, u0]
  have t0' : ∀ i, 0 ≤ τ i := fun i => by linarith only [t_lo i, u0]
  have sn := fun i => one_minus M (tf i) (te i) (t_lo i) (t_hi i)
  -- D at the end points and in the middle
  set tm := r ^ 2 / (L ^ 2 + r ^ 2) with htm
  have sumpos := sc.pos
  have Dform : ∀ z, Den L r z = (L ^ 2 + r ^ 2) * (z - tm) ^ 2 + L ^ 2 * r ^ 2 / (L ^ 2 + r ^ 2) :=
    fun z => Den_form sumpos z
  have Dlow := sc.Dlow
  set l2 := M.mul_rn L0 L0 with hl2
  set r2 := M.mul_rn rc rc with hr2
  have den := fun i => den_near M sc l2f l2e r2f r2e (tf i) (te i) (sn i).1 (sn i).2 (t_lo i) (t_hi i)
  have ld := fun i => lg_both hlg (den i).1 (z := Den L r (τ i))
    (low45 (le_trans (by rw [ue]; norm_num : 256 * u ≤ 50) (Dlow _)))
    (high45 (le_trans (sc.Dhigh (t0' i) (t1' i)) (by norm_num)))
    (le_trans (den i).2 (by linarith only [Dlow (τ i)]))
  obtain ⟨mf, me, dmf, dme⟩ := middle_near M hsqr sc l2f l2e r2f r2e (m := M.div_rn r2 (M.add_rn l2 r2)) rfl
  rw [← htm] at me dme
  set m := M.div_rn r2 (M.add_rn l2 r2) with hm
  set s' := M.sub_rn float64One m with hs'
  have tm0 : 0 ≤ tm := div_nonneg (sq_nonneg _) sumpos.le
  have tm1 : tm ≤ 1 := by rw [htm, div_le_one sumpos]; linarith only [sq_nonneg L]
  have ldm := lg_both hmlg dmf (z := Den L r tm)
    (low45 (le_trans (by rw [ue]; norm_num : 256 * u ≤ 50) (Dlow _)))
    (high45 (le_trans (sc.Dhigh tm0 tm1) (by norm_num)))
    (le_trans dme (by linarith only [Dlow tm]))
  have T0 : 256 * u ≤ T := le_trans ta45 hT.1
  have T1 : 256 * u ≤ 1 - T := le_trans tb45 (by linarith only [hT.2])
  have Tpos : 0 < T := lt_of_lt_of_le (by rw [ue]; norm_num) T0
  have Spos : 0 < 1 - T := lt_of_lt_of_le (by rw [ue]; norm_num) T1
  have Dpos : ∀ z, 0 < Den L r z := fun z => lt_of_lt_of_le (by norm_num) (Dlow z)
  have mono : ∀ a b : ℝ, 0 < a → a ≤ b → Real.logb 2 a ≤ Real.logb 2 b :=
    fun a b h h' => Real.logb_le_logb_of_le one_lt_two h h'
  set E : ℝ := 55 / 1000 with hE
  set ld0 := lg (M.add_rn (M.mul_rn l2 (M.mul_rn (t 0) (t 0)))
    (M.mul_rn r2 (M.mul_rn (M.sub_rn float64One (t 0)) (M.sub_rn float64One (t 0))))) with hld0
  set ld1 := lg (M.add_rn (M.mul_rn l2 (M.mul_rn (t 1) (t 1)))
    (M.mul_rn r2 (M.mul_rn (M.sub_rn float64One (t 1)) (M.sub_rn float64One (t 1))))) with hld1
  set ldM := mlg (M.add_rn (M.mul_rn (M.mul_rn l2 m) m) (M.mul_rn r2 (sqr s'))) with hldM
  have f0 : ld0.IsFin := (ld 0).1
  have f1 : ld1.IsFin := (ld 1).1
  have fM : ldM.IsFin := ldm.1
  obtain ⟨n01, x01, nv01, xv01⟩ := minmax_fin f0 f1
  obtain ⟨nM, -, nvM, -⟩ := minmax_fin n01 fM
  obtain ⟨-, xM, -, xvM⟩ := minmax_fin x01 fM
  set ldmin := if (t 0).lt m ∧ m.lt (t 1) then npmin (npmin ld0 ld1) ldM else npmin ld0 ld1 with hmin
  set ldmax := if (t 0).lt m ∧ m.lt (t 1) then npmax (npmax ld0 ld1) ldM else npmax ld0 ld1 with hmax
  have minf : ldmin.IsFin ∧ ldmin.val ≤ ld0.val ∧ ldmin.val ≤ ld1.val ∧ |ldmin.val| ≤ 60 ∧
      (((t 0).lt m ∧ m.lt (t 1)) → ldmin.val ≤ ldM.val) := by
    have a := abs_le.1 (ld 0).2.2.2
    have b := abs_le.1 (ld 1).2.2.2
    have c := abs_le.1 ldm.2.2.2
    rw [hmin]
    split_ifs with h
    · rw [nvM, nv01]
      refine ⟨nM, le_trans (min_le_left _ _) (min_le_left _ _), le_trans (min_le_left _ _) (min_le_right _ _),
        abs_le.2 ⟨le_min (le_min a.1 b.1) c.1, le_trans (min_le_right _ _) c.2⟩, fun _ => min_le_right _ _⟩
    · rw [nv01]
      exact ⟨n01, min_le_left _ _, min_le_right _ _,
        abs_le.2 ⟨le_min a.1 b.1, le_trans (min_le_left _ _) a.2⟩, fun c => (h c).elim⟩
  have maxf : ldmax.IsFin ∧ ld0.val ≤ ldmax.val ∧ ld1.val ≤ ldmax.val ∧ |ldmax.val| ≤ 60 := by
    have a := abs_le.1 (ld 0).2.2.2
    have b := abs_le.1 (ld 1).2.2.2
    have c := abs_le.1 ldm.2.2.2
    rw [hmax]
    split_ifs with h
    · rw [xvM, xv01]
      exact ⟨xM, le_trans (le_max_left _ _) (le_max_left _ _), le_trans (le_max_right _ _) (le_max_left _ _),
        abs_le.2 ⟨le_trans c.1 (le_max_right _ _), max_le (max_le a.2 b.2) c.2⟩⟩
    · rw [xv01]
      exact ⟨x01, le_max_left _ _, le_max_right _ _,
        abs_le.2 ⟨le_trans a.1 (le_max_left _ _), max_le a.2 b.2⟩⟩
  have order : ∀ c c' : ℝ, (c - tm) ^ 2 ≤ (c' - tm) ^ 2 → Den L r c ≤ Den L r c' := by
    intro c c' h
    rw [Dform c, Dform c']
    have := mul_le_mul_of_nonneg_left h sumpos.le
    linarith only [this]
  have low : ldmin.val - E ≤ Real.logb 2 (Den L r T) := by
    have at_end : ∀ i, Den L r (τ i) ≤ Den L r T → (if i = 0 then ld0 else ld1).val - E
        ≤ Real.logb 2 (Den L r T) := by
      intro i h
      refine le_trans ?_ (mono _ _ (Dpos _) h)
      fin_cases i
      · exact (ld 0).2.1
      · exact (ld 1).2.1
    by_cases c1 : tm ≤ ta
    · have h := at_end 0 (order _ _ (show (ta - tm) ^ 2 ≤ (T - tm) ^ 2 from
        pow_le_pow_left₀ (by linarith only [c1]) (by linarith only [hT.1]) 2))
      simp only [if_true] at h
      linarith only [h, minf.2.1]
    by_cases c2 : tb ≤ tm
    · have h := at_end 1 (order _ _ (show (tb - tm) ^ 2 ≤ (T - tm) ^ 2 by
        have := pow_le_pow_left₀ (show 0 ≤ tm - tb by linarith only [c2]) (show tm - tb ≤ tm - T by linarith only [hT.2]) 2
        exact le_trans (le_of_eq (by ring)) (le_trans this (le_of_eq (by ring)))))
      simp only [one_ne_zero, if_false] at h
      linarith only [h, minf.2.2.1]
    rw [not_le] at c1 c2
    have mid : Den L r tm ≤ Den L r T := order _ _ (by rw [sub_self, zero_pow two_ne_zero]; exact sq_nonneg _)
    by_cases inside : (t 0).lt m ∧ m.lt (t 1)
    · have h := le_trans ldm.2.1 (mono _ _ (Dpos _) mid)
      linarith only [h, minf.2.2.2.2 inside]
    -- the middle point was left out: it is next to an end
    have near : ∀ i, |τ i - tm| ≤ 2 / 10 ^ 9 → (if i = 0 then ld0 else ld1).val - E
        ≤ Real.logb 2 (Den L r T) := by
      intro i h
      have hd := (abs_le.1 (den i).2).2
      have sq : (τ i - tm) ^ 2 ≤ 4 / 10 ^ 18 := by
        have := pow_le_pow_left₀ (abs_nonneg _) h 2
        rw [sq_abs] at this
        exact le_trans this (by norm_num)
      have De : Den L r (τ i) ≤ Den L r tm + 1 / 10 ^ 9 := by
        rw [Dform (τ i), Dform tm, sub_self]
        have := mul_le_mul (show L ^ 2 + r ^ 2 ≤ 50000 by linarith only [sc.sq.2.1, sc.sq.2.2.2]) sq (sq_nonneg _) (by norm_num)
        linarith only [this]
      have DT := Dlow T
      have dpos : 0 < (M.add_rn (M.mul_rn l2 (M.mul_rn (t i) (t i)))
          (M.mul_rn r2 (M.mul_rn (M.sub_rn float64One (t i)) (M.sub_rn float64One (t i))))).val := by
        have := (abs_le.1 (den i).2).1
        linarith only [this, Dlow (τ i)]
      have res := lg_le hlg (den i).1 dpos (Dpos T) (by linarith only [hd, De, mid, DT])
      fin_cases i
      · exact res
      · exact res
    have mv' := abs_le.1 me
    have mlt : ¬ ((t 0).val < m.val ∧ m.val < (t 1).val) := by
      intro h
      obtain ⟨y0, hy0, e0⟩ := exists_finite_of_isFin (tf 0)
      obtain ⟨y1, hy1, e1⟩ := exists_finite_of_isFin (tf 1)
      obtain ⟨ym, hym, em⟩ := exists_finite_of_isFin mf
      apply inside
      rw [e0, e1, em] at h ⊢
      exact h
    have nine : 9 * u ≤ 1 / 10 ^ 10 := by rw [ue]; norm_num
    by_cases c3 : m.val ≤ (t 0).val
    · have a := (abs_le.1 te0).2
      have h := near 0 (show |ta - tm| ≤ 2 / 10 ^ 9 from abs_le.2 ⟨by linarith only [mv'.1, a, c3, nine], by linarith only [c1]⟩)
      simp only [if_true] at h
      linarith only [h, minf.2.1]
    · have c4 : (t 1).val ≤ m.val := by
        by_contra c4
        exact mlt ⟨not_le.1 c3, not_le.1 c4⟩
      have a := (abs_le.1 te1).1
      have h := near 1 (show |tb - tm| ≤ 2 / 10 ^ 9 from abs_le.2 ⟨by linarith only [c2], by linarith only [a, c4, mv'.2, nine]⟩)
      simp only [one_ne_zero, if_false] at h
      linarith only [h, minf.2.2.1]
  have high : Real.logb 2 (Den L r T) ≤ ldmax.val + E := by
    rcases le_total T tm with c | c
    · have h : Den L r T ≤ Den L r ta := order _ _ (by
        have := pow_le_pow_left₀ (show 0 ≤ tm - T by linarith only [c]) (show tm - T ≤ tm - ta by linarith only [hT.1]) 2
        exact le_trans (le_of_eq (by ring)) (le_trans this (le_of_eq (by ring))))
      have h' := le_trans (mono _ _ (Dpos _) h) (ld 0).2.2.1
      have := maxf.2.1
      linarith only [h', this]
    · have h : Den L r T ≤ Den L r tb := order _ _
        (pow_le_pow_left₀ (by linarith only [c]) (by linarith only [hT.2]) 2)
      have h' := le_trans (mono _ _ (Dpos _) h) (ld 1).2.2.1
      have := maxf.2.2.1
      linarith only [h', this]
  exact ⟨minf.1, maxf.1, minf.2.2.2.1, maxf.2.2.2, low, high⟩

/-- **`finite_log2_bounds`** (page). `t` and `x` are held end nodes, each within `9u` of an exact end node `ta`, `tb`,
`xa`, `xb` (`finite_node_ends.contract`). For every `T` in `[ta, tb]` and every `X` in `[xa, xb]` the exact
logarithm of each of the seven quantities lies in `[low - 1.2, high + 1.2]`, and `low`, `high` are finite. -/
theorem finite_log2_bounds.contract (M : ArithModel) {lg mlg sqr rint : Float64Val → Float64Val}
    (hlg : LogSpec lg) (hmlg : LogSpec mlg) (hsqr : SquareSpec sqr) (hrint : RintSpec rint)
    {ex : Fin 4 → Float64Val} (exf : ∀ i, (ex i).IsFin)
    (size : |(ex 0).val| + |(ex 1).val| + |(ex 2).val| + 2 * |(ex 3).val| ≤ 20)
    (whole : ∃ k : ℤ, 2 * (ex 3).val = k)
    {L0 rc : Float64Val} (Lf : L0.IsFin) (rf : rc.IsFin) (L10 : 10 ≤ L0.val) (L100 : L0.val ≤ 100)
    (r10 : 10 ≤ rc.val) (r200 : rc.val ≤ 200)
    {t x : Fin 2 → Float64Val} (tf : ∀ i, (t i).IsFin) (xf : ∀ i, (x i).IsFin)
    {ta tb xa xb : ℝ} (te0 : |(t 0).val - ta| ≤ 9 * u) (te1 : |(t 1).val - tb| ≤ 9 * u)
    (xe0 : |(x 0).val - xa| ≤ 9 * u) (xe1 : |(x 1).val - xb| ≤ 9 * u)
    (ta45 : (2 : ℝ) ^ (-45 : ℤ) ≤ ta) (tab : ta ≤ tb) (tb45 : (2 : ℝ) ^ (-45 : ℤ) ≤ 1 - tb)
    (xa0 : 0 ≤ xa) (xab : xa ≤ xb) (xb1 : xb ≤ 1) (xb2 : 12 / 10 ^ 9 ≤ 1 - xb ^ 2) :
    ∀ T ∈ Set.Icc ta tb, ∀ X ∈ Set.Icc xa xb, ∀ k : Fin 7,
      let o := finite_log2_bounds M lg mlg sqr rint ex t x L0 rc
      (o k).1.IsFin ∧ (o k).2.IsFin ∧
      (o k).1.val - 6 / 5 ≤ Real.logb 2 (quantity (fun i => (ex i).val) L0.val rc.val T X k) ∧
      Real.logb 2 (quantity (fun i => (ex i).val) L0.val rc.val T X k) ≤ (o k).2.val + 6 / 5 := by
  intro T hT X hX k
  have u0 := u_nonneg
  have e45 : (2 : ℝ) ^ (-45 : ℤ) = 256 * u := by rw [ue]; norm_num
  rw [e45] at ta45 tb45
  have sc : Scales L0.val rc.val := ⟨L10, L100, r10, r200⟩
  obtain ⟨l2f, l2e⟩ := square_near M Lf (show 0 ≤ L0.val by linarith only [L10]) (show L0.val ≤ 200 by linarith only [L100])
  obtain ⟨r2f, r2e⟩ := square_near M rf (show 0 ≤ rc.val by linarith only [r10]) (show rc.val ≤ 200 by linarith only [r200])
  set L := L0.val with hL
  set r := rc.val with hr
  -- the two end points of the cell in t
  set τ : Fin 2 → ℝ := ![ta, tb] with hτ
  have te : ∀ i, |(t i).val - τ i| ≤ 9 * u := Fin.forall_fin_two.2 ⟨te0, te1⟩
  have t_lo : ∀ i, 256 * u ≤ τ i := Fin.forall_fin_two.2 ⟨ta45, le_trans ta45 tab⟩
  have t_hi : ∀ i, 256 * u ≤ 1 - τ i := Fin.forall_fin_two.2 ⟨show 256 * u ≤ 1 - ta by linarith only [tab, tb45], tb45⟩
  have t1' : ∀ i, τ i ≤ 1 := fun i => by linarith only [t_hi i, u0]
  have t0' : ∀ i, 0 ≤ τ i := fun i => by linarith only [t_lo i, u0]
  have sn := fun i => one_minus M (tf i) (te i) (t_lo i) (t_hi i)
  have lt := fun i => lg_both hlg (tf i) (z := τ i) (low45 (t_lo i)) (high45 (le_trans (t1' i) (by norm_num)))
    (le_trans (te i) (by linarith only [t_lo i, u0]))
  -- where `1 - τ` is small, `t` is at least `1/2` and the subtraction `1 - t` is exact
  have near : ∀ i, |(M.sub_rn float64One (t i)).val - (1 - τ i)| ≤ (1 - τ i) / 28 := by
    intro i
    have h := t_hi i
    rcases le_or_gt (1 / 1000 : ℝ) (1 - τ i) with big | small
    · refine le_trans (sn i).2 ?_
      have h1 : u * (1 - τ i) ≤ (1 / 1000) * (1 - τ i) :=
        mul_le_mul_of_nonneg_right (by rw [ue]; norm_num) (by linarith only [big])
      have h2 : 10 * u ≤ 1 / 100000 := by rw [ue]; norm_num
      linarith only [h1, h2, big]
    · have a := abs_le.1 (te i)
      have h9 : 9 * u ≤ 1 / 100000 := by rw [ue]; norm_num
      have ex1 : IsFloat64Unbounded (1 - (t i).val) :=
        one_sub_exact (isFloat64Unbounded_val (tf i)) (by linarith only [a.1, small, h9])
          (by linarith only [a.2, h, h9, ue])
      rw [sub_rn_val M (sn i).1, val_float64One, rn_of_unbounded M ex1,
        show 1 - (t i).val - (1 - τ i) = -((t i).val - τ i) by ring, abs_neg]
      exact le_trans (te i) (by linarith only [h, u0])
  have ls := fun i => lg_both hlg (sn i).1 (z := 1 - τ i) (low45 (t_hi i))
    (high45 (le_trans (show 1 - τ i ≤ 1 by linarith only [t0' i]) (by norm_num))) (near i)
  have Dlow := sc.Dlow
  -- the point of the cell
  have T0 : 256 * u ≤ T := le_trans ta45 hT.1
  have T1 : 256 * u ≤ 1 - T := le_trans tb45 (by linarith only [hT.2])
  have Tpos : 0 < T := lt_of_lt_of_le (by rw [ue]; norm_num) T0
  have Spos : 0 < 1 - T := lt_of_lt_of_le (by rw [ue]; norm_num) T1
  have Dpos : ∀ z, 0 < Den L r z := fun z => lt_of_lt_of_le (by norm_num) (Dlow z)
  have mono : ∀ a b : ℝ, 0 < a → a ≤ b → Real.logb 2 a ≤ Real.logb 2 b :=
    fun a b h h' => Real.logb_le_logb_of_le one_lt_two h h'
  set E : ℝ := 55 / 1000 with hE
  have b60 : ∀ i, |(ex i).val| ≤ 20 := by
    intro i
    have a0 := abs_nonneg (ex 0).val
    have a1 := abs_nonneg (ex 1).val
    have a2 := abs_nonneg (ex 2).val
    have a3 := abs_nonneg (ex 3).val
    have h4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases h4 with rfl | rfl | rfl | rfl <;> linarith only [size, a0, a1, a2, a3]
  -- the three terms in t
  have A0 := term M (exf 0) (lt 0).1 (lt 1).1 (G := Real.logb 2 T) (E := E) (b60 0) (lt 0).2.2.2
    (lt 1).2.2.2
    (Or.inl (le_trans (lt 0).2.1 (mono _ _ (lt_of_lt_of_le (by rw [ue]; norm_num) (t_lo 0)) hT.1)))
    (Or.inr (le_trans (mono _ _ Tpos hT.2) (lt 1).2.2.1))
  have A1 := term M (exf 1) (ls 0).1 (ls 1).1 (G := Real.logb 2 (1 - T)) (E := E) (b60 1) (ls 0).2.2.2
    (ls 1).2.2.2
    (Or.inr (le_trans (ls 1).2.1 (mono _ _ (lt_of_lt_of_le (by rw [ue]; norm_num) (t_hi 1))
      (show 1 - tb ≤ 1 - T by linarith only [hT.2]))))
    (Or.inl (le_trans (mono _ _ Spos (show 1 - T ≤ 1 - ta by linarith only [hT.1])) (ls 0).2.2.1))
  obtain ⟨minf1, maxf1, min60, max60, low, high⟩ :=
    D_bounds M hlg hmlg hsqr Lf rf sc tf te0 te1 ta45 tab tb45 hT
  have n2 : (ex 2).neg.IsFin := isFin_neg_iff.2 (exf 2)
  have A2 := term M n2 minf1 maxf1 (G := Real.logb 2 (Den L r T)) (E := E)
    (by rw [val_neg, abs_neg]; exact b60 2) min60 max60 (Or.inl low) (Or.inr high)
  rw [val_neg, abs_neg] at A2
  -- the term in x
  have pq : (M.mul_rn float64Two (ex 3)).IsFin ∧ (M.mul_rn float64Two (ex 3)).val = 2 * (ex 3).val := by
    have a : |float64Two.val * (ex 3).val| ≤ 40 := by
      rw [val_float64Two, abs_mul, abs_two]; linarith only [b60 3]
    obtain ⟨f, v⟩ := mul_fin M isFin_float64Two (exf 3) (le_trans a (by norm_num))
    refine ⟨f, ?_⟩
    obtain ⟨j, hj⟩ := whole
    have jb : |j| ≤ 2 ^ 53 - 1 := by
      have h : |(j : ℝ)| ≤ 40 := by
        rw [← hj, abs_mul, abs_two]; linarith only [b60 3]
      have h' : |j| ≤ 40 := by exact_mod_cast h
      exact le_trans h' (by norm_num)
    rw [v, val_float64Two, hj]
    exact rn_of_isFloat64 M (isFloat64_int jb)
  have p3e : rint (M.mul_rn float64Two (ex 3)) = M.mul_rn float64Two (ex 3) := by
    obtain ⟨j, hj⟩ := whole
    refine hrint _ pq.1 ⟨j, by rw [pq.2, hj]⟩ ?_
    rw [pq.2, abs_mul, abs_two]; linarith only [b60 3]
  set p3 := M.mul_rn float64Two (ex 3) with hp3
  set ξ : Fin 2 → ℝ := ![xa, xb] with hξ
  have xe : ∀ i, |(x i).val - ξ i| ≤ 9 * u := Fin.forall_fin_two.2 ⟨xe0, xe1⟩
  have x_0 : ∀ i, 0 ≤ ξ i := Fin.forall_fin_two.2 ⟨xa0, le_trans xa0 xab⟩
  have x_b : ∀ i, ξ i ≤ xb := Fin.forall_fin_two.2 ⟨xab, le_rfl⟩
  have zlow : ∀ i, 12 / 10 ^ 9 ≤ 1 - ξ i ^ 2 := fun i => by
    have := pow_le_pow_left₀ (x_0 i) (x_b i) 2
    linarith
  have lq : ∀ i, (lg (M.sub_rn float64One (M.mul_rn (x i) (x i)))).IsFin ∧
      (lg (M.sub_rn float64One (M.mul_rn (x i) (x i)))).val - E ≤ Real.logb 2 (1 - ξ i ^ 2) ∧
      Real.logb 2 (1 - ξ i ^ 2) ≤ (lg (M.sub_rn float64One (M.mul_rn (x i) (x i)))).val + E ∧
      |(lg (M.sub_rn float64One (M.mul_rn (x i) (x i)))).val| ≤ 60 := by
    intro i
    obtain ⟨f, close⟩ := x_near M (xf i) (xe i) (x_0 i) (le_trans (x_b i) xb1) (zlow i)
    exact lg_both hlg f (low45 (le_trans (by rw [ue]; norm_num : 256 * u ≤ 12 / 10 ^ 9) (zlow i)))
      (high45 (le_trans (show 1 - ξ i ^ 2 ≤ 1 by linarith [sq_nonneg (ξ i)]) (by norm_num))) close
  have p3b : |p3.val| ≤ 40 := by rw [pq.2, abs_mul, abs_two]; linarith only [b60 3]
  have xfa := fun i => half_term M pq.1 (lq i).1 p3b (lq i).2.2.2
  have Xa : 0 ≤ X := le_trans xa0 hX.1
  have z1pos : 0 < 1 - xb ^ 2 := lt_of_lt_of_le (by norm_num) xb2
  have zX : 1 - xb ^ 2 ≤ 1 - X ^ 2 := by
    have := pow_le_pow_left₀ Xa hX.2 2
    linarith
  have Xpos : 0 < 1 - X ^ 2 := lt_of_lt_of_le z1pos zX
  have zXa : 1 - X ^ 2 ≤ 1 - xa ^ 2 := by
    have := pow_le_pow_left₀ xa0 hX.1 2
    linarith
  have A3 := range2 (xfa 0).1 (xfa 1).1 (p := p3.val)
    (v0 := (lg (M.sub_rn float64One (M.mul_rn (x 0) (x 0)))).val / 2)
    (v1 := (lg (M.sub_rn float64One (M.mul_rn (x 1) (x 1)))).val / 2)
    (G := Real.logb 2 (1 - X ^ 2) / 2) (E := E / 2) (ε := 1 / 10 ^ 11) (B := 1300) (xfa 0).2.1 (xfa 1).2.1
    (Or.inr (by
      have h : (lg (M.sub_rn float64One (M.mul_rn (x 1) (x 1)))).val - E ≤ Real.logb 2 (1 - X ^ 2) :=
        le_trans (lq 1).2.1 (mono _ _ z1pos zX)
      have h' := div_le_div_of_nonneg_right h (zero_le_two : (0 : ℝ) ≤ 2)
      rw [sub_div] at h'
      exact h'))
    (Or.inl (by
      have h : Real.logb 2 (1 - X ^ 2) ≤ (lg (M.sub_rn float64One (M.mul_rn (x 0) (x 0)))).val + E :=
        le_trans (mono _ _ Xpos zXa) (lq 0).2.2.1
      have h' := div_le_div_of_nonneg_right h (zero_le_two : (0 : ℝ) ≤ 2)
      rw [add_div] at h'
      exact h'))
    (xfa 0).2.2 (xfa 1).2.2
  have g3 : p3.val * (Real.logb 2 (1 - X ^ 2) / 2) = (ex 3).val * Real.logb 2 (1 - X ^ 2) := by
    rw [pq.2]; ring
  have e3 : |p3.val| * (E / 2) = |(ex 3).val| * E := by
    rw [pq.2, abs_mul, abs_two]; ring
  rw [g3, e3] at A3
  -- sums
  have P := Around.add M A0 A1 (by norm_num)
  have Q := Around.add M P A2 (by norm_num)
  have R := Around.add M Q A3 (by norm_num)
  have budget : (|(ex 0).val| + |(ex 1).val| + |(ex 2).val| + |(ex 3).val|) * E ≤ 11 / 10 := by
    have a3 := abs_nonneg (ex 3).val
    have := mul_le_mul_of_nonneg_right
      (show |(ex 0).val| + |(ex 1).val| + |(ex 2).val| + |(ex 3).val| ≤ 20 by linarith)
      (show 0 ≤ E by norm_num [E])
    exact le_trans this (by norm_num [E])
  have nn : ∀ i, 0 ≤ |(ex i).val| * E := fun i => mul_nonneg (abs_nonneg _) (by norm_num [E])
  have small : (1 : ℝ) / 10 ^ 11 ≤ 1 / 1000 := by norm_num
  -- the outputs and the quantities
  intro o
  have o0 : o 0 = (npmin (M.mul_rn (ex 0) (lg (t 0))) (M.mul_rn (ex 0) (lg (t 1))),
      npmax (M.mul_rn (ex 0) (lg (t 0))) (M.mul_rn (ex 0) (lg (t 1)))) := rfl
  have o1 : o 1 = (npmin (M.mul_rn (ex 1) (lg (M.sub_rn float64One (t 0))))
        (M.mul_rn (ex 1) (lg (M.sub_rn float64One (t 1)))),
      npmax (M.mul_rn (ex 1) (lg (M.sub_rn float64One (t 0))))
        (M.mul_rn (ex 1) (lg (M.sub_rn float64One (t 1))))) := rfl
  have o2 : o 2 = (npmin (M.mul_rn (ex 2).neg (ld_lo M lg mlg sqr t L0 rc))
        (M.mul_rn (ex 2).neg (ld_hi M lg mlg sqr t L0 rc)),
      npmax (M.mul_rn (ex 2).neg (ld_lo M lg mlg sqr t L0 rc))
        (M.mul_rn (ex 2).neg (ld_hi M lg mlg sqr t L0 rc))) := rfl
  have o3 : o 3 = (M.add_rn (o 0).1 (o 1).1, M.add_rn (o 0).2 (o 1).2) := rfl
  have o4 : o 4 = (M.add_rn (o 3).1 (o 2).1, M.add_rn (o 3).2 (o 2).2) := rfl
  have o5 : o 5 = (npmin
        (M.div_rn (M.mul_rn p3 (lg (M.sub_rn float64One (M.mul_rn (x 0) (x 0))))) float64Two)
        (M.div_rn (M.mul_rn p3 (lg (M.sub_rn float64One (M.mul_rn (x 1) (x 1))))) float64Two),
      npmax
        (M.div_rn (M.mul_rn p3 (lg (M.sub_rn float64One (M.mul_rn (x 0) (x 0))))) float64Two)
        (M.div_rn (M.mul_rn p3 (lg (M.sub_rn float64One (M.mul_rn (x 1) (x 1))))) float64Two)) := by
    rw [← p3e]; rfl
  have o6 : o 6 = (M.add_rn (o 4).1 (o 5).1, M.add_rn (o 4).2 (o 5).2) := rfl
  have B0 : Around (o 0).1 (o 0).2 ((ex 0).val * Real.logb 2 T) (|(ex 0).val| * E + 1 / 10 ^ 11) 1300 := by
    rw [o0]; exact A0
  have B1 : Around (o 1).1 (o 1).2 ((ex 1).val * Real.logb 2 (1 - T)) (|(ex 1).val| * E + 1 / 10 ^ 11)
      1300 := by rw [o1]; exact A1
  have B2 : Around (o 2).1 (o 2).2 (-(ex 2).val * Real.logb 2 (Den L r T))
      (|(ex 2).val| * E + 1 / 10 ^ 11) 1300 := by rw [o2]; exact A2
  have B5 : Around (o 5).1 (o 5).2 ((ex 3).val * Real.logb 2 (1 - X ^ 2)) (|(ex 3).val| * E + 1 / 10 ^ 11)
      1300 := by rw [o5]; exact A3
  have C3 := Around.add M B0 B1 (by norm_num)
  rw [show M.add_rn (o 0).1 (o 1).1 = (o 3).1 from rfl, show M.add_rn (o 0).2 (o 1).2 = (o 3).2 from rfl] at C3
  have C4 := Around.add M C3 B2 (by norm_num)
  rw [show M.add_rn (o 3).1 (o 2).1 = (o 4).1 from rfl, show M.add_rn (o 3).2 (o 2).2 = (o 4).2 from rfl] at C4
  have C6 := Around.add M C4 B5 (by norm_num)
  rw [show M.add_rn (o 4).1 (o 5).1 = (o 6).1 from rfl, show M.add_rn (o 4).2 (o 5).2 = (o 6).2 from rfl] at C6
  have lp : ∀ (z p : ℝ), 0 < z → Real.logb 2 (z ^ p) = p * Real.logb 2 z :=
    fun z p h => Real.logb_rpow_eq_mul_logb_of_pos h
  have Tp : ∀ p : ℝ, 0 < T ^ p := fun p => Real.rpow_pos_of_pos Tpos p
  have Sp : ∀ p : ℝ, 0 < (1 - T) ^ p := fun p => Real.rpow_pos_of_pos Spos p
  have Dp : ∀ p : ℝ, 0 < Den L r T ^ p := fun p => Real.rpow_pos_of_pos (Dpos T) p
  have Xp : ∀ p : ℝ, 0 < (1 - X ^ 2) ^ p := fun p => Real.rpow_pos_of_pos Xpos p
  have n0 := nn 0
  have n1 := nn 1
  have n2' := nn 2
  have n3 := nn 3
  have budget' : |(ex 0).val| * E + |(ex 1).val| * E + |(ex 2).val| * E + |(ex 3).val| * E ≤ 11 / 10 := by
    rw [← add_mul, ← add_mul, ← add_mul]; exact budget
  -- the margins of the seven outputs are below `6/5`
  have margins : ∀ a b c d : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → a + b + c + d ≤ 11 / 10 →
      a + 1 / 10 ^ 11 ≤ 6 / 5 ∧ b + 1 / 10 ^ 11 ≤ 6 / 5 ∧ c + 1 / 10 ^ 11 ≤ 6 / 5 ∧
      a + 1 / 10 ^ 11 + (b + 1 / 10 ^ 11) + 1 / 10 ^ 11 ≤ 6 / 5 ∧
      a + 1 / 10 ^ 11 + (b + 1 / 10 ^ 11) + 1 / 10 ^ 11 + (c + 1 / 10 ^ 11) + 1 / 10 ^ 11 ≤ 6 / 5 ∧
      d + 1 / 10 ^ 11 ≤ 6 / 5 ∧
      a + 1 / 10 ^ 11 + (b + 1 / 10 ^ 11) + 1 / 10 ^ 11 + (c + 1 / 10 ^ 11) + 1 / 10 ^ 11 + (d + 1 / 10 ^ 11)
        + 1 / 10 ^ 11 ≤ 6 / 5 := by
    intro a b c d ha hb hc hd h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith only [ha, hb, hc, hd, h]
  obtain ⟨m0, m1, m2, m3, m4, m5, m6⟩ := margins _ _ _ _ n0 n1 n2' n3 budget'
  fin_cases k
  · have h := B0.out m0
    rw [← lp T _ Tpos] at h
    exact h
  · have h := B1.out m1
    rw [← lp (1 - T) _ Spos] at h
    exact h
  · have h := B2.out m2
    rw [← lp _ _ (Dpos T)] at h
    exact h
  · have h := C3.out m3
    rw [← lp T _ Tpos, ← lp (1 - T) _ Spos, ← Real.logb_mul (Tp _).ne' (Sp _).ne'] at h
    exact h
  · have h := C4.out m4
    rw [← lp T _ Tpos, ← lp (1 - T) _ Spos, ← lp _ _ (Dpos T), ← Real.logb_mul (Tp _).ne' (Sp _).ne',
      ← Real.logb_mul (mul_pos (Tp _) (Sp _)).ne' (Dp _).ne'] at h
    exact h
  · have h := B5.out m5
    rw [← lp _ _ Xpos] at h
    exact h
  · have h := C6.out m6
    rw [← lp T _ Tpos, ← lp (1 - T) _ Spos, ← lp _ _ (Dpos T), ← lp _ _ Xpos,
      ← Real.logb_mul (Tp _).ne' (Sp _).ne', ← Real.logb_mul (mul_pos (Tp _) (Sp _)).ne' (Dp _).ne',
      ← Real.logb_mul (mul_pos (mul_pos (Tp _) (Sp _)) (Dp _)).ne' (Xp _).ne'] at h
    exact h

/-! ## `finite_tau_faults` (lines 1604-1628) -/

/-- The test of one number, lines 1610 and 1617: finite, at least `2^-1022` (`FINITE_NORMAL`) and below `2^1024`. -/
def Normal (d : Float64Val) : Prop :=
  d.IsFin ∧ (2 : ℝ) ^ (-1022 : ℤ) ≤ d.val ∧ d.val < (2 : ℝ) ^ (1024 : ℤ)

/-- The raised weight `RN(d (1 + 2^-22))`, the product of `defect/projected_stage.py:43` (the function `_cells`
there, written out here). -/
noncomputable def raised_weight (M : ArithModel) (f : Float64Val) : Float64Val :=
  M.mul_rn f (lit M (1 + 2 ^ (-22 : ℤ)))

/-- `finite_tau_faults`, lines 1604-1628. `rows` are the doubles of the table `tau_rows_projected`, `factors` the
doubles `taufac` of the cells. `w` is `raised_weight`. The outputs:
the faults, the number of tested entries, and whether both lists of passed numbers are not empty. -/
noncomputable def finite_tau_faults (M : ArithModel) (rows factors : List Float64Val) : List String × ℕ × Bool :=
  let w := raised_weight M
  let doubles := (rows.filter fun d => decide (Normal d)).map Float64Val.val
  let raised := (factors.filter fun f => decide (Normal f ∧ Normal (w f))).map fun f => (w f).val
  let faults :=
    rows.filterMap (fun d => if Normal d then none else some "tau_rows_projected") ++
    factors.filterMap (fun f =>
      if ¬ Normal f then some "taufac" else if ¬ Normal (w f) then some "raised taufac" else none) ++
    (if doubles ≠ [] ∧ raised ≠ [] then
      (if ¬ (2 : ℝ) ^ (-1022 : ℤ) ≤ least doubles * least raised then ["least product"] else []) ++
      (if ¬ 2 * greatest doubles * greatest raised < (2 : ℝ) ^ (1024 : ℤ) then ["largest product"] else [])
    else [])
  (faults, rows.length + 2 * factors.length, decide (doubles ≠ [] ∧ raised ≠ []))

private lemma nil_of {c : Prop} [Decidable c] {s : String} (h : (if c then [s] else []) = []) : ¬ c := by
  intro hc
  rw [if_pos hc] at h
  exact List.cons_ne_nil _ _ h

/-- **`finite_tau_faults`** (page). If there is no fault and the last output is true: all `T`, `f`, `w` are finite and
at least `2^-1022`; for every row and cell `T w` is at least `2^-1022`, `2 T w < 2^1024`, so `T w < 2^1023`, and the
rounded product is finite, at most `2^1023`, with relative error at most `u`. Not stated: the page's remark that the
later products by 0, 1 or 2 in `defect/projected.py` are exact. -/
theorem finite_tau_faults.contract (M : ArithModel) (rows factors : List Float64Val) (n : ℕ)
    (out : finite_tau_faults M rows factors = ([], n, true)) :
    let w := raised_weight M
    n = rows.length + 2 * factors.length ∧ rows ≠ [] ∧ factors ≠ [] ∧
    (∀ T ∈ rows, Normal T) ∧ (∀ f ∈ factors, Normal f ∧ Normal (w f)) ∧
    ∀ T ∈ rows, ∀ f ∈ factors,
      (2 : ℝ) ^ (-1022 : ℤ) ≤ T.val * (w f).val ∧ 2 * (T.val * (w f).val) < (2 : ℝ) ^ (1024 : ℤ) ∧
      T.val * (w f).val < (2 : ℝ) ^ (1023 : ℤ) ∧ (M.mul_rn T (w f)).IsFin ∧
      (M.mul_rn T (w f)).val ≤ (2 : ℝ) ^ (1023 : ℤ) ∧
      |(M.mul_rn T (w f)).val - T.val * (w f).val| ≤ u * (T.val * (w f).val) := by
  intro w
  unfold finite_tau_faults at out
  simp only [Prod.mk.injEq, List.append_eq_nil_iff] at out
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, count, ne⟩ := out
  have ne' := of_decide_eq_true ne
  rw [if_pos ne'] at h3
  rw [List.append_eq_nil_iff] at h3
  have least_ok := not_not.1 (nil_of h3.1)
  have great_ok := not_not.1 (nil_of h3.2)
  have rN : ∀ T ∈ rows, Normal T := by
    intro T hT
    have := List.filterMap_eq_nil_iff.1 h1 T hT
    by_contra c
    rw [if_neg c] at this
    exact Option.some_ne_none _ this
  have fN : ∀ f ∈ factors, Normal f ∧ Normal (w f) := by
    intro f hf
    have h := List.filterMap_eq_nil_iff.1 h2 f hf
    split_ifs at h with a b
    exact ⟨a, b⟩
  refine ⟨count.symm, fun c => ne'.1 (by simp [c]), fun c => ne'.2 (by simp [c]), rN, fN, fun T hT f hf => ?_⟩
  set doubles := (rows.filter fun d => decide (Normal d)).map Float64Val.val with hd
  set raised := (factors.filter fun f => decide (Normal f ∧ Normal (w f))).map fun f => (w f).val with hr
  have mT : T.val ∈ doubles := List.mem_map.2 ⟨T, List.mem_filter.2 ⟨hT, decide_eq_true (rN T hT)⟩, rfl⟩
  have mw : (w f).val ∈ raised := List.mem_map.2 ⟨f, List.mem_filter.2 ⟨hf, decide_eq_true (fN f hf)⟩, rfl⟩
  have pos : ∀ x : Float64Val, Normal x → 0 ≤ x.val := fun x h => le_trans (by positivity) h.2.1
  have d0 : 0 ≤ least doubles := le_least _ ne'.1 fun a ha => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    exact pos x (of_decide_eq_true (List.mem_filter.1 hx).2)
  have w0 : 0 ≤ least raised := le_least _ ne'.2 fun a ha => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    exact pos _ (of_decide_eq_true (List.mem_filter.1 hx).2).2
  have T0 := pos T (rN T hT)
  have W0 := pos _ (fN f hf).2
  have low : (2 : ℝ) ^ (-1022 : ℤ) ≤ T.val * (w f).val :=
    le_trans least_ok (mul_le_mul (least_le _ _ mT) (least_le _ _ mw) w0 T0)
  have high : 2 * (T.val * (w f).val) < (2 : ℝ) ^ (1024 : ℤ) := by
    refine lt_of_le_of_lt ?_ great_ok
    have h := mul_le_mul (le_greatest _ _ mT) (le_greatest _ _ mw) W0
      (le_trans T0 (le_greatest _ _ mT))
    linarith
  have half : T.val * (w f).val < (2 : ℝ) ^ (1023 : ℤ) := by
    have e : (2 : ℝ) ^ (1024 : ℤ) = 2 * 2 ^ (1023 : ℤ) := by
      rw [show (1024 : ℤ) = 1 + 1023 by norm_num, zpow_add₀ (two_ne_zero' ℝ), zpow_one]
    rw [e] at high
    exact lt_of_mul_lt_mul_left high zero_le_two
  have dbl : IsFloat64Unbounded ((2 : ℝ) ^ (1023 : ℤ)) := isFloat64Unbounded_zpow (by norm_num)
  have top := rn_le_of_le M dbl half.le
  have p0 : 0 ≤ T.val * (w f).val := mul_nonneg T0 W0
  have finite : (M.mul_rn T (w f)).IsFin := by
    rw [mul_rn_finite M (rN T hT).1 (fN f hf).2.1, roundRNVal_isFin_iff M,
      abs_of_nonneg (rn_nonneg M p0)]
    exact le_trans top (two_zpow_le_omegaMax le_rfl)
  have value := mul_rn_val M finite
  exact ⟨low, high, half, finite, by rw [value]; exact top,
    by rw [value]; exact rn_rel_err_pos M low⟩

/-- The assumption can be met: one row weight 1 and one factor 1. -/
example (M : ArithModel) : finite_tau_faults M [float64One] [float64One] = ([], 3, true) := by
  have one : float64One.val = 1 := val_float64One
  have low1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 :=
    le_trans (zpow_le_zpow_right₀ one_le_two (show (-1022 : ℤ) ≤ 0 by norm_num)) (by norm_num)
  have big : (4 : ℝ) < 2 ^ (1024 : ℤ) := by
    refine lt_of_lt_of_le (show (4 : ℝ) < 2 ^ (3 : ℤ) by norm_num) (zpow_le_zpow_right₀ one_le_two (by norm_num))
  set c : ℝ := 1 + 2 ^ (-22 : ℤ) with hc
  have c1 : 1 ≤ c := le_add_of_nonneg_right (by positivity)
  have c2 : c ≤ 2 := by rw [hc]; norm_num
  have exact_c : M.rn c = c := by
    have e : c = (((2 ^ 22 + 1 : ℤ)) : ℝ) * (2 : ℝ) ^ (-22 : ℤ) := by rw [hc]; norm_num
    rw [e]
    exact rn_of_unbounded M (isFloat64Unbounded_dyadic (by norm_num) (by norm_num))
  have top : |c| ≤ omegaMax := by
    rw [abs_of_nonneg (by linarith)]; exact c2.trans two_le_omegaMax
  obtain ⟨cf, cv⟩ := lit_val M top
  rw [exact_c] at cv
  set w := raised_weight M float64One with hw
  obtain ⟨wf, wv⟩ : w.IsFin ∧ w.val = c := by
    have e : w = roundRNVal M.rn M.rn_mem (float64One.val * (lit M c).val) := by
      rw [hw]; exact mul_rn_finite M isFin_float64One cf
    have f : (roundRNVal M.rn M.rn_mem (float64One.val * (lit M c).val)).IsFin := by
      rw [roundRNVal_isFin_iff M, one, one_mul, cv, exact_c]; exact top
    rw [e]
    exact ⟨f, by rw [roundRNVal_val M f, one, one_mul, cv, exact_c]⟩
  have N1 : Normal float64One :=
    ⟨isFin_float64One, by rw [one]; exact low1, by rw [one]; exact lt_trans (by norm_num) big⟩
  have Nw : Normal w := ⟨wf, by rw [wv]; exact low1.trans c1, by rw [wv]; exact lt_of_le_of_lt (c2.trans (by norm_num)) big⟩
  have r1 : [float64One].filter (fun d => decide (Normal d)) = [float64One] := by
    simp [N1]
  have r2 : [float64One].filter (fun f => decide (Normal f ∧ Normal (raised_weight M f))) = [float64One] := by
    simp [N1, ← hw, Nw]
  have p1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 * w.val := by
    rw [one_mul]
    exact Nw.2.1
  have p2 : 2 * 1 * w.val < (2 : ℝ) ^ (1024 : ℤ) := by
    rw [wv]; exact lt_of_le_of_lt (show 2 * 1 * c ≤ 4 by linarith only [c2]) big
  unfold finite_tau_faults
  simp only [r1, r2, List.map_cons, List.map_nil, ← hw, one, least, greatest]
  simp [N1, Nw, ← hw, p1, p2]
  exact ⟨by simpa using p1, by simpa using p2⟩

/-! ## `holds_piece_verdict` (lines 433-481)

The definition and the proof are in the helper `data_conditions_holds.lean`. -/

/-- **`holds_piece_verdict`** (page). If the value is true: there is a piece in a ring, no special entry, and every piece
has a kind that is not 2 and `a >= 0`. For every piece that is `Made`, with `D0` the exact distance of `(r2, z2)` from
0: constants, held values and `D` are finite, and an arc has `c > a`, `c > b`; `|side value| <= 2 (1 + 10u) D0` on
`[a, b]`; an arc has `c <= 2.05 (1 + 4u) D0` and value `>= 0.4899 c` on `[a, b]`; in a ring `b`, the arc radii and the
held values are at most `(1 + 10^-9) R`, and the held values are `>= 0`. -/
theorem holds_piece_verdict.contract (M : ArithModel) (found : List (Option Piece))
    (out : true ∈ holds_piece_verdict M found) :
    found ≠ [] ∧ (∃ p, some p ∈ found ∧ p.outer.isSome) ∧ none ∉ found ∧
    ∀ p, some p ∈ found → p.kind ≠ float64Two ∧ float64Zero.le p.a ∧ ∀ D0, Made M p D0 →
      (∀ i, (p.side i).2.IsFin ∧ (∀ e, (p.w i e).IsFin) ∧ p.D.IsFin ∧
        ((p.side i).1 ≠ 0 → p.a.IsFin ∧ p.b.IsFin) ∧
        ((p.side i).1 = 2 → p.a.val < (p.side i).2.val ∧ p.b.val < (p.side i).2.val)) ∧
      (∀ i v, (p.side i).1 = 0 ∨ (p.a.val ≤ v ∧ v ≤ p.b.val) →
        |sideValue (p.side i).1 (p.side i).2.val v| ≤ 2 * (1 + 10 * u) * D0) ∧
      (∀ i, (p.side i).1 = 2 → (p.side i).2.val ≤ 205 / 100 * (1 + 4 * u) * D0 ∧
        ∀ v, p.a.val ≤ v → v ≤ p.b.val →
          4899 / 10000 * (p.side i).2.val ≤ Real.sqrt ((p.side i).2.val ^ 2 - v ^ 2)) ∧
      (∀ o, p.outer = some o → o.IsFin ∧ 0 < o.val ∧ p.b.IsFin ∧ p.b.val ≤ o.val * HOLDS_OUTER ∧
        ∀ i, ((p.side i).1 = 2 → (p.side i).2.val ≤ o.val * HOLDS_OUTER) ∧
          ∀ e, 0 ≤ (p.w i e).val ∧ (p.w i e).val ≤ o.val * HOLDS_OUTER) :=
  holds_piece_verdict.core M found out

/-- A result exists wherever Python does not stop. -/
theorem holds_piece_verdict.exists_result (M : ArithModel) (found : List (Option Piece))
    (runs : ∀ p, some p ∈ found → Runs p) : ∃ r, r ∈ holds_piece_verdict M found :=
  holds_piece_verdict.exists_core M found runs

/-- The assumptions of the contract can hold together. -/
example (M : ArithModel) : true ∈ holds_piece_verdict M [some onePiece] ∧ Made M onePiece 1 :=
  holds_piece_verdict.example_core M

/-- The rounded exact logarithm of a positive double is within `1/1000` of it. -/
private lemma log_model (M : ArithModel) {y : Float64Val} (yf : y.IsFin) (y0 : 0 < y.val) :
    (lit M (Real.logb 2 y.val)).IsFin ∧ |(lit M (Real.logb 2 y.val)).val - Real.logb 2 y.val| ≤ 1 / 1000 := by
  have u0 := u_nonneg
  have ue : u = 1 / 9007199254740992 := by unfold u; norm_num
  have d := isFloat64_val yf
  obtain ⟨n, hn⟩ := exists_int_mul_etaMin d.1
  have n1 : (1 : ℤ) ≤ n := by
    by_contra c
    have : (n : ℝ) ≤ 0 := by exact_mod_cast (by omega : n ≤ 0)
    have := mul_nonpos_of_nonpos_of_nonneg this etaMin_pos.le
    linarith
  have lo : ((2 : ℝ) ^ (1074 : ℕ))⁻¹ ≤ y.val := by
    have e : ((2 : ℝ) ^ (1074 : ℕ))⁻¹ = etaMin := by
      unfold etaMin
      rw [zpow_neg, show (1074 : ℤ) = ((1074 : ℕ) : ℤ) by norm_num, zpow_natCast]
    rw [e, hn]
    exact le_mul_of_one_le_left etaMin_pos.le (by exact_mod_cast n1)
  have hi : y.val ≤ (2 : ℝ) ^ (1024 : ℕ) := by
    have h := (abs_le.1 d.2).2
    have e : omegaMax ≤ (2 : ℝ) ^ (1024 : ℕ) := by
      unfold omegaMax
      rw [show (1024 : ℤ) = ((1024 : ℕ) : ℤ) by norm_num, zpow_natCast]
      exact sub_le_self _ (zpow_nonneg zero_le_two _)
    exact le_trans h e
  have two : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one one_lt_two
  have l1 : -1074 ≤ Real.logb 2 y.val := by
    have h := Real.logb_le_logb_of_le one_lt_two (inv_pos.2 (pow_pos two_pos _)) lo
    rw [Real.logb_inv, Real.logb_pow, two, mul_one] at h
    exact_mod_cast h
  have l2 : Real.logb 2 y.val ≤ 1024 := by
    have h := Real.logb_le_logb_of_le one_lt_two y0 hi
    rw [Real.logb_pow, two, mul_one] at h
    exact_mod_cast h
  have ab : |Real.logb 2 y.val| ≤ 1100 := abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨f, v⟩ := lit_val M (x := Real.logb 2 y.val) (le_trans ab (le_trans (by norm_num)
    (le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 4 ≤ 100)) ten_pow_100_le_omegaMax)))
  refine ⟨f, ?_⟩
  rw [v]
  refine le_trans (abs_rn_sub_le M _) ?_
  have h1 := mul_le_mul_of_nonneg_left ab u0
  have h2 : etaMin ≤ u := eta_le_u
  rw [ue] at h1 h2 ⊢
  linarith

/-! ## The assumptions of `finite_log2_bounds.contract` can hold together -/

/-- A library logarithm that rounds the exact one meets `LogSpec`. -/
example (M : ArithModel) : LogSpec fun y => lit M (Real.logb 2 y.val) := by
  intro y yf y0
  exact log_model M yf y0

/-- One cell with `t = 1/2`, `x = 0`, all exponents 0, `L0 = rc = 10`, and library functions that round the exact
values. -/
example (M : ArithModel) : ∀ T ∈ Set.Icc (1 / 2 : ℝ) (1 / 2), ∀ X ∈ Set.Icc (0 : ℝ) 0, ∀ k : Fin 7,
    let o := finite_log2_bounds M (fun y => lit M (Real.logb 2 y.val)) (fun y => lit M (Real.logb 2 y.val))
      (fun y => M.mul_rn y y) id (fun _ => float64Zero) (fun _ => lit M (1 / 2)) (fun _ => float64Zero) (lit M 10)
      (lit M 10)
    (o k).1.IsFin ∧ (o k).2.IsFin := by
  have u0 := u_nonneg
  have ue : u = 1 / 9007199254740992 := by unfold u; norm_num
  have big : ∀ z : ℝ, |z| ≤ 100 → |z| ≤ omegaMax := fun z h =>
    le_trans h (le_trans (by norm_num) (le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10)
      (by norm_num : 2 ≤ 100)) ten_pow_100_le_omegaMax))
  have ten : (lit M 10).IsFin ∧ (lit M 10).val = 10 := by
    obtain ⟨f, v⟩ := lit_val M (x := 10) (big _ (by norm_num))
    refine ⟨f, by rw [v]; exact rn_of_isFloat64 M (by
      have h := isFloat64_int (n := 10) (by norm_num)
      simpa using h)⟩
  have half : (lit M (1 / 2)).IsFin ∧ (lit M (1 / 2)).val = 1 / 2 := by
    obtain ⟨f, v⟩ := lit_val M (x := 1 / 2) (big _ (by rw [abs_of_nonneg] <;> norm_num))
    refine ⟨f, by rw [v]; exact rn_of_isFloat64 M (by
      have h : IsFloat64 ((2 : ℝ) ^ (-1 : ℤ)) := isFloat64_zpow (by norm_num) (by norm_num)
      have e : (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 := by norm_num
      rwa [e] at h)⟩
  have sq : SquareSpec fun y => M.mul_rn y y := by
    intro y yf lo hi
    show (M.mul_rn y y).IsFin ∧ |(M.mul_rn y y).val - y.val ^ 2| ≤ 8 * u * y.val ^ 2
    have y2 : (1 : ℝ) / 10 ^ 6 ≤ y.val ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num) lo 2
      refine le_trans (by norm_num) this
    have y3 : y.val ^ 2 ≤ 1 := pow_le_one₀ (le_trans (by norm_num) lo) hi
    have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ y.val ^ 2 := by
      refine le_trans ?_ y2
      exact le_trans (zpow_le_zpow_right₀ one_le_two (show (-1022 : ℤ) ≤ -100 by norm_num)) (by norm_num)
    obtain ⟨f, v⟩ := mul_fin M yf yf (by
      rw [← sq, abs_of_nonneg (sq_nonneg _)]; exact le_trans y3 (by norm_num))
    refine ⟨f, ?_⟩
    rw [v, ← sq]
    refine le_trans (rn_rel_err_pos M normal) ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have lg : LogSpec fun y => lit M (Real.logb 2 y.val) := fun y yf y0 => log_model M yf y0
  have rint : RintSpec id := fun _ _ _ _ => rfl
  have z0 : float64Zero.val = 0 := val_float64Zero
  intro T hT X hX k o
  have h := finite_log2_bounds.contract M lg lg sq rint (ex := fun _ => float64Zero) (fun _ => isFin_float64Zero)
    (by simp [z0]) ⟨0, by simp [z0]⟩ (L0 := lit M 10) (rc := lit M 10) ten.1 ten.1 (by rw [ten.2])
    (by rw [ten.2]; norm_num) (by rw [ten.2]) (by rw [ten.2]; norm_num) (t := fun _ => lit M (1 / 2))
    (x := fun _ => float64Zero) (fun _ => half.1) (fun _ => isFin_float64Zero) (ta := 1 / 2) (tb := 1 / 2) (xa := 0)
    (xb := 0) (by rw [half.2, sub_self, abs_zero]; linarith) (by rw [half.2, sub_self, abs_zero]; linarith)
    (by rw [z0, sub_self, abs_zero]; linarith) (by rw [z0, sub_self, abs_zero]; linarith)
    (le_trans (zpow_le_zpow_right₀ one_le_two (show (-45 : ℤ) ≤ -1 by norm_num)) (by norm_num)) le_rfl
    (le_trans (zpow_le_zpow_right₀ one_le_two (show (-45 : ℤ) ≤ -1 by norm_num)) (by norm_num)) le_rfl le_rfl
    (by norm_num) (by norm_num) T hT X hX k
  exact ⟨h.1, h.2.1⟩

end checks.data_conditions

#print axioms checks.data_conditions.finite_node_ends.contract
#print axioms checks.data_conditions.finite_log2_bounds.contract
#print axioms checks.data_conditions.finite_tau_faults.contract
#print axioms checks.data_conditions.holds_piece_verdict.contract
