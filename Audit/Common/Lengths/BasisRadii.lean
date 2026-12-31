import Audit.orbit.tables
import Audit.orbit.cell_grid

/-!
# The radii of a table of basis functions

Page: `Common/Lengths.md`, section 4, "The tables with their radii". The stored balls are made by `arb_to_ball`
(`orbit/tables.py:66-72`), and `eta` by `CellGrid.table` (`orbit/cell_grid.py:186-193`).
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd1b Common Set Finset
open orbit.cell_grid bounds.arb_tables arith.kernels.balls

namespace Common.Lengths

/-- The stored balls `q` of a table with the exact entries `T`.
* Arb's ball `v` contains the entry and the stored ball is `arb_to_ball v` (`orbit/tables.py:66-72`);
* the pair passes the test of `ball_on_card` (`orbit/cell_grid.py:32-42`);
* **L4** (`Assumptions.md`, section 8; page, section 6): a finite radius is at most `2^-60` (with `1.001` for the
  conversion) of the largest number of the whole table. The `10^-300` covers the `1e-320` of line 72. -/
def StoredTable (M : ArithModel) {α : Type} (T : α → ℝ) (q : α → RealBall) : Prop :=
  ∀ e, (∃ v : Arb, v.Contains (T e) ∧ q e ∈ orbit.tables.arb_to_ball M v) ∧ NormalisedTest M (q e).hi (q e).lo ∧
    ((q e).rad.IsFin → ∃ e', (q e).rad.val ≤ 1001 / 1000 * 2 ^ (-60 : ℤ) * |T e'| + 1 / 10 ^ 300)

/-! ### `eta` -/

private lemma entry_c (M : ArithModel) {h rad c : Float64Val} (hfin : h.IsFin) (rfin : rad.IsFin)
    (r0 : 0 ≤ rad.val)
    (hc : c ∈ Assume.torch.maximum
      (M.sub_rn rad (M.mul_rn (M.mul_rn (table_kappa M) h.abs) (lit M (1 - 2 ^ (-50 : ℤ))))) float64Zero) :
    c.IsFin ∧ 0 ≤ c.val ∧ c.val ≤ rad.val := by
  have κdbl : IsFloat64 ((2 : ℝ) ^ (-104 : ℤ)) := isFloat64_zpow (by norm_num) (by norm_num)
  have κeq : table_kappa M = .finite _ κdbl := roundRNVal_eq_self M κdbl
  have m8dbl : IsFloat64 (1 - (2 : ℝ) ^ (-50 : ℤ)) := RoundingProductsAux.isFloat64_one_sub_pow2_neg50
  have m8eq : lit M (1 - 2 ^ (-50 : ℤ)) = .finite _ m8dbl := roundRNVal_eq_self M m8dbl
  obtain ⟨hv, hhv, he⟩ := exists_finite_of_isFin hfin
  have habs : h.abs = .finite |hv| (isFloat64_abs hhv) := by rw [he]; rfl
  have κh : 0 ≤ (2 : ℝ) ^ (-104 : ℤ) * |hv| := mul_nonneg (by positivity) (abs_nonneg _)
  have κh_le : (2 : ℝ) ^ (-104 : ℤ) * |hv| ≤ omegaMax :=
    le_trans (mul_le_of_le_one_left (abs_nonneg _) (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num))) hhv.2
  have a1 := lit_val M (x := 2 ^ (-104 : ℤ) * |hv|) (by rwa [abs_of_nonneg κh])
  obtain ⟨a, ha, ae⟩ := exists_finite_of_isFin a1.1
  have a0 : 0 ≤ a := by
    have := a1.2; rw [ae] at this; change a = _ at this; rw [this]; exact rn_nonneg M κh
  have am0 : 0 ≤ a * (1 - 2 ^ (-50 : ℤ)) := mul_nonneg a0 (by norm_num)
  have am_le : a * (1 - 2 ^ (-50 : ℤ)) ≤ a := mul_le_of_le_one_right a0 (sub_le_self _ (by positivity))
  have b1 := lit_val M (x := a * (1 - 2 ^ (-50 : ℤ)))
    (by rw [abs_of_nonneg am0]; exact am_le.trans (le_trans (le_abs_self a) ha.2))
  obtain ⟨y, hy, ye⟩ := exists_finite_of_isFin b1.1
  have y0 : 0 ≤ y := by
    have := b1.2; rw [ye] at this; change y = _ at this; rw [this]; exact rn_nonneg M am0
  have s : M.mul_rn (M.mul_rn (table_kappa M) h.abs) (lit M (1 - 2 ^ (-50 : ℤ))) = .finite y hy := by
    rw [κeq, habs, mul_rn_fin, ae, m8eq, mul_rn_fin, ye]
  obtain ⟨rv, hrv, re⟩ := exists_finite_of_isFin rfin
  have rv0 : 0 ≤ rv := by rw [re] at r0; exact r0
  have diff : |rv - y| ≤ omegaMax := by
    have h1 : y ≤ omegaMax := le_trans (le_abs_self y) hy.2
    have h2 : rv ≤ omegaMax := le_trans (le_abs_self rv) hrv.2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have d := lit_val M diff
  obtain ⟨z, hz, ze⟩ := exists_finite_of_isFin d.1
  have zle : z ≤ rv := by
    have := d.2; rw [ze] at this; change z = _ at this; rw [this]
    have e : M.rn rv = rv := by
      have l := lit_val M (x := rv) (by rw [abs_of_nonneg rv0]; exact le_trans (le_abs_self rv) hrv.2)
      have s : lit M rv = .finite rv hrv := roundRNVal_eq_self M hrv
      rw [s] at l; exact l.2.symm
    exact (rn_mono M (sub_le_self rv y0)).trans_eq e
  rw [s, re, sub_rn_fin, ze] at hc
  obtain ⟨⟨k, hk⟩, c2⟩ := hc
  have zz : float64Zero = .finite 0 isFloat64_zero := rfl
  have cases : c = .finite z hz ∨ c = float64Zero := by
    fin_cases k
    · exact Or.inl hk
    · exact Or.inr hk
  have cfin : c.IsFin := by
    rcases cases with e | e <;> rw [e]
    · trivial
    · exact isFin_float64Zero
  have nn : c ≠ .nan := fun e => by rw [e] at cfin; exact cfin
  have ge : float64Zero.le c := (c2.resolve_left nn) 1
  have c0 : 0 ≤ c.val := by
    obtain ⟨cv, hcv, e⟩ := exists_finite_of_isFin cfin
    rw [e, zz] at ge; rw [e]; exact ge
  refine ⟨cfin, c0, ?_⟩
  rcases cases with e | e <;> rw [e, re]
  · exact zle
  · exact rv0

private lemma rad_fin (M : ArithModel) {h rad c z : Float64Val} (rad0 : NonNegOrInf rad) (zfin : z.IsFin)
    (le : c.le z)
    (hc : c ∈ Assume.torch.maximum
      (M.sub_rn rad (M.mul_rn (M.mul_rn (table_kappa M) h.abs) (lit M (1 - 2 ^ (-50 : ℤ))))) float64Zero) :
    rad.IsFin := by
  set Y := M.mul_rn (M.mul_rn (table_kappa M) h.abs) (lit M (1 - 2 ^ (-50 : ℤ))) with hY
  obtain ⟨zv, hzv, ze⟩ := exists_finite_of_isFin zfin
  rw [ze] at le
  have nn : c ≠ .nan := fun e => by rw [e] at le; exact le
  have s : (M.sub_rn rad Y).le c := (hc.2.resolve_left nn) 0
  have bad : M.sub_rn rad Y ≠ .posInf ∧ M.sub_rn rad Y ≠ .nan := by
    refine ⟨fun e => ?_, fun e => ?_⟩
    · rw [e] at s
      rcases c with ⟨cv, hcv⟩ | _ | _ | _
      · exact s
      · exact le
      · exact s
      · exact s
    · rw [e] at s
      rcases c with ⟨cv, hcv⟩ | _ | _ | _ <;> exact s
  rcases rad with ⟨rv, hrv⟩ | _ | _ | _
  · trivial
  · exfalso
    rw [M.sub_rn_eq] at bad
    rcases Y with ⟨yv, hyv⟩ | _ | _ | _
    · exact bad.1 rfl
    · exact bad.2 rfl
    · exact bad.1 rfl
    · exact bad.2 rfl
  · exact (rad0.1 rfl).elim
  · exfalso
    rw [M.sub_rn_eq] at bad
    rcases Y with ⟨yv, hyv⟩ | _ | _ | _ <;> exact bad.2 rfl

/-- A finite `eta` shows that all radii are finite, and it is at most the largest radius, up to rounding. -/
theorem eta_bounds (M : ArithModel) {ι : Type} [Fintype ι] (h rad : ι → Float64Val)
    (rad0 : ∀ i, NonNegOrInf (rad i)) (words : ∀ i, (rad i).IsFin → (h i).IsFin) (R : ℝ)
    (hR : ∀ i, (rad i).IsFin → (rad i).val ≤ R) {eta : Float64Val} (out : eta ∈ band_eta M h rad)
    (fin : eta.IsFin) :
    (∀ i, (rad i).IsFin) ∧ 0 ≤ eta.val ∧ eta.val ≤ (1 + 1 / 10 ^ 6) * R + 1 / 10 ^ 29 := by
  have p8dbl : IsFloat64 (1 + (2 : ℝ) ^ (-50 : ℤ)) := RoundingProductsAux.isFloat64_one_add_pow2_neg50
  have p8eq : lit M (1 + 2 ^ (-50 : ℤ)) = .finite _ p8dbl := roundRNVal_eq_self M p8dbl
  rw [band_eta_def] at out
  obtain ⟨c, hc, z, hz, rfl⟩ := out
  have zfin : z.IsFin := (mul_rn_isFin_args M fin).1
  have zmax : ∀ i, (c i).le z := by
    intro i
    rcases hz.2 with h' | h'
    · rw [h'] at zfin; exact zfin.elim
    · simpa using h' (Fintype.equivFin ι i)
  have rf : ∀ i, (rad i).IsFin := fun i => rad_fin M (rad0 i) zfin (zmax i) (hc i)
  obtain ⟨k, hk⟩ := hz.1
  set i := (Fintype.equivFin ι).symm k with hi
  change z = c i at hk
  have ci := entry_c M (words i (rf i)) (rf i) ((rad0 i).2 (rf i)) (hc i)
  rw [← hk] at ci
  have zR : z.val ≤ R := ci.2.2.trans (hR i (rf i))
  have R0 : 0 ≤ R := ci.2.1.trans zR
  have val := mul_rn_val M fin
  have pv : (lit M (1 + 2 ^ (-50 : ℤ))).val = 1 + 2 ^ (-50 : ℤ) := by rw [p8eq]; rfl
  rw [pv] at val
  have x0 : 0 ≤ z.val * (1 + 2 ^ (-50 : ℤ)) := mul_nonneg ci.2.1 (by positivity)
  refine ⟨rf, ?_, ?_⟩
  · rw [val]; exact rn_nonneg M x0
  rw [val]
  have err := (abs_le.1 (abs_rn_sub_le M (z.val * (1 + 2 ^ (-50 : ℤ))))).2
  rw [abs_of_nonneg x0] at err
  have u1 : u ≤ 1 / 10 ^ 9 := by unfold u; norm_num
  have p1 : (2 : ℝ) ^ (-50 : ℤ) ≤ 1 / 10 ^ 9 := by norm_num
  have e1 : etaMin ≤ 1 / 10 ^ 30 := bounds.arb_tables.etaMin_le
  have x1 : z.val * (1 + 2 ^ (-50 : ℤ)) ≤ R * (1 + 1 / 10 ^ 9) :=
    mul_le_mul zR (by linarith) (by positivity) R0
  have x2 := mul_le_mul u1 x1 x0 (by positivity)
  linarith

/-- With finite words and radii of size at most 1, `eta` is finite. -/
lemma eta_fin (M : ArithModel) {ι : Type} [Fintype ι] (h rad : ι → Float64Val)
    (hh : ∀ i, (h i).IsFin) (rf : ∀ i, (rad i).IsFin) (r0 : ∀ i, 0 ≤ (rad i).val) (r1 : ∀ i, (rad i).val ≤ 1)
    {eta : Float64Val} (out : eta ∈ band_eta M h rad) : eta.IsFin := by
  have p8dbl : IsFloat64 (1 + (2 : ℝ) ^ (-50 : ℤ)) := RoundingProductsAux.isFloat64_one_add_pow2_neg50
  have p8eq : lit M (1 + 2 ^ (-50 : ℤ)) = .finite _ p8dbl := roundRNVal_eq_self M p8dbl
  rw [band_eta_def] at out
  obtain ⟨c, hc, z, hz, rfl⟩ := out
  obtain ⟨k, hk⟩ := hz.1
  set i := (Fintype.equivFin ι).symm k with hi
  change z = c i at hk
  have ci := entry_c M (hh i) (rf i) (r0 i) (hc i)
  rw [← hk] at ci
  obtain ⟨zv, hzv, ze⟩ := exists_finite_of_isFin ci.1
  have z0 : 0 ≤ zv := by have := ci.2.1; rwa [ze] at this
  have z1 : zv ≤ 1 := by have := ci.2.2.trans (r1 i); rwa [ze] at this
  rw [p8eq, ze, mul_rn_fin]
  have x0 : 0 ≤ zv * (1 + 2 ^ (-50 : ℤ)) := mul_nonneg z0 (by positivity)
  refine (lit_val M ?_).1
  rw [abs_of_nonneg x0]
  have p1 : (2 : ℝ) ^ (-50 : ℤ) ≤ 1 := by norm_num
  have x1 : zv * (1 + 2 ^ (-50 : ℤ)) ≤ 1 * 2 := mul_le_mul z1 (by linarith) (by positivity) zero_le_one
  exact le_trans (x1.trans (by norm_num)) two_le_omegaMax

/-! ### The stored words -/

private lemma words_bound (M : ArithModel) {a : RealBall} {T R : ℝ} {v : Arb} (hv : v.Contains T)
    (out : a ∈ orbit.tables.arb_to_ball M v) (test : NormalisedTest M a.hi a.lo) (fin : a.rad.IsFin)
    (hR : a.rad.val ≤ R) : |a.hi.val| + |a.lo.val| ≤ (1 + 1 / 10 ^ 6) * (|T| + R) + 1 / 10 ^ 29 := by
  have c := orbit.tables.arb_to_ball.contract M v a out
  have hl := c.1.2.2 fin
  have enc := (c.2.1 hl.1 hl.2 fin T hv).1
  have e1 : etaMin ≤ 1 / 10 ^ 30 := bounds.arb_tables.etaMin_le
  have e0 : 0 < etaMin := etaMin_pos
  have u1 : u ≤ 1 / 10 ^ 9 := by unfold u; norm_num
  have u0 : 0 ≤ u := u_nonneg
  have sum : |a.hi.val + a.lo.val| ≤ |T| + R := by
    have t := abs_sub_abs_le_abs_sub (a.hi.val + a.lo.val) T
    rw [abs_sub_comm] at t
    linarith
  have low : |a.lo.val| ≤ u * |a.hi.val| + u * (u * |a.hi.val|) + etaMin := by
    obtain ⟨hv', hhv, he⟩ := exists_finite_of_isFin hl.1
    obtain ⟨lv, hlv, le⟩ := exists_finite_of_isFin hl.2
    unfold NormalisedTest at test
    have m : M.mul_rn float64Pow2Neg53 a.hi.abs = lit M (2 ^ (-53 : ℤ) * |hv'|) := by
      rw [he]; exact mul_rn_fin M _ _
    have x0 : 0 ≤ (2 : ℝ) ^ (-53 : ℤ) * |hv'| := mul_nonneg (by positivity) (abs_nonneg _)
    have x1 : (2 : ℝ) ^ (-53 : ℤ) * |hv'| ≤ omegaMax :=
      le_trans (mul_le_of_le_one_left (abs_nonneg _) (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num))) hhv.2
    have lv' := lit_val M (x := 2 ^ (-53 : ℤ) * |hv'|) (by rwa [abs_of_nonneg x0])
    obtain ⟨w, hw, we⟩ := exists_finite_of_isFin lv'.1
    rw [m, we, le] at test
    have t : |lv| ≤ w := test
    have wv : w = M.rn (2 ^ (-53 : ℤ) * |hv'|) := by have := lv'.2; rwa [we] at this
    have err := (abs_le.1 (abs_rn_sub_le M (2 ^ (-53 : ℤ) * |hv'|))).2
    rw [abs_of_nonneg x0] at err
    have uv : (2 : ℝ) ^ (-53 : ℤ) = u := rfl
    rw [uv] at err wv
    rw [he, le]
    change |lv| ≤ u * |hv'| + u * (u * |hv'|) + etaMin
    linarith
  have tri : |a.hi.val| ≤ |a.hi.val + a.lo.val| + |a.lo.val| := by
    have t := abs_sub_abs_le_abs_sub a.hi.val (-a.lo.val)
    rw [abs_neg, sub_neg_eq_add] at t
    linarith
  set h := |a.hi.val| with hh
  have h0 : 0 ≤ h := abs_nonneg _
  have uh := mul_le_mul_of_nonneg_right u1 h0
  have uuh := mul_le_mul_of_nonneg_right u1 (mul_nonneg u0 h0)
  have TR : 0 ≤ |T| + R := (abs_nonneg _).trans sum
  linarith

/-- The sizes of the stored entries with `eta`, for any selection `pick` of the entries of a table with entries of
modulus at most `Tmax`. -/
theorem stored_sizes (M : ArithModel) {α J : Type} [Fintype J] (T : α → ℝ) (q : α → RealBall)
    (st : StoredTable M T q) (pick : J → α) (Tmax : ℝ) (hT : ∀ e, |T e| ≤ Tmax) {eta : Float64Val}
    (out : eta ∈ band_eta M (fun j => (q (pick j)).hi) (fun j => (q (pick j)).rad)) (fin : eta.IsFin) :
    0 ≤ eta.val ∧ ∀ j, |(q (pick j)).hi.val| + |(q (pick j)).lo.val| + eta.val ≤
      (1 + 1 / 10 ^ 5) * |T (pick j)| + (2 + 1 / 10 ^ 5) * (1001 / 1000 * 2 ^ (-60 : ℤ) * Tmax) + 1 / 10 ^ 28 := by
  set R0 := 1001 / 1000 * 2 ^ (-60 : ℤ) * Tmax with hR0
  set R := R0 + 1 / 10 ^ 300 with hR
  have radR : ∀ e, (q e).rad.IsFin → (q e).rad.val ≤ R := by
    intro e f
    obtain ⟨e', h⟩ := (st e).2.2 f
    refine h.trans ?_
    rw [hR, hR0]
    exact add_le_add (mul_le_mul_of_nonneg_left (hT e') (by positivity)) le_rfl
  have con : ∀ e, NonNegOrInf (q e).rad ∧ ((q e).rad.IsFin → (q e).hi.IsFin) := by
    intro e
    obtain ⟨⟨v, hv, o⟩, -, -⟩ := st e
    have c := orbit.tables.arb_to_ball.contract M v _ o
    exact ⟨c.1.1, fun f => (c.1.2.2 f).1⟩
  have eb := eta_bounds M (fun j => (q (pick j)).hi) (fun j => (q (pick j)).rad)
    (fun j => (con (pick j)).1) (fun j => (con (pick j)).2) R (fun j => radR (pick j)) out fin
  refine ⟨eb.2.1, fun j => ?_⟩
  obtain ⟨⟨v, hv, o⟩, test, -⟩ := st (pick j)
  have w := words_bound M hv o test (eb.1 j) (radR (pick j) (eb.1 j))
  have Tm0 : 0 ≤ Tmax := (abs_nonneg _).trans (hT (pick j))
  have R00 : 0 ≤ R0 := by rw [hR0]; positivity
  have T0 := abs_nonneg (T (pick j))
  have tiny : (1 / 10 ^ 300 : ℝ) ≤ 1 / 10 ^ 40 := by
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have e2 := eb.2.2
  rw [hR] at w e2
  generalize (1 / 10 ^ 300 : ℝ) = τ at w e2 tiny
  linarith

/-! ### The assumptions can be met -/

/-- Entries that are 64-bit numbers of modulus at most 1 can be stored with tiny radii. -/
lemma exact_stored (M : ArithModel) {α : Type} (T : α → ℝ) (dbl : ∀ e, IsFloat64 (T e)) :
    ∃ q : α → RealBall, StoredTable M T q ∧
      ∀ e, (q e).hi.IsFin ∧ (q e).rad.IsFin ∧ 0 ≤ (q e).rad.val ∧ (q e).rad.val ≤ 1 := by
  set rad := pair_radius M (lit M 0) with hrad
  have zdbl : IsFloat64 (0 : ℝ) := isFloat64_zero
  have z : lit M 0 = .finite 0 zdbl := roundRNVal_eq_self M zdbl
  have hfin : ∀ e, lit M (T e) = .finite (T e) (dbl e) := fun e => roundRNVal_eq_self M (dbl e)
  have small : |(1 / 10 ^ 320 : ℝ)| ≤ omegaMax := by
    rw [abs_of_nonneg (by positivity)]
    refine le_trans ?_ two_le_omegaMax
    exact (div_le_self zero_le_one (one_le_pow₀ (by norm_num))).trans one_le_two
  have c := lit_val M small
  obtain ⟨y, hy, ye⟩ := exists_finite_of_isFin c.1
  have y0 : 0 ≤ y := by
    have := c.2; rw [ye] at this; change y = _ at this; rw [this]; exact rn_nonneg M (by positivity)
  have y1 : y ≤ 1 / 2 := by
    have := c.2; rw [ye] at this; change y = _ at this; rw [this]
    have h : (1 / 10 ^ 320 : ℝ) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num)
        ((by norm_num : (4 : ℝ) ≤ 10 ^ 1).trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    have e := (abs_le.1 (abs_rn_sub_le M (1 / 10 ^ 320))).2
    rw [abs_of_nonneg (by positivity)] at e
    have u1 : u ≤ 1 / 10 ^ 9 := by unfold u; norm_num
    have e1 : etaMin ≤ 1 / 10 ^ 30 := bounds.arb_tables.etaMin_le
    have := mul_le_mul u1 h (by positivity) (by positivity)
    generalize (1 / 10 ^ 320 : ℝ) = τ at *
    linarith
  have r : rad = lit M y := by
    have m : M.mul_rn (lit M 0) (lit M (1 + 2 ^ (-50 : ℤ))) = .finite 0 zdbl := by
      have p8dbl : IsFloat64 (1 + (2 : ℝ) ^ (-50 : ℤ)) := RoundingProductsAux.isFloat64_one_add_pow2_neg50
      have p8eq : lit M (1 + 2 ^ (-50 : ℤ)) = .finite _ p8dbl := roundRNVal_eq_self M p8dbl
      rw [z, p8eq, mul_rn_fin, zero_mul, z]
    have a : M.add_rn (.finite 0 zdbl) (.finite y hy) = lit M (0 + y) := by rw [M.add_rn_eq]; rfl
    rw [hrad, pair_radius, m, ye, a, zero_add]
  have ry : lit M y = .finite y hy := roundRNVal_eq_self M hy
  refine ⟨fun e => ⟨lit M (T e), lit M 0, rad⟩, fun e => ?_, fun e => ?_⟩
  · have v : (⟨T e, 0, le_rfl⟩ : Arb).Contains (T e) := by
      change |T e - T e| ≤ (0 : ℝ); rw [sub_self, abs_zero]
    refine ⟨⟨⟨T e, 0, le_rfl⟩, v, ?_⟩, ?_, fun _ => ⟨e, ?_⟩⟩
    · rw [orbit.tables.arb_to_ball_def, ball_pair_def]
      have bound : ∀ x, (⟨T e, 0, le_rfl⟩ : Arb).Contains x →
          |x - (lit M (T e)).val - (lit M 0).val| ≤ 0 := by
        intro x hx
        have hx' : |x - T e| ≤ 0 := hx
        have : x = T e := sub_eq_zero.1 (abs_nonpos_iff.1 hx')
        rw [hfin e, z, this]
        change |T e - T e - 0| ≤ 0
        simp
      exact ⟨lit M (T e), trivial, lit M 0, trivial, 0, bound, lit M 0,
        ⟨lit_mem_float_nonneg M le_rfl, fun h => (h ⟨by rw [hfin e]; trivial, by rw [z]; trivial⟩).elim⟩, rfl⟩
    · have x0 : 0 ≤ (2 : ℝ) ^ (-53 : ℤ) * |T e| := mul_nonneg (by positivity) (abs_nonneg _)
      have x1 : (2 : ℝ) ^ (-53 : ℤ) * |T e| ≤ omegaMax :=
        le_trans (mul_le_of_le_one_left (abs_nonneg _) (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)))
          (dbl e).2
      have l := lit_val M (x := 2 ^ (-53 : ℤ) * |T e|) (by rwa [abs_of_nonneg x0])
      obtain ⟨w, hw, we⟩ := exists_finite_of_isFin l.1
      have w0 : 0 ≤ w := by
        have := l.2; rw [we] at this; change w = _ at this; rw [this]; exact rn_nonneg M x0
      unfold NormalisedTest
      have mm : M.mul_rn float64Pow2Neg53 (lit M (T e)).abs = .finite w hw := by
        rw [hfin e, ← we]; exact mul_rn_fin M _ _
      change leF (lit M 0).abs (M.mul_rn float64Pow2Neg53 (lit M (T e)).abs)
      rw [mm, z]
      change |(0 : ℝ)| ≤ w
      rwa [abs_zero]
    · change rad.val ≤ _
      rw [r, ry]
      change y ≤ _
      have h := c.2
      rw [ye] at h
      change y = _ at h
      have tiny : y ≤ 1 / 10 ^ 300 := by
        have big : (1 / 10 ^ 320 : ℝ) ≤ 1 / 10 ^ 301 :=
          one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
        have two : (1 / 10 ^ 301 : ℝ) = 1 / 10 * (1 / 10 ^ 300) := by
          rw [show (301 : ℕ) = 300 + 1 from rfl, pow_succ, one_div_mul_one_div_rev]
        have e' := (abs_le.1 (abs_rn_sub_le M (1 / 10 ^ 320))).2
        rw [abs_of_nonneg (by positivity)] at e'
        have u1 : u ≤ 1 := by unfold u; norm_num
        have eta : etaMin ≤ 1 / 10 ^ 320 := by
          have h : (10 : ℝ) ^ 320 ≤ 2 ^ 1074 :=
            calc (10 : ℝ) ^ 320 ≤ 10 ^ (3 * 107) := pow_le_pow_right₀ (by norm_num) (by norm_num)
              _ = (10 ^ 3) ^ 107 := pow_mul _ _ _
              _ ≤ (2 ^ 10) ^ 107 := pow_le_pow_left₀ (by positivity) (by norm_num) _
              _ = 2 ^ (10 * 107) := (pow_mul _ _ _).symm
              _ ≤ 2 ^ 1074 := pow_le_pow_right₀ (by norm_num) (by norm_num)
          have e : etaMin = 1 / (2 : ℝ) ^ 1074 := by
            rw [etaMin, one_div, show (-1074 : ℤ) = -((1074 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
          rw [e]
          exact one_div_le_one_div_of_le (by positivity) h
        have := mul_le_of_le_one_left (show (0 : ℝ) ≤ 1 / 10 ^ 320 by positivity) u1
        rw [h]
        generalize (1 / 10 ^ 320 : ℝ) = τ at *
        rw [two] at big
        have p : (0 : ℝ) ≤ 1 / 10 ^ 300 := by positivity
        generalize (1 / 10 ^ 300 : ℝ) = σ at *
        linarith
      exact tiny.trans (le_add_of_nonneg_left (by positivity))
  · change (lit M (T e)).IsFin ∧ rad.IsFin ∧ 0 ≤ rad.val ∧ rad.val ≤ 1
    rw [r, ry, hfin e]
    exact ⟨trivial, trivial, y0, y1.trans (by norm_num)⟩

end Common.Lengths
