import NSOrbit.Statements.Rnd3aB
import NSOrbit.Proofs.Rnd217Main
import NSOrbit.Proofs.LapRnd219Aux2

open scoped BigOperators Classical
open NSOrbit.Rnd3a NSOrbit.LapRnd219Aux1 NSOrbit.LapRnd219Aux2

namespace NSOrbit.LapRnd219Main

lemma fe_add (M : ArithModel) (L : ArithLibsV5) {a b : FloatExpr} {j k : ℕ} {y z : ℝ}
    (hy : 0 ≤ y) (hz : 0 ≤ z) (h1 : HasLower j y (a.num M L)) (h2 : HasLower k z (b.num M L))
    (hinr : (a + b).InRange M L) :
    HasLower (max j k + 1) (y + z) ((a + b).num M L) := by
  have hfin : (M.add_rn (a.eval M L) (b.eval M L)).IsFin := hinr.2.2
  have h := hasLower_add_rn M (a := a.eval M L) (b := b.eval M L)
    (hasLower_nonneg hy h1) (hasLower_nonneg hz h2) hfin
  exact hasLower_trans (hasLower_add hy hz h1 h2) h

lemma fe_mul (M : ArithModel) (L : ArithLibsV5) {a b : FloatExpr} {j k : ℕ} {y z : ℝ}
    (hy : 0 ≤ y) (hz : 0 ≤ z) (h1 : HasLower j y (a.num M L)) (h2 : HasLower k z (b.num M L))
    (hinr : (a * b).InRange M L) :
    HasLower (j + k + 1) (y * z) ((a * b).num M L) := by
  have h := hasLower_mul_rn_noted M (a := a.eval M L) (b := b.eval M L)
    (hasLower_nonneg hy h1) (hasLower_nonneg hz h2) hinr.2.2
  exact hasLower_trans (hasLower_mul hy hz h1 h2) h

lemma fe_div (M : ArithModel) (L : ArithLibsV5) {a : FloatExpr} {d : Float64Val} {j : ℕ} {y : ℝ}
    (hy : 0 ≤ y) (hd : 0 < d.val) (h1 : HasLower j y (a.num M L))
    (hinr : (a / FloatExpr.held d).InRange M L) :
    HasLower (j + 1) (y / d.val) ((a / FloatExpr.held d).num M L) := by
  have h := hasLower_div_rn_noted M (a := a.eval M L) (b := d)
    (eval_isFin_of_inRange hinr.1) hinr.2.1 (hasLower_nonneg hy h1) hd hinr.2.2
  exact hasLower_trans (hasLower_div_right_exact hd h1) h

lemma fe_held (M : ArithModel) (L : ArithLibsV5) (z : Float64Val) :
    HasLower 0 z.val ((FloatExpr.held z).num M L) :=
  hasLower_zero z.val

lemma fe_two (M : ArithModel) (L : ArithLibsV5) : HasLower 0 (2 : ℝ) ((2 : FloatExpr).num M L) := by
  have h : (2 : FloatExpr).num M L = 2 := by
    change (toFloat M ((2 : ℕ) : ℝ)).val = 2
    rw [Nat.cast_ofNat, toFloat_val_exact M isFloat64_two]
  rw [h]; exact hasLower_zero _

lemma fe_half (M : ArithModel) (L : ArithLibsV5) :
    HasLower 0 (1 / 2 : ℝ) ((0.5 : FloatExpr).num M L) := by
  have h : (0.5 : FloatExpr).num M L = 1 / 2 := by
    change (toFloat M ((OfScientific.ofScientific 5 true 1 : ℚ) : ℝ)).val = 1 / 2
    have hq : ((OfScientific.ofScientific 5 true 1 : ℚ) : ℝ) = 1 / 2 := by norm_num
    rw [hq, toFloat_val_exact M isFloat64_half]
  rw [h]; exact hasLower_zero _

lemma fe_two_sq (M : ArithModel) (L : ArithLibsV5) (hO : OutsideFactsV5 M L) {v w : Float64Val}
    (hv : 0 ≤ v.val) (hwf : w.IsFin) (hdom : Rnd3aB.SqInDomain w.val)
    (hinr : (2 * FloatExpr.held v * FloatExpr.sq (FloatExpr.held w)).InRange M L) :
    HasLower 12 (2 * v.val * w.val ^ 2)
      ((2 * FloatExpr.held v * FloatExpr.sq (FloatExpr.held w)).num M L) := by
  have h1 := fe_mul M L (by norm_num) hv (fe_two M L) (fe_held M L v) hinr.1
  have h2 := hasLower_sq_of_sqInDomain M L hO hwf hdom hinr.2.1
  exact fe_mul M L (mul_nonneg (by norm_num) hv) (sq_nonneg _) h1 h2 hinr

lemma tail_nonneg (M : ArithModel) (L : ArithLibsV5) (hO : OutsideFactsV5 M L)
    (x : CellBounds) (f : FreeNumbers) (hperp : x.NoPerp)
    (hfnn : Rnd3aB.FreeNumbersFinNN f) (h1 : 0 < f.beta1.val) (h2 : 0 < f.beta2.val)
    (h3 : 0 < f.beta3.val) :
    ((tailPerp x f).1.InRange M L → 0 ≤ (tailPerp x f).1.num M L) ∧
    ((tailPerp x f).2.1.InRange M L → 0 ≤ (tailPerp x f).2.1.num M L) ∧
    ((tailPerp x f).2.2.InRange M L → 0 ≤ (tailPerp x f).2.2.num M L) := by
  obtain ⟨hpS, hpG, hpW, hpO, _⟩ := hperp
  have hup := (hfnn f.upsilonPerp (by simp)).2
  have hz : float64Zero.val = 0 := rfl
  have hzf : float64Zero.IsFin := trivial
  have hdom : Rnd3aB.SqInDomain float64Zero.val := Or.inl hz
  have hz0 : 0 ≤ float64Zero.val := by rw [hz]
  have hk := kappa9_props M L hO
  have hk9 : (0 : ℝ) ≤ 3 / Real.sqrt 8 := div_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hkl : HasLower 0 (3 / Real.sqrt 8) (kappa9.num M L) := by
    unfold HasLower; rw [pow_zero, one_mul]; exact hk.2
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simp only [tailPerp, hpS, hpW] at h ⊢
    have hv : (FloatExpr.held float64Zero / FloatExpr.held f.beta1 +
        2 * FloatExpr.held f.upsilonPerp * FloatExpr.sq (FloatExpr.held float64Zero)).InRange M L :=
      h.1.1
    have a := fe_div M L hz0 h1 (fe_held M L float64Zero) hv.1
    have b := fe_two_sq M L hO hup hzf hdom hv.2.1
    have c := fe_add M L (div_nonneg hz0 h1.le)
      (mul_nonneg (mul_nonneg (by norm_num) hup) (sq_nonneg _)) a b hv
    exact upward_nonneg M L (hasLower_nonneg (add_nonneg (div_nonneg hz0 h1.le)
      (mul_nonneg (mul_nonneg (by norm_num) hup) (sq_nonneg _))) c) h
  · simp only [tailPerp, hpG] at h ⊢
    have hv : (kappa9 * FloatExpr.held float64Zero / FloatExpr.held f.beta2).InRange M L := h.1.1
    have a := fe_mul M L hk9 hz0 hkl (fe_held M L float64Zero) hv.1
    have b := fe_div M L (mul_nonneg hk9 hz0) h2 a hv
    exact upward_nonneg M L (hasLower_nonneg (div_nonneg (mul_nonneg hk9 hz0) h2.le) b) h
  · simp only [tailPerp, hpG, hpO] at h ⊢
    have hv : (kappa9 * FloatExpr.held float64Zero / FloatExpr.held f.beta3 +
        2 * FloatExpr.held f.upsilonPerp * FloatExpr.sq (FloatExpr.held float64Zero)).InRange M L :=
      h.1.1
    have a := fe_mul M L hk9 hz0 hkl (fe_held M L float64Zero) hv.1.1
    have a' := fe_div M L (mul_nonneg hk9 hz0) h3 a hv.1
    have b := fe_two_sq M L hO hup hzf hdom hv.2.1
    have c := fe_add M L (div_nonneg (mul_nonneg hk9 hz0) h3.le)
      (mul_nonneg (mul_nonneg (by norm_num) hup) (sq_nonneg _)) a' b hv
    exact upward_nonneg M L (hasLower_nonneg (add_nonneg (div_nonneg (mul_nonneg hk9 hz0) h3.le)
      (mul_nonneg (mul_nonneg (by norm_num) hup) (sq_nonneg _))) c) h

lemma deact (M : ArithModel) (L : ArithLibsV5) {v : FloatExpr} {j : ℕ} {base : ℝ}
    (hbase : 0 ≤ base) (h : HasLower j base (v.num M L))
    (hinr : ((0 + v * UP) * UP).InRange M L) (hj : j ≤ 5000) :
    base ≤ ((0 + v * UP) * UP).num M L := by
  have hsum : (0 + v * UP).InRange M L := hinr.1
  have h1 : base ≤ (v * UP).num M L := hasLower_mul_UP_ge M L hbase hj h hsum.2.1
  have hp : ((v * UP).eval M L).IsFin := eval_isFin_of_inRange hsum.2.1
  have h0 : ((0 : FloatExpr).eval M L).val = 0 := by
    change (toFloat M ((0 : ℕ) : ℝ)).val = 0
    rw [Nat.cast_zero, toFloat_val_exact M RoundingBallsAux.isFloat64_zero]
  have heq : (0 + v * UP).num M L = (v * UP).num M L := by
    change (M.add_rn ((0 : FloatExpr).eval M L) ((v * UP).eval M L)).val = ((v * UP).eval M L).val
    have hfin : (M.add_rn ((0 : FloatExpr).eval M L) ((v * UP).eval M L)).IsFin := hsum.2.2
    rw [add_rn_val M hfin, h0, zero_add]
    cases hc : (v * UP).eval M L with
    | finite pv hpv => exact rn_id M hpv.1
    | _ => simp [hc, Float64Val.IsFin] at hp
  have h2 : HasLower 0 base ((0 + v * UP).num M L) := by
    unfold HasLower; rw [pow_zero, one_mul, heq]; exact h1
  exact hasLower_mul_UP_ge M L hbase (by omega) h2 hinr

lemma classSum (M : ArithModel) (L : ArithLibsV5) (cs : Bool) (classes : List ClassNumbers)
    (term : ClassNumbers → FloatExpr) (ex : ClassNumbers → ℝ) (hlen : classes.length ≤ 16)
    (hex : ∀ y ∈ classes, 0 ≤ ex y)
    (hterm : ∀ y ∈ classes, (term y).InRange M L → HasLower 13 (ex y) ((term y).num M L))
    (hinr : (pySum cs (classes.map term)).InRange M L) :
    HasLower 29 (classes.map ex).sum ((pySum cs (classes.map term)).num M L) := by
  have hel := pySum_inRange_elems hinr
  have hT : ∀ y ∈ classes, HasLower 13 (ex y) ((term y).num M L) :=
    fun y hy => hterm y hy (hel _ (List.mem_map_of_mem hy))
  have hnn : ∀ t ∈ classes.map term, 0 ≤ t.num M L := by
    intro t ht
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ht
    exact hasLower_nonneg (hex y hy) (hT y hy)
  have hs := pySum_hasLower M L cs (classes.map term) (by rw [List.length_map]; omega) hnn hinr
  rw [List.length_map, List.map_map] at hs
  have hE : 0 ≤ (classes.map ex).sum := by
    apply List.sum_nonneg
    intro r hr
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hr
    exact hex y hy
  have h13 : HasLower 13 (classes.map ex).sum
      (classes.map ((fun t => t.num M L) ∘ term)).sum := by
    unfold HasLower
    rw [← List.sum_map_mul_left]
    exact List.sum_le_sum fun y hy => hT y hy
  exact hasLower_mono hE (by omega) (hasLower_trans h13 hs)

lemma sqUP_ge (M : ArithModel) (L : ArithLibsV5) (hO : OutsideFactsV5 M L)
    (hinr : (FloatExpr.sq UP).InRange M L) :
    1 + 18000 * u ≤ (FloatExpr.sq UP).num M L := by
  have hUP : (UP.eval M L).IsFin ∧ (UP.eval M L).val = 1 + 9008 * u := (rnd_201 M L).2.2.2.2.1
  have hfin : ((FloatExpr.sq UP).eval M L).IsFin := eval_isFin_of_inRange hinr
  have hrel := hO.out10_lib_funcs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pySite (1 + 9008 * u) 2
    (Or.inr (by norm_num)) (by norm_num)
  have hsq : (1 + 9008 * u) ^ (2 : ℤ) = (1 + 9008 * u) ^ (2 : ℕ) := zpow_natCast _ 2
  rw [hsq] at hrel
  have heq : (FloatExpr.sq UP).eval M L = toFloat M (L.powIntHost pySite (1 + 9008 * u) 2) := by
    change libValue M (fun x => L.powIntHost pySite x 2) (UP.eval M L) = _
    cases hc : UP.eval M L with
    | finite r hr =>
      have h2 := hUP.2
      rw [hc] at h2
      change r = 1 + 9008 * u at h2
      subst h2
      rfl
    | _ => have h1 := hUP.1; simp [hc, Float64Val.IsFin] at h1
  have hlo : (2 : ℝ) ^ (-1022 : ℤ) ≤ |(1 + 9008 * u) ^ 2| := by
    have h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 := by
      have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-1022 : ℤ) ≤ 0)
      simpa using this
    have h2 : (1 : ℝ) ≤ (1 + 9008 * u) ^ 2 := by norm_num [u]
    rw [abs_of_nonneg (sq_nonneg _)]
    exact le_trans h1 h2
  have h2le : (2 : ℝ) ^ (1 : ℤ) ≤ omegaMax := by
    have h := (RoundingBallsAux.isFloat64_zpow 1 (by norm_num) (by norm_num)).2
    rwa [abs_of_nonneg (by positivity)] at h
  have h2le' : (2 : ℝ) ≤ omegaMax := by simpa using h2le
  have hhi : |(1 + 9008 * u) ^ 2| ≤ omegaMax := by
    rw [abs_of_nonneg (sq_nonneg _)]
    have h1 : (1 + 9008 * u) ^ 2 ≤ (2 : ℝ) := by norm_num [u]
    exact le_trans h1 h2le'
  have herr := hrel.2.1 hlo hhi
  rw [abs_of_nonneg (sq_nonneg (1 + 9008 * u))] at herr
  have happ : 1 + 18000 * u ≤ L.powIntHost pySite (1 + 9008 * u) 2 := by
    have h1 : 1 + 18000 * u ≤ (1 + 9008 * u) ^ 2 - 8 * u * (1 + 9008 * u) ^ 2 := by norm_num [u]
    have h2 := (abs_le.mp herr).1
    linarith
  have hF : IsFloat64 (1 + 18000 * u) := by
    refine ⟨⟨4503599627379496, -52, by norm_num, by norm_num, by norm_num [u]⟩, ?_⟩
    have h1 : |1 + 18000 * u| ≤ (2 : ℝ) := by
      rw [abs_of_nonneg (by norm_num [u])]; norm_num [u]
    exact le_trans h1 h2le'
  rw [heq] at hfin
  change 1 + 18000 * u ≤ ((FloatExpr.sq UP).eval M L).val
  rw [heq, toFloat_val_of_isFin M hfin, ← rn_id M hF.1]
  exact rn_mono M happ

lemma rowEntry (M : ArithModel) (L : ArithLibsV5) (hO : OutsideFactsV5 M L)
    {first D : FloatExpr} {E base : ℝ} (hE : 0 ≤ E) (hbase : 0 ≤ base)
    (hfirst : first.InRange M L → HasLower 29 E (first.num M L))
    (hD : D.InRange M L → base ≤ D.num M L)
    (hinr : ((first * FloatExpr.sq UP + D) * UP).InRange M L) :
    base + E ≤ ((first * FloatExpr.sq UP + D) * UP).num M L := by
  have hv : (first * FloatExpr.sq UP + D).InRange M L := hinr.1
  have hP : (first * FloatExpr.sq UP).InRange M L := hv.1
  have hf := hfirst hP.1
  have hs := sqUP_ge M L hO hP.2.1
  have hDD := hD hv.2.1
  have hf0 : 0 ≤ first.num M L := hasLower_nonneg hE hf
  have hs0 : 0 ≤ (FloatExpr.sq UP).num M L :=
    le_trans (by norm_num [u]) hs
  have hPE : E ≤ (first * FloatExpr.sq UP).num M L := by
    have hm : HasLower 1 (first.num M L * (FloatExpr.sq UP).num M L)
        ((first * FloatExpr.sq UP).num M L) :=
      hasLower_mul_rn_noted M (a := first.eval M L) (b := (FloatExpr.sq UP).eval M L) hf0 hs0 hP.2.2
    have hprod : (1 - u) ^ 29 * E * (1 + 18000 * u) ≤
        first.num M L * (FloatExpr.sq UP).num M L :=
      mul_le_mul hf hs (by norm_num [u]) hf0
    have hu1 : (0 : ℝ) ≤ (1 - u) ^ 1 := by norm_num [u]
    have hc : (1 : ℝ) ≤ (1 - u) ^ 1 * ((1 - u) ^ 29 * (1 + 18000 * u)) := by norm_num [u]
    unfold HasLower at hm
    calc E = 1 * E := (one_mul E).symm
      _ ≤ ((1 - u) ^ 1 * ((1 - u) ^ 29 * (1 + 18000 * u))) * E := mul_le_mul_of_nonneg_right hc hE
      _ = (1 - u) ^ 1 * ((1 - u) ^ 29 * E * (1 + 18000 * u)) := by ring
      _ ≤ (1 - u) ^ 1 * (first.num M L * (FloatExpr.sq UP).num M L) :=
          mul_le_mul_of_nonneg_left hprod hu1
      _ ≤ (first * FloatExpr.sq UP).num M L := hm
  have hP0 : 0 ≤ (first * FloatExpr.sq UP).num M L := le_trans hE hPE
  have hD0 : 0 ≤ D.num M L := le_trans hbase hDD
  have hadd : HasLower 1 ((first * FloatExpr.sq UP).num M L + D.num M L)
      ((first * FloatExpr.sq UP + D).num M L) :=
    hasLower_add_rn M (a := (first * FloatExpr.sq UP).eval M L) (b := D.eval M L) hP0 hD0 hv.2.2
  have hy : HasLower 1 (base + E) ((first * FloatExpr.sq UP + D).num M L) := by
    have hu1 : (0 : ℝ) ≤ (1 - u) ^ 1 := by norm_num [u]
    unfold HasLower at hadd ⊢
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith) hu1) hadd
  exact hasLower_mul_UP_ge M L (add_nonneg hbase hE) (by omega) hy hinr

lemma longHExact_nonneg (M : ArithModel) (n : Option ℤ) (x : CellBounds)
    (hx : x.Tested M) :
    let He := Rnd3aB.longHExact n x
    0 ≤ He.1 ∧ 0 ≤ He.2.1 ∧ 0 ≤ He.2.2.1 ∧ 0 ≤ He.2.2.2.1 ∧ 0 ≤ He.2.2.2.2 := by
  have haux : ∀ (ys : List LongPart) (oe : ℝ × ℝ × ℝ × ℝ × ℝ),
      (∀ y ∈ ys, (∀ v ∈ [y.eS, y.eG, y.eW, y.eO, y.beta, y.upL, y.upH], Admissible M v) ∧
        ∀ v ∈ [y.beta, y.upL, y.upH], flt float64Zero v) →
      0 ≤ oe.1 → 0 ≤ oe.2.1 → 0 ≤ oe.2.2.1 → 0 ≤ oe.2.2.2.1 → 0 ≤ oe.2.2.2.2 →
      let He := ys.foldl (fun out y =>
        let hi : Prop := longHigh n y
        let f0 : ℝ := if hi then 1 + 1 / y.beta.val else y.beta.val
        let f : ℝ := if n = none then max f0 y.beta.val else f0
        let uSrc : ℝ := if hi then y.upL.val + y.upH.val else y.upH.val
        let uRow : ℝ := if hi then y.upH.val else y.upL.val
        (out.1 + f * y.eS.val, out.2.1 + f * (3 / Real.sqrt 8) * y.eG.val,
          out.2.2.1 + 2 * uSrc * y.eW.val ^ 2, out.2.2.2.1 + 2 * uSrc * y.eO.val ^ 2,
          out.2.2.2.2 + 1 / uRow)) oe
      0 ≤ He.1 ∧ 0 ≤ He.2.1 ∧ 0 ≤ He.2.2.1 ∧ 0 ≤ He.2.2.2.1 ∧ 0 ≤ He.2.2.2.2 := by
    intro ys
    induction ys with
    | nil => intro oe _ h0 h1 h2 h3 h4; exact ⟨h0, h1, h2, h3, h4⟩
    | cons y ys ih =>
      intro oe hys h0 h1 h2 h3 h4
      have hy := hys y (List.mem_cons_self ..)
      have heS := (val_nonneg_of_admissible (hy.1 y.eS (by simp))).2
      have heG := (val_nonneg_of_admissible (hy.1 y.eG (by simp))).2
      have hb := (val_nonneg_of_admissible (hy.1 y.beta (by simp))).2
      have hL := (val_nonneg_of_admissible (hy.1 y.upL (by simp))).2
      have hH := (val_nonneg_of_admissible (hy.1 y.upH (by simp))).2
      apply ih _ (fun z hz => hys z (List.mem_cons_of_mem _ hz))
      · refine add_nonneg h0 (mul_nonneg ?_ heS); split_ifs <;> positivity
      · refine add_nonneg h1 (mul_nonneg (mul_nonneg ?_ (by positivity)) heG); split_ifs <;> positivity
      · refine add_nonneg h2 (mul_nonneg (mul_nonneg (by norm_num) ?_) (sq_nonneg _))
        split_ifs <;> positivity
      · refine add_nonneg h3 (mul_nonneg (mul_nonneg (by norm_num) ?_) (sq_nonneg _))
        split_ifs <;> positivity
      · refine add_nonneg h4 (div_nonneg zero_le_one ?_); split_ifs <;> positivity
  exact haux x.hi (0, 0, 0, 0, 0) hx.2 le_rfl le_rfl le_rfl le_rfl le_rfl

end NSOrbit.LapRnd219Main

namespace NSOrbit

open NSOrbit.LapRnd219Main

theorem rnd_219 : RND_219 := by
  intro M L cs x f beta ups halfWidth classes hO hx hperp hf hfnn hbetaf hbeta hupsf hups hwf hw
    hlen hcl hlong row hr1 hr2 hr3 base
  have hH := rnd_217.1 M L none x hO hx hlong
  have hHe := longHExact_nonneg M none x hx
  obtain ⟨hH0, hH1, hH2, hH3, _⟩ := hH
  obtain ⟨hn0, hn1, hn2, hn3, _⟩ := hHe

  obtain ⟨hb1, hb2, hb3, hell, hLL⟩ := hf.positive
  have hb1' : 0 < f.beta1.val := val_of_flt_zero (hfnn f.beta1 (by simp)).1 hb1
  have hb2' : 0 < f.beta2.val := val_of_flt_zero (hfnn f.beta2 (by simp)).1 hb2
  have hb3' : 0 < f.beta3.val := val_of_flt_zero (hfnn f.beta3 (by simp)).1 hb3
  have hell' : 0 < f.ell.val := val_of_flt_zero (hfnn f.ell (by simp)).1 hell
  have hL' : 0 < f.L.val := val_of_flt_zero (hfnn f.L (by simp)).1 hLL
  have hup := (hfnn f.upsilon (by simp)).2
  have htail := tail_nonneg M L hO x f hperp hfnn hb1' hb2' hb3'

  have heS := val_nonneg_of_admissible (hx.1 x.eS (by simp))
  have heG := val_nonneg_of_admissible (hx.1 x.eG (by simp))
  have heW := val_nonneg_of_admissible (hx.1 x.eW (by simp))
  have heO := val_nonneg_of_admissible (hx.1 x.eO (by simp))
  have hdW := sqInDomain_of_admissible (hx.1 x.eW (by simp))
  have hdO := sqInDomain_of_admissible (hx.1 x.eO (by simp))
  have hk := kappa9_props M L hO
  have hk9 : (0 : ℝ) ≤ 3 / Real.sqrt 8 := div_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hkl : HasLower 0 (3 / Real.sqrt 8) (kappa9.num M L) := by
    unfold HasLower; rw [pow_zero, one_mul]; exact hk.2
  have hl0 : HasLower 0 (Rnd3aB.longHExact none x).1 ((longHarmonicTerms none x).h0.num M L) := by
    unfold HasLower; rw [pow_zero, one_mul]; exact hH0
  have hl1 : HasLower 0 (Rnd3aB.longHExact none x).2.1 ((longHarmonicTerms none x).h1.num M L) := by
    unfold HasLower; rw [pow_zero, one_mul]; exact hH1
  have hl2 : HasLower 0 (Rnd3aB.longHExact none x).2.2.1
      ((longHarmonicTerms none x).h2.num M L) := by
    unfold HasLower; rw [pow_zero, one_mul]; exact hH2
  have hl3 : HasLower 0 (Rnd3aB.longHExact none x).2.2.2.1
      ((longHarmonicTerms none x).h3.num M L) := by
    unfold HasLower; rw [pow_zero, one_mul]; exact hH3
  have hzero : ∀ t : FloatExpr, 0 ≤ t.num M L → HasLower 0 0 (t.num M L) := by
    intro t ht; unfold HasLower; rw [mul_zero]; exact ht

  have nA : 0 ≤ 2 * f.upsilon.val * x.eW.val ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) hup) (sq_nonneg _)
  have nB : 0 ≤ 2 * f.upsilon.val * x.eO.val ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) hup) (sq_nonneg _)
  have nk : 0 ≤ 3 / Real.sqrt 8 * x.eG.val + (Rnd3aB.longHExact none x).2.1 :=
    add_nonneg (mul_nonneg hk9 heG.2) hn1
  have nb1 : 0 ≤ base.1 := by
    change 0 ≤ x.eS.val + 2 * f.upsilon.val * x.eW.val ^ 2 + (Rnd3aB.longHExact none x).1 +
      (Rnd3aB.longHExact none x).2.2.1
    exact add_nonneg (add_nonneg (add_nonneg heS.2 nA) hn0) hn2
  have nb2 : 0 ≤ base.2.1 := by
    change 0 ≤ (3 / Real.sqrt 8 * x.eG.val + (Rnd3aB.longHExact none x).2.1) * f.L.val
    exact mul_nonneg nk hL'.le
  have nb3 : 0 ≤ base.2.2 := by
    change 0 ≤ (3 / Real.sqrt 8 * x.eG.val + (Rnd3aB.longHExact none x).2.1) / f.ell.val +
      2 * f.upsilon.val * x.eO.val ^ 2 + (Rnd3aB.longHExact none x).2.2.2.1
    exact add_nonneg (add_nonneg (div_nonneg nk hell'.le) nB) hn3

  have hD1 : (deactivatedCharges x f none).1.InRange M L →
      base.1 ≤ (deactivatedCharges x f none).1.num M L := by
    intro h
    have hX : (FloatExpr.held x.eS + 2 * FloatExpr.held f.upsilon * FloatExpr.sq (FloatExpr.held x.eW)
        + (tailPerp x f).1 + (longHarmonicTerms none x).h0
        + (longHarmonicTerms none x).h2).InRange M L := h.1.2.1.1
    have hX4 := hX.1
    have hX3 := hX4.1
    have hX2 := hX3.1
    have hT := htail.1 hX3.2.1
    have c1 := fe_two_sq M L hO hup heW.1 hdW hX2.2.1
    have c2 := fe_add M L heS.2 nA (fe_held M L x.eS) c1 hX2
    have c3 := fe_add M L (add_nonneg heS.2 nA) le_rfl c2 (hzero _ hT) hX3
    have c4 := fe_add M L (add_nonneg (add_nonneg heS.2 nA) le_rfl) hn0 c3 hl0 hX4
    have c5 := fe_add M L (add_nonneg (add_nonneg (add_nonneg heS.2 nA) le_rfl) hn0) hn2 c4 hl2 hX
    simp only [add_zero] at c5
    exact deact M L nb1 c5 h (by norm_num)
  have hD2 : (deactivatedCharges x f none).2.1.InRange M L →
      base.2.1 ≤ (deactivatedCharges x f none).2.1.num M L := by
    intro h
    have hX : ((kappa9 * FloatExpr.held x.eG + (longHarmonicTerms none x).h1) * FloatExpr.held f.L
        + (tailPerp x f).2.1).InRange M L := h.1.2.1.1
    have hX2 := hX.1
    have hX1 := hX2.1
    have hT := htail.2.1 hX.2.1
    have c1 := fe_mul M L hk9 heG.2 hkl (fe_held M L x.eG) hX1.1
    have c2 := fe_add M L (mul_nonneg hk9 heG.2) hn1 c1 hl1 hX1
    have c3 := fe_mul M L nk hL'.le c2 (fe_held M L f.L) hX2
    have c4 := fe_add M L (mul_nonneg nk hL'.le) le_rfl c3 (hzero _ hT) hX
    simp only [add_zero] at c4
    exact deact M L nb2 c4 h (by norm_num)
  have hD3 : (deactivatedCharges x f none).2.2.InRange M L →
      base.2.2 ≤ (deactivatedCharges x f none).2.2.num M L := by
    intro h
    have hX : ((kappa9 * FloatExpr.held x.eG + (longHarmonicTerms none x).h1) / FloatExpr.held f.ell
        + 2 * FloatExpr.held f.upsilon * FloatExpr.sq (FloatExpr.held x.eO)
        + (tailPerp x f).2.2 + (longHarmonicTerms none x).h3).InRange M L := h.1.2.1.1
    have hX4 := hX.1
    have hX3 := hX4.1
    have hX2 := hX3.1
    have hX1 := hX2.1
    have hT := htail.2.2 hX4.2.1
    have c1 := fe_mul M L hk9 heG.2 hkl (fe_held M L x.eG) hX1.1
    have c2 := fe_add M L (mul_nonneg hk9 heG.2) hn1 c1 hl1 hX1
    have c3 := fe_div M L nk hell' c2 hX2
    have c4 := fe_two_sq M L hO hup heO.1 hdO hX3.2.1
    have c5 := fe_add M L (div_nonneg nk hell'.le) nB c3 c4 hX3
    have c6 := fe_add M L (add_nonneg (div_nonneg nk hell'.le) nB) le_rfl c5 (hzero _ hT) hX4
    have c7 := fe_add M L (add_nonneg (add_nonneg (div_nonneg nk hell'.le) nB) le_rfl) hn3 c6 hl3 hX
    simp only [add_zero] at c7
    exact deact M L nb3 c7 h (by norm_num)

  have nS : ∀ y ∈ classes, 0 ≤ y.S.val / beta.val + 2 * ups.val * y.W.val ^ 2 := by
    intro y hy
    exact add_nonneg (div_nonneg (hcl y hy).2.1 hbeta.le)
      (mul_nonneg (mul_nonneg (by norm_num) hups) (sq_nonneg _))
  have nG : ∀ y ∈ classes,
      0 ≤ (1 / 2 : ℝ) * y.kappa.val * y.G.val * halfWidth.val / beta.val := by
    intro y hy
    obtain ⟨_, _, _, hG, _, _, _, _, _, _, _, hkap⟩ := hcl y hy
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hkap) hG) hw.le) hbeta.le
  have nO : ∀ y ∈ classes, 0 ≤ (1 / 2 : ℝ) * y.kappa.val * y.G.val / halfWidth.val / beta.val +
      2 * ups.val * y.O.val ^ 2 := by
    intro y hy
    obtain ⟨_, _, _, hG, _, _, _, _, _, _, _, hkap⟩ := hcl y hy
    exact add_nonneg (div_nonneg (div_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hkap) hG) hw.le) hbeta.le)
      (mul_nonneg (mul_nonneg (by norm_num) hups) (sq_nonneg _))
  have nsum : ∀ ex : ClassNumbers → ℝ, (∀ y ∈ classes, 0 ≤ ex y) → 0 ≤ (classes.map ex).sum := by
    intro ex hex
    apply List.sum_nonneg
    intro r hr
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hr
    exact hex y hy
  refine ⟨rowEntry M L hO (nsum _ nS) nb1 ?_ hD1 hr1, rowEntry M L hO (nsum _ nG) nb2 ?_ hD2 hr2,
    rowEntry M L hO (nsum _ nO) nb3 ?_ hD3 hr3⟩
  · intro h
    refine classSum M L cs classes _ _ hlen nS (fun y hy ht => ?_) h
    obtain ⟨_, hS, _, _, hWf, _, hWd, _, _, _, _, _⟩ := hcl y hy
    have c1 := fe_div M L hS hbeta (fe_held M L y.S) ht.1
    have c2 := fe_two_sq M L hO hups hWf hWd ht.2.1
    exact fe_add M L (div_nonneg hS hbeta.le)
      (mul_nonneg (mul_nonneg (by norm_num) hups) (sq_nonneg _)) c1 c2 ht
  · intro h
    refine classSum M L cs classes _ _ hlen nG (fun y hy ht => ?_) h
    obtain ⟨_, _, _, hG, _, _, _, _, _, _, _, hkap⟩ := hcl y hy
    have n1 : (0 : ℝ) ≤ 1 / 2 * y.kappa.val := mul_nonneg (by norm_num) hkap
    have n2 := mul_nonneg n1 hG
    have n3 := mul_nonneg n2 hw.le
    have c1 := fe_mul M L (by norm_num) hkap (fe_half M L) (fe_held M L y.kappa) ht.1.1.1
    have c2 := fe_mul M L n1 hG c1 (fe_held M L y.G) ht.1.1
    have c3 := fe_mul M L n2 hw.le c2 (fe_held M L halfWidth) ht.1
    have c4 := fe_div M L n3 hbeta c3 ht
    exact hasLower_mono (div_nonneg n3 hbeta.le) (by norm_num) c4
  · intro h
    refine classSum M L cs classes _ _ hlen nO (fun y hy ht => ?_) h
    obtain ⟨_, _, _, hG, _, _, _, hOf, _, hOd, _, hkap⟩ := hcl y hy
    have n1 : (0 : ℝ) ≤ 1 / 2 * y.kappa.val := mul_nonneg (by norm_num) hkap
    have n2 := mul_nonneg n1 hG
    have n3 := div_nonneg n2 hw.le
    have c1 := fe_mul M L (by norm_num) hkap (fe_half M L) (fe_held M L y.kappa) ht.1.1.1.1
    have c2 := fe_mul M L n1 hG c1 (fe_held M L y.G) ht.1.1.1
    have c3 := fe_div M L n2 hw c2 ht.1.1
    have c4 := fe_div M L n3 hbeta c3 ht.1
    have c5 := fe_two_sq M L hO hups hOf hOd ht.2.1
    exact fe_add M L (div_nonneg n3 hbeta.le)
      (mul_nonneg (mul_nonneg (by norm_num) hups) (sq_nonneg _)) c4 c5 ht

end NSOrbit
