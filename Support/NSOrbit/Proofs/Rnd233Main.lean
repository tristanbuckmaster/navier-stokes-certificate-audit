import NSOrbit.Statements.Rnd3aC
import NSOrbit.Proofs.Rnd01Main
import NSOrbit.Proofs.Rnd244Main
import NSOrbit.Proofs.Rnd245Main

open scoped BigOperators Classical ComplexConjugate

namespace NSOrbit

open NSOrbit.Rnd3a

namespace Rnd233Main

private lemma u_pos : (0 : ℝ) < u := by unfold u; positivity

private lemma etaMin_pos : (0 : ℝ) < etaMin := by unfold etaMin; positivity

private lemma h0_pos : (0 : ℝ) < etaMin / 2 := by linarith [etaMin_pos]

private lemma roundRNVal_isFin_val (M : ArithModel) {x v : ℝ} {hv : IsFloat64 v}
    (h : roundRNVal M.rn M.rn_mem x = .finite v hv) : v = M.rn x := by
  unfold roundRNVal at h
  split_ifs at h
  cases h; rfl

private lemma rn_abs_err_le (M : ArithModel) (x : ℝ) :
    |M.rn x - x| ≤ u * |x| + etaMin / 2 := by
  have h := ((rnd_01 M).2.2.2.1 x).2
  exact le_trans h (max_le (by linarith [etaMin_pos])
    (by linarith [mul_nonneg u_pos.le (abs_nonneg x)]))

private lemma add_rn_val_err (M : ArithModel) {a b : Float64Val}
    (ha : a.IsFin) (hb : b.IsFin) (hres : (M.add_rn a b).IsFin) :
    |(M.add_rn a b).val - (a.val + b.val)| ≤ u * |a.val + b.val| := by
  cases a with
  | posInf => exact absurd ha (by simp [Float64Val.IsFin])
  | negInf => exact absurd ha (by simp [Float64Val.IsFin])
  | nan => exact absurd ha (by simp [Float64Val.IsFin])
  | finite av hav =>
  cases b with
  | posInf => exact absurd hb (by simp [Float64Val.IsFin])
  | negInf => exact absurd hb (by simp [Float64Val.IsFin])
  | nan => exact absurd hb (by simp [Float64Val.IsFin])
  | finite bv hbv =>
    rw [M.add_rn_eq] at hres ⊢
    simp only [ieeeAdd] at hres ⊢
    cases hr : roundRNVal M.rn M.rn_mem (av + bv) with
    | finite rv hrv =>
      rw [Float64Val.val, Float64Val.val, Float64Val.val, roundRNVal_isFin_val M hr]
      have h := (rnd_01 M).2.2.2.2 av bv hav.1 hbv.1
      rw [abs_sub_comm]
      exact h.2.2.1
    | posInf => simp [hr, Float64Val.IsFin] at hres
    | negInf => simp [hr, Float64Val.IsFin] at hres
    | nan => simp [hr, Float64Val.IsFin] at hres

private lemma sub_rn_val_err (M : ArithModel) {a b : Float64Val}
    (ha : a.IsFin) (hb : b.IsFin) (hres : (M.sub_rn a b).IsFin) :
    |(M.sub_rn a b).val - (a.val - b.val)| ≤ u * |a.val - b.val| := by
  cases a with
  | posInf => exact absurd ha (by simp [Float64Val.IsFin])
  | negInf => exact absurd ha (by simp [Float64Val.IsFin])
  | nan => exact absurd ha (by simp [Float64Val.IsFin])
  | finite av hav =>
  cases b with
  | posInf => exact absurd hb (by simp [Float64Val.IsFin])
  | negInf => exact absurd hb (by simp [Float64Val.IsFin])
  | nan => exact absurd hb (by simp [Float64Val.IsFin])
  | finite bv hbv =>
    rw [M.sub_rn_eq] at hres ⊢
    simp only [ieeeAdd, Float64Val.neg] at hres ⊢
    cases hr : roundRNVal M.rn M.rn_mem (av + -bv) with
    | finite rv hrv =>
      rw [Float64Val.val, Float64Val.val, Float64Val.val, roundRNVal_isFin_val M hr]
      have hnbv : IsFloat64Unbounded (-bv) := by
        rcases hbv.1 with ⟨m, e, hm, he, rfl⟩
        exact ⟨-m, e, by simpa using hm, he, by push_cast; ring⟩
      have h := (rnd_01 M).2.2.2.2 av (-bv) hav.1 hnbv
      have hsub : av + -bv = av - bv := by ring
      rw [hsub] at h ⊢
      rw [abs_sub_comm]
      exact h.2.2.1
    | posInf => simp [hr, Float64Val.IsFin] at hres
    | negInf => simp [hr, Float64Val.IsFin] at hres
    | nan => simp [hr, Float64Val.IsFin] at hres

private lemma mul_rn_val_err (M : ArithModel) {a b : Float64Val}
    (ha : a.IsFin) (hb : b.IsFin) (hres : (M.mul_rn a b).IsFin) :
    |(M.mul_rn a b).val - a.val * b.val| ≤ u * |a.val * b.val| + etaMin / 2 := by
  cases a with
  | posInf => exact absurd ha (by simp [Float64Val.IsFin])
  | negInf => exact absurd ha (by simp [Float64Val.IsFin])
  | nan => exact absurd ha (by simp [Float64Val.IsFin])
  | finite av hav =>
  cases b with
  | posInf => exact absurd hb (by simp [Float64Val.IsFin])
  | negInf => exact absurd hb (by simp [Float64Val.IsFin])
  | nan => exact absurd hb (by simp [Float64Val.IsFin])
  | finite bv hbv =>
    rw [M.mul_rn_eq] at hres ⊢
    simp only [ieeeMul] at hres ⊢
    cases hr : roundRNVal M.rn M.rn_mem (av * bv) with
    | finite rv hrv =>
      rw [Float64Val.val, Float64Val.val, Float64Val.val, roundRNVal_isFin_val M hr]
      exact rn_abs_err_le M (av * bv)
    | posInf => simp [hr, Float64Val.IsFin] at hres
    | negInf => simp [hr, Float64Val.IsFin] at hres
    | nan => simp [hr, Float64Val.IsFin] at hres

private lemma add_rn_self_exact (M : ArithModel) {a : Float64Val}
    (ha : a.IsFin) (hres : (M.add_rn a a).IsFin) :
    (M.add_rn a a).val = 2 * a.val := by
  cases a with
  | posInf => exact absurd ha (by simp [Float64Val.IsFin])
  | negInf => exact absurd ha (by simp [Float64Val.IsFin])
  | nan => exact absurd ha (by simp [Float64Val.IsFin])
  | finite av hav =>
    rw [M.add_rn_eq] at hres ⊢
    simp only [ieeeAdd] at hres ⊢
    cases hr : roundRNVal M.rn M.rn_mem (av + av) with
    | finite rv hrv =>
      rw [Float64Val.val, Float64Val.val, roundRNVal_isFin_val M hr]
      have hmem : IsFloat64Unbounded (av + av) := by
        rcases hav.1 with ⟨m, e, hm, he, rfl⟩
        refine ⟨m, e + 1, hm, by omega, ?_⟩
        rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; ring
      rw [(rnd_01 M).1.2.2.1 (av + av) hmem]
      ring
    | posInf => simp [hr, Float64Val.IsFin] at hres
    | negInf => simp [hr, Float64Val.IsFin] at hres
    | nan => simp [hr, Float64Val.IsFin] at hres

private lemma add_prop (M : ArithModel) {a b : Float64Val}
    (ha : a.IsFin) (hb : b.IsFin) (hres : (M.add_rn a b).IsFin)
    {ax bx Xa Xb Ea Eb K : ℝ}
    (hax : |ax| ≤ Xa) (hbx : |bx| ≤ Xb)
    (hea : |a.val - ax| ≤ K * Xa + Ea) (heb : |b.val - bx| ≤ K * Xb + Eb) :
    |(M.add_rn a b).val - (ax + bx)| ≤
      ((1 + u) * (K + 1) - 1) * (Xa + Xb) + (1 + u) * (Ea + Eb) := by
  have hr := add_rn_val_err M ha hb hres
  have h1 : |a.val + b.val - (ax + bx)| ≤ |a.val - ax| + |b.val - bx| := by
    calc |a.val + b.val - (ax + bx)| = |(a.val - ax) + (b.val - bx)| := by ring_nf
      _ ≤ |a.val - ax| + |b.val - bx| := abs_add_le _ _
  have h2 : |a.val + b.val| ≤ |ax + bx| + |a.val + b.val - (ax + bx)| := by
    calc |a.val + b.val| = |(ax + bx) + (a.val + b.val - (ax + bx))| := by ring_nf
      _ ≤ |ax + bx| + |a.val + b.val - (ax + bx)| := abs_add_le _ _
  have h3 : |ax + bx| ≤ Xa + Xb := le_trans (abs_add_le ax bx) (add_le_add hax hbx)
  have htri : |(M.add_rn a b).val - (ax + bx)| ≤
      |(M.add_rn a b).val - (a.val + b.val)| + |a.val + b.val - (ax + bx)| := by
    calc |(M.add_rn a b).val - (ax + bx)|
        = |((M.add_rn a b).val - (a.val + b.val)) + (a.val + b.val - (ax + bx))| := by ring_nf
      _ ≤ |(M.add_rn a b).val - (a.val + b.val)| + |a.val + b.val - (ax + bx)| := abs_add_le _ _
  have hu : (0 : ℝ) ≤ u := u_pos.le
  nlinarith

private lemma sub_prop (M : ArithModel) {a b : Float64Val}
    (ha : a.IsFin) (hb : b.IsFin) (hres : (M.sub_rn a b).IsFin)
    {ax bx Xa Xb Ea Eb K : ℝ}
    (hax : |ax| ≤ Xa) (hbx : |bx| ≤ Xb)
    (hea : |a.val - ax| ≤ K * Xa + Ea) (heb : |b.val - bx| ≤ K * Xb + Eb) :
    |(M.sub_rn a b).val - (ax - bx)| ≤
      ((1 + u) * (K + 1) - 1) * (Xa + Xb) + (1 + u) * (Ea + Eb) := by
  have hr := sub_rn_val_err M ha hb hres
  have h1 : |a.val - b.val - (ax - bx)| ≤ |a.val - ax| + |b.val - bx| := by
    calc |a.val - b.val - (ax - bx)| = |(a.val - ax) + (-(b.val - bx))| := by ring_nf
      _ ≤ |a.val - ax| + |-(b.val - bx)| := abs_add_le _ _
      _ = |a.val - ax| + |b.val - bx| := by rw [abs_neg]
  have h2 : |a.val - b.val| ≤ |ax - bx| + |a.val - b.val - (ax - bx)| := by
    calc |a.val - b.val| = |(ax - bx) + (a.val - b.val - (ax - bx))| := by ring_nf
      _ ≤ |ax - bx| + |a.val - b.val - (ax - bx)| := abs_add_le _ _
  have h3 : |ax - bx| ≤ Xa + Xb := le_trans (abs_sub ax bx) (add_le_add hax hbx)
  have htri : |(M.sub_rn a b).val - (ax - bx)| ≤
      |(M.sub_rn a b).val - (a.val - b.val)| + |a.val - b.val - (ax - bx)| := by
    calc |(M.sub_rn a b).val - (ax - bx)|
        = |((M.sub_rn a b).val - (a.val - b.val)) + (a.val - b.val - (ax - bx))| := by ring_nf
      _ ≤ |(M.sub_rn a b).val - (a.val - b.val)| + |a.val - b.val - (ax - bx)| := abs_add_le _ _
  have hu : (0 : ℝ) ≤ u := u_pos.le
  nlinarith

private lemma mul_prop_exact_right (M : ArithModel) {a b : Float64Val}
    (ha : a.IsFin) (hb : b.IsFin) (hres : (M.mul_rn a b).IsFin)
    {ax Xa Ea K : ℝ}
    (hax : |ax| ≤ Xa) (hea : |a.val - ax| ≤ K * Xa + Ea) :
    |(M.mul_rn a b).val - ax * b.val| ≤
      ((1 + u) * (K + 1) - 1) * (Xa * |b.val|) + ((1 + u) * Ea * |b.val| + etaMin / 2) := by
  have hr := mul_rn_val_err M ha hb hres
  have h1 : |a.val * b.val - ax * b.val| = |a.val - ax| * |b.val| := by
    rw [← sub_mul, abs_mul]
  have h2 : |a.val * b.val| ≤ |ax * b.val| + |a.val * b.val - ax * b.val| := by
    calc |a.val * b.val| = |ax * b.val + (a.val * b.val - ax * b.val)| := by ring_nf
      _ ≤ |ax * b.val| + |a.val * b.val - ax * b.val| := abs_add_le _ _
  have h3 : |ax * b.val| ≤ Xa * |b.val| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hax (abs_nonneg _)
  have htri : |(M.mul_rn a b).val - ax * b.val| ≤
      |(M.mul_rn a b).val - a.val * b.val| + |a.val * b.val - ax * b.val| := by
    calc |(M.mul_rn a b).val - ax * b.val|
        = |((M.mul_rn a b).val - a.val * b.val) + (a.val * b.val - ax * b.val)| := by ring_nf
      _ ≤ |(M.mul_rn a b).val - a.val * b.val| + |a.val * b.val - ax * b.val| := abs_add_le _ _
  have h4 : |a.val - ax| * |b.val| ≤ (K * Xa + Ea) * |b.val| :=
    mul_le_mul_of_nonneg_right hea (abs_nonneg _)
  have hu : (0 : ℝ) ≤ u := u_pos.le
  nlinarith

private lemma modsq_err (M : ArithModel) (z : CF) (hz : z.IsFin)
    (hsx : (M.mul_rn z.1 z.1).IsFin) (hsy : (M.mul_rn z.2 z.2).IsFin)
    (hm : (M.add_rn (M.mul_rn z.1 z.1) (M.mul_rn z.2 z.2)).IsFin) :
    |(M.add_rn (M.mul_rn z.1 z.1) (M.mul_rn z.2 z.2)).val - ‖z.val‖ ^ 2| ≤
      ((1 + u) ^ 2 - 1) * ‖z.val‖ ^ 2 + 2 * (1 + u) * (etaMin / 2) := by
  have hx := mul_rn_val_err M hz.1 hz.1 hsx
  have hy := mul_rn_val_err M hz.2 hz.2 hsy
  rw [abs_of_nonneg (mul_self_nonneg z.1.val)] at hx
  rw [abs_of_nonneg (mul_self_nonneg z.2.val)] at hy
  have hnorm : ‖z.val‖ ^ 2 = z.1.val * z.1.val + z.2.val * z.2.val := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [CF.val]
  have hp := add_prop M hsx hsy hm
    (ax := z.1.val * z.1.val) (bx := z.2.val * z.2.val)
    (Xa := z.1.val * z.1.val) (Xb := z.2.val * z.2.val)
    (Ea := etaMin / 2) (Eb := etaMin / 2) (K := u)
    (by rw [abs_of_nonneg (mul_self_nonneg _)])
    (by rw [abs_of_nonneg (mul_self_nonneg _)])
    hx hy
  rw [← hnorm] at hp
  linarith

private lemma minor3_err (M : ArithModel) (d1 d2 d3 : Float64Val) (e12 e13 e23 : CF)
    (hd1 : d1.IsFin) (hd2 : d2.IsFin) (hd3 : d3.IsFin)
    (he12 : e12.IsFin) (he13 : e13.IsFin) (he23 : e23.IsFin)
    (hall : ∀ w ∈ (hermitianValues M d1 d2 d3 e12 e13 e23).all, w.IsFin) :
    let v := hermitianValues M d1 d2 d3 e12 e13 e23
    let D := d1.val * d2.val * d3.val + 2 * (e12.val * e23.val * conj e13.val).re -
      d1.val * ‖e23.val‖ ^ 2 - d2.val * ‖e13.val‖ ^ 2 - d3.val * ‖e12.val‖ ^ 2
    |v.minor3.val - D| ≤
      (801 / 100 : ℝ) * u * minorsScale d1 d2 d3 e12 e13 e23 +
      12 * (etaMin / 2) * (minorsSize d1 d2 d3 e12 e13 e23 + 1) := by
  set v := hermitianValues M d1 d2 d3 e12 e13 e23
  set Y := minorsSize d1 d2 d3 e12 e13 e23
  set S := minorsScale d1 d2 d3 e12 e13 e23
  let h0 := etaMin / 2
  have hY_nn : 0 ≤ Y := le_trans (abs_nonneg d1.val)
    (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hd1Y : |d1.val| ≤ Y :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hd2Y : |d2.val| ≤ Y :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hd3Y : |d3.val| ≤ Y :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  have he13Y : e13.norm1 ≤ Y :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))

  have fin_of : ∀ w ∈ v.all, w.IsFin := hall
  have hsq12x : v.sq12x.IsFin := fin_of _ (by simp [HermitianValues.all])
  have hsq12y : v.sq12y.IsFin := fin_of _ (by simp [HermitianValues.all])
  have hm12 : v.m12.IsFin := fin_of _ (by simp [HermitianValues.all])
  have hsq13x : v.sq13x.IsFin := fin_of _ (by simp [HermitianValues.all])
  have hsq13y : v.sq13y.IsFin := fin_of _ (by simp [HermitianValues.all])
  have hm13 : v.m13.IsFin := fin_of _ (by simp [HermitianValues.all])
  have hsq23x : v.sq23x.IsFin := fin_of _ (by simp [HermitianValues.all])
  have hsq23y : v.sq23y.IsFin := fin_of _ (by simp [HermitianValues.all])
  have hm23 : v.m23.IsFin := fin_of _ (by simp [HermitianValues.all])
  have hd12 : v.d12.IsFin := fin_of _ (by simp [HermitianValues.all])
  have hp1 : v.p1.IsFin := fin_of _ (by simp [HermitianValues.all])
  have hp2 : v.p2.IsFin := fin_of _ (by simp [HermitianValues.all])
  have hb1 : v.bracket1.IsFin := fin_of _ (by simp [HermitianValues.all])
  have ht1 : v.term1.IsFin := fin_of _ (by simp [HermitianValues.all])
  have hp3 : v.p3.IsFin := fin_of _ (by simp [HermitianValues.all])
  have hp4 : v.p4.IsFin := fin_of _ (by simp [HermitianValues.all])
  have hb2 : v.bracket2.IsFin := fin_of _ (by simp [HermitianValues.all])
  have ht2 : v.term2.IsFin := fin_of _ (by simp [HermitianValues.all])
  have htri : v.triple.IsFin := fin_of _ (by simp [HermitianValues.all])
  have hd123 : v.d123.IsFin := fin_of _ (by simp [HermitianValues.all])
  have hw1 : v.w1.IsFin := fin_of _ (by simp [HermitianValues.all])
  have hw2 : v.w2.IsFin := fin_of _ (by simp [HermitianValues.all])
  have hw3 : v.w3.IsFin := fin_of _ (by simp [HermitianValues.all])
  have htwice : v.twice.IsFin := fin_of _ (by simp [HermitianValues.all])
  have ha0 : v.a0.IsFin := fin_of _ (by simp [HermitianValues.all])
  have ha1 : v.a1.IsFin := fin_of _ (by simp [HermitianValues.all])
  have ha2 : v.a2.IsFin := fin_of _ (by simp [HermitianValues.all])
  have hmin3 : v.minor3.IsFin := fin_of _ (by simp [HermitianValues.all])
  have h1u : (0 : ℝ) ≤ 1 + u := by linarith [u_pos]
  have hh0 : (0 : ℝ) ≤ h0 := h0_pos.le

  have hd12_err : |v.d12.val - d1.val * d2.val| ≤ u * |d1.val * d2.val| + h0 :=
    mul_rn_val_err M hd1 hd2 hd12
  have hd123_err : |v.d123.val - d1.val * d2.val * d3.val| ≤
      ((1 + u) ^ 2 - 1) * |d1.val * d2.val * d3.val| + ((1 + u) * Y + 1) * h0 := by
    have h := mul_prop_exact_right M hd12 hd3 hd123 (ax := d1.val * d2.val)
      (Xa := |d1.val * d2.val|) (Ea := h0) (K := u) le_rfl hd12_err
    change |v.d123.val - d1.val * d2.val * d3.val| ≤ _ at h
    have habs : |d1.val * d2.val| * |d3.val| = |d1.val * d2.val * d3.val| := by rw [← abs_mul]
    rw [habs] at h
    have hle : (1 + u) * h0 * |d3.val| + h0 ≤ ((1 + u) * Y + 1) * h0 := by
      have hsub : ((1 + u) * Y + 1) * h0 - ((1 + u) * h0 * |d3.val| + h0) =
          (1 + u) * h0 * (Y - |d3.val|) := by ring
      have hnn : 0 ≤ (1 + u) * h0 * (Y - |d3.val|) :=
        mul_nonneg (mul_nonneg h1u hh0) (sub_nonneg.mpr hd3Y)
      linarith only [hsub, hnn]
    have hK : (1 + u) * (u + 1) - 1 = (1 + u) ^ 2 - 1 := by ring
    rw [hK] at h
    exact le_trans h (add_le_add le_rfl hle)

  set X12 := e12.norm1 * e23.norm1
  set Xtri := e12.norm1 * e13.norm1 * e23.norm1
  have hpair_le1 : ∀ (a b : CF), |a.1.val * b.1.val| + |a.2.val * b.2.val| ≤ a.norm1 * b.norm1 := by
    intro a b
    simp only [CF.norm1, abs_mul]
    have ha1 := abs_nonneg a.1.val; have ha2 := abs_nonneg a.2.val
    have hb1 := abs_nonneg b.1.val; have hb2 := abs_nonneg b.2.val
    have : (|a.1.val| + |a.2.val|) * (|b.1.val| + |b.2.val|) -
        (|a.1.val| * |b.1.val| + |a.2.val| * |b.2.val|) =
        |a.1.val| * |b.2.val| + |a.2.val| * |b.1.val| := by ring
    have hnn : 0 ≤ |a.1.val| * |b.2.val| + |a.2.val| * |b.1.val| :=
      add_nonneg (mul_nonneg ha1 hb2) (mul_nonneg ha2 hb1)
    linarith only [this, hnn]
  have hpair_le2 : ∀ (a b : CF), |a.1.val * b.2.val| + |a.2.val * b.1.val| ≤ a.norm1 * b.norm1 := by
    intro a b
    simp only [CF.norm1, abs_mul]
    have ha1 := abs_nonneg a.1.val; have ha2 := abs_nonneg a.2.val
    have hb1 := abs_nonneg b.1.val; have hb2 := abs_nonneg b.2.val
    have : (|a.1.val| + |a.2.val|) * (|b.1.val| + |b.2.val|) -
        (|a.1.val| * |b.2.val| + |a.2.val| * |b.1.val|) =
        |a.1.val| * |b.1.val| + |a.2.val| * |b.2.val| := by ring
    have hnn : 0 ≤ |a.1.val| * |b.1.val| + |a.2.val| * |b.2.val| :=
      add_nonneg (mul_nonneg ha1 hb1) (mul_nonneg ha2 hb2)
    linarith only [this, hnn]
  have hX12_1 : |e12.1.val * e23.1.val| + |e12.2.val * e23.2.val| ≤ X12 := hpair_le1 e12 e23
  have hX12_2 : |e12.1.val * e23.2.val| + |e12.2.val * e23.1.val| ≤ X12 := hpair_le2 e12 e23
  have hcoeff3 : 0 ≤ (1 + u) ^ 3 - 1 := by
    have : 1 ≤ (1 + u) ^ 3 := one_le_pow₀ (by linarith only [u_pos])
    linarith only [this]
  have hp1_err := mul_rn_val_err M he12.1 he23.1 hp1
  have hp2_err := mul_rn_val_err M he12.2 he23.2 hp2
  have hb1_err : |v.bracket1.val - (e12.1.val * e23.1.val - e12.2.val * e23.2.val)| ≤
      ((1 + u) ^ 2 - 1) * (|e12.1.val * e23.1.val| + |e12.2.val * e23.2.val|) +
      2 * (1 + u) * h0 := by
    have h := sub_prop M hp1 hp2 hb1
      (ax := e12.1.val * e23.1.val) (bx := e12.2.val * e23.2.val)
      (Xa := |e12.1.val * e23.1.val|) (Xb := |e12.2.val * e23.2.val|)
      (Ea := h0) (Eb := h0) (K := u) le_rfl le_rfl hp1_err hp2_err
    change |v.bracket1.val - (e12.1.val * e23.1.val - e12.2.val * e23.2.val)| ≤ _ at h
    have hK : (1 + u) * (u + 1) - 1 = (1 + u) ^ 2 - 1 := by ring
    rw [hK] at h
    linarith only [h]
  have ht1_err : |v.term1.val - (e12.1.val * e23.1.val - e12.2.val * e23.2.val) * e13.1.val| ≤
      ((1 + u) ^ 3 - 1) * (X12 * |e13.1.val|) + (2 * (1 + u) ^ 2 * |e13.1.val| + 1) * h0 := by
    have hax : |e12.1.val * e23.1.val - e12.2.val * e23.2.val| ≤
        |e12.1.val * e23.1.val| + |e12.2.val * e23.2.val| := abs_sub _ _
    have h := mul_prop_exact_right M hb1 he13.1 ht1
      (ax := e12.1.val * e23.1.val - e12.2.val * e23.2.val)
      (Xa := |e12.1.val * e23.1.val| + |e12.2.val * e23.2.val|)
      (Ea := 2 * (1 + u) * h0) (K := (1 + u) ^ 2 - 1) hax hb1_err
    change |v.term1.val - (e12.1.val * e23.1.val - e12.2.val * e23.2.val) * e13.1.val| ≤ _ at h
    have hK : (1 + u) * ((1 + u) ^ 2 - 1 + 1) - 1 = (1 + u) ^ 3 - 1 := by ring
    rw [hK] at h
    have hprod : ((1 + u) ^ 3 - 1) * ((|e12.1.val * e23.1.val| + |e12.2.val * e23.2.val|) * |e13.1.val|) ≤
        ((1 + u) ^ 3 - 1) * (X12 * |e13.1.val|) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hX12_1 (abs_nonneg _)) hcoeff3
    have hE : (1 + u) * (2 * (1 + u) * h0) * |e13.1.val| + etaMin / 2 =
        (2 * (1 + u) ^ 2 * |e13.1.val| + 1) * h0 := by simp only [h0]; ring
    linarith only [h, hprod, hE]
  have hp3_err := mul_rn_val_err M he12.1 he23.2 hp3
  have hp4_err := mul_rn_val_err M he12.2 he23.1 hp4
  have hb2_err : |v.bracket2.val - (e12.1.val * e23.2.val + e12.2.val * e23.1.val)| ≤
      ((1 + u) ^ 2 - 1) * (|e12.1.val * e23.2.val| + |e12.2.val * e23.1.val|) +
      2 * (1 + u) * h0 := by
    have h := add_prop M hp3 hp4 hb2
      (ax := e12.1.val * e23.2.val) (bx := e12.2.val * e23.1.val)
      (Xa := |e12.1.val * e23.2.val|) (Xb := |e12.2.val * e23.1.val|)
      (Ea := h0) (Eb := h0) (K := u) le_rfl le_rfl hp3_err hp4_err
    change |v.bracket2.val - (e12.1.val * e23.2.val + e12.2.val * e23.1.val)| ≤ _ at h
    have hK : (1 + u) * (u + 1) - 1 = (1 + u) ^ 2 - 1 := by ring
    rw [hK] at h
    linarith only [h]
  have ht2_err : |v.term2.val - (e12.1.val * e23.2.val + e12.2.val * e23.1.val) * e13.2.val| ≤
      ((1 + u) ^ 3 - 1) * (X12 * |e13.2.val|) + (2 * (1 + u) ^ 2 * |e13.2.val| + 1) * h0 := by
    have hax : |e12.1.val * e23.2.val + e12.2.val * e23.1.val| ≤
        |e12.1.val * e23.2.val| + |e12.2.val * e23.1.val| := abs_add_le _ _
    have h := mul_prop_exact_right M hb2 he13.2 ht2
      (ax := e12.1.val * e23.2.val + e12.2.val * e23.1.val)
      (Xa := |e12.1.val * e23.2.val| + |e12.2.val * e23.1.val|)
      (Ea := 2 * (1 + u) * h0) (K := (1 + u) ^ 2 - 1) hax hb2_err
    change |v.term2.val - (e12.1.val * e23.2.val + e12.2.val * e23.1.val) * e13.2.val| ≤ _ at h
    have hK : (1 + u) * ((1 + u) ^ 2 - 1 + 1) - 1 = (1 + u) ^ 3 - 1 := by ring
    rw [hK] at h
    have hprod : ((1 + u) ^ 3 - 1) * ((|e12.1.val * e23.2.val| + |e12.2.val * e23.1.val|) * |e13.2.val|) ≤
        ((1 + u) ^ 3 - 1) * (X12 * |e13.2.val|) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hX12_2 (abs_nonneg _)) hcoeff3
    have hE : (1 + u) * (2 * (1 + u) * h0) * |e13.2.val| + etaMin / 2 =
        (2 * (1 + u) ^ 2 * |e13.2.val| + 1) * h0 := by simp only [h0]; ring
    linarith only [h, hprod, hE]
  have htriple_ex : (e12.1.val * e23.1.val - e12.2.val * e23.2.val) * e13.1.val +
      (e12.1.val * e23.2.val + e12.2.val * e23.1.val) * e13.2.val =
      (e12.val * e23.val * conj e13.val).re := by
    simp only [CF.val, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have htriple_err : |v.triple.val - (e12.val * e23.val * conj e13.val).re| ≤
      ((1 + u) ^ 4 - 1) * Xtri + (2 * (1 + u) ^ 3 * Y + 2 * (1 + u)) * h0 := by
    have hax1 : |(e12.1.val * e23.1.val - e12.2.val * e23.2.val) * e13.1.val| ≤ X12 * |e13.1.val| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (le_trans (abs_sub _ _) hX12_1) (abs_nonneg _)
    have hax2 : |(e12.1.val * e23.2.val + e12.2.val * e23.1.val) * e13.2.val| ≤ X12 * |e13.2.val| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (le_trans (abs_add_le _ _) hX12_2) (abs_nonneg _)
    have h := add_prop M ht1 ht2 htri
      (ax := (e12.1.val * e23.1.val - e12.2.val * e23.2.val) * e13.1.val)
      (bx := (e12.1.val * e23.2.val + e12.2.val * e23.1.val) * e13.2.val)
      (Xa := X12 * |e13.1.val|) (Xb := X12 * |e13.2.val|)
      (Ea := (2 * (1 + u) ^ 2 * |e13.1.val| + 1) * h0)
      (Eb := (2 * (1 + u) ^ 2 * |e13.2.val| + 1) * h0)
      (K := (1 + u) ^ 3 - 1) hax1 hax2 ht1_err ht2_err
    change |v.triple.val - _| ≤ _ at h
    rw [htriple_ex] at h
    have hK : (1 + u) * ((1 + u) ^ 3 - 1 + 1) - 1 = (1 + u) ^ 4 - 1 := by ring
    rw [hK] at h
    have hsumX : X12 * |e13.1.val| + X12 * |e13.2.val| = Xtri := by
      simp only [X12, Xtri, CF.norm1]; ring
    rw [hsumX] at h
    have hE_eq : (1 + u) * ((2 * (1 + u) ^ 2 * |e13.1.val| + 1) * h0 +
        (2 * (1 + u) ^ 2 * |e13.2.val| + 1) * h0) =
        (2 * (1 + u) ^ 3 * (|e13.1.val| + |e13.2.val|) + 2 * (1 + u)) * h0 := by ring
    have hE_le : (2 * (1 + u) ^ 3 * (|e13.1.val| + |e13.2.val|) + 2 * (1 + u)) * h0 ≤
        (2 * (1 + u) ^ 3 * Y + 2 * (1 + u)) * h0 := by
      have hc : 0 ≤ 2 * (1 + u) ^ 3 := by positivity
      have h1 : 2 * (1 + u) ^ 3 * (|e13.1.val| + |e13.2.val|) ≤ 2 * (1 + u) ^ 3 * Y :=
        mul_le_mul_of_nonneg_left he13Y hc
      exact mul_le_mul_of_nonneg_right (by linarith only [h1]) hh0
    linarith only [h, hE_eq, hE_le]
  have htwice_err : |v.twice.val - 2 * (e12.val * e23.val * conj e13.val).re| ≤
      ((1 + u) ^ 4 - 1) * (2 * Xtri) + (4 * (1 + u) ^ 3 * Y + 4 * (1 + u)) * h0 := by
    have htw : v.twice.val = 2 * v.triple.val := add_rn_self_exact M htri htwice
    rw [htw]
    have heq : 2 * v.triple.val - 2 * (e12.val * e23.val * conj e13.val).re =
        2 * (v.triple.val - (e12.val * e23.val * conj e13.val).re) := by ring
    rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith

  have hm23_err := modsq_err M e23 he23 hsq23x hsq23y hm23
  have hm13_err := modsq_err M e13 he13 hsq13x hsq13y hm13
  have hm12_err := modsq_err M e12 he12 hsq12x hsq12y hm12
  have hw_err : ∀ (d m : Float64Val) (z : CF),
      d.IsFin → m.IsFin → (M.mul_rn d m).IsFin → |d.val| ≤ Y →
      |m.val - ‖z.val‖ ^ 2| ≤ ((1 + u) ^ 2 - 1) * ‖z.val‖ ^ 2 + 2 * (1 + u) * h0 →
      |(M.mul_rn d m).val - d.val * ‖z.val‖ ^ 2| ≤
        ((1 + u) ^ 3 - 1) * (|d.val| * ‖z.val‖ ^ 2) + (2 * (1 + u) ^ 2 * Y + 1) * h0 := by
    intro d m z hd hm_f hres hdY hm_e
    have hcomm : M.mul_rn d m = M.mul_rn m d := by
      cases d with
      | posInf => exact absurd hd (by simp [Float64Val.IsFin])
      | negInf => exact absurd hd (by simp [Float64Val.IsFin])
      | nan => exact absurd hd (by simp [Float64Val.IsFin])
      | finite dv hdv =>
      cases m with
      | posInf => exact absurd hm_f (by simp [Float64Val.IsFin])
      | negInf => exact absurd hm_f (by simp [Float64Val.IsFin])
      | nan => exact absurd hm_f (by simp [Float64Val.IsFin])
      | finite mv hmv =>
        rw [M.mul_rn_eq, M.mul_rn_eq]; simp [ieeeMul, mul_comm]
    rw [hcomm] at hres ⊢
    have h := mul_prop_exact_right M hm_f hd hres
      (ax := ‖z.val‖ ^ 2) (Xa := ‖z.val‖ ^ 2)
      (Ea := 2 * (1 + u) * h0) (K := (1 + u) ^ 2 - 1)
      (by rw [abs_of_nonneg (sq_nonneg _)]) hm_e
    have hK : (1 + u) * ((1 + u) ^ 2 - 1 + 1) - 1 = (1 + u) ^ 3 - 1 := by ring
    rw [hK] at h
    rw [mul_comm (‖z.val‖ ^ 2) d.val, mul_comm (‖z.val‖ ^ 2) |d.val|] at h
    have hE_le : (1 + u) * (2 * (1 + u) * h0) * |d.val| + etaMin / 2 ≤
        (2 * (1 + u) ^ 2 * Y + 1) * h0 := by
      have hsub : (2 * (1 + u) ^ 2 * Y + 1) * h0 - ((1 + u) * (2 * (1 + u) * h0) * |d.val| + etaMin / 2) =
          2 * (1 + u) ^ 2 * h0 * (Y - |d.val|) := by simp only [h0]; ring
      have hnn : 0 ≤ 2 * (1 + u) ^ 2 * h0 * (Y - |d.val|) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg h1u 2)) hh0) (sub_nonneg.mpr hdY)
      linarith only [hsub, hnn]
    linarith only [h, hE_le]
  have hw1_err := hw_err d1 v.m23 e23 hd1 hm23 hw1 hd1Y hm23_err
  have hw2_err := hw_err d2 v.m13 e13 hd2 hm13 hw2 hd2Y hm13_err
  have hw3_err := hw_err d3 v.m12 e12 hd3 hm12 hw3 hd3Y hm12_err

  set T1 := |d1.val * d2.val * d3.val|
  set T2 := 2 * Xtri
  set T3 := |d1.val| * ‖e23.val‖ ^ 2
  set T4 := |d2.val| * ‖e13.val‖ ^ 2
  set T5 := |d3.val| * ‖e12.val‖ ^ 2
  have hS_eq : T1 + T2 + T3 + T4 + T5 = S := by
    simp only [T1, T2, T3, T4, T5, Xtri, S, minorsScale]; ring
  have hT1_nn : 0 ≤ T1 := abs_nonneg _
  have hT2_nn : 0 ≤ T2 := by simp only [T2, Xtri, CF.norm1]; positivity
  have hT3_nn : 0 ≤ T3 := by positivity
  have hT4_nn : 0 ≤ T4 := by positivity
  have hT5_nn : 0 ≤ T5 := by positivity
  have htri_abs : |2 * (e12.val * e23.val * conj e13.val).re| ≤ T2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    calc |(e12.val * e23.val * conj e13.val).re|
        ≤ ‖e12.val * e23.val * conj e13.val‖ := Complex.abs_re_le_norm _
      _ = ‖e12.val‖ * ‖e23.val‖ * ‖e13.val‖ := by
          rw [norm_mul, norm_mul, RCLike.norm_conj]
      _ ≤ e12.norm1 * e23.norm1 * e13.norm1 := by
          have hnorm1_ge : ∀ z : CF, ‖z.val‖ ≤ z.norm1 := fun z => by
            have := Complex.norm_le_abs_re_add_abs_im z.val
            simpa [CF.val, CF.norm1] using this
          exact mul_le_mul (mul_le_mul (hnorm1_ge e12) (hnorm1_ge e23) (norm_nonneg _)
              (by simp [CF.norm1]; positivity))
            (hnorm1_ge e13) (norm_nonneg _) (by simp [CF.norm1]; positivity)
      _ = Xtri := by ring
  have hw1_abs : |d1.val * ‖e23.val‖ ^ 2| ≤ T3 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖e23.val‖)]
  have hw2_abs : |d2.val * ‖e13.val‖ ^ 2| ≤ T4 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖e13.val‖)]
  have hw3_abs : |d3.val * ‖e12.val‖ ^ 2| ≤ T5 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖e12.val‖)]

  have hK4_ge2 : (1 + u) ^ 2 - 1 ≤ (1 + u) ^ 4 - 1 := by
    have : (1 + u) ^ 2 ≤ (1 + u) ^ 4 := pow_le_pow_right₀ (by linarith [u_pos]) (by norm_num)
    linarith
  have hK4_ge3 : (1 + u) ^ 3 - 1 ≤ (1 + u) ^ 4 - 1 := by
    have : (1 + u) ^ 3 ≤ (1 + u) ^ 4 := pow_le_pow_right₀ (by linarith [u_pos]) (by norm_num)
    linarith
  have hd123_err' : |v.d123.val - d1.val * d2.val * d3.val| ≤
      ((1 + u) ^ 4 - 1) * T1 + ((1 + u) * Y + 1) * h0 :=
    le_trans hd123_err (add_le_add (mul_le_mul_of_nonneg_right hK4_ge2 hT1_nn) le_rfl)
  have ha0_err : |v.a0.val - (d1.val * d2.val * d3.val + 2 * (e12.val * e23.val * conj e13.val).re)| ≤
      ((1 + u) ^ 5 - 1) * (T1 + T2) +
      (1 + u) * (((1 + u) * Y + 1) + (4 * (1 + u) ^ 3 * Y + 4 * (1 + u))) * h0 := by
    have h := add_prop M hd123 htwice ha0
      (ax := d1.val * d2.val * d3.val) (bx := 2 * (e12.val * e23.val * conj e13.val).re)
      (Xa := T1) (Xb := T2)
      (Ea := ((1 + u) * Y + 1) * h0)
      (Eb := (4 * (1 + u) ^ 3 * Y + 4 * (1 + u)) * h0)
      (K := (1 + u) ^ 4 - 1) le_rfl htri_abs hd123_err' htwice_err
    change |v.a0.val - _| ≤ _ at h
    have hK : (1 + u) * ((1 + u) ^ 4 - 1 + 1) - 1 = (1 + u) ^ 5 - 1 := by ring
    rw [hK] at h
    linarith only [h]
  have hK5_ge3 : (1 + u) ^ 3 - 1 ≤ (1 + u) ^ 5 - 1 := by
    have : (1 + u) ^ 3 ≤ (1 + u) ^ 5 := pow_le_pow_right₀ (by linarith only [u_pos]) (by norm_num)
    linarith only [this]
  have hw1_err' : |v.w1.val - d1.val * ‖e23.val‖ ^ 2| ≤
      ((1 + u) ^ 5 - 1) * T3 + (2 * (1 + u) ^ 2 * Y + 1) * h0 :=
    le_trans hw1_err (add_le_add (mul_le_mul_of_nonneg_right hK5_ge3 hT3_nn) le_rfl)
  have ha1_err : |v.a1.val - (d1.val * d2.val * d3.val + 2 * (e12.val * e23.val * conj e13.val).re -
      d1.val * ‖e23.val‖ ^ 2)| ≤
      ((1 + u) ^ 6 - 1) * (T1 + T2 + T3) +
      (1 + u) * ((1 + u) * (((1 + u) * Y + 1) + (4 * (1 + u) ^ 3 * Y + 4 * (1 + u))) +
        (2 * (1 + u) ^ 2 * Y + 1)) * h0 := by
    have h := sub_prop M ha0 hw1 ha1
      (ax := d1.val * d2.val * d3.val + 2 * (e12.val * e23.val * conj e13.val).re)
      (bx := d1.val * ‖e23.val‖ ^ 2)
      (Xa := T1 + T2) (Xb := T3)
      (Ea := (1 + u) * (((1 + u) * Y + 1) + (4 * (1 + u) ^ 3 * Y + 4 * (1 + u))) * h0)
      (Eb := (2 * (1 + u) ^ 2 * Y + 1) * h0)
      (K := (1 + u) ^ 5 - 1) (le_trans (abs_add_le _ _) (add_le_add le_rfl htri_abs))
      hw1_abs ha0_err hw1_err'
    change |v.a1.val - _| ≤ _ at h
    have hK : (1 + u) * ((1 + u) ^ 5 - 1 + 1) - 1 = (1 + u) ^ 6 - 1 := by ring
    rw [hK] at h
    linarith only [h]
  have hK6_ge3 : (1 + u) ^ 3 - 1 ≤ (1 + u) ^ 6 - 1 := by
    have : (1 + u) ^ 3 ≤ (1 + u) ^ 6 := pow_le_pow_right₀ (by linarith only [u_pos]) (by norm_num)
    linarith only [this]
  have hw2_err' : |v.w2.val - d2.val * ‖e13.val‖ ^ 2| ≤
      ((1 + u) ^ 6 - 1) * T4 + (2 * (1 + u) ^ 2 * Y + 1) * h0 :=
    le_trans hw2_err (add_le_add (mul_le_mul_of_nonneg_right hK6_ge3 hT4_nn) le_rfl)
  have ha2_err : |v.a2.val - (d1.val * d2.val * d3.val + 2 * (e12.val * e23.val * conj e13.val).re -
      d1.val * ‖e23.val‖ ^ 2 - d2.val * ‖e13.val‖ ^ 2)| ≤
      ((1 + u) ^ 7 - 1) * (T1 + T2 + T3 + T4) +
      (1 + u) * ((1 + u) * ((1 + u) * (((1 + u) * Y + 1) + (4 * (1 + u) ^ 3 * Y + 4 * (1 + u))) +
        (2 * (1 + u) ^ 2 * Y + 1)) + (2 * (1 + u) ^ 2 * Y + 1)) * h0 := by
    have hax : |d1.val * d2.val * d3.val + 2 * (e12.val * e23.val * conj e13.val).re -
        d1.val * ‖e23.val‖ ^ 2| ≤ T1 + T2 + T3 :=
      le_trans (abs_sub _ _) (add_le_add (le_trans (abs_add_le _ _) (add_le_add le_rfl htri_abs)) hw1_abs)
    have h := sub_prop M ha1 hw2 ha2
      (ax := d1.val * d2.val * d3.val + 2 * (e12.val * e23.val * conj e13.val).re -
        d1.val * ‖e23.val‖ ^ 2)
      (bx := d2.val * ‖e13.val‖ ^ 2)
      (Xa := T1 + T2 + T3) (Xb := T4)
      (Ea := (1 + u) * ((1 + u) * (((1 + u) * Y + 1) + (4 * (1 + u) ^ 3 * Y + 4 * (1 + u))) +
        (2 * (1 + u) ^ 2 * Y + 1)) * h0)
      (Eb := (2 * (1 + u) ^ 2 * Y + 1) * h0)
      (K := (1 + u) ^ 6 - 1) hax hw2_abs ha1_err hw2_err'
    change |v.a2.val - _| ≤ _ at h
    have hK : (1 + u) * ((1 + u) ^ 6 - 1 + 1) - 1 = (1 + u) ^ 7 - 1 := by ring
    rw [hK] at h
    linarith only [h]
  have hK7_ge3 : (1 + u) ^ 3 - 1 ≤ (1 + u) ^ 7 - 1 := by
    have : (1 + u) ^ 3 ≤ (1 + u) ^ 7 := pow_le_pow_right₀ (by linarith only [u_pos]) (by norm_num)
    linarith only [this]
  have hw3_err' : |v.w3.val - d3.val * ‖e12.val‖ ^ 2| ≤
      ((1 + u) ^ 7 - 1) * T5 + (2 * (1 + u) ^ 2 * Y + 1) * h0 :=
    le_trans hw3_err (add_le_add (mul_le_mul_of_nonneg_right hK7_ge3 hT5_nn) le_rfl)
  have hmin3_err : |v.minor3.val - (d1.val * d2.val * d3.val + 2 * (e12.val * e23.val * conj e13.val).re -
      d1.val * ‖e23.val‖ ^ 2 - d2.val * ‖e13.val‖ ^ 2 - d3.val * ‖e12.val‖ ^ 2)| ≤
      ((1 + u) ^ 8 - 1) * S +
      (1 + u) * ((1 + u) * ((1 + u) * ((1 + u) * (((1 + u) * Y + 1) + (4 * (1 + u) ^ 3 * Y + 4 * (1 + u))) +
        (2 * (1 + u) ^ 2 * Y + 1)) + (2 * (1 + u) ^ 2 * Y + 1)) + (2 * (1 + u) ^ 2 * Y + 1)) * h0 := by
    have hax : |d1.val * d2.val * d3.val + 2 * (e12.val * e23.val * conj e13.val).re -
        d1.val * ‖e23.val‖ ^ 2 - d2.val * ‖e13.val‖ ^ 2| ≤ T1 + T2 + T3 + T4 :=
      le_trans (abs_sub _ _)
        (add_le_add (le_trans (abs_sub _ _)
          (add_le_add (le_trans (abs_add_le _ _) (add_le_add le_rfl htri_abs)) hw1_abs)) hw2_abs)
    have h := sub_prop M ha2 hw3 hmin3
      (ax := d1.val * d2.val * d3.val + 2 * (e12.val * e23.val * conj e13.val).re -
        d1.val * ‖e23.val‖ ^ 2 - d2.val * ‖e13.val‖ ^ 2)
      (bx := d3.val * ‖e12.val‖ ^ 2)
      (Xa := T1 + T2 + T3 + T4) (Xb := T5)
      (Ea := (1 + u) * ((1 + u) * ((1 + u) * (((1 + u) * Y + 1) + (4 * (1 + u) ^ 3 * Y + 4 * (1 + u))) +
        (2 * (1 + u) ^ 2 * Y + 1)) + (2 * (1 + u) ^ 2 * Y + 1)) * h0)
      (Eb := (2 * (1 + u) ^ 2 * Y + 1) * h0)
      (K := (1 + u) ^ 7 - 1) hax hw3_abs ha2_err hw3_err'
    change |v.minor3.val - _| ≤ _ at h
    have hK : (1 + u) * ((1 + u) ^ 7 - 1 + 1) - 1 = (1 + u) ^ 8 - 1 := by ring
    rw [hK, hS_eq] at h
    linarith only [h]
  have hrel_bound : ((1 + u) ^ 8 - 1) ≤ (801 / 100 : ℝ) * u := by unfold u; norm_num
  have hS_nn : 0 ≤ S := by linarith only [hS_eq, hT1_nn, hT2_nn, hT3_nn, hT4_nn, hT5_nn]
  have hY_coeff : (1 + u) ^ 5 + 4 * (1 + u) ^ 7 + 2 * (1 + u) ^ 5 + 2 * (1 + u) ^ 4 + 2 * (1 + u) ^ 3 ≤ 12 := by
    unfold u; norm_num
  have h1_coeff : (1 + u) ^ 4 + 4 * (1 + u) ^ 5 + (1 + u) ^ 3 + (1 + u) ^ 2 + (1 + u) ≤ 12 := by
    unfold u; norm_num
  have habs_bound :
      (1 + u) * ((1 + u) * ((1 + u) * ((1 + u) * (((1 + u) * Y + 1) + (4 * (1 + u) ^ 3 * Y + 4 * (1 + u))) +
        (2 * (1 + u) ^ 2 * Y + 1)) + (2 * (1 + u) ^ 2 * Y + 1)) + (2 * (1 + u) ^ 2 * Y + 1)) * h0 ≤
      12 * h0 * (Y + 1) := by
    have hsimp :
        (1 + u) * ((1 + u) * ((1 + u) * ((1 + u) * (((1 + u) * Y + 1) + (4 * (1 + u) ^ 3 * Y + 4 * (1 + u))) +
          (2 * (1 + u) ^ 2 * Y + 1)) + (2 * (1 + u) ^ 2 * Y + 1)) + (2 * (1 + u) ^ 2 * Y + 1)) =
        ((1 + u) ^ 5 + 4 * (1 + u) ^ 7 + 2 * (1 + u) ^ 5 + 2 * (1 + u) ^ 4 + 2 * (1 + u) ^ 3) * Y +
        ((1 + u) ^ 4 + 4 * (1 + u) ^ 5 + (1 + u) ^ 3 + (1 + u) ^ 2 + (1 + u)) := by ring
    rw [hsimp]
    have hsum := add_le_add (mul_le_mul_of_nonneg_right hY_coeff hY_nn) h1_coeff
    calc _ * h0 ≤ (12 * Y + 12) * h0 := mul_le_mul_of_nonneg_right hsum hh0
      _ = 12 * h0 * (Y + 1) := by ring
  exact le_trans hmin3_err (add_le_add (mul_le_mul_of_nonneg_right hrel_bound hS_nn) habs_bound)

private lemma pow2_neg1022_le_inv_pow10_290 : (2 : ℝ) ^ (-1022 : ℤ) ≤ (1 : ℝ) / 10 ^ 290 := by
  rw [zpow_neg, one_div]
  refine inv_anti₀ (by positivity) ?_
  have h10 : (10 : ℝ) ^ 3 ≤ (2 : ℝ) ^ 10 := by norm_num
  have h1 : (10 : ℝ) ^ 290 ≤ (2 : ℝ) ^ 1022 := by
    calc (10 : ℝ) ^ 290 ≤ (10 : ℝ) ^ 291 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ = ((10 : ℝ) ^ 3) ^ 97 := by rw [← pow_mul]
      _ ≤ ((2 : ℝ) ^ 10) ^ 97 := pow_le_pow_left₀ (by positivity) h10 97
      _ = (2 : ℝ) ^ 970 := by rw [← pow_mul]
      _ ≤ (2 : ℝ) ^ 1022 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  exact_mod_cast h1

private lemma h0_le_frac_e290 : etaMin / 2 ≤ (1 / 2000 : ℝ) / 10 ^ 290 := by
  have h1 : (2 : ℝ) ^ (-1074 : ℤ) = (2 : ℝ) ^ (-52 : ℤ) * (2 : ℝ) ^ (-1022 : ℤ) := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  have h2 : (2 : ℝ) ^ (-52 : ℤ) ≤ (1 / 1000 : ℝ) := by norm_num
  unfold etaMin
  rw [h1]
  have h3 := mul_le_mul h2 pow2_neg1022_le_inv_pow10_290 (by positivity) (by norm_num)
  calc (2 : ℝ) ^ (-52 : ℤ) * (2 : ℝ) ^ (-1022 : ℤ) / 2
      ≤ ((1 / 1000 : ℝ) * (1 / 10 ^ 290)) / 2 := by linarith only [h3]
    _ = (1 / 2000 : ℝ) / 10 ^ 290 := by ring

private lemma const_step8 :
    13 * (etaMin / 2) / ((98 / 100 : ℝ) / 10 ^ 290) ≤ (1 : ℝ) / 10 ^ 32 := by
  unfold etaMin
  have hpow : (11 : ℝ) * 10 ^ 21 ≤ 10 * (2 : ℝ) ^ 70 := by norm_num
  have h15 : ((11 : ℝ) * 10 ^ 21) ^ 15 ≤ (10 * (2 : ℝ) ^ 70) ^ 15 :=
    pow_le_pow_left₀ (by positivity) hpow 15
  have hbase : 13 * (10 : ℝ) ^ 7 * 10 ^ 15 ≤ (98 / 100 : ℝ) * 2 ^ 25 * 11 ^ 15 := by norm_num
  have hsplit1 : (10 : ℝ) ^ 322 = (10 : ℝ) ^ 7 * ((10 : ℝ) ^ 21) ^ 15 := by
    rw [← pow_mul, ← pow_add]
  have hsplit2 : (2 : ℝ) ^ 1075 = (2 : ℝ) ^ 25 * ((2 : ℝ) ^ 70) ^ 15 := by
    rw [← pow_mul, ← pow_add]
  have hmain : 13 * (10 : ℝ) ^ 322 ≤ (98 / 100 : ℝ) * (2 : ℝ) ^ 1075 := by
    calc 13 * (10 : ℝ) ^ 322
        = (13 * (10 : ℝ) ^ 7) * ((10 : ℝ) ^ 21) ^ 15 := by rw [hsplit1, mul_assoc]
      _ = (13 * (10 : ℝ) ^ 7 * 10 ^ 15 * ((11 : ℝ) * 10 ^ 21) ^ 15) / (10 ^ 15 * 11 ^ 15) := by
          rw [mul_pow]; field_simp
      _ ≤ ((98 / 100 : ℝ) * 2 ^ 25 * 11 ^ 15 * (10 * (2 : ℝ) ^ 70) ^ 15) / (10 ^ 15 * 11 ^ 15) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul hbase h15 (by positivity) (by positivity)
      _ = (98 / 100 : ℝ) * (2 : ℝ) ^ 1075 := by rw [hsplit2, mul_pow]; field_simp
  have h2 : (2 : ℝ) ^ (-1074 : ℤ) / 2 = ((2 : ℝ) ^ 1075)⁻¹ := by
    have : (2 : ℝ) ^ (-1074 : ℤ) / 2 = (2 : ℝ) ^ (-1075 : ℤ) := by
      rw [div_eq_mul_inv, ← zpow_neg_one, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    rw [this, zpow_neg]; norm_cast
  have hpow322 : (10 : ℝ) ^ 32 * (10 : ℝ) ^ 290 = (10 : ℝ) ^ 322 := by rw [← pow_add]
  rw [h2, div_le_div_iff₀ (by positivity) (by positivity)]
  calc 13 * ((2 : ℝ) ^ 1075)⁻¹ * 10 ^ 32
      = (13 * (10 : ℝ) ^ 322) / ((2 : ℝ) ^ 1075 * 10 ^ 290) := by
          rw [← hpow322]; field_simp
    _ ≤ ((98 / 100 : ℝ) * (2 : ℝ) ^ 1075) / ((2 : ℝ) ^ 1075 * 10 ^ 290) :=
        div_le_div_of_nonneg_right hmain (by positivity)
    _ = 1 * ((98 / 100 : ℝ) / 10 ^ 290) := by field_simp

private lemma e290_lower (M : ArithModel) :
    (1 - u) * (1 / 10 ^ 290) ≤ (toFloat M (1 / 10 ^ 290)).val := by
  have hge := pow2_neg1022_le_inv_pow10_290
  have hpos : (0 : ℝ) < (1 : ℝ) / 10 ^ 290 := by positivity
  have herr : |M.rn (1 / 10 ^ 290) - 1 / 10 ^ 290| ≤ u * (1 / 10 ^ 290) := by
    have h := ((rnd_01 M).2.2.2.1 (1 / 10 ^ 290)).1 (Or.inl (by rwa [abs_of_pos hpos]))
    rwa [abs_of_pos hpos] at h
  have hlo : (1 - u) * (1 / 10 ^ 290) ≤ M.rn (1 / 10 ^ 290) := by
    linarith [(abs_le.mp herr).1]
  have hhi : M.rn (1 / 10 ^ 290) ≤ (1 + u) * (1 / 10 ^ 290) := by
    linarith [(abs_le.mp herr).2]
  have hpos_r : 0 < M.rn (1 / 10 ^ 290) :=
    lt_of_lt_of_le (mul_pos (by unfold u; norm_num) hpos) hlo
  have hle_om : |M.rn (1 / 10 ^ 290)| ≤ omegaMax := by
    rw [abs_of_pos hpos_r]
    have h1 : (1 + u) * (1 / 10 ^ 290) ≤ 1 := by
      have : (2 : ℝ) ≤ (10 : ℝ) ^ 290 := by
        calc (2 : ℝ) ≤ (10 : ℝ) ^ 1 := by norm_num
          _ ≤ (10 : ℝ) ^ 290 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      have hhalf : (1 : ℝ) / 10 ^ 290 ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
      have hu1 : u ≤ 1 := by unfold u; norm_num
      nlinarith
    have hom : (1 : ℝ) ≤ omegaMax := by
      unfold omegaMax
      have h1' : (1 : ℝ) ≤ (2 : ℝ) ^ (971 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
      have h2' : (2 : ℝ) ^ (971 : ℤ) + (2 : ℝ) ^ (971 : ℤ) = (2 : ℝ) ^ (972 : ℤ) := by
        calc (2 : ℝ) ^ (971 : ℤ) + (2 : ℝ) ^ (971 : ℤ)
            = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (971 : ℤ) := by rw [zpow_one]; ring
          _ = (2 : ℝ) ^ (972 : ℤ) := by
              rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
      have h3' : (2 : ℝ) ^ (972 : ℤ) ≤ (2 : ℝ) ^ (1024 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have h4' : (2 : ℝ) ^ (971 : ℤ) ≤ (2 : ℝ) ^ (1024 : ℤ) - (2 : ℝ) ^ (971 : ℤ) :=
        le_sub_iff_add_le.mpr (by rw [h2']; exact h3')
      exact le_trans h1' h4'
    linarith only [hhi, h1, hom]
  have heq : toFloat M (1 / 10 ^ 290) = .finite (M.rn (1 / 10 ^ 290)) ⟨M.rn_mem _, hle_om⟩ := by
    unfold toFloat roundRNVal
    simp only [hle_om, ↓reduceDIte]
  rw [heq]
  exact hlo

end Rnd233Main

theorem rnd_233 : RND_233 := by
  intro M d1 d2 d3 e12 e13 e23 hd1 hd2 hd3 he12 he13 he23 hpos x
  have hall := rnd_244 M d1 d2 d3 e12 e13 e23 hd1 hd2 hd3 he12 he13 he23 hpos
  rcases hpos with ⟨h1, h2, h3⟩
  have h245a := (rnd_245.1) M d1 d2 d3 e12 e13 e23 hd1 hd2 hd3 he12 he13 he23 h1 h2
  have h245b := (rnd_245.2.1) M d1 d2 d3 e12 e13 e23 hd1 hd2 hd3 he12 he13 he23 h1 h2 h3
  set v := hermitianValues M d1 d2 d3 e12 e13 e23
  set Y := minorsSize d1 d2 d3 e12 e13 e23
  set S := minorsScale d1 d2 d3 e12 e13 e23
  let h0 := etaMin / 2
  set m : ℝ := d1.val * d2.val - ‖e12.val‖ ^ 2
  set D : ℝ := d1.val * d2.val * d3.val + 2 * (e12.val * e23.val * conj e13.val).re -
    d1.val * ‖e23.val‖ ^ 2 - d2.val * ‖e13.val‖ ^ 2 - d3.val * ‖e12.val‖ ^ 2
  set c : ℂ := (d1.val : ℂ) * e23.val - conj e12.val * e13.val
  have hd1_pos : 0 < d1.val := by
    cases h : d1 with
    | finite dv hdv => simpa [h, flt, float64Zero, Float64Val.val] using h1
    | posInf => exact absurd (h ▸ hd1) (by simp [Float64Val.IsFin])
    | negInf => exact absurd (h ▸ hd1) (by simp [Float64Val.IsFin])
    | nan => exact absurd (h ▸ hd1) (by simp [Float64Val.IsFin])
  have hm_ge : (98 / 100 : ℝ) / 10 ^ 290 ≤ m := h245a.2.2.2.2.1
  have hm_pos : 0 < m := h245a.2.2.2.2.2.1
  have hY_nn : 0 ≤ Y := le_trans (abs_nonneg d1.val)
    (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hS_nn : 0 ≤ S := by
    simp only [S, minorsScale, CF.norm1]; positivity

  have hmin3_err := Rnd233Main.minor3_err M d1 d2 d3 e12 e13 e23 hd1 hd2 hd3 he12 he13 he23 hall

  have ht3_fin : v.t3.IsFin := hall _ (by simp [HermitianValues.all])
  have hmin3_fin : v.minor3.IsFin := hall _ (by simp [HermitianValues.all])
  have ht3_lt : v.t3.val < v.minor3.val := by
    cases hA : v.t3 with
    | posInf => exact absurd (hA ▸ ht3_fin) (by simp [Float64Val.IsFin])
    | negInf => exact absurd (hA ▸ ht3_fin) (by simp [Float64Val.IsFin])
    | nan => exact absurd (hA ▸ ht3_fin) (by simp [Float64Val.IsFin])
    | finite av hav =>
    cases hB : v.minor3 with
    | posInf => exact absurd (hB ▸ hmin3_fin) (by simp [Float64Val.IsFin])
    | negInf => exact absurd (hB ▸ hmin3_fin) (by simp [Float64Val.IsFin])
    | nan => exact absurd (hB ▸ hmin3_fin) (by simp [Float64Val.IsFin])
    | finite bv hbv =>
      have : flt v.t3 v.minor3 := h3
      simpa [hA, hB, flt, Float64Val.val] using this

  have hscale_lo : S * (1 - 9 * u) - 12 * h0 * (Y + 1) ≤ v.scale.val := h245b.2.2.2.2.2.2.2.2.1
  have ht3_lo : (16 * u * v.scale.val + (toFloat M (1 / 10 ^ 290)).val) * (1 - 2 * u) - h0 ≤
      v.t3.val := h245b.2.2.2.2.2.2.2.2.2
  have he290_lo := Rnd233Main.e290_lower M
  have hh0_le := Rnd233Main.h0_le_frac_e290
  have hD_lo : -13 * h0 * Y ≤ D := by
    have hD_ge_min3 : v.minor3.val - (801 / 100 : ℝ) * u * S - 12 * h0 * (Y + 1) ≤ D := by
      dsimp only at hmin3_err
      have hr := (abs_le.mp hmin3_err).2
      change v.minor3.val - D ≤ (801 / 100 : ℝ) * u * S + 12 * h0 * (Y + 1) at hr
      linarith only [hr]
    have hu_pos := Rnd233Main.u_pos
    have hh0_pos := Rnd233Main.h0_pos
    have h1 : 16 * u * (S * (1 - 9 * u) - 12 * h0 * (Y + 1)) * (1 - 2 * u) ≤
        16 * u * v.scale.val * (1 - 2 * u) := by
      have hc : 0 ≤ 16 * u * (1 - 2 * u) := by unfold u; norm_num
      have hsc := mul_le_mul_of_nonneg_left hscale_lo hc
      linarith only [hsc]
    have h2 : (99 / 100 : ℝ) / 10 ^ 290 ≤ (toFloat M (1 / 10 ^ 290)).val * (1 - 2 * u) := by
      have hcoef : (99 / 100 : ℝ) ≤ (1 - u) * (1 - 2 * u) := by unfold u; norm_num
      have hcoef2 : 0 ≤ 1 - 2 * u := by unfold u; norm_num
      have he := mul_le_mul_of_nonneg_right he290_lo hcoef2
      have hpow_pos : (0 : ℝ) ≤ 1 / 10 ^ 290 := by positivity
      calc (99 / 100 : ℝ) / 10 ^ 290 = (99 / 100 : ℝ) * (1 / 10 ^ 290) := by ring
        _ ≤ (1 - u) * (1 - 2 * u) * (1 / 10 ^ 290) := mul_le_mul_of_nonneg_right hcoef hpow_pos
        _ = (1 - u) * (1 / 10 ^ 290) * (1 - 2 * u) := by ring
        _ ≤ (toFloat M (1 / 10 ^ 290)).val * (1 - 2 * u) := he
    have hS_coef : (801 / 100 : ℝ) * u ≤ 16 * u * (1 - 9 * u) * (1 - 2 * u) := by
      unfold u; norm_num
    have hY_coef : 12 + 16 * u * 12 * (1 - 2 * u) ≤ (13 : ℝ) := by unfold u; norm_num
    have h14h0 : 14 * h0 ≤ (99 / 100 : ℝ) / 10 ^ 290 :=
      calc 14 * h0 ≤ 14 * ((1 / 2000 : ℝ) / 10 ^ 290) :=
            mul_le_mul_of_nonneg_left hh0_le (by norm_num)
        _ = (14 / 2000 : ℝ) * (1 / 10 ^ 290) := by ring
        _ ≤ (99 / 100 : ℝ) * (1 / 10 ^ 290) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = (99 / 100 : ℝ) / 10 ^ 290 := by ring
    have hS_term : (801 / 100 : ℝ) * u * S ≤ 16 * u * (1 - 9 * u) * (1 - 2 * u) * S :=
      mul_le_mul_of_nonneg_right hS_coef hS_nn
    have hY_term : (12 + 16 * u * 12 * (1 - 2 * u)) * (h0 * (Y + 1)) ≤ 13 * (h0 * (Y + 1)) :=
      mul_le_mul_of_nonneg_right hY_coef (mul_nonneg hh0_pos.le (by linarith only [hY_nn]))
    linarith only [hD_ge_min3, ht3_lt, ht3_lo, h1, h2, hS_term, hY_term, h14h0]

  have hident :
      d1.val * m * Rnd3aC.hermitianQuad d1.val d2.val d3.val e12.val e13.val e23.val x =
      m * ‖(d1.val : ℂ) * x 0 + e12.val * x 1 + e13.val * x 2‖ ^ 2 +
      ‖(m : ℂ) * x 1 + c * x 2‖ ^ 2 +
      d1.val * D * ‖x 2‖ ^ 2 := by
    simp only [Rnd3aC.hermitianQuad, m, c, D, Complex.sq_norm, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im]
    ring
  have hquad_ge : d1.val * D * ‖x 2‖ ^ 2 ≤
      d1.val * m * Rnd3aC.hermitianQuad d1.val d2.val d3.val e12.val e13.val e23.val x := by
    rw [hident]
    have ht1 : 0 ≤ m * ‖(d1.val : ℂ) * x 0 + e12.val * x 1 + e13.val * x 2‖ ^ 2 := by positivity
    have ht2 : 0 ≤ ‖(m : ℂ) * x 1 + c * x 2‖ ^ 2 := by positivity
    linarith
  have hquad_ge' : D / m * ‖x 2‖ ^ 2 ≤
      Rnd3aC.hermitianQuad d1.val d2.val d3.val e12.val e13.val e23.val x := by
    have hd1m : 0 < d1.val * m := mul_pos hd1_pos hm_pos
    have : d1.val * m * (D / m * ‖x 2‖ ^ 2) = d1.val * D * ‖x 2‖ ^ 2 := by field_simp
    nlinarith

  have hDm_lo : -Y / (10 : ℝ) ^ (32 : ℕ) ≤ D / m := by
    have hh0_pos := Rnd233Main.h0_pos
    have h13_nn : 0 ≤ 13 * h0 * Y := mul_nonneg (mul_nonneg (by norm_num) hh0_pos.le) hY_nn
    have hstep1 : (-13 * h0 * Y) / ((98 / 100 : ℝ) / 10 ^ 290) ≤ D / m := by
      calc (-13 * h0 * Y) / ((98 / 100 : ℝ) / 10 ^ 290)
          = -(13 * h0 * Y / ((98 / 100 : ℝ) / 10 ^ 290)) := by ring
        _ ≤ -(13 * h0 * Y / m) :=
            neg_le_neg (div_le_div_of_nonneg_left h13_nn (by positivity) hm_ge)
        _ = (-13 * h0 * Y) / m := by ring
        _ ≤ D / m := div_le_div_of_nonneg_right hD_lo hm_pos.le
    have hstep2 : -Y / (10 : ℝ) ^ (32 : ℕ) ≤ (-13 * h0 * Y) / ((98 / 100 : ℝ) / 10 ^ 290) := by
      have hc := Rnd233Main.const_step8
      have hmul := mul_le_mul_of_nonneg_right hc hY_nn
      calc -Y / (10 : ℝ) ^ (32 : ℕ) = -((1 / (10 : ℝ) ^ (32 : ℕ)) * Y) := by ring
        _ ≤ -((13 * h0 / ((98 / 100 : ℝ) / 10 ^ 290)) * Y) := neg_le_neg hmul
        _ = (-13 * h0 * Y) / ((98 / 100 : ℝ) / 10 ^ 290) := by ring
    exact le_trans hstep2 hstep1
  have hnorm_le : ‖x 2‖ ^ 2 ≤ ∑ i : Fin 3, ‖x i‖ ^ 2 := by
    rw [Fin.sum_univ_three]
    linarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖]
  have hnegY : -Y / (10 : ℝ) ^ (32 : ℕ) ≤ 0 := by
    have : 0 ≤ Y / (10 : ℝ) ^ (32 : ℕ) := div_nonneg hY_nn (by positivity)
    linarith
  calc -Y * (∑ i : Fin 3, ‖x i‖ ^ 2) / (10 : ℝ) ^ (32 : ℕ)
      = (-Y / (10 : ℝ) ^ (32 : ℕ)) * (∑ i : Fin 3, ‖x i‖ ^ 2) := by ring
    _ ≤ (-Y / (10 : ℝ) ^ (32 : ℕ)) * ‖x 2‖ ^ 2 :=
        mul_le_mul_of_nonpos_left hnorm_le hnegY
    _ ≤ D / m * ‖x 2‖ ^ 2 := mul_le_mul_of_nonneg_right hDm_lo (sq_nonneg _)
    _ ≤ Rnd3aC.hermitianQuad d1.val d2.val d3.val e12.val e13.val e23.val x := hquad_ge'

end NSOrbit
