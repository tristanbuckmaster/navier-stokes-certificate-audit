import Audit.holds.EnclosuresErrorsColumns
import Audit.holds.EnclosuresErrorsFloor
import Audit.holds.EnclosuresErrorsTest

/-!
# `holds/enclosures.py`: `HoldErrors.cell_errors`, the integral inside `R_3`, and all four statements together

Page: `enclosures.md`. The definitions and the statements are in `EnclosuresErrorsDefs.lean`.
-/

open NSOrbit NSOrbit.KitFloat Common Assume

namespace holds.enclosures

namespace HoldErrors.cell_errors

open err

/-! ## Inside `R_3`, lines 592-594 -/

private lemma one_dim {g : ℝ → ℝ} (hg : Continuous g) (g0 : ∀ x, 0 ≤ g x) {d : ℕ} {N : ℝ} (N0 : 0 ≤ N)
    (hN : ∫ x in (-1 : ℝ)..1, g x = N) (hb : ∀ x, -1 ≤ x → x ≤ 1 → g x ≤ ((d : ℝ) + 1) ^ 2 / 2 * N) :
    N / (2 * ((d : ℝ) + 1) ^ 2) ≤ ∫ x in (-1 : ℝ)..1, (1 - x) * g x := by
  set e : ℝ := 1 / ((d : ℝ) + 1) ^ 2 with he
  have d1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  have epos : 0 < e := by positivity
  have ele : e ≤ 1 := by rw [he, div_le_one (by positivity)]; exact one_le_pow₀ d1
  have ig : ∀ a b : ℝ, IntervalIntegrable g MeasureTheory.volume a b := fun a b => hg.intervalIntegrable a b
  have c1 : Continuous fun x : ℝ => (1 - x) * g x := (continuous_const.sub continuous_id).mul hg
  have i1 : ∀ a b : ℝ, IntervalIntegrable (fun x => (1 - x) * g x) MeasureTheory.volume a b :=
    fun a b => c1.intervalIntegrable a b
  have s1 : ∫ x in (-1 : ℝ)..1, g x = (∫ x in (-1 : ℝ)..(1 - e), g x) + ∫ x in (1 - e)..1, g x :=
    (intervalIntegral.integral_add_adjacent_intervals (ig _ _) (ig _ _)).symm
  have s2 : ∫ x in (-1 : ℝ)..1, (1 - x) * g x
      = (∫ x in (-1 : ℝ)..(1 - e), (1 - x) * g x) + ∫ x in (1 - e)..1, (1 - x) * g x :=
    (intervalIntegral.integral_add_adjacent_intervals (i1 _ _) (i1 _ _)).symm
  have top : ∫ x in (1 - e)..1, g x ≤ N / 2 := by
    have h : ∫ x in (1 - e)..1, g x ≤ ∫ _ in (1 - e)..1, ((d : ℝ) + 1) ^ 2 / 2 * N := by
      refine intervalIntegral.integral_mono_on (by linarith) (ig _ _) intervalIntegrable_const fun x hx => ?_
      exact hb x (by linarith [hx.1]) hx.2
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    refine h.trans (le_of_eq ?_)
    have : ((d : ℝ) + 1) ≠ 0 := by positivity
    rw [he]; field_simp; ring
  have low : e * ∫ x in (-1 : ℝ)..(1 - e), g x ≤ ∫ x in (-1 : ℝ)..(1 - e), (1 - x) * g x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by linarith) ((ig _ _).const_mul e) (i1 _ _) fun x hx => ?_
    exact mul_le_mul_of_nonneg_right (by linarith [hx.2]) (g0 x)
  have pos : 0 ≤ ∫ x in (1 - e)..1, (1 - x) * g x :=
    intervalIntegral.integral_nonneg (by linarith) fun x hx => mul_nonneg (by linarith [hx.2]) (g0 x)
  have h1 : N / 2 ≤ ∫ x in (-1 : ℝ)..(1 - e), g x := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 epos.le
  have e3 : e * (N / 2) = N / (2 * ((d : ℝ) + 1) ^ 2) := by
    have : ((d : ℝ) + 1) ≠ 0 := by positivity
    rw [he]; field_simp
  rw [s2, ← e3]; linarith

private lemma ortho_real {phi : ℕ → ℝ → ℝ} {d : ℕ} (hp : LegendreBasis phi d) (a : Fin (d + 1) → ℝ) :
    ∫ x in (-1 : ℝ)..1, (∑ i : Fin (d + 1), a i * phi i x) ^ 2 = ∑ i, a i ^ 2 := by
  have hc : ∀ i : Fin (d + 1), Continuous (phi i) := fun i => hp.cont i (Nat.lt_succ_iff.1 i.2)
  have e : (fun x => (∑ i : Fin (d + 1), a i * phi i x) ^ 2)
      = fun x => ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), a i * a j * (phi i x * phi j x) := by
    funext x
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have ct : ∀ i j : Fin (d + 1), Continuous fun x => a i * a j * (phi i x * phi j x) :=
    fun i j => continuous_const.mul ((hc i).mul (hc j))
  rw [e, intervalIntegral.integral_finsetSum fun i _ =>
    (continuous_finsetSum _ fun j _ => ct i j).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finsetSum fun j _ => (ct i j).intervalIntegrable _ _]
  have : ∀ j : Fin (d + 1), ∫ x in (-1 : ℝ)..1, a i * a j * (phi i x * phi j x)
      = if i = j then a i * a i else 0 := by
    intro j
    rw [intervalIntegral.integral_const_mul,
      hp.ortho i (Nat.lt_succ_iff.1 i.2) j (Nat.lt_succ_iff.1 j.2)]
    by_cases h : i = j
    · subst h; simp
    · rw [if_neg h, if_neg fun c => h (Fin.ext c), mul_zero]
  simp only [this, Finset.sum_ite_eq, Finset.mem_univ, if_true, sq]

/-- A combination of the basis: its norm in `L^2` and its size. -/
private lemma ortho_complex {phi : ℕ → ℝ → ℝ} {d : ℕ} (hp : LegendreBasis phi d) (a : Fin (d + 1) → ℂ) :
    Continuous (fun x => ‖∑ i : Fin (d + 1), a i * ((phi i x : ℝ) : ℂ)‖ ^ 2) ∧
    ∫ x in (-1 : ℝ)..1, ‖∑ i : Fin (d + 1), a i * ((phi i x : ℝ) : ℂ)‖ ^ 2 = ∑ i, ‖a i‖ ^ 2 ∧
    ∀ x, -1 ≤ x → x ≤ 1 →
      ‖∑ i : Fin (d + 1), a i * ((phi i x : ℝ) : ℂ)‖ ^ 2 ≤ ((d : ℝ) + 1) ^ 2 / 2 * ∑ i, ‖a i‖ ^ 2 := by
  have hc : ∀ i : Fin (d + 1), Continuous (phi i) := fun i => hp.cont i (Nat.lt_succ_iff.1 i.2)
  have n2 : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have e : ∀ x, ‖∑ i : Fin (d + 1), a i * ((phi i x : ℝ) : ℂ)‖ ^ 2
      = (∑ i : Fin (d + 1), (a i).re * phi i x) ^ 2 + (∑ i : Fin (d + 1), (a i).im * phi i x) ^ 2 := by
    intro x
    rw [n2, Complex.re_sum, Complex.im_sum]
    simp only [Complex.re_mul_ofReal, Complex.im_mul_ofReal]
  have c1 : ∀ f : Fin (d + 1) → ℝ, Continuous fun x => (∑ i : Fin (d + 1), f i * phi i x) ^ 2 := fun f =>
    (continuous_finsetSum _ fun i _ => continuous_const.mul (hc i)).pow 2
  have tot : ∑ i, ‖a i‖ ^ 2 = (∑ i, (a i).re ^ 2) + ∑ i, (a i).im ^ 2 := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => n2 _
  refine ⟨?_, ?_, fun x x1 x2 => ?_⟩
  · simp only [e]; exact (c1 _).add (c1 _)
  · simp only [e]
    rw [intervalIntegral.integral_add ((c1 _).intervalIntegrable _ _) ((c1 _).intervalIntegrable _ _),
      ortho_real hp, ortho_real hp, tot]
  have bsum : ∑ i : Fin (d + 1), phi i x ^ 2 ≤ ((d : ℝ) + 1) ^ 2 / 2 := by
    refine (Finset.sum_le_sum fun (i : Fin (d + 1)) _ => hp.bound i.val (Nat.lt_succ_iff.1 i.isLt) x x1 x2).trans
      (le_of_eq ?_)
    rw [Fin.sum_univ_eq_sum_range fun i => (2 * (i : ℝ) + 1) / 2]
    have : ∀ n : ℕ, ∑ i ∈ Finset.range n, (2 * (i : ℝ) + 1) / 2 = (n : ℝ) ^ 2 / 2 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    rw [this, Nat.cast_add, Nat.cast_one]
  have cs : ∀ f : Fin (d + 1) → ℝ, (∑ i : Fin (d + 1), f i * phi i x) ^ 2
      ≤ (∑ i, f i ^ 2) * (((d : ℝ) + 1) ^ 2 / 2) := fun f =>
    (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
      (mul_le_mul_of_nonneg_left bsum (Finset.sum_nonneg fun i _ => sq_nonneg _))
  rw [e, tot]
  refine (add_le_add (cs _) (cs _)).trans (le_of_eq (by ring))

private lemma weighted {phi : ℕ → ℝ → ℝ} {d : ℕ} (hp : LegendreBasis phi d) (a : Fin (d + 1) → ℂ)
    (r2 h : ℝ) (h0 : 0 ≤ h) :
    ∫ x in (-1 : ℝ)..1, (r2 - h * (1 - x) / 2) * ‖∑ i : Fin (d + 1), a i * ((phi i x : ℝ) : ℂ)‖ ^ 2
      ≤ (r2 - h / (4 * ((d : ℝ) + 1) ^ 2)) * ∑ i, ‖a i‖ ^ 2 := by
  obtain ⟨hc, hN, hb⟩ := ortho_complex hp a
  set g := fun x => ‖∑ i : Fin (d + 1), a i * ((phi i x : ℝ) : ℂ)‖ ^ 2 with hg
  set N := ∑ i, ‖a i‖ ^ 2 with hNdef
  have N0 : 0 ≤ N := Finset.sum_nonneg fun i _ => sq_nonneg _
  have low := one_dim hc (fun x => sq_nonneg _) N0 hN hb
  have c1 : Continuous fun x : ℝ => (1 - x) * g x := (continuous_const.sub continuous_id).mul hc
  have e : ∫ x in (-1 : ℝ)..1, (r2 - h * (1 - x) / 2) * g x
      = r2 * N - h / 2 * ∫ x in (-1 : ℝ)..1, (1 - x) * g x := by
    have : (fun x => (r2 - h * (1 - x) / 2) * g x) = fun x => r2 * g x - h / 2 * ((1 - x) * g x) := by
      funext x; ring
    have i1 : IntervalIntegrable (fun x => r2 * g x) MeasureTheory.volume (-1) 1 :=
      (continuous_const.mul hc).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun x => h / 2 * ((1 - x) * g x)) MeasureTheory.volume (-1) 1 :=
      (continuous_const.mul c1).intervalIntegrable _ _
    rw [this, intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hN]
  rw [e]
  have := mul_le_mul_of_nonneg_left low (show 0 ≤ h / 2 by linarith)
  have e2 : (r2 - h / (4 * ((d : ℝ) + 1) ^ 2)) * N = r2 * N - h / 2 * (N / (2 * ((d : ℝ) + 1) ^ 2)) := by
    have : ((d : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    ring
  rw [e2]; linarith

private lemma cell_integral {phi : ℕ → ℝ → ℝ} {d : ℕ} (hp : LegendreBasis phi d)
    (C : Fin (d + 1) → Fin (d + 1) → ℂ) (r1 z1 h r2 : ℝ) (hpos : 0 < h) (hr2 : r2 = r1 + h) :
    ∫ z in z1..(z1 + h), ∫ r in r1..(r1 + h), r * ‖spline phi d C r1 z1 h r z‖ ^ 2
      ≤ (r2 - h / (4 * ((d : ℝ) + 1) ^ 2)) * ∑ i, ∑ j, ‖C i j‖ ^ 2 := by
  set K := r2 - h / (4 * ((d : ℝ) + 1) ^ 2) with hK
  have hne : h ≠ 0 := hpos.ne'
  have hh : h / 2 ≠ 0 := by positivity
  set b := fun (y : ℝ) (i : Fin (d + 1)) => ∑ j : Fin (d + 1), C i j * ((phi j y : ℝ) : ℂ) with hb
  have change : ∀ (f : ℝ → ℝ) (c : ℝ), ∫ t in c..(c + h), f t = h / 2 * ∫ x in (-1 : ℝ)..1, f (h / 2 * x + (c + h / 2)) := by
    intro f c
    rw [intervalIntegral.integral_comp_mul_add f hh, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hh, one_mul]
    congr 1 <;> ring
  have loc : ∀ (c x : ℝ), 2 * (h / 2 * x + (c + h / 2) - c) / h - 1 = x := by
    intro c x; field_simp; ring
  have inner : ∀ y : ℝ, (∫ r in r1..(r1 + h), r * ‖spline phi d C r1 z1 h r (h / 2 * y + (z1 + h / 2))‖ ^ 2)
      = 2 / h * ∫ x in (-1 : ℝ)..1, (r2 - h * (1 - x) / 2) * ‖∑ i : Fin (d + 1), b y i * ((phi i x : ℝ) : ℂ)‖ ^ 2 := by
    intro y
    rw [change _ r1]
    have e : ∀ x, spline phi d C r1 z1 h (h / 2 * x + (r1 + h / 2)) (h / 2 * y + (z1 + h / 2))
        = ((2 / h : ℝ) : ℂ) * ∑ i : Fin (d + 1), b y i * ((phi i x : ℝ) : ℂ) := by
      intro x
      unfold spline
      rw [loc, loc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hb]
      simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast; ring
    have e2 : (fun x => (h / 2 * x + (r1 + h / 2))
          * ‖spline phi d C r1 z1 h (h / 2 * x + (r1 + h / 2)) (h / 2 * y + (z1 + h / 2))‖ ^ 2)
        = fun x => (2 / h) ^ 2 * ((r2 - h * (1 - x) / 2)
          * ‖∑ i : Fin (d + 1), b y i * ((phi i x : ℝ) : ℂ)‖ ^ 2) := by
      funext x
      rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 2 / h), mul_pow,
        hr2]
      ring
    rw [e2, intervalIntegral.integral_const_mul, ← mul_assoc]
    congr 1
    field_simp
  have outer : (∫ z in z1..(z1 + h), ∫ r in r1..(r1 + h), r * ‖spline phi d C r1 z1 h r z‖ ^ 2)
      = ∫ y in (-1 : ℝ)..1, ∫ x in (-1 : ℝ)..1,
        (r2 - h * (1 - x) / 2) * ‖∑ i : Fin (d + 1), b y i * ((phi i x : ℝ) : ℂ)‖ ^ 2 := by
    rw [change _ z1]
    simp only [inner]
    rw [intervalIntegral.integral_const_mul, ← mul_assoc]
    have : h / 2 * (2 / h) = 1 := by field_simp
    rw [this, one_mul]
  rw [outer]
  have cphi : ∀ i : Fin (d + 1), Continuous (phi i) := fun i => hp.cont i (Nat.lt_succ_iff.1 i.2)
  have cb : ∀ i, Continuous fun y => b y i := fun i =>
    continuous_finsetSum _ fun j _ => continuous_const.mul (Complex.continuous_ofReal.comp (cphi j))
  set F := fun (y x : ℝ) =>
    (r2 - h * (1 - x) / 2) * ‖∑ i : Fin (d + 1), b y i * ((phi i x : ℝ) : ℂ)‖ ^ 2 with hF
  have cF : Continuous (Function.uncurry F) := by
    refine Continuous.mul (continuous_const.sub ((continuous_const.mul (continuous_const.sub continuous_snd)).div_const _)) ?_
    refine (continuous_norm.comp (continuous_finsetSum _ fun i _ => ?_)).pow 2
    exact ((cb i).comp continuous_fst).mul (Complex.continuous_ofReal.comp ((cphi i).comp continuous_snd))
  have cin : Continuous fun y => ∫ x in (-1 : ℝ)..1, F y x :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' cF (-1) 1
  have cN : ∀ i, Continuous fun y => ‖b y i‖ ^ 2 := fun i => (continuous_norm.comp (cb i)).pow 2
  have cS : Continuous fun y => K * ∑ i, ‖b y i‖ ^ 2 := continuous_const.mul (continuous_finsetSum _ fun i _ => cN i)
  refine (intervalIntegral.integral_mono_on (by norm_num) (cin.intervalIntegrable _ _) (cS.intervalIntegrable _ _)
    fun y _ => weighted hp (b y) r2 h hpos.le).trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum fun i _ => (cN i).intervalIntegrable _ _]
  congr 1
  exact Finset.sum_congr rfl fun i _ => (ortho_complex hp (C i)).2.1

/-- `stored_sq.Contract` with the floor of the program (see `EnclosuresErrorsFloor.lean`). -/
def stored_sq.FloorContract : Prop :=
  ∀ (M : ArithModel) (d H nc n : ℕ) (phi : ℕ → ℝ → ℝ)
    (C : Fin nc → Fin H → Fin (d + 1) → Fin (d + 1) → ℂ) (b : Fin nc → Fin n → Float64Val)
    (e : Fin n ≃ Fin H × Fin (d + 1) × Fin (d + 1)) (r2 : Float64Val) (r1 z1 h D : ℝ),
    LegendreBasis phi d → 1 ≤ d → d ≤ 12 → H ≤ 1000 → nc ≤ 9 →
    (∀ c k, err.Raised (99 / 100 / 10 ^ 60) (C c (e k).1 (e k).2.1 (e k).2.2) (b c k)) →
    0 < h → r2.IsFin → r2.val = r1 + h → 0 ≤ r1 → 5 / 4 ≤ r2.val → r2.val ≤ D →
    (d : ℝ) * (d + 1) * (80 * D / h + 6) * u ≤ 9 / 10 ^ 10 →
    ∀ out ∈ stored_sq M b r2, out.IsFin →
      (∑ c, ∑ q, ∫ z in z1..(z1 + h), ∫ r in r1..(r1 + h), r * ‖spline phi d (C c q) r1 z1 h r z‖ ^ 2) ≤ out.val ∧
      (out.val = 0 ∨ 1 / 10 ^ 121 ≤ out.val)

theorem stored_sq.floor_contract : stored_sq.FloorContract := by
  intro M d H nc n phi C b e r2 r1 z1 h D hp d1 d12 hH hnc hR hpos r2f r2v r10 r2ge r2D d3 out hout hfin
  have u0 := u_nonneg
  have hu0 := one_sub_u_nonneg
  unfold stored_sq at hout
  rw [Prog.mem_bind] at hout
  obtain ⟨inner, hin, hout⟩ := hout
  rw [Prog.mem_each] at hin
  set one := onePlus M (1 / 10 ^ 12) with hone
  have op := onePlus_spec M (x := 1 / 10 ^ 12)
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num))
  have one_ge : 1 + 9 / 10 ^ 13 ≤ one.val := le_trans (by unfold u; norm_num) op.2.1
  have one1 : 1 ≤ one.val := le_trans (le_add_of_nonneg_right (by positivity)) one_ge
  set term := fun c k => M.mul_rn (M.mul_rn (M.mul_rn (b c k) (b c k)) r2) one with hterm
  have bfin : ∀ c k, (b c k).IsFin := fun c k => (hR c k).1
  have b0 : ∀ c k, 0 ≤ (b c k).val := fun c k => (hR c k).2.1
  have big : ∀ c k, (b c k).val ≠ 0 → 99 / 100 / 10 ^ 60 ≤ (b c k).val := fun c k h =>
    (hR c k).2.2.2.1 fun hc => h ((hR c k).2.2.1 hc)
  have r20 : 0 ≤ r2.val := le_trans (by norm_num) r2ge
  have tnn : ∀ c k, NonNegOrInf (term c k) := fun c k => by
    have hb := nonNegOrInf_of_fin (bfin c k) (b0 c k)
    exact nonNegOrInf_mul_rn M (nonNegOrInf_mul_rn M (nonNegOrInf_mul_rn M hb hb) (nonNegOrInf_of_fin r2f r20))
      (nonNegOrInf_of_fin op.1 (le_trans zero_le_one one1))
  have isl := fun c => torch.sum_lower M (hin c) (tnn c)
  have osl := torch.sum_lower M hout fun c => (isl c).1
  have os := osl.2 hfin
  have tfin : ∀ c k, (term c k).IsFin := fun c k => ((isl c).2 (os.1 c)).1 k
  -- one term
  have tge : ∀ c k, (1 - u) ^ 3 * ((b c k).val ^ 2 * r2.val * one.val) ≤ (term c k).val := by
    intro c k
    have h3 := mul_rn_isFin_args M (tfin c k)
    have h2 := mul_rn_isFin_args M h3.1
    rcases eq_or_ne (b c k).val 0 with h | h
    · have z1' := mul_zero_spec M (bfin c k) (bfin c k) (by rw [h, mul_zero])
      have z2 := mul_zero_spec M z1'.1 r2f (by rw [z1'.2, zero_mul])
      have z3 := mul_zero_spec M z2.1 op.1 (by rw [z2.2, zero_mul])
      rw [h, z3.2]; simp
    have hb := big c k h
    have bb : (1 / 10 ^ 120 / 2 : ℝ) ≤ (b c k).val * (b c k).val := by
      refine le_trans ?_ (mul_le_mul hb hb (by positivity) (b0 c k))
      norm_num
    set bb' := (b c k).val * (b c k).val with hbb
    have s1 : (1 - u) * bb' ≤ (M.mul_rn (b c k) (b c k)).val :=
      mul_ge M h2.1 (b0 c k) (b0 c k) le_rfl le_rfl (tiny_le (le_trans (by norm_num) bb))
    have half : (1 : ℝ) / 2 ≤ 1 - u := by unfold u; norm_num
    have s1b : 1 / 10 ^ 121 ≤ (1 - u) * bb' := by
      refine le_trans ?_ (mul_le_mul half bb (by positivity) hu0)
      norm_num
    have s2 : (1 - u) * ((1 - u) * bb' * r2.val) ≤ (M.mul_rn (M.mul_rn (b c k) (b c k)) r2).val := by
      refine mul_ge M h3.1 (le_trans (by positivity) s1b) r20 s1 le_rfl (tiny_le ?_)
      refine le_trans ?_ (mul_le_mul s1b r2ge (by norm_num) (le_trans (by positivity) s1b))
      norm_num
    have s2b : 1 / 10 ^ 122 ≤ (1 - u) * ((1 - u) * bb' * r2.val) := by
      refine le_trans ?_ (mul_le_mul half (mul_le_mul s1b r2ge (by norm_num) (le_trans (by positivity) s1b))
        (by positivity) hu0)
      norm_num
    have s3 : (1 - u) * ((1 - u) * ((1 - u) * bb' * r2.val) * one.val) ≤ (term c k).val := by
      refine mul_ge M (tfin c k) (le_trans (by positivity) s2b) (le_trans zero_le_one one1) s2 le_rfl (tiny_le ?_)
      refine le_trans ?_ (mul_le_mul s2b one1 (by norm_num) (le_trans (by positivity) s2b))
      rw [mul_one]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    refine le_trans (le_of_eq ?_) s3
    rw [hbb]; ring
  -- the two sums
  set Sb := ∑ c, ∑ k, (b c k).val ^ 2 with hSb
  have hn : n = H * ((d + 1) * (d + 1)) := by
    have := Fintype.card_congr e
    simpa using this
  have nle : n ≤ 169000 := by
    rw [hn]
    exact Nat.mul_le_mul hH (Nat.mul_le_mul (show d + 1 ≤ 13 by omega) (show d + 1 ≤ 13 by omega))
  have T0 : ∀ c k, 0 ≤ (term c k).val := fun c k => (tnn c k).2 (tfin c k)
  have outge : (1 - u) ^ 169008 * ∑ c, ∑ k, (term c k).val ≤ out.val := by
    have h1 : ∀ c, (1 - u) ^ 169000 * ∑ k, (term c k).val ≤ (inner c).val := by
      intro c
      refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hu0 one_sub_u_le_one (show n - 1 ≤ 169000 by
        omega)) (Finset.sum_nonneg fun k _ => T0 c k)) ((isl c).2 (os.1 c)).2
    have h2 := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => h1 c
    rw [← Finset.mul_sum] at h2
    have i0 : 0 ≤ ∑ c, (inner c).val := Finset.sum_nonneg fun c _ => (isl c).1.2 (os.1 c)
    refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hu0 one_sub_u_le_one (show nc - 1 ≤ 8 by omega)) i0) os.2)
    rw [show (169008 : ℕ) = 8 + 169000 from rfl, pow_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 (pow_nonneg hu0 _)
  have sumterms : (1 - u) ^ 3 * (Sb * r2.val * one.val) ≤ ∑ c, ∑ k, (term c k).val := by
    have : (1 - u) ^ 3 * (Sb * r2.val * one.val)
        = ∑ c, ∑ k, (1 - u) ^ 3 * ((b c k).val ^ 2 * r2.val * one.val) := by
      rw [hSb]
      simp only [Finset.sum_mul, Finset.mul_sum]
    rw [this]
    exact Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun k _ => tge c k
  have Sb0 : 0 ≤ Sb := Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun k _ => sq_nonneg _
  have total : (1 - u) ^ 169011 * (Sb * r2.val * one.val) ≤ out.val := by
    rw [show (169011 : ℕ) = 169008 + 3 from rfl, pow_add, mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left sumterms (pow_nonneg hu0 _)) outge
  -- the large power gets a name: `linarith` would multiply it out
  clear outge
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Named Q ((1 - u) ^ 169011) := ⟨_, ⟨rfl⟩⟩
  rw [← hQ.eq] at total
  have Q0 : 0 ≤ Q := by rw [hQ.eq]; exact pow_nonneg hu0 _
  have Qhalf : (1 : ℝ) / 2 ≤ Q := by rw [hQ.eq]; exact half_le_pow 169011 (by norm_num)
  have Qb : 1 - (169011 : ℕ) * u ≤ Q := by rw [hQ.eq]; exact bernoulli_one_sub_u 169011
  refine ⟨?_, ?_⟩
  swap
  · by_cases hz : ∀ c k, (b c k).val = 0
    · left
      have tz : ∀ c k, (term c k).IsFin ∧ (term c k).val = 0 := fun c k => by
        have z1' := mul_zero_spec M (bfin c k) (bfin c k) (by rw [hz c k, mul_zero])
        have z2 := mul_zero_spec M z1'.1 r2f (by rw [z1'.2, zero_mul])
        exact mul_zero_spec M z2.1 op.1 (by rw [z2.2, zero_mul])
      exact (sum_zero M hout fun c => sum_zero M (hin c) (tz c)).2
    right
    push Not at hz
    obtain ⟨c, k, hck⟩ := hz
    have h1 : (99 / 100 / 10 ^ 60 : ℝ) ^ 2 ≤ Sb := by
      refine le_trans (pow_le_pow_left₀ (by positivity) (big c k hck) 2) ?_
      refine le_trans ?_ (Finset.single_le_sum (f := fun c => ∑ k, (b c k).val ^ 2)
        (fun c _ => Finset.sum_nonneg fun k _ => sq_nonneg _) (Finset.mem_univ c))
      exact Finset.single_le_sum (f := fun k => (b c k).val ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ k)
    refine le_trans ?_ total
    have h2 := mul_le_mul (mul_le_mul h1 r2ge (by norm_num) Sb0) one1 zero_le_one (mul_nonneg Sb0 r20)
    refine le_trans ?_ (mul_le_mul Qhalf h2 (by positivity) Q0)
    norm_num
  -- the integral
  set S := ∑ c, ∑ q, ∑ i, ∑ j, ‖C c q i j‖ ^ 2 with hS
  set K := r2.val - h / (4 * ((d : ℝ) + 1) ^ 2) with hK
  have int : (∑ c, ∑ q, ∫ z in z1..(z1 + h), ∫ r in r1..(r1 + h), r * ‖spline phi d (C c q) r1 z1 h r z‖ ^ 2)
      ≤ K * S := by
    rw [hS, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun q _ => cell_integral hp (C c q) r1 z1 h r2.val hpos r2v
  have S0 : 0 ≤ S := by rw [hS]; positivity
  have SbS : (1 - 6 * u) ^ 2 * S ≤ Sb := by
    have h6 : 0 ≤ 1 - 6 * u := by unfold u; norm_num
    rw [hS, hSb, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    have re : ∑ k, (b c k).val ^ 2 = ∑ x : Fin H × Fin (d + 1) × Fin (d + 1), (b c (e.symm x)).val ^ 2 :=
      (Equiv.sum_comp e.symm fun k => (b c k).val ^ 2).symm
    rw [re, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ => ?_
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have := (hR c (e.symm (q, i, j))).2.2.2.2
    rw [Equiv.apply_symm_apply] at this
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg h6 (norm_nonneg _)) this 2
  have Dpos : 0 < D := lt_of_lt_of_le (by norm_num) (r2ge.trans r2D)
  have hD : D ≤ 50666 * h := by
    have dr : (1 : ℝ) ≤ d := by exact_mod_cast d1
    have dd : (2 : ℝ) ≤ (d : ℝ) * (d + 1) := by
      have := mul_le_mul dr (show (2 : ℝ) ≤ d + 1 by linarith) (by norm_num) (by linarith)
      linarith
    have h1 : 2 * (80 * D / h) * u ≤ 9 / 10 ^ 10 := by
      refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul dd (show 80 * D / h ≤ 80 * D / h + 6 by linarith)
        (div_nonneg (by linarith) hpos.le) (by linarith)) u0) d3
    have h2 : D / h ≤ 50666 := by
      have e2 : 2 * (80 * D / h) * u = (D / h) * (160 * u) := by ring
      rw [e2, ← le_div_iff₀ (by unfold u; norm_num : (0 : ℝ) < 160 * u)] at h1
      exact h1.trans (by unfold u; norm_num)
    rwa [div_le_iff₀ hpos] at h2
  have room : K ≤ (1 - 1 / 10 ^ 9) * r2.val := by
    have dr : (d : ℝ) ≤ 12 := by exact_mod_cast d12
    have d1' : (0 : ℝ) < (d : ℝ) + 1 := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
    have sq13 : ((d : ℝ) + 1) ^ 2 ≤ 169 := by
      have := pow_le_pow_left₀ d1'.le (show (d : ℝ) + 1 ≤ 13 by linarith) 2
      linarith
    have h1 : h / 676 ≤ h / (4 * ((d : ℝ) + 1) ^ 2) :=
      div_le_div_of_nonneg_left hpos.le (by positivity) (by linarith)
    have h2 : 1 / 10 ^ 9 * r2.val ≤ h / 676 := by
      have := r2D.trans hD
      linarith
    rw [hK]; linarith
  have Kle : K * S ≤ Q * (Sb * r2.val * one.val) := by
    have h6 : 0 ≤ (1 - 6 * u) ^ 2 := sq_nonneg _
    have fac : 1 - 1 / 10 ^ 9 ≤ Q * (1 - 6 * u) ^ 2 := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right Qb h6)
      unfold u; norm_num
    calc K * S ≤ ((1 - 1 / 10 ^ 9) * r2.val) * S := mul_le_mul_of_nonneg_right room S0
      _ = (1 - 1 / 10 ^ 9) * (S * r2.val) := by ring
      _ ≤ (Q * (1 - 6 * u) ^ 2) * (S * r2.val) := mul_le_mul_of_nonneg_right fac (mul_nonneg S0 r20)
      _ = Q * (((1 - 6 * u) ^ 2 * S) * r2.val * 1) := by ring
      _ ≤ Q * (Sb * r2.val * one.val) := by
        refine mul_le_mul_of_nonneg_left ?_ Q0
        exact mul_le_mul (mul_le_mul_of_nonneg_right SbS r20) one1 zero_le_one (mul_nonneg Sb0 r20)
  exact int.trans (Kle.trans total)

/-- The statement of the definitions file follows. -/
theorem stored_sq.contract : stored_sq.Contract := by
  intro M d H nc n phi C b e r2 r1 z1 h D hp d1 d12 hH hnc hR hpos r2f r2v r10 r2ge r2D d3 out hout hfin
  refine stored_sq.floor_contract M d H nc n phi C b e r2 r1 z1 h D hp d1 d12 hH hnc (fun c k => ?_) hpos r2f r2v r10
    r2ge r2D d3 out hout hfin
  obtain ⟨h1, h2, h3, h4, h5⟩ := hR c k
  exact ⟨h1, h2, h3, fun hv => le_trans (by norm_num) (h4 hv), h5⟩

theorem stored_sq.exists_result (M : ArithModel) {nc n : ℕ} (b : Fin nc → Fin n → Float64Val) (r2 : Float64Val) :
    ∃ out, out ∈ stored_sq M b r2 := by
  unfold stored_sq
  refine Prog.exists_bind (Prog.exists_each fun c => torch.exists_sum M _) fun inner _ => torch.exists_sum M _

/-- The basis of the degrees 0 and 1 satisfies the assumption on the basis. -/
theorem legendre_one : ∃ phi, LegendreBasis phi 1 := by
  refine ⟨fun i x => if i = 0 then Real.sqrt (1 / 2) else Real.sqrt (3 / 2) * x, ?_, ?_, ?_⟩
  · intro i _
    by_cases h : i = 0
    · simp only [if_pos h]; exact continuous_const
    · simp only [if_neg h]; exact continuous_const.mul continuous_id
  · intro i hi j hj
    have s1 : Real.sqrt (1 / 2) * Real.sqrt (1 / 2) = 1 / 2 := Real.mul_self_sqrt (by norm_num)
    have s3 : Real.sqrt (3 / 2) * Real.sqrt (3 / 2) = 3 / 2 := Real.mul_self_sqrt (by norm_num)
    have odd : ∀ c : ℝ, ∫ x in (-1 : ℝ)..1, c * x = 0 := fun c => by
      rw [intervalIntegral.integral_const_mul, integral_id]; norm_num
    have i01 : i = 0 ∨ i = 1 := by omega
    have j01 : j = 0 ∨ j = 1 := by omega
    rcases i01 with rfl | rfl <;> rcases j01 with rfl | rfl <;> simp only [if_true, one_ne_zero, zero_ne_one, if_false]
    · rw [s1, intervalIntegral.integral_const]; norm_num
    · have : (fun x : ℝ => Real.sqrt (1 / 2) * (Real.sqrt (3 / 2) * x))
          = fun x => (Real.sqrt (1 / 2) * Real.sqrt (3 / 2)) * x := by funext x; ring
      rw [this, odd]
    · have : (fun x : ℝ => (Real.sqrt (3 / 2) * x) * Real.sqrt (1 / 2))
          = fun x => (Real.sqrt (1 / 2) * Real.sqrt (3 / 2)) * x := by funext x; ring
      rw [this, odd]
    · have : (fun x : ℝ => (Real.sqrt (3 / 2) * x) * (Real.sqrt (3 / 2) * x)) = fun x => (3 / 2) * x ^ 2 := by
        funext x; linear_combination (x ^ 2) * s3
      rw [this, intervalIntegral.integral_const_mul, integral_pow]; norm_num
  · intro i hi x x1 x2
    have i01 : i = 0 ∨ i = 1 := by omega
    rcases i01 with rfl | rfl
    · rw [if_pos rfl, Real.sq_sqrt (by norm_num)]; norm_num
    · rw [if_neg one_ne_zero, mul_pow, Real.sq_sqrt (by norm_num)]
      have : x ^ 2 ≤ 1 := by
        have := pow_le_pow_left₀ (abs_nonneg x) (abs_le.2 ⟨x1, x2⟩) 2
        rwa [sq_abs, one_pow] at this
      norm_num
      exact abs_le.2 ⟨x1, x2⟩

/-- The hypotheses of the statement can hold together: one hold, one component, a zero column, the cell `[1, 2]`. -/
example : (∃ phi, LegendreBasis phi 1) ∧
    err.Raised (1 / 10 ^ 60) 0 float64Zero ∧ float64Two.IsFin ∧ float64Two.val = 1 + 1 ∧
    (5 : ℝ) / 4 ≤ float64Two.val ∧ (1 : ℝ) * (1 + 1) * (80 * 2 / 1 + 6) * u ≤ 9 / 10 ^ 10 := by
  refine ⟨legendre_one, ⟨isFin_float64Zero, by rw [val_float64Zero], fun _ => val_float64Zero,
    fun h => absurd rfl h, by rw [val_float64Zero, norm_zero, mul_zero]⟩, isFin_float64Two,
    by rw [val_float64Two]; norm_num, by rw [val_float64Two]; norm_num, by unfold u; norm_num⟩

/-- The four steps with the floor of the program, the double `1e-60`, which lies just below `10^-60`. The statement
`HoldErrors.cell_errors.Contract` of the definitions file asks for `10^-60`; a raised entry does not give that, so it
is not the contract of this function. -/
theorem contract : stored_sq.FloorContract ∧ col_bound.FloorContract ∧ test.Contract ∧ loop.Contract :=
  ⟨stored_sq.floor_contract, col_bound.floor_contract, test.contract, loop.contract⟩

/-- The same, under its earlier name. -/
theorem floor_contract : stored_sq.FloorContract ∧ col_bound.FloorContract ∧ test.Contract ∧ loop.Contract :=
  contract

end HoldErrors.cell_errors

end holds.enclosures

#print axioms holds.enclosures.HoldErrors.cell_errors.stored_sq.contract
#print axioms holds.enclosures.HoldErrors.cell_errors.contract
#print axioms holds.enclosures.HoldErrors.cell_errors.floor_contract
