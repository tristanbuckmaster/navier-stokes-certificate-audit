import Audit.bounds.arb_tables
import Audit.Common.Fields
import NSOrbit.Proofs.Rnd39Aux1
import NSOrbit.Proofs.Sup47Main

/-!
# `orbit/tables.py`

Page: `tables.md`. `arb_to_ball`, `radial_weights_on_cell`, `angular_weights_on_cell`. The steps of `arb_to_ball` are
those of `bounds.arb_tables.ball_pair`, so it is defined as that function; the radius formula stands once, there.

The two functions for the weights are modelled with the exact numbers behind the balls of Arb: every result of Arb
contains the exact value, and a comparison is true only if the exact comparison is (FLINT, a standing assumption of the
page). What `gauss_legendre_01` and the call of `chebyshev_majorant` give enters as said at `GaussRule01` and
`majorant_call`.

Supporting theorems: `rnd_31` (in `bounds.arb_tables`), `LapRnd32Main.part_c` (the low word, for a midpoint that is 0 or at
least `2^-1021`), `sup_47` (bounds on the ellipses and the error of interpolation for both weights).
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd1b Common
open MeasureTheory Polynomial

namespace orbit.tables

/-- The low word of the nearest doubles: if `h` is the double nearest to `m` and `l` the double nearest to `m - h`,
then `|l| ≤ u |h|`. That Arb forms `m - h` exactly is the reading of the page (300 bits hold it). -/
theorem small_low (M : ArithModel) (m : ℝ) (fin : (lit M m).IsFin) :
    (lit M (m - (lit M m).val)).IsFin ∧ |(lit M (m - (lit M m).val)).val| ≤ u * |(lit M m).val| := by
  have η0 : 0 < etaMin := etaMin_pos
  have u0 : 0 ≤ u := u_nonneg
  have usmall : u ≤ 1 / 1000000 := by rw [show u = (2 : ℝ) ^ (-53 : ℤ) from rfl]; norm_num
  have om : 1 ≤ omegaMax := le_trans (by norm_num) two_le_omegaMax
  have hbound : |M.rn m| ≤ omegaMax := (roundRNVal_isFin_iff M).1 fin
  have hval : (lit M m).val = M.rn m := roundRNVal_val M fin
  have hdbl : IsFloat64 (M.rn m) := ⟨M.rn_mem m, hbound⟩
  rw [hval]
  set t := m - M.rn m with ht
  have terr : |t| ≤ u * |m| + etaMin / 2 := by rw [ht, abs_sub_comm]; exact abs_rn_sub_le M m
  have mle : |m| ≤ omegaMax + |t| := by
    have e : m = M.rn m + t := by rw [ht]; ring
    calc |m| = |M.rn m + t| := by rw [← e]
      _ ≤ |M.rn m| + |t| := abs_add_le _ _
      _ ≤ _ := add_le_add hbound le_rfl
  have tom : |t| ≤ omegaMax := by
    have h1 : |t| ≤ u * (omegaMax + |t|) + etaMin / 2 :=
      terr.trans (add_le_add (mul_le_mul_of_nonneg_left mle u0) le_rfl)
    have h2 : etaMin ≤ 1 / 1000000 := bounds.arb_tables.etaMin_le.trans (by norm_num)
    have h3 : u * omegaMax ≤ 1 / 1000000 * omegaMax := mul_le_mul_of_nonneg_right usmall (by linarith)
    have h4 : u * |t| ≤ 1 / 1000000 * |t| := mul_le_mul_of_nonneg_right usmall (abs_nonneg _)
    linarith
  have rt : |M.rn t| ≤ omegaMax := abs_rn_le_of_abs_le M isFloat64Unbounded_omegaMax tom
  have lfin : (lit M t).IsFin := (roundRNVal_isFin_iff M).2 rt
  have lval : (lit M t).val = M.rn t := roundRNVal_val M lfin
  refine ⟨lfin, ?_⟩
  rw [lval]
  by_cases big : m = 0 ∨ (2 : ℝ) ^ (-1021 : ℤ) ≤ |m|
  · let L : ArithLibsV5 := { bounds.arb_tables.someLibs with arfGetD := M.rn }
    let A : NSOrbit.Rnd1b.ArbOps :=
      { subFloat := fun _ v k => (v.1 - k, v.2)
        absBall := fun v => v
        div := fun _ v _ => v
        cosPi := fun _ v => v
        sinPi := fun _ v => v }
    have sub : ArbSubMidRounded A := fun prec v h _ => by
      change |v.1 - h - (v.1 - h)| ≤ _
      rw [sub_self, abs_zero]; positivity
    have get : ∀ x : ℝ, L.arfGetD x = M.rn x := fun _ => rfl
    have hhi : heldOfReal (M.rn m) = .finite _ hdbl := dif_pos hdbl
    have tdbl : IsFloat64 (M.rn t) := ⟨M.rn_mem t, rt⟩
    have hlo : heldOfReal (M.rn t) = .finite _ tdbl := dif_pos tdbl
    have old := NSOrbit.LapRnd32Main.part_c M L A (m, 0) sub get big
    have e : arbToBall M L A 300 (m, 0) = ⟨.finite _ hdbl, .finite _ tdbl,
        arbPairRad M L A 300 (m, 0) (.finite _ hdbl) (.finite _ tdbl)⟩ := by
      have h1 : heldOfReal (L.arfGetD ((m, 0) : ArbBall).1) = .finite _ hdbl := hhi
      unfold arbToBall
      rw [h1]
      have h2 : heldOfReal (L.arfGetD (A.subFloat 300 (m, 0) (M.rn m)).1) = .finite _ tdbl := hlo
      simp only [h2]
    simp only [e] at old
    exact old trivial trivial
  · obtain ⟨-, small⟩ := not_or.1 big
    have c : |m| < (2 : ℝ) ^ (-1021 : ℤ) := not_le.1 small
    have h1 : |t| ≤ etaMin / 2 := by
      rw [ht, abs_sub_comm]; exact bounds.arb_tables.rn_small_err M c
    have z : M.rn (etaMin / 2) = 0 := NSOrbit.Rnd39Aux1.rn_half_eta_eq_zero M
    have b := abs_le.1 h1
    have up : M.rn t ≤ 0 := z ▸ rn_mono M b.2
    have dn : 0 ≤ M.rn t := by
      have := rn_mono M b.1
      rwa [rn_neg, z, neg_zero] at this
    rw [le_antisymm up dn, abs_zero]
    exact mul_nonneg u0 (abs_nonneg _)

/-- `orbit.tables.arb_to_ball`, lines 66-72: the same steps as `ball_pair`, at the working precision of 300 bits. -/
noncomputable irreducible_def arb_to_ball (M : ArithModel) (v : Arb) : Prog RealBall :=
  bounds.arb_tables.ball_pair M v

theorem arb_to_ball.exists_result (M : ArithModel) (v : Arb) : ∃ r, r ∈ arb_to_ball M v := by
  rw [arb_to_ball_def]; exact bounds.arb_tables.ball_pair.exists_result M v

/-- With `float` to the nearest double (`h` of the midpoint, `l` of the exact midpoint of `v - h`) there is a result. -/
theorem arb_to_ball.exists_nearest (M : ArithModel) (v : Arb) :
    ∃ r, r ∈ arb_to_ball M v ∧ r.hi = lit M v.mid ∧ r.lo = lit M (v.mid - r.hi.val) := by
  obtain ⟨r, hr, hh, hl⟩ := bounds.arb_tables.ball_pair.exists_words M v (lit M v.mid)
    (lit M (v.mid - (lit M v.mid).val))
  exact ⟨r, by rwa [arb_to_ball_def], hh, by rw [hl, hh]⟩

/-- `arb_to_ball`. The only assumption about the ball is that it contains the numbers meant.
1. The radius is not negative and not `-∞`; if finite, it is at least `2024 etaMin` and `h`, `l` are finite. If they are,
   the radius exceeds `|x - h - l|` by `2 etaMin` and is at least `(1 + 4u)` times it, whatever `h` and `l` are.
2. If `float` rounds to nearest (the stronger reading of `Assumptions.md`, section 8, L3, open on the page), then a
   finite `h` gives a small low word, and the triple encloses every `x` of the ball.
3. A `h` or `l` that is not finite gives a radius that is not finite (part of 1.). A ball of Arb that is itself
infinite or "not a number" is not covered: `Arb` has finite balls only. -/
theorem arb_to_ball.contract (M : ArithModel) (v : Arb) (r : RealBall) (out : r ∈ arb_to_ball M v) :
    (NonNegOrInf r.rad ∧ (r.rad.IsFin → 2024 * etaMin ≤ r.rad.val) ∧ (r.rad.IsFin → r.hi.IsFin ∧ r.lo.IsFin)) ∧
    (r.hi.IsFin → r.lo.IsFin → r.rad.IsFin → ∀ x, v.Contains x →
      |x - (r.hi.val + r.lo.val)| + 2 * etaMin ≤ r.rad.val ∧
      (1 + 4 * u) * |x - r.hi.val - r.lo.val| ≤ r.rad.val) ∧
    (r.hi = lit M v.mid → r.lo = lit M (v.mid - r.hi.val) → r.hi.IsFin →
      r.lo.IsFin ∧ |r.lo.val| ≤ u * |r.hi.val| ∧ ∀ x, v.Contains x → Encloses r x) := by
  rw [arb_to_ball_def] at out
  have old := bounds.arb_tables.ball_pair.contract M v r out
  refine ⟨old.1, old.2, fun hh hl fin => ?_⟩
  have low : r.lo.IsFin ∧ |r.lo.val| ≤ u * |r.hi.val| := by
    rw [hl, hh]; exact small_low M v.mid (hh ▸ fin)
  refine ⟨low.1, low.2, fun x hx => ?_⟩
  by_cases rf : r.rad.IsFin
  swap
  · exact .of_not_isFin _ old.1.1 rf
  refine .of_finite fin low.1 rf low.2 ?_
  have := (old.2 fin low.1 rf x hx).1
  have η0 : 0 < etaMin := etaMin_pos
  linarith

/-! ### The rule of Gauss -/

/-- What `gauss_legendre_01` (lines 75-82) supplies for the exact numbers behind its balls: `N` nodes in `(0, 1)`,
positive weights, exact for degree `≤ 2 N - 1`. Page `tables.md`, sections `gauss_legendre_01` and `gauss_nodes`:
FLINT, `legendre_p_root`, and the classical theorem of Gauss. -/
structure GaussRule01 (N : ℕ) (y c : Fin N → ℝ) : Prop where
  mem : ∀ i, y i ∈ Set.Ioo (0 : ℝ) 1
  pos : ∀ i, 0 < c i
  rule : ∀ q : ℝ[X], q.natDegree ≤ 2 * N - 1 → ∫ x in (0 : ℝ)..1, q.eval x = ∑ i, c i * q.eval (y i)

/-- The node `a + (b - a) y_i` of the cell, line 91. -/
def nodeOn (a b : ℝ) {N : ℕ} (y : Fin N → ℝ) (i : Fin N) : ℝ := a + (b - a) * y i

/-- The weight `(b - a) c_i` of the cell, line 91. -/
def weightOn (a b : ℝ) {N : ℕ} (c : Fin N → ℝ) (i : Fin N) : ℝ := (b - a) * c i

/-- The rule of one point is such a rule. -/
theorem gaussRule01_one : GaussRule01 1 (fun _ => 1 / 2) (fun _ => 1) := by
  refine ⟨fun _ => by norm_num, fun _ => one_pos, fun q hq => ?_⟩
  obtain ⟨s, t, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one (show q.natDegree ≤ 1 by omega)
  simp only [eval_add, eval_mul, eval_C, eval_X, Finset.univ_unique, Finset.sum_singleton, one_mul]
  rw [intervalIntegral.integral_add (f := fun x => s * x) (g := fun _ => t)
    ((continuous_const.mul continuous_id').intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const_mul, integral_id,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma rule_on {a b : ℝ} {N : ℕ} {y c : Fin N → ℝ} (g : GaussRule01 N y c) (q : ℝ[X])
    (hq : q.natDegree ≤ 2 * N - 1) :
    ∫ x in a..b, q.eval x = ∑ i, weightOn a b c i * q.eval (nodeOn a b y i) := by
  have deg : (q.comp (C a + C (b - a) * X)).natDegree ≤ 2 * N - 1 := by
    have h1 : (C a + C (b - a) * X : ℝ[X]).natDegree ≤ 1 := by compute_degree
    exact (natDegree_comp_le.trans (Nat.mul_le_mul_left _ h1)).trans (by omega)
  have h := g.rule _ deg
  simp only [eval_comp, eval_add, eval_C, eval_mul, eval_X] at h
  have s := intervalIntegral.smul_integral_comp_add_mul (a := (0 : ℝ)) (b := 1) (fun x => q.eval x) (b - a) a
  rw [mul_zero, add_zero, mul_one, add_sub_cancel] at s
  rw [← s, h, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [weightOn, nodeOn, mul_assoc]

private lemma rule_onC {a b : ℝ} {N : ℕ} {y c : Fin N → ℝ} (g : GaussRule01 N y c) (Q : ℂ[X])
    (hQ : Q.natDegree ≤ 2 * N - 1) :
    ∫ x in a..b, Q.eval (x : ℂ) = ∑ i, (weightOn a b c i : ℂ) * Q.eval (nodeOn a b y i : ℂ) := by
  have ev : ∀ z : ℂ, Q.eval z = ∑ k ∈ Finset.range (2 * N - 1 + 1), Q.coeff k * z ^ k :=
    fun z => eval_eq_sum_range' (by omega) z
  simp only [ev]
  rw [intervalIntegral.integral_finsetSum (f := fun k (x : ℝ) => Q.coeff k * (x : ℂ) ^ k) fun k _ =>
    (continuous_const.mul (Complex.continuous_ofReal.pow k)).intervalIntegrable _ _]
  have mono : ∀ k ∈ Finset.range (2 * N - 1 + 1), (∫ x in a..b, Q.coeff k * (x : ℂ) ^ k) =
      ∑ i, (weightOn a b c i : ℂ) * (Q.coeff k * (nodeOn a b y i : ℂ) ^ k) := by
    intro k hk
    have h := rule_on (a := a) (b := b) g (X ^ k) (by
      rw [natDegree_X_pow]; have := Finset.mem_range.1 hk; omega)
    simp only [eval_pow, eval_X] at h
    have e : (∫ x in a..b, (x : ℂ) ^ k) = ((∫ x in a..b, x ^ k : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]; simp only [Complex.ofReal_pow]
    rw [intervalIntegral.integral_const_mul, e, h]
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Finset.sum_congr rfl mono, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]

private lemma setIntegral_Ioo_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ} (ab : a ≤ b)
    (f : ℝ → E) : ∫ x in Set.Ioo a b, f x = ∫ x in a..b, f x := by
  rw [intervalIntegral.integral_of_le ab, integral_Ioc_eq_integral_Ioo]

/-! ### From the interpolation error to the two kinds of rules

`vol` is the factor of the volume, `om` the weight with the poles outside the cell, `q` the polynomial near `om`, `e`
its error, `d` a bound of its degree. -/

/-- The admissible functions of the upper rule: `G vol / om` is a polynomial of degree `≤ 2 N - 1 - d`. -/
def Adm (a b : ℝ) (N d : ℕ) (vol om : ℝ → ℝ) (G : ℝ → ℝ) : Prop :=
  ∃ Q : ℝ[X], Q.natDegree + d ≤ 2 * N - 1 ∧ ∀ t ∈ Set.Ioo a b, G t * vol t = Q.eval t * om t

/-- The same for complex functions (the signed rule). -/
def AdmC (a b : ℝ) (N d : ℕ) (vol om : ℝ → ℝ) (G : ℝ → ℂ) : Prop :=
  ∃ Q : ℂ[X], Q.natDegree + d ≤ 2 * N - 1 ∧ ∀ t ∈ Set.Ioo a b, G t * (vol t : ℂ) = Q.eval (t : ℂ) * (om t : ℂ)

/-- The measure `vol t dt` on the cell. -/
noncomputable def cellMeasure (a b : ℝ) (vol : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioo a b)).withDensity fun t => ENNReal.ofReal (vol t)

/-- The exact weight `ω_i vol(t_i) (q(t_i) + s) / om(t_i)`. -/
noncomputable def exactWeight (a b : ℝ) {N : ℕ} (y c : Fin N → ℝ) (vol om : ℝ → ℝ) (q : ℝ[X]) (s : ℝ)
    (i : Fin N) : ℝ :=
  weightOn a b c i * vol (nodeOn a b y i) * (q.eval (nodeOn a b y i) + s) / om (nodeOn a b y i)

private lemma node_mem {a b : ℝ} {N : ℕ} {y c : Fin N → ℝ} (ab : a < b) (g : GaussRule01 N y c) (i : Fin N) :
    nodeOn a b y i ∈ Set.Ioo a b := by
  have h := g.mem i
  have p : 0 < b - a := sub_pos.2 ab
  refine ⟨lt_add_of_pos_right _ (mul_pos p h.1), ?_⟩
  have := mul_lt_mul_of_pos_left h.2 p
  unfold nodeOn
  linarith

section Core

variable {a b : ℝ} {N d : ℕ} {y c : Fin N → ℝ} {vol om : ℝ → ℝ} {q : ℝ[X]} {e : ℝ}

/-- The upper rule: weights with `q + e`. -/
private lemma upper_core (ab : a < b) (g : GaussRule01 N y c) (volm : Measurable vol) (vol0 : ∀ t, 0 ≤ vol t)
    (volpos : ∀ t ∈ Set.Ioo a b, 0 < vol t) (omc : ContinuousOn om (Set.Icc a b))
    (ompos : ∀ t ∈ Set.Icc a b, 0 < om t) (qd : q.natDegree ≤ d) (e0 : 0 ≤ e)
    (close : ∀ t ∈ Set.Icc a b, |q.eval t - om t| ≤ e) :
    (∀ i, 0 < exactWeight a b y c vol om q e i) ∧
    (∀ G : ℝ → ℝ, Adm a b N d vol om G → (∀ t ∈ Set.Ioo a b, 0 ≤ G t) →
      IntegrableOn (fun t => G t * vol t) (Set.Ioo a b) ∧
      ∫ t in Set.Ioo a b, G t * vol t ≤ ∑ i, exactWeight a b y c vol om q e i * G (nodeOn a b y i)) ∧
    UpperRule (exactWeight a b y c vol om q e) (nodeOn a b y) (cellMeasure a b vol) (Adm a b N d vol om) := by
  have mem := node_mem ab g
  have wpos : ∀ i, 0 < exactWeight a b y c vol om q e i := by
    intro i
    have ic := Set.Ioo_subset_Icc_self (mem i)
    have o := ompos _ ic
    have qe : 0 < q.eval (nodeOn a b y i) + e := by
      have := (abs_le.1 (close _ ic)).1
      linarith
    exact div_pos (mul_pos (mul_pos (mul_pos (sub_pos.2 ab) (g.pos i)) (volpos _ (mem i))) qe) o
  have main : ∀ G : ℝ → ℝ, Adm a b N d vol om G → (∀ t ∈ Set.Ioo a b, 0 ≤ G t) →
      IntegrableOn (fun t => G t * vol t) (Set.Ioo a b) ∧
      ∫ t in Set.Ioo a b, G t * vol t ≤ ∑ i, exactWeight a b y c vol om q e i * G (nodeOn a b y i) := by
    rintro G ⟨Q, deg, eq⟩ G0
    have Q0 : ∀ t ∈ Set.Ioo a b, 0 ≤ Q.eval t := by
      intro t ht
      have o := ompos t (Set.Ioo_subset_Icc_self ht)
      have h : 0 ≤ Q.eval t * om t := eq t ht ▸ mul_nonneg (G0 t ht) (vol0 t)
      exact nonneg_of_mul_nonneg_left h o
    have int1 : IntegrableOn (fun t => Q.eval t * om t) (Set.Ioo a b) :=
      ((Q.continuous.continuousOn.mul omc).integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
    have int2 : IntegrableOn (fun t => (Q * (q + C e)).eval t) (Set.Ioo a b) :=
      ((Q * (q + C e)).continuous.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
    have int : IntegrableOn (fun t => G t * vol t) (Set.Ioo a b) :=
      int1.congr_fun (fun t ht => (eq t ht).symm) measurableSet_Ioo
    refine ⟨int, ?_⟩
    have le : ∫ t in Set.Ioo a b, G t * vol t ≤ ∫ t in Set.Ioo a b, (Q * (q + C e)).eval t := by
      refine setIntegral_mono_on int int2 measurableSet_Ioo fun t ht => ?_
      rw [eq t ht, eval_mul, eval_add, eval_C]
      refine mul_le_mul_of_nonneg_left ?_ (Q0 t ht)
      have := (abs_le.1 (close t (Set.Ioo_subset_Icc_self ht))).1
      linarith
    have deg2 : (Q * (q + C e)).natDegree ≤ 2 * N - 1 := by
      have h1 : (q + C e).natDegree ≤ d := (natDegree_add_C (p := q) (a := e)).le.trans qd
      exact (natDegree_mul_le.trans (Nat.add_le_add_left h1 _)).trans deg
    rw [setIntegral_Ioo_eq ab.le (fun t => (Q * (q + C e)).eval t), rule_on g _ deg2] at le
    refine le.trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    have o := (ompos _ (Set.Ioo_subset_Icc_self (mem i))).ne'
    have h := eq _ (mem i)
    have h' : Q.eval (nodeOn a b y i) = G (nodeOn a b y i) * vol (nodeOn a b y i) / om (nodeOn a b y i) := by
      rw [h, mul_div_assoc, div_self o, mul_one]
    rw [eval_mul, eval_add, eval_C, h', exactWeight]
    ring
  refine ⟨wpos, main, fun i => (wpos i).le, fun G adm G0 => ?_⟩
  obtain ⟨int, le⟩ := main G adm fun t _ => G0 t
  have dm : Measurable fun t => ENNReal.ofReal (vol t) := volm.ennreal_ofReal
  have smul : (fun t => (ENNReal.ofReal (vol t)).toReal • G t) = fun t => G t * vol t := by
    funext t; rw [ENNReal.toReal_ofReal (vol0 t), smul_eq_mul, mul_comm]
  unfold cellMeasure
  refine ⟨(integrable_withDensity_iff_integrable_smul' dm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).2
    (by rw [smul]; exact int), ?_⟩
  rw [integral_withDensity_eq_integral_toReal_smul dm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), smul]
  exact le

/-- The signed rule: weights with `q` alone, relative error `E` if `e ≤ E om` on the cell. -/
private lemma signed_core (ab : a < b) (g : GaussRule01 N y c) (volm : Measurable vol) (vol0 : ∀ t, 0 ≤ vol t)
    (omc : ContinuousOn om (Set.Icc a b)) (ompos : ∀ t ∈ Set.Icc a b, 0 < om t) (qd : q.natDegree ≤ d)
    (close : ∀ t ∈ Set.Icc a b, |q.eval t - om t| ≤ e) {E : ℝ} (E0 : 0 ≤ E)
    (big : ∀ t ∈ Set.Icc a b, e ≤ E * om t) :
    SignedRule (exactWeight a b y c vol om q 0) (nodeOn a b y) (cellMeasure a b vol) (AdmC a b N d vol om) E := by
  classical
  have mem := node_mem ab g
  refine ⟨fun t => if t ∈ Set.Ioo a b then q.eval t / om t - 1 else 0, fun t => ?_, ?_⟩
  · dsimp only
    split_ifs with ht
    swap
    · rw [abs_zero]; exact E0
    have ic := Set.Ioo_subset_Icc_self ht
    have o := ompos t ic
    rw [show q.eval t / om t - 1 = (q.eval t - om t) / om t by field_simp, abs_div, abs_of_pos o, div_le_iff₀ o]
    exact (close t ic).trans (big t ic)
  rintro G ⟨Q, deg, eq⟩
  set err : ℝ → ℝ := fun t => if t ∈ Set.Ioo a b then q.eval t / om t - 1 else 0 with herr
  set qc : ℂ[X] := q.map (algebraMap ℝ ℂ) with hqc
  have qev : ∀ t : ℝ, qc.eval (t : ℂ) = ((q.eval t : ℝ) : ℂ) := fun t => eval_map_apply (algebraMap ℝ ℂ) t
  have dm : Measurable fun t => ENNReal.ofReal (vol t) := volm.ennreal_ofReal
  have lt : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), ENNReal.ofReal (vol t) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have tr : ∀ (t : ℝ) (z : ℂ), (ENNReal.ofReal (vol t)).toReal • z = z * (vol t : ℂ) := fun t z => by
    rw [ENNReal.toReal_ofReal (vol0 t), Complex.real_smul, mul_comm]
  have h1 : Set.EqOn (fun t : ℝ => Q.eval (t : ℂ) * (om t : ℂ))
      (fun t => (ENNReal.ofReal (vol t)).toReal • G t) (Set.Ioo a b) := fun t ht => by
    dsimp only; rw [tr, eq t ht]
  have h2 : Set.EqOn (fun t : ℝ => (Q * qc).eval (t : ℂ))
      (fun t => (ENNReal.ofReal (vol t)).toReal • (G t * (1 + (err t : ℂ)))) (Set.Ioo a b) := fun t ht => by
    have o : (om t : ℂ) ≠ 0 := by exact_mod_cast (ompos t (Set.Ioo_subset_Icc_self ht)).ne'
    have ee : err t = q.eval t / om t - 1 := if_pos ht
    have key : G t * (1 + (err t : ℂ)) * (vol t : ℂ) = Q.eval (t : ℂ) * ((q.eval t : ℝ) : ℂ) := by
      rw [mul_right_comm, eq t ht, ee]; push_cast; field_simp; ring
    dsimp only
    rw [tr, key, eval_mul, qev]
  have i1 : IntegrableOn (fun t : ℝ => Q.eval (t : ℂ) * (om t : ℂ)) (Set.Ioo a b) :=
    (((Q.continuous.comp Complex.continuous_ofReal).continuousOn.mul
      (Complex.continuous_ofReal.comp_continuousOn omc)).integrableOn_compact isCompact_Icc).mono_set
      Set.Ioo_subset_Icc_self
  have i2 : IntegrableOn (fun t : ℝ => (Q * qc).eval (t : ℂ)) (Set.Ioo a b) :=
    (((Q * qc).continuous.comp Complex.continuous_ofReal).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Set.Ioo_subset_Icc_self
  unfold cellMeasure
  refine ⟨(integrable_withDensity_iff_integrable_smul' dm lt).2 (i1.congr_fun h1 measurableSet_Ioo),
    (integrable_withDensity_iff_integrable_smul' dm lt).2 (i2.congr_fun h2 measurableSet_Ioo), ?_⟩
  have deg2 : (Q * qc).natDegree ≤ 2 * N - 1 :=
    (natDegree_mul_le.trans (Nat.add_le_add_left (natDegree_map_le.trans qd) _)).trans deg
  rw [integral_withDensity_eq_integral_toReal_smul dm lt, ← setIntegral_congr_fun measurableSet_Ioo h2,
    setIntegral_Ioo_eq ab.le (fun t : ℝ => (Q * qc).eval (t : ℂ)), rule_onC g _ deg2]
  refine Finset.sum_congr rfl fun i _ => ?_
  have o : (om (nodeOn a b y i) : ℂ) ≠ 0 := by
    exact_mod_cast (ompos _ (Set.Ioo_subset_Icc_self (mem i))).ne'
  have h' : Q.eval (nodeOn a b y i : ℂ) =
      G (nodeOn a b y i) * (vol (nodeOn a b y i) : ℂ) / (om (nodeOn a b y i) : ℂ) := by
    rw [eq _ (mem i), mul_div_assoc, div_self o, mul_one]
  rw [eval_mul, qev, h', exactWeight, add_zero]
  push_cast
  ring

end Core

/-! ### The call of `chebyshev_majorant` -/

/-- `ELLIPSES`, line 45: the doubles of the list. -/
noncomputable def ELLIPSES (M : ArithModel) : List ℝ :=
  [(lit M 1.2).val, 3 / 2, 2, 5 / 2, 3, 4, 5, 7, 10, 14, 20, 30, 50, 80, 130, 200, 400]

private lemma ellipses_range (M : ArithModel) : ∀ ρ ∈ ELLIPSES M, 1 < ρ ∧ ρ ≤ 400 := by
  have first : 1 < (lit M 1.2).val ∧ (lit M 1.2).val ≤ 400 := by
    have h : |(1.2 : ℝ)| ≤ omegaMax := le_trans (by norm_num) two_le_omegaMax
    rw [(lit_val M h).2]
    have low : (9 / 8 : ℝ) ≤ M.rn 1.2 := by
      have d : IsFloat64Unbounded (((9 : ℤ) : ℝ) * (2 : ℝ) ^ (-3 : ℤ)) :=
        isFloat64Unbounded_dyadic (by norm_num) (by norm_num)
      rw [show ((9 : ℤ) : ℝ) * (2 : ℝ) ^ (-3 : ℤ) = 9 / 8 by norm_num] at d
      exact le_rn_of_le M d (by norm_num)
    have high : M.rn 1.2 ≤ 2 := rn_le_of_le M isFloat64_two.1 (by norm_num)
    exact ⟨by linarith, by linarith⟩
  intro ρ h
  simp only [ELLIPSES, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact first
  all_goals constructor <;> norm_num

/-- The call of `chebyshev_majorant` (lines 183-210) as the library computes it: exact arithmetic of Arb. It returns
the polynomial `P` of degree `≤ n` in `z` that agrees with `om` at the points `μ + ℓ cos(k π / n)`, and a number `e` not
below `4 M / (ρ^n (ρ - 1))` for one `ρ` of the list at which `majorant` returns a number `M` (`usable`, `maj`). The
least upper end, line 206, is one such number. There is no result if no `ρ` is usable (lines 208-209). -/
def majorant_call (M : ArithModel) (om : ℝ → ℝ) (a b : ℝ) (n : ℕ) (usable : ℝ → ℝ → ℝ → Prop)
    (maj : ℝ → ℝ → ℝ → ℝ) : Prog (ℝ[X] × ℝ) :=
  Prog.any fun r =>
    (r.1.natDegree ≤ n ∧ ∀ k ≤ n,
      r.1.eval (Chebyshev.node n k) = om ((a + b) / 2 + (b - a) / 2 * Chebyshev.node n k)) ∧
    ∃ ρ ∈ ELLIPSES M,
      usable ((a + b) / 2) ((b - a) / 2 * (ρ + 1 / ρ) / 2) ((b - a) / 2 * (ρ - 1 / ρ) / 2) ∧
      4 * maj ((a + b) / 2) ((b - a) / 2 * (ρ + 1 / ρ) / 2) ((b - a) / 2 * (ρ - 1 / ρ) / 2) /
        (ρ ^ n * (ρ - 1)) ≤ r.2

private lemma majorant_call_exists (M : ArithModel) (om : ℝ → ℝ) (a b : ℝ) {n : ℕ} (n1 : 1 ≤ n)
    (usable : ℝ → ℝ → ℝ → Prop) (maj : ℝ → ℝ → ℝ → ℝ)
    (some : ∃ ρ ∈ ELLIPSES M,
      usable ((a + b) / 2) ((b - a) / 2 * (ρ + 1 / ρ) / 2) ((b - a) / 2 * (ρ - 1 / ρ) / 2)) :
    ∃ r, r ∈ majorant_call M om a b n usable maj ∧ 0 ≤ r.2 := by
  classical
  obtain ⟨ρ, hρ, use⟩ := some
  have inj : Set.InjOn (Chebyshev.node n) (Finset.range (n + 1) : Set ℕ) :=
    (Chebyshev.strictAntiOn_node n).injOn
  set P := Lagrange.interpolate (Finset.range (n + 1)) (Chebyshev.node n)
    (fun k => om ((a + b) / 2 + (b - a) / 2 * Chebyshev.node n k)) with hP
  have deg : P.natDegree ≤ n := by
    have h := Lagrange.degree_interpolate_le
      (r := fun k => om ((a + b) / 2 + (b - a) / 2 * Chebyshev.node n k)) inj
    rw [Finset.card_range, Nat.add_sub_cancel] at h
    exact natDegree_le_of_degree_le h
  refine ⟨(P, max 0 (4 * maj ((a + b) / 2) ((b - a) / 2 * (ρ + 1 / ρ) / 2) ((b - a) / 2 * (ρ - 1 / ρ) / 2) /
    (ρ ^ n * (ρ - 1)))), ⟨⟨deg, fun k hk => ?_⟩, ρ, hρ, use, le_max_right _ _⟩, le_max_left _ _⟩
  exact Lagrange.eval_interpolate_at_node _ inj (Finset.mem_range.2 (Nat.lt_succ_of_le hk))

/-- The polynomial of the call, written in `t`: `z = (t - μ) / ℓ`, line 210. -/
noncomputable def inT (a b : ℝ) (P : ℝ[X]) : ℝ[X] := P.comp (C ((b - a) / 2)⁻¹ * (X - C ((a + b) / 2)))

private lemma inT_eval (a b : ℝ) (P : ℝ[X]) (t : ℝ) :
    (inT a b P).eval t = P.eval ((t - (a + b) / 2) / ((b - a) / 2)) := by
  rw [inT, eval_comp, eval_mul, eval_C, eval_sub, eval_X, eval_C, inv_mul_eq_div]

private lemma inT_natDegree {a b : ℝ} {P : ℝ[X]} {n : ℕ} (h : P.natDegree ≤ n) : (inT a b P).natDegree ≤ n := by
  have h1 : (C ((b - a) / 2)⁻¹ * (X - C ((a + b) / 2)) : ℝ[X]).natDegree ≤ 1 := by compute_degree
  exact (natDegree_comp_le.trans (Nat.mul_le_mul h h1)).trans (by omega)

private lemma inT_one (a b : ℝ) : inT a b 1 = 1 := by rw [inT, one_comp]

/-- What the call gives when the theorem on ellipses (`bound`) holds for `om`: the error `e` on the cell, and `e` is
not very small. -/
private lemma majorant_call_bound (M : ArithModel) {om : ℝ → ℝ} {a b : ℝ} {n : ℕ} (ab : a < b)
    {usable : ℝ → ℝ → ℝ → Prop} {maj : ℝ → ℝ → ℝ → ℝ} {r : ℝ[X] × ℝ}
    (out : r ∈ majorant_call M om a b n usable maj)
    (ompos : ∀ t ∈ Set.Icc a b, 0 < om t)
    (bound : ∀ ρ : ℝ, 1 < ρ →
      usable ((a + b) / 2) ((b - a) / 2 * (ρ + 1 / ρ) / 2) ((b - a) / 2 * (ρ - 1 / ρ) / 2) →
      ∀ p : ℝ[X], p.natDegree ≤ n →
        (∀ k ≤ n, p.eval ((a + b) / 2 + (b - a) / 2 * Chebyshev.node n k) =
          om ((a + b) / 2 + (b - a) / 2 * Chebyshev.node n k)) →
        ∀ t ∈ Set.Icc a b,
          |p.eval t - om t| ≤ 4 * maj ((a + b) / 2) ((b - a) / 2 * (ρ + 1 / ρ) / 2)
            ((b - a) / 2 * (ρ - 1 / ρ) / 2) / (ρ ^ n * (ρ - 1)) ∧
          om t ≤ maj ((a + b) / 2) ((b - a) / 2 * (ρ + 1 / ρ) / 2) ((b - a) / 2 * (ρ - 1 / ρ) / 2)) :
    (inT a b r.1).natDegree ≤ n ∧ 0 ≤ r.2 ∧ (∀ t ∈ Set.Icc a b, |(inT a b r.1).eval t - om t| ≤ r.2) ∧
      (n ≤ 32 → ∀ t ∈ Set.Icc a b, 4 * om t ≤ r.2 * (400 ^ 32 * 399)) := by
  obtain ⟨⟨deg, at_nodes⟩, ρ, hρ, use, le⟩ := out
  obtain ⟨ρ1, ρ400⟩ := ellipses_range M ρ hρ
  have l0 : (b - a) / 2 ≠ 0 := (div_pos (sub_pos.2 ab) two_pos).ne'
  have nodes : ∀ k ≤ n, (inT a b r.1).eval ((a + b) / 2 + (b - a) / 2 * Chebyshev.node n k) =
      om ((a + b) / 2 + (b - a) / 2 * Chebyshev.node n k) := by
    intro k hk
    rw [inT_eval, add_sub_cancel_left, mul_div_cancel_left₀ _ l0]
    exact at_nodes k hk
  have all := bound ρ ρ1 use _ (inT_natDegree deg) nodes
  have D0 : 0 < ρ ^ n * (ρ - 1) := mul_pos (pow_pos (by linarith) _) (by linarith)
  have close : ∀ t ∈ Set.Icc a b, |(inT a b r.1).eval t - om t| ≤ r.2 := fun t ht => (all t ht).1.trans le
  refine ⟨inT_natDegree deg, (abs_nonneg _).trans (close a ⟨le_rfl, ab.le⟩), close, fun n32 t ht => ?_⟩
  have m := (all t ht).2
  have m0 := (ompos t ht).trans_le m
  have h1 := (div_le_iff₀ D0).1 le
  have e0 : 0 ≤ r.2 := (abs_nonneg _).trans (close t ht)
  have D1 : ρ ^ n * (ρ - 1) ≤ 400 ^ 32 * 399 := by
    have p1 : ρ ^ n ≤ 400 ^ 32 :=
      (pow_le_pow_left₀ (by linarith) ρ400 n).trans (pow_le_pow_right₀ (by norm_num) n32)
    exact mul_le_mul p1 (by linarith) (by linarith) (by positivity)
  calc 4 * om t ≤ 4 * _ := mul_le_mul_of_nonneg_left m (by norm_num)
    _ ≤ r.2 * (ρ ^ n * (ρ - 1)) := h1
    _ ≤ _ := mul_le_mul_of_nonneg_left D1 e0

/-- The interval `[-1, 1]` lies in every Bernstein region. -/
private lemma real_mem_region {ρ x : ℝ} (ρ1 : 1 < ρ) (hx : |x| ≤ 1) : (x : ℂ) ∈ bernsteinRegion ρ := by
  have ρ0 : 0 < ρ := by linarith
  have A1 : 1 ≤ bernsteinA ρ := by
    have h : bernsteinA ρ - 1 = (ρ - 1) ^ 2 / (2 * ρ) := by unfold bernsteinA; field_simp; ring
    have : 0 ≤ (ρ - 1) ^ 2 / (2 * ρ) := by positivity
    linarith
  show ((x : ℂ).re / bernsteinA ρ) ^ 2 + ((x : ℂ).im / bernsteinB ρ) ^ 2 ≤ 1
  rw [Complex.ofReal_re, Complex.ofReal_im, zero_div, zero_pow two_ne_zero, add_zero, sq_le_one_iff_abs_le_one,
    abs_div, abs_of_pos (lt_of_lt_of_le one_pos A1)]
  exact div_le_one_of_le₀ (hx.trans A1) (le_trans zero_le_one A1)

/-- From the form of `sup_47` (complex polynomial, ellipse in `z`) to the form of the call. -/
private lemma from_sup47 {a b ρ Mx : ℝ} {n : ℕ} {om : ℝ → ℝ} {W : ℂ → ℂ} (ab : a < b) (ρ1 : 1 < ρ)
    (Wom : ∀ t : ℝ, W (t : ℂ) = (om t : ℂ))
    (region : ∀ z ∈ bernsteinRegion ρ,
      ‖W ((((a + b) / 2 : ℝ) : ℂ) + (((b - a) / 2 : ℝ) : ℂ) * z)‖ ≤ Mx)
    (interp : ∀ p : ℂ[X], p.natDegree ≤ n →
      (∀ k ≤ n, p.eval ((((a + b) / 2 + (b - a) / 2 * Chebyshev.node n k : ℝ)) : ℂ) =
        W ((((a + b) / 2 + (b - a) / 2 * Chebyshev.node n k : ℝ)) : ℂ)) →
      ∀ t ∈ Set.Icc a b, ‖W (t : ℂ) - p.eval (t : ℂ)‖ ≤ 4 * Mx * ρ ^ (-(n : ℤ)) / (ρ - 1))
    (p : ℝ[X]) (pd : p.natDegree ≤ n)
    (nodes : ∀ k ≤ n, p.eval ((a + b) / 2 + (b - a) / 2 * Chebyshev.node n k) =
      om ((a + b) / 2 + (b - a) / 2 * Chebyshev.node n k))
    (t : ℝ) (ht : t ∈ Set.Icc a b) :
    |p.eval t - om t| ≤ 4 * Mx / (ρ ^ n * (ρ - 1)) ∧ om t ≤ Mx := by
  have ev : ∀ s : ℝ, (p.map (algebraMap ℝ ℂ)).eval (s : ℂ) = ((p.eval s : ℝ) : ℂ) :=
    fun s => eval_map_apply (algebraMap ℝ ℂ) s
  have h := interp _ (natDegree_map_le.trans pd) (fun k hk => by rw [ev, Wom, nodes k hk]) t ht
  rw [Wom, ev, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm] at h
  refine ⟨h.trans (le_of_eq ?_), ?_⟩
  · have ρ0 : ρ ≠ 0 := by positivity
    have ρm : ρ - 1 ≠ 0 := (sub_pos.2 ρ1).ne'
    rw [zpow_neg, zpow_natCast]; field_simp
  have l0 : 0 < (b - a) / 2 := div_pos (sub_pos.2 ab) two_pos
  have z1 : |(t - (a + b) / 2) / ((b - a) / 2)| ≤ 1 := by
    rw [abs_div, abs_of_pos l0, div_le_one l0, abs_le]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have r := region _ (real_mem_region ρ1 z1)
  have e : (((a + b) / 2 : ℝ) : ℂ) + (((b - a) / 2 : ℝ) : ℂ) * (((t - (a + b) / 2) / ((b - a) / 2) : ℝ) : ℂ) =
      (t : ℂ) := by
    have : (a + b) / 2 + (b - a) / 2 * ((t - (a + b) / 2) / ((b - a) / 2)) = t := by
      rw [mul_div_cancel₀ _ l0.ne']; ring
    exact_mod_cast this
  rw [e, Wom, Complex.norm_real, Real.norm_eq_abs] at r
  exact (le_abs_self _).trans r

/-! ### The number `float(x.upper()) * (1 + 2.0**-50)` -/

/-- Lines 283 and 318. `x ≥ 0` is the exact number of the Arb ball, `z` its upper end (`0` if `x` is the exact `0`: Arb
divides and multiplies an exact zero without error), `f = float(z)` (`Assumptions.md`, section 8, L3; `0` for `0`). -/
noncomputable def up_error (M : ArithModel) (x : ℝ) : Prog Float64Val := do
  let z ← (Prog.any fun z => x ≤ z ∧ (x = 0 → z = 0) : Prog ℝ)
  let f ← (Prog.any fun f => f ∈ bounds.arb_tables.float_nonneg z ∧ (z = 0 → f = float64Zero) : Prog Float64Val)
  pure (M.mul_rn f (lit M (1 + 2 ^ (-50 : ℤ))))

private lemma lit_zero (M : ArithModel) : lit M 0 = float64Zero := roundRNVal_eq_self M isFloat64_zero

private lemma up_error_exists (M : ArithModel) {x : ℝ} (x0 : 0 ≤ x) : ∃ E, E ∈ up_error M x := by
  refine Prog.exists_bind ⟨x, le_rfl, id⟩ fun z hz => ?_
  have z0 : 0 ≤ z := x0.trans hz.1
  refine Prog.exists_bind ⟨lit M z, bounds.arb_tables.lit_mem_float_nonneg M z0, fun h => ?_⟩
    fun _ _ => Prog.exists_pure _
  rw [h, lit_zero]

private lemma up_error_contract (M : ArithModel) {x : ℝ} {E : Float64Val} (out : E ∈ up_error M x) :
    NonNegOrInf E ∧ (x = 0 → E = float64Zero) ∧ (E.IsFin → (2 : ℝ) ^ (-1022 : ℤ) ≤ x → x ≤ E.val) := by
  obtain ⟨z, ⟨xz, zz⟩, f, ⟨hf, fz⟩, out⟩ := out
  obtain rfl := Prog.mem_pure.1 out
  have u0 : 0 ≤ u := u_nonneg
  have usmall : u ≤ 1 / 1000000 := by rw [show u = (2 : ℝ) ^ (-53 : ℤ) from rfl]; norm_num
  have p8 : IsFloat64 (1 + (2 : ℝ) ^ (-50 : ℤ)) := RoundingProductsAux.isFloat64_one_add_pow2_neg50
  have p8eq : lit M (1 + 2 ^ (-50 : ℤ)) = .finite _ p8 := roundRNVal_eq_self M p8
  have e8 : (1 : ℝ) + 2 ^ (-50 : ℤ) = 1 + 8 * u := by
    rw [show u = (2 : ℝ) ^ (-53 : ℤ) from rfl]; norm_num
  have p8nn : NonNegOrInf (lit M (1 + 2 ^ (-50 : ℤ))) := by
    rw [p8eq]; exact ⟨by simp, fun _ => by change (0 : ℝ) ≤ 1 + 2 ^ (-50 : ℤ); positivity⟩
  refine ⟨nonNegOrInf_mul_rn M hf.1 p8nn, fun h => ?_, fun fin big => ?_⟩
  · have e : M.mul_rn float64Zero (lit M (1 + 2 ^ (-50 : ℤ))) = float64Zero := by
      have h0 := bounds.arb_tables.mul_rn_fin M isFloat64_zero p8
      rw [zero_mul, lit_zero] at h0
      rw [p8eq]; exact h0
    rw [fz (zz h), e]
  have ffin : f.IsFin := (mul_rn_isFin_args M fin).1
  have wval : (M.mul_rn f (lit M (1 + 2 ^ (-50 : ℤ)))).val = M.rn (f.val * (1 + 8 * u)) := by
    rw [mul_rn_val M fin, p8eq, ← e8]; rfl
  have y0 : 0 ≤ z := le_trans (by positivity) (big.trans xz)
  have zbig : (2 : ℝ) ^ (-1022 : ℤ) ≤ z := big.trans xz
  have eta_u : 2 * u * (2 : ℝ) ^ (-1022 : ℤ) = etaMin := by
    have := etaMin_half_eq_u_mul; linarith
  have flow : (1 - 2 * u) * z ≤ f.val := by
    have b := hf.2 ffin
    rw [max_eq_left (by rw [← eta_u]; exact mul_le_mul_of_nonneg_left zbig (by linarith))] at b
    have := (abs_le.1 b).1
    linarith
  have k1 : z ≤ f.val * (1 + 8 * u) := by
    have : z ≤ (1 - 2 * u) * z * (1 + 8 * u) := by
      have : (1 : ℝ) ≤ (1 - 2 * u) * (1 + 8 * u) := by nlinarith
      nlinarith
    exact this.trans (mul_le_mul_of_nonneg_right flow (by linarith))
  have fac : (1 : ℝ) ≤ (1 - u) * ((1 - 2 * u) * (1 + 8 * u)) := by
    nlinarith [mul_le_mul_of_nonneg_left usmall u0, pow_nonneg u0 3]
  refine xz.trans ?_
  rw [wval]
  calc z ≤ (1 - u) * ((1 - 2 * u) * (1 + 8 * u)) * z := le_mul_of_one_le_left y0 fac
    _ = (1 - u) * ((1 - 2 * u) * z * (1 + 8 * u)) := by ring
    _ ≤ (1 - u) * (f.val * (1 + 8 * u)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right flow (by linarith)) (by linarith)
    _ ≤ _ := rn_ge_of_normal M (zbig.trans k1)

/-! ### A column of the output -/

/-- What `arb_to_ball` gives for one exact number `x` (conclusions 1 and 3 of the page). -/
def Column (r : RealBall) (x : ℝ) : Prop :=
  NonNegOrInf r.rad ∧ (r.rad.IsFin → r.hi.IsFin ∧ r.lo.IsFin ∧ 2024 * etaMin ≤ r.rad.val ∧
    |x - (r.hi.val + r.lo.val)| + 2 * etaMin ≤ r.rad.val ∧ (1 + 4 * u) * |x - r.hi.val - r.lo.val| ≤ r.rad.val)

/-- One column: the Arb ball of `x`, then `arb_to_ball`. -/
noncomputable def column (M : ArithModel) (x : ℝ) : Prog RealBall := Arb.of x >>= arb_to_ball M

private lemma column_exists (M : ArithModel) (x : ℝ) : ∃ r, r ∈ column M x :=
  Prog.exists_bind (Arb.exists_of x) fun v _ => arb_to_ball.exists_result M v

private lemma column_contract (M : ArithModel) {x : ℝ} {r : RealBall} (out : r ∈ column M x) : Column r x := by
  obtain ⟨v, hv, out⟩ := out
  have old := arb_to_ball.contract M v r out
  refine ⟨old.1.1, fun fin => ?_⟩
  have w := old.1.2.2 fin
  exact ⟨w.1, w.2, old.1.2.1 fin, old.2.1 w.1 w.2 fin x hv⟩

/-! ### `radial_weights_on_cell` -/

/-- `d(t)`, line 244. -/
def radialDen (L0 rc t : ℝ) : ℝ := L0 ^ 2 * t ^ 2 + rc ^ 2 * (1 - t) ^ 2

/-- `om(t)`, lines 243-245. -/
noncomputable def radialOm (L0 rc : ℝ) (kt ks kd : ℕ) (t : ℝ) : ℝ :=
  1 / (t ^ kt * (1 - t) ^ ks * radialDen L0 rc t ^ kd)

/-- The volume factor of line 269. -/
noncomputable def radialVol (L0 t : ℝ) : ℝ := L0 ^ 3 * t ^ 2 / (1 - t) ^ 4

/-- `gap_squared`, lines 253-255, with `pole_re`, `pole_im` of lines 240-241. -/
noncomputable def gapSq (L0 rc μ A B : ℝ) : ℝ :=
  (max (|rc ^ 2 / (L0 ^ 2 + rc ^ 2) - μ| - A) 0) ^ 2 + (max (L0 * rc / (L0 ^ 2 + rc ^ 2) - B) 0) ^ 2

/-- The number that `majorant` returns, lines 258-261; `s_power` is the power `0` of `1 - t`, so `1`. -/
noncomputable def radialMaj (L0 rc : ℝ) (kt ks kd : ℕ) (μ A B : ℝ) : ℝ :=
  1 / (μ - A) ^ kt * (1 / (1 - μ - A) ^ ks) * (1 / ((L0 ^ 2 + rc ^ 2) * gapSq L0 rc μ A B) ^ kd)

/-- `majorant` does not return `None`, lines 248-257. -/
def RadialUsable (L0 rc : ℝ) (kt ks kd : ℕ) (μ A B : ℝ) : Prop :=
  (kt ≠ 0 → 0 < μ - A) ∧ (ks ≠ 0 → 0 < 1 - μ - A) ∧ (kd ≠ 0 → 0 < gapSq L0 rc μ A B)

/-- The degree that the polynomial of the call takes away from the rule: `n`, or `0` if there is no call. -/
def radialDeg (kt ks kd n : ℕ) : ℕ := if kt = 0 ∧ ks = 0 ∧ kd = 0 then 0 else n

/-- `orbit.tables.radial_weights_on_cell`, lines 213-284. `y`, `c` are the exact nodes and weights behind the balls of
`gauss_legendre_01`; `a`, `b`, `L0`, `rc` are doubles, `S_EXPONENT = 0`. `signed = false` is `signed == 0`. The first
output has the columns `(h, l, r)`, the second is `E` (`0.0` if not signed). -/
noncomputable irreducible_def radial_weights_on_cell (M : ArithModel) (a b : ℝ) {N : ℕ} (y c : Fin N → ℝ)
    (kt ks kd : ℕ) (L0 rc : ℝ) (n : ℕ) (signed : Bool) : Prog ((Fin N → RealBall) × Float64Val) :=
  Prog.require ((kt = 0 ∨ 0 < a) ∧ (ks = 0 ∨ b ≠ 1)) >>= fun _ =>
  (if kt = 0 ∧ ks = 0 ∧ kd = 0 then (pure (1, 0) : Prog (ℝ[X] × ℝ)) else
    majorant_call M (radialOm L0 rc kt ks kd) a b n (RadialUsable L0 rc kt ks kd) (radialMaj L0 rc kt ks kd)) >>=
  fun q =>
  (Prog.each fun i => column M (exactWeight a b y c (radialVol L0) (radialOm L0 rc kt ks kd) (inT a b q.1)
    (if signed then 0 else q.2) i)) >>= fun col =>
  (if signed then
      (Prog.any fun D => radialDen L0 rc a ≤ D ∧ radialDen L0 rc b ≤ D : Prog ℝ) >>= fun D =>
        up_error M (q.2 / (1 / (b ^ kt * (1 - a) ^ ks * D ^ kd)))
    else pure float64Zero) >>= fun E =>
  pure (col, E)

/-- There is a result if the test of line 236 passes and, when a weight has a pole, one ellipse is usable. -/
theorem radial_weights_on_cell.exists_result (M : ArithModel) {a b : ℝ} (a0 : 0 ≤ a) (ab : a < b) (b1 : b ≤ 1)
    {N : ℕ} (y c : Fin N → ℝ) (kt ks kd : ℕ) (L0 rc : ℝ) {n : ℕ} (n1 : 1 ≤ n) (signed : Bool)
    (test : (kt = 0 ∨ 0 < a) ∧ (ks = 0 ∨ b ≠ 1))
    (ell : (kt = 0 ∧ ks = 0 ∧ kd = 0) ∨ ∃ ρ ∈ ELLIPSES M, RadialUsable L0 rc kt ks kd ((a + b) / 2)
      ((b - a) / 2 * (ρ + 1 / ρ) / 2) ((b - a) / 2 * (ρ - 1 / ρ) / 2)) :
    ∃ r, r ∈ radial_weights_on_cell M a b y c kt ks kd L0 rc n signed := by
  rw [radial_weights_on_cell_def]
  refine Prog.exists_bind (Prog.exists_require test) fun _ _ => ?_
  have call : ∃ q : ℝ[X] × ℝ, q ∈ (if kt = 0 ∧ ks = 0 ∧ kd = 0 then (pure (1, 0) : Prog (ℝ[X] × ℝ)) else
      majorant_call M (radialOm L0 rc kt ks kd) a b n (RadialUsable L0 rc kt ks kd) (radialMaj L0 rc kt ks kd)) ∧
      0 ≤ q.2 := by
    split_ifs with z
    · exact ⟨(1, 0), rfl, le_rfl⟩
    · exact majorant_call_exists M _ a b n1 _ _ (ell.resolve_left z)
  obtain ⟨q, hq, q0⟩ := call
  obtain ⟨col, hcol⟩ := Prog.exists_each (f := fun i => column M (exactWeight a b y c (radialVol L0)
    (radialOm L0 rc kt ks kd) (inT a b q.1) (if signed then 0 else q.2) i)) fun i => column_exists M _
  have second : ∃ E, E ∈ (if signed then
      (Prog.any fun D => radialDen L0 rc a ≤ D ∧ radialDen L0 rc b ≤ D : Prog ℝ) >>= fun D =>
        up_error M (q.2 / (1 / (b ^ kt * (1 - a) ^ ks * D ^ kd)))
    else pure float64Zero) := by
    cases signed
    · exact ⟨float64Zero, rfl⟩
    have d0 : ∀ t : ℝ, 0 ≤ radialDen L0 rc t := fun t => by unfold radialDen; positivity
    refine Prog.exists_bind ⟨max (radialDen L0 rc a) (radialDen L0 rc b), le_max_left _ _, le_max_right _ _⟩
      fun D hD => up_error_exists M ?_
    have D0 : 0 ≤ D := (d0 a).trans hD.1
    have b0 : 0 ≤ b := a0.trans ab.le
    have a1 : 0 ≤ 1 - a := by linarith
    exact div_nonneg q0 (div_nonneg zero_le_one (mul_nonneg (mul_nonneg (pow_nonneg b0 _) (pow_nonneg a1 _))
      (pow_nonneg D0 _)))
  obtain ⟨E, hE⟩ := second
  exact ⟨(col, E), q, hq, col, hcol, E, hE, rfl⟩

private lemma radialDen_pos {L0 rc : ℝ} (L0p : 0 < L0) (rcp : 0 < rc) (t : ℝ) : 0 < radialDen L0 rc t := by
  unfold radialDen
  by_cases t0 : t = 0
  · subst t0; simpa using pow_pos rcp 2
  · have h1 : 0 < L0 ^ 2 * t ^ 2 := mul_pos (pow_pos L0p 2) (by positivity)
    have h2 : 0 ≤ rc ^ 2 * (1 - t) ^ 2 := by positivity
    linarith

/-- `d` is convex, so it is largest at an end of the cell. -/
private lemma radialDen_le {L0 rc a b t D : ℝ} (ab : a < b) (ht : t ∈ Set.Icc a b) (Da : radialDen L0 rc a ≤ D)
    (Db : radialDen L0 rc b ≤ D) : radialDen L0 rc t ≤ D := by
  have p : 0 < b - a := sub_pos.2 ab
  have id : radialDen L0 rc t * (b - a) = (b - t) * radialDen L0 rc a + (t - a) * radialDen L0 rc b -
      (L0 ^ 2 + rc ^ 2) * (t - a) * (b - t) * (b - a) := by unfold radialDen; ring
  have h0 : 0 ≤ (L0 ^ 2 + rc ^ 2) * (t - a) * (b - t) * (b - a) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 ht.1)) (sub_nonneg.2 ht.2)) p.le
  have h1 := mul_le_mul_of_nonneg_left Da (sub_nonneg.2 ht.2)
  have h2 := mul_le_mul_of_nonneg_left Db (sub_nonneg.2 ht.1)
  have : radialDen L0 rc t * (b - a) ≤ D * (b - a) := by
    have e : (b - t) * D + (t - a) * D = D * (b - a) := by ring
    linarith
  exact le_of_mul_le_mul_right this p

/-- The bound of `om` below, lines 278-280. -/
private lemma radialOm_ge {L0 rc a b t D : ℝ} {kt ks kd : ℕ} (L0p : 0 < L0) (rcp : 0 < rc) (a0 : 0 ≤ a)
    (ab : a < b) (ht : t ∈ Set.Icc a b) (tp : 0 < t ^ kt * (1 - t) ^ ks) (b1 : b ≤ 1)
    (Da : radialDen L0 rc a ≤ D) (Db : radialDen L0 rc b ≤ D) :
    1 / (b ^ kt * (1 - a) ^ ks * D ^ kd) ≤ radialOm L0 rc kt ks kd t := by
  have t0 : 0 ≤ t := a0.trans ht.1
  have s0 : 0 ≤ 1 - t := by linarith [ht.2]
  have d0 := radialDen_pos L0p rcp t
  refine one_div_le_one_div_of_le (mul_pos tp (pow_pos d0 _)) ?_
  have h1 : t ^ kt ≤ b ^ kt := pow_le_pow_left₀ t0 ht.2 _
  have h2 : (1 - t) ^ ks ≤ (1 - a) ^ ks := pow_le_pow_left₀ s0 (by linarith [ht.1]) _
  have h3 : radialDen L0 rc t ^ kd ≤ D ^ kd := pow_le_pow_left₀ d0.le (radialDen_le ab ht Da Db) _
  have b0 : 0 ≤ b := a0.trans ab.le
  have a1 : 0 ≤ 1 - a := by linarith [ht.1, ht.2]
  exact mul_le_mul (mul_le_mul h1 h2 (pow_nonneg s0 _) (pow_nonneg b0 _)) h3 (pow_nonneg d0.le _)
    (mul_nonneg (pow_nonneg b0 _) (pow_nonneg a1 _))

/-- The powers of `t` and `1 - t` are positive on a cell that passes the test of line 236. -/
private lemma radial_powers_pos {a b t : ℝ} {kt ks : ℕ} (a0 : 0 ≤ a) (b1 : b ≤ 1) (ab : a < b)
    (tt : kt = 0 ∨ 0 < a) (ts : ks = 0 ∨ b < 1) (ht : t ∈ Set.Icc a b) : 0 < t ^ kt * (1 - t) ^ ks := by
  refine mul_pos ?_ ?_
  · rcases tt with h | h
    · rw [h, pow_zero]; exact one_pos
    · exact pow_pos (h.trans_le ht.1) _
  · rcases ts with h | h
    · rw [h, pow_zero]; exact one_pos
    · exact pow_pos (by linarith [ht.2]) _

private lemma radialWeight_ofReal (L0 rc : ℝ) (kt ks kd : ℕ) (t : ℝ) :
    radialWeight L0 rc kt ks kd (t : ℂ) = (radialOm L0 rc kt ks kd t : ℂ) := by
  unfold radialWeight radialDenom radialOm radialDen
  simp only [zpow_neg, zpow_natCast]
  push_cast
  ring

private lemma radialGapSq_eq (L0 rc μ A B : ℝ) : radialGapSq L0 rc μ A B = gapSq L0 rc μ A B := by
  have re : (radialPole L0 rc).re = rc ^ 2 / (L0 ^ 2 + rc ^ 2) := by
    unfold radialPole
    rw [Complex.div_ofReal_re, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
      add_zero]
  have im : (radialPole L0 rc).im = L0 * rc / (L0 ^ 2 + rc ^ 2) := by
    unfold radialPole
    rw [Complex.div_ofReal_im, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one,
      zero_add]
  unfold radialGapSq gapSq
  rw [re, im]

/-- The bound on the ellipse and the error of interpolation for the radial weight (`sup_47`). -/
private lemma radial_bound {L0 rc a b : ℝ} {kt ks kd n : ℕ} (a0 : 0 ≤ a) (ab : a < b) (b1 : b ≤ 1) (L0p : 0 < L0)
    (rcp : 0 < rc) (n1 : 1 ≤ n) (ρ : ℝ) (ρ1 : 1 < ρ)
    (use : RadialUsable L0 rc kt ks kd ((a + b) / 2) ((b - a) / 2 * (ρ + 1 / ρ) / 2)
      ((b - a) / 2 * (ρ - 1 / ρ) / 2))
    (p : ℝ[X]) (pd : p.natDegree ≤ n)
    (nodes : ∀ k ≤ n, p.eval ((a + b) / 2 + (b - a) / 2 * Chebyshev.node n k) =
      radialOm L0 rc kt ks kd ((a + b) / 2 + (b - a) / 2 * Chebyshev.node n k))
    (t : ℝ) (ht : t ∈ Set.Icc a b) :
    |p.eval t - radialOm L0 rc kt ks kd t| ≤
      4 * radialMaj L0 rc kt ks kd ((a + b) / 2) ((b - a) / 2 * (ρ + 1 / ρ) / 2) ((b - a) / 2 * (ρ - 1 / ρ) / 2) /
        (ρ ^ n * (ρ - 1)) ∧
    radialOm L0 rc kt ks kd t ≤
      radialMaj L0 rc kt ks kd ((a + b) / 2) ((b - a) / 2 * (ρ + 1 / ρ) / 2) ((b - a) / 2 * (ρ - 1 / ρ) / 2) := by
  have eA : (b - a) / 2 * bernsteinA ρ = (b - a) / 2 * (ρ + 1 / ρ) / 2 := by
    unfold bernsteinA; rw [one_div]; ring
  have eB : (b - a) / 2 * bernsteinB ρ = (b - a) / 2 * (ρ - 1 / ρ) / 2 := by
    unfold bernsteinB; rw [one_div]; ring
  have old := sup_47.1 a b L0 rc ρ kt ks kd n a0 ab b1 L0p rcp ρ1 n1
  dsimp only at old
  rw [eA, eB, radialGapSq_eq] at old
  obtain ⟨⟨U, -, -, -, region⟩, interp⟩ := old
    ((em (kt = 0)).imp_right use.1) ((em (ks = 0)).imp_right use.2.1) ((em (kd = 0)).imp_right use.2.2)
  have eM : ((a + b) / 2 - (b - a) / 2 * (ρ + 1 / ρ) / 2) ^ (-(kt : ℤ)) *
      (1 - (a + b) / 2 - (b - a) / 2 * (ρ + 1 / ρ) / 2) ^ (-(ks : ℤ)) *
      ((L0 ^ 2 + rc ^ 2) * gapSq L0 rc ((a + b) / 2) ((b - a) / 2 * (ρ + 1 / ρ) / 2)
        ((b - a) / 2 * (ρ - 1 / ρ) / 2)) ^ (-(kd : ℤ)) =
      radialMaj L0 rc kt ks kd ((a + b) / 2) ((b - a) / 2 * (ρ + 1 / ρ) / 2) ((b - a) / 2 * (ρ - 1 / ρ) / 2) := by
    unfold radialMaj
    simp only [zpow_neg, zpow_natCast]
    ring
  rw [eM] at region interp
  exact from_sup47 (om := radialOm L0 rc kt ks kd) (W := radialWeight L0 rc kt ks kd) ab ρ1
    (radialWeight_ofReal L0 rc kt ks kd) region interp p pd nodes t ht

/-- `radial_weights_on_cell`. Assumed: the cell and the data of the page; `1 ≤ n ≤ 32` (the callers give 8, 16 or 32);
the rule of `gauss_legendre_01`.

The exact weights are `exactWeight`: `ω_i L0³ t_i² (1 - t_i)⁻⁴ (p(t_i) + s) / om(t_i)` with `p` a polynomial within
`e` of `om` on the cell, `s = e` if not signed and `0` if signed. Every column is the triple of `arb_to_ball` of them.
Not signed: the second output is `0`, the weights are `> 0`, and the rule bounds the integral of every admissible
`G ≥ 0` from above (`Adm`: `G vol / om` is a polynomial of degree `≤ 2 N - 1 - n`; `n` is dropped if all exponents are
`0`). Signed: `E ≥ 0` or `+∞`; if finite, `E` is `0` or above `10⁻⁸⁶`, `E ≥ e / om` on the cell, and `SignedRule`. -/
theorem radial_weights_on_cell.contract (M : ArithModel) {a b : ℝ} (a0 : 0 ≤ a) (ab : a < b) (b1 : b ≤ 1) {N : ℕ}
    {y c : Fin N → ℝ} (gauss : GaussRule01 N y c) (kt ks kd : ℕ) {L0 rc : ℝ} (L0p : 0 < L0) (rcp : 0 < rc) {n : ℕ}
    (n1 : 1 ≤ n) (n32 : n ≤ 32) (signed : Bool) (col : Fin N → RealBall) (E : Float64Val)
    (out : (col, E) ∈ radial_weights_on_cell M a b y c kt ks kd L0 rc n signed) :
    ((kt = 0 ∨ 0 < a) ∧ (ks = 0 ∨ b < 1)) ∧
    ∃ (p : ℝ[X]) (e : ℝ), p.natDegree ≤ radialDeg kt ks kd n ∧ 0 ≤ e ∧
      (∀ t ∈ Set.Icc a b, |p.eval t - radialOm L0 rc kt ks kd t| ≤ e) ∧
      (kt = 0 ∧ ks = 0 ∧ kd = 0 → p = 1 ∧ e = 0 ∧ E = float64Zero) ∧
      (∀ i, Column (col i) (exactWeight a b y c (radialVol L0) (radialOm L0 rc kt ks kd) p
        (if signed then 0 else e) i)) ∧
      (signed = false → E = float64Zero ∧
        (∀ i, 0 < exactWeight a b y c (radialVol L0) (radialOm L0 rc kt ks kd) p e i) ∧
        (∀ G : ℝ → ℝ, Adm a b N (radialDeg kt ks kd n) (radialVol L0) (radialOm L0 rc kt ks kd) G →
          (∀ t ∈ Set.Ioo a b, 0 ≤ G t) →
          IntegrableOn (fun t => G t * radialVol L0 t) (Set.Ioo a b) ∧
          ∫ t in Set.Ioo a b, G t * radialVol L0 t ≤
            ∑ i, exactWeight a b y c (radialVol L0) (radialOm L0 rc kt ks kd) p e i * G (nodeOn a b y i)) ∧
        UpperRule (exactWeight a b y c (radialVol L0) (radialOm L0 rc kt ks kd) p e) (nodeOn a b y)
          (cellMeasure a b (radialVol L0))
          (Adm a b N (radialDeg kt ks kd n) (radialVol L0) (radialOm L0 rc kt ks kd))) ∧
      (signed = true → NonNegOrInf E ∧ (E.IsFin →
        (E.val = 0 ∨ 1 / 10 ^ 86 < E.val) ∧
        (∀ t ∈ Set.Icc a b, e ≤ E.val * radialOm L0 rc kt ks kd t) ∧
        SignedRule (exactWeight a b y c (radialVol L0) (radialOm L0 rc kt ks kd) p 0) (nodeOn a b y)
          (cellMeasure a b (radialVol L0))
          (AdmC a b N (radialDeg kt ks kd n) (radialVol L0) (radialOm L0 rc kt ks kd)) E.val)) := by
  rw [radial_weights_on_cell_def] at out
  obtain ⟨⟨⟩, test, q, call, col', hcol, E', hE, out⟩ := out
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Prog.mem_pure.1 out)
  have tt := test.1
  have ts : ks = 0 ∨ b < 1 := test.2.imp_right fun h => lt_of_le_of_ne b1 h
  refine ⟨⟨tt, ts⟩, ?_⟩
  have pows : ∀ t ∈ Set.Icc a b, 0 < t ^ kt * (1 - t) ^ ks := fun t ht => radial_powers_pos a0 b1 ab tt ts ht
  have ompos : ∀ t ∈ Set.Icc a b, 0 < radialOm L0 rc kt ks kd t := fun t ht =>
    div_pos one_pos (mul_pos (pows t ht) (pow_pos (radialDen_pos L0p rcp t) _))
  have omc : ContinuousOn (radialOm L0 rc kt ks kd) (Set.Icc a b) := by
    have h : Continuous fun t : ℝ => t ^ kt * (1 - t) ^ ks * radialDen L0 rc t ^ kd := by
      unfold radialDen; fun_prop
    exact continuousOn_const.div h.continuousOn fun t ht =>
      (mul_pos (pows t ht) (pow_pos (radialDen_pos L0p rcp t) _)).ne'
  have volm : Measurable (radialVol L0) := by unfold radialVol; fun_prop
  have vol0 : ∀ t, 0 ≤ radialVol L0 t := fun t => by
    unfold radialVol
    exact div_nonneg (mul_nonneg (pow_nonneg L0p.le _) (sq_nonneg _)) (Even.pow_nonneg (by decide) _)
  have volpos : ∀ t ∈ Set.Ioo a b, 0 < radialVol L0 t := fun t ht => by
    have t0 : 0 < t := lt_of_le_of_lt a0 ht.1
    have s0 : 0 < 1 - t := by linarith [ht.2]
    exact div_pos (mul_pos (pow_pos L0p _) (pow_pos t0 _)) (pow_pos s0 _)
  -- the polynomial and its error, with or without the call
  have info : (inT a b q.1).natDegree ≤ radialDeg kt ks kd n ∧ 0 ≤ q.2 ∧
      (∀ t ∈ Set.Icc a b, |(inT a b q.1).eval t - radialOm L0 rc kt ks kd t| ≤ q.2) ∧
      (kt = 0 ∧ ks = 0 ∧ kd = 0 → inT a b q.1 = 1 ∧ q.2 = 0) ∧
      (¬ (kt = 0 ∧ ks = 0 ∧ kd = 0) → ∀ t ∈ Set.Icc a b,
        4 * radialOm L0 rc kt ks kd t ≤ q.2 * (400 ^ 32 * 399)) := by
    unfold radialDeg
    split_ifs at call ⊢ with z
    · obtain rfl := Prog.mem_pure.1 call
      have one : ∀ t : ℝ, radialOm L0 rc kt ks kd t = 1 := fun t => by
        unfold radialOm; rw [z.1, z.2.1, z.2.2]; simp
      refine ⟨by rw [inT_one, natDegree_one], le_rfl, fun t _ => ?_, fun _ => ⟨inT_one a b, rfl⟩,
        fun h => (h z).elim⟩
      rw [inT_one, eval_one, one t, sub_self, abs_zero]
    · have h := majorant_call_bound M ab call ompos
        (fun ρ ρ1 use p pd nodes t ht => radial_bound a0 ab b1 L0p rcp n1 ρ ρ1 use p pd nodes t ht)
      exact ⟨h.1, h.2.1, h.2.2.1, fun h' => (z h').elim, fun _ => h.2.2.2 n32⟩
  obtain ⟨pd, e0, close, zero, large⟩ := info
  -- the second output when signed
  have second : signed = true → NonNegOrInf E ∧ (kt = 0 ∧ ks = 0 ∧ kd = 0 → E = float64Zero) ∧ (E.IsFin →
      (E.val = 0 ∨ 1 / 10 ^ 86 < E.val) ∧ ∀ t ∈ Set.Icc a b, q.2 ≤ E.val * radialOm L0 rc kt ks kd t) := by
    intro s
    rw [if_pos s] at hE
    obtain ⟨D, ⟨Da, Db⟩, hE⟩ := hE
    have c := up_error_contract M hE
    have D0 : 0 < D := (radialDen_pos L0p rcp a).trans_le Da
    have b0 : 0 < b := lt_of_le_of_lt a0 ab
    have a1 : 0 < 1 - a := by linarith
    set m := 1 / (b ^ kt * (1 - a) ^ ks * D ^ kd) with hm
    have m0 : 0 < m := div_pos one_pos (mul_pos (mul_pos (pow_pos b0 _) (pow_pos a1 _)) (pow_pos D0 _))
    have low : ∀ t ∈ Set.Icc a b, m ≤ radialOm L0 rc kt ks kd t := fun t ht =>
      radialOm_ge L0p rcp a0 ab ht (pows t ht) b1 Da Db
    have zeroE : kt = 0 ∧ ks = 0 ∧ kd = 0 → E = float64Zero := fun z => by
      refine c.2.1 ?_
      rw [(zero z).2, zero_div]
    refine ⟨c.1, zeroE, fun fin => ?_⟩
    by_cases z : kt = 0 ∧ ks = 0 ∧ kd = 0
    · rw [zeroE z]
      refine ⟨Or.inl rfl, fun t _ => ?_⟩
      rw [(zero z).2]; exact le_of_eq (zero_mul _).symm
    have K0 : (0 : ℝ) < 400 ^ 32 * 399 := by positivity
    have am : a ∈ Set.Icc a b := ⟨le_rfl, ab.le⟩
    have x4 : 4 / (400 ^ 32 * 399) ≤ q.2 / m := by
      rw [div_le_div_iff₀ K0 m0]
      exact (mul_le_mul_of_nonneg_left (low a am) (by norm_num)).trans (large z a am)
    have tiny : (2 : ℝ) ^ (-1022 : ℤ) ≤ 4 / (400 ^ 32 * 399) := by
      have h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-300 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have h2 : (2 : ℝ) ^ (-300 : ℤ) = (1 / 2 ^ 150) ^ 2 := by
        rw [show (-300 : ℤ) = -((150 : ℕ) : ℤ) * ((2 : ℕ) : ℤ) by norm_num, zpow_mul, zpow_neg, zpow_natCast,
          zpow_natCast, one_div]
      refine h1.trans (h2.le.trans ?_)
      norm_num
    have xE := c.2.2 fin (tiny.trans x4)
    refine ⟨Or.inr (lt_of_lt_of_le ?_ (x4.trans xE)), fun t ht => ?_⟩
    · norm_num
    have E0 : 0 ≤ E.val := c.1.2 fin
    calc q.2 = q.2 / m * m := (div_mul_cancel₀ _ m0.ne').symm
      _ ≤ E.val * m := mul_le_mul_of_nonneg_right xE m0.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (low t ht) E0
  have zeroAll : kt = 0 ∧ ks = 0 ∧ kd = 0 → E = float64Zero := fun z => by
    cases hs : signed
    · rw [hs] at hE; exact Prog.mem_pure.1 hE
    · exact (second hs).2.1 z
  refine ⟨inT a b q.1, q.2, pd, e0, close, fun z => ⟨(zero z).1, (zero z).2, zeroAll z⟩,
    fun i => column_contract M (hcol i), fun s => ?_, fun s => ?_⟩
  · have up := upper_core ab gauss volm vol0 volpos omc ompos pd e0 close
    rw [if_neg (by rw [s]; decide)] at hE
    exact ⟨Prog.mem_pure.1 hE, up.1, up.2.1, up.2.2⟩
  · have c := second s
    refine ⟨c.1, fun fin => ⟨(c.2.2 fin).1, (c.2.2 fin).2, ?_⟩⟩
    exact signed_core ab gauss volm vol0 omc ompos pd close (c.1.2 fin) (c.2.2 fin).2

/-! ### `angular_weights_on_cell` -/

/-- `om(x)`, lines 296-297. -/
noncomputable def angularOm (ky kv : ℕ) (x : ℝ) : ℝ := 1 / ((1 - x) ^ ky * (1 + x) ^ kv)

/-- The number that `majorant` returns, lines 307-308. -/
noncomputable def angularMaj (ky kv : ℕ) (μ A _B : ℝ) : ℝ := 1 / (1 - μ - A) ^ ky / (1 + μ - A) ^ kv

/-- `majorant` does not return `None`, lines 303-306. -/
def AngularUsable (ky : ℕ) (μ A _B : ℝ) : Prop := (ky ≠ 0 → 0 < 1 - μ - A) ∧ 0 < 1 + μ - A

/-- As `radialDeg`. -/
def angularDeg (ky kv n : ℕ) : ℕ := if ky = 0 ∧ kv = 0 then 0 else n

/-- `orbit.tables.angular_weights_on_cell`, lines 287-318. As `radial_weights_on_cell`, without the volume. If both
exponents are `0`, the plain weights and `0.0`, whatever `signed` is (lines 299-300). -/
noncomputable irreducible_def angular_weights_on_cell (M : ArithModel) (a b : ℝ) {N : ℕ} (y c : Fin N → ℝ)
    (ky kv n : ℕ) (signed : Bool) : Prog ((Fin N → RealBall) × Float64Val) := do
  Prog.require (ky = 0 ∨ b < 1)
  if ky = 0 ∧ kv = 0 then
    (Prog.each fun i => column M (weightOn a b c i)) >>= fun col => pure (col, float64Zero)
  else
    majorant_call M (angularOm ky kv) a b n (AngularUsable ky) (angularMaj ky kv) >>= fun q =>
    (Prog.each fun i => column M (exactWeight a b y c (fun _ => 1) (angularOm ky kv) (inT a b q.1)
      (if signed then 0 else q.2) i)) >>= fun col =>
    (if signed then up_error M (q.2 * (1 - a) ^ ky * (1 + b) ^ kv) else pure float64Zero) >>= fun E =>
    pure (col, E)

/-- There is a result if the test of line 293 passes and, when a weight has a pole, one ellipse is usable. -/
theorem angular_weights_on_cell.exists_result (M : ArithModel) {a b : ℝ} (a0 : 0 ≤ a) (ab : a < b) (b1 : b ≤ 1)
    {N : ℕ} (y c : Fin N → ℝ) (ky kv : ℕ) {n : ℕ} (n1 : 1 ≤ n) (signed : Bool) (test : ky = 0 ∨ b < 1)
    (ell : (ky = 0 ∧ kv = 0) ∨ ∃ ρ ∈ ELLIPSES M, AngularUsable ky ((a + b) / 2)
      ((b - a) / 2 * (ρ + 1 / ρ) / 2) ((b - a) / 2 * (ρ - 1 / ρ) / 2)) :
    ∃ r, r ∈ angular_weights_on_cell M a b y c ky kv n signed := by
  rw [angular_weights_on_cell_def]
  refine Prog.exists_bind (Prog.exists_require test) fun _ _ => ?_
  by_cases z : ky = 0 ∧ kv = 0
  · rw [if_pos z]
    exact Prog.exists_bind (Prog.exists_each fun i => column_exists M _) fun _ _ => Prog.exists_pure _
  rw [if_neg z]
  obtain ⟨q, hq, q0⟩ := majorant_call_exists M (angularOm ky kv) a b n1 (AngularUsable ky) (angularMaj ky kv)
    (ell.resolve_left z)
  refine Prog.exists_bind ⟨q, hq⟩ fun q' hq' => ?_
  refine Prog.exists_bind (Prog.exists_each fun i => column_exists M _) fun _ _ => ?_
  refine Prog.exists_bind ?_ fun _ _ => Prog.exists_pure _
  cases signed
  · exact ⟨float64Zero, rfl⟩
  refine up_error_exists M ?_
  have a1 : 0 ≤ 1 - a := by linarith
  have b0 : 0 ≤ 1 + b := by linarith
  obtain ⟨⟨_, at_nodes⟩, ρ, hρ, use, le⟩ := hq'
  have D0 : 0 < ρ ^ n * (ρ - 1) := by
    have := (ellipses_range M ρ hρ).1
    exact mul_pos (pow_pos (by linarith) _) (by linarith)
  have maj0 : 0 ≤ angularMaj ky kv ((a + b) / 2) ((b - a) / 2 * (ρ + 1 / ρ) / 2)
      ((b - a) / 2 * (ρ - 1 / ρ) / 2) := by
    refine div_nonneg (div_nonneg zero_le_one ?_) (pow_nonneg use.2.le _)
    by_cases k : ky = 0
    · rw [k, pow_zero]; exact zero_le_one
    · exact pow_nonneg (use.1 k).le _
  have : 0 ≤ q'.2 := le_trans (div_nonneg (mul_nonneg (by norm_num) maj0) D0.le) le
  exact mul_nonneg (mul_nonneg this (pow_nonneg a1 _)) (pow_nonneg b0 _)

private lemma angularWeight_ofReal (ky kv : ℕ) (x : ℝ) :
    angularWeight ky kv (x : ℂ) = (angularOm ky kv x : ℂ) := by
  unfold angularWeight angularOm
  simp only [zpow_neg, zpow_natCast]
  push_cast
  ring

/-- The bound on the ellipse and the error of interpolation for the angular weight (`sup_47`). -/
private lemma angular_bound {a b : ℝ} {ky kv n : ℕ} (a0 : 0 ≤ a) (ab : a < b) (b1 : b ≤ 1) (n1 : 1 ≤ n) (ρ : ℝ)
    (ρ1 : 1 < ρ)
    (use : AngularUsable ky ((a + b) / 2) ((b - a) / 2 * (ρ + 1 / ρ) / 2) ((b - a) / 2 * (ρ - 1 / ρ) / 2))
    (p : ℝ[X]) (pd : p.natDegree ≤ n)
    (nodes : ∀ k ≤ n, p.eval ((a + b) / 2 + (b - a) / 2 * Chebyshev.node n k) =
      angularOm ky kv ((a + b) / 2 + (b - a) / 2 * Chebyshev.node n k))
    (t : ℝ) (ht : t ∈ Set.Icc a b) :
    |p.eval t - angularOm ky kv t| ≤
      4 * angularMaj ky kv ((a + b) / 2) ((b - a) / 2 * (ρ + 1 / ρ) / 2) ((b - a) / 2 * (ρ - 1 / ρ) / 2) /
        (ρ ^ n * (ρ - 1)) ∧
    angularOm ky kv t ≤
      angularMaj ky kv ((a + b) / 2) ((b - a) / 2 * (ρ + 1 / ρ) / 2) ((b - a) / 2 * (ρ - 1 / ρ) / 2) := by
  have eA : (b - a) / 2 * bernsteinA ρ = (b - a) / 2 * (ρ + 1 / ρ) / 2 := by
    unfold bernsteinA; rw [one_div]; ring
  have old := sup_47.2 a b ρ ky kv n (by linarith) ab b1 ρ1 n1
  dsimp only at old
  rw [eA] at old
  obtain ⟨⟨U, -, -, -, region⟩, interp⟩ := old ((em (ky = 0)).imp_right use.1) use.2
  have eM : (1 - (a + b) / 2 - (b - a) / 2 * (ρ + 1 / ρ) / 2) ^ (-(ky : ℤ)) *
      (1 + (a + b) / 2 - (b - a) / 2 * (ρ + 1 / ρ) / 2) ^ (-(kv : ℤ)) =
      angularMaj ky kv ((a + b) / 2) ((b - a) / 2 * (ρ + 1 / ρ) / 2) ((b - a) / 2 * (ρ - 1 / ρ) / 2) := by
    unfold angularMaj
    simp only [zpow_neg, zpow_natCast]
    ring
  rw [eM] at region interp
  exact from_sup47 (om := angularOm ky kv) (W := angularWeight ky kv) ab ρ1 (angularWeight_ofReal ky kv) region
    interp p pd nodes t ht

private lemma cellMeasure_one (a b : ℝ) : cellMeasure a b (fun _ => 1) = volume.restrict (Set.Ioo a b) := by
  have h : (fun _ : ℝ => ENNReal.ofReal 1) = 1 := by funext; simp
  rw [cellMeasure, h, withDensity_one]

/-- `angular_weights_on_cell`. Assumed: `0 ≤ a < b ≤ 1`; `1 ≤ n ≤ 32`; the rule of `gauss_legendre_01`.
As `radial_weights_on_cell.contract`, without the factor of the volume. -/
theorem angular_weights_on_cell.contract (M : ArithModel) {a b : ℝ} (a0 : 0 ≤ a) (ab : a < b) (b1 : b ≤ 1) {N : ℕ}
    {y c : Fin N → ℝ} (gauss : GaussRule01 N y c) (ky kv : ℕ) {n : ℕ} (n1 : 1 ≤ n) (n32 : n ≤ 32) (signed : Bool)
    (col : Fin N → RealBall) (E : Float64Val)
    (out : (col, E) ∈ angular_weights_on_cell M a b y c ky kv n signed) :
    (ky = 0 ∨ b < 1) ∧
    ∃ (p : ℝ[X]) (e : ℝ), p.natDegree ≤ angularDeg ky kv n ∧ 0 ≤ e ∧
      (∀ t ∈ Set.Icc a b, |p.eval t - angularOm ky kv t| ≤ e) ∧
      (ky = 0 ∧ kv = 0 → p = 1 ∧ e = 0 ∧ E = float64Zero) ∧
      (∀ i, Column (col i) (exactWeight a b y c (fun _ => 1) (angularOm ky kv) p (if signed then 0 else e) i)) ∧
      (signed = false → E = float64Zero ∧
        (∀ i, 0 < exactWeight a b y c (fun _ => 1) (angularOm ky kv) p e i) ∧
        (∀ G : ℝ → ℝ, Adm a b N (angularDeg ky kv n) (fun _ => 1) (angularOm ky kv) G →
          (∀ t ∈ Set.Ioo a b, 0 ≤ G t) →
          IntegrableOn G (Set.Ioo a b) ∧
          ∫ t in Set.Ioo a b, G t ≤
            ∑ i, exactWeight a b y c (fun _ => 1) (angularOm ky kv) p e i * G (nodeOn a b y i)) ∧
        UpperRule (exactWeight a b y c (fun _ => 1) (angularOm ky kv) p e) (nodeOn a b y)
          (volume.restrict (Set.Ioo a b)) (Adm a b N (angularDeg ky kv n) (fun _ => 1) (angularOm ky kv))) ∧
      (signed = true → NonNegOrInf E ∧ (E.IsFin →
        (E.val = 0 ∨ 1 / 10 ^ 86 < E.val) ∧
        (∀ t ∈ Set.Icc a b, e ≤ E.val * angularOm ky kv t) ∧
        SignedRule (exactWeight a b y c (fun _ => 1) (angularOm ky kv) p 0) (nodeOn a b y)
          (volume.restrict (Set.Ioo a b))
          (AdmC a b N (angularDeg ky kv n) (fun _ => 1) (angularOm ky kv)) E.val)) := by
  rw [angular_weights_on_cell_def] at out
  obtain ⟨⟨⟩, test, out⟩ := out
  have ts : ky = 0 ∨ b < 1 := test
  refine ⟨ts, ?_⟩
  have pows : ∀ t ∈ Set.Icc a b, 0 < (1 - t) ^ ky * (1 + t) ^ kv := fun t ht => by
    have t0 : 0 ≤ t := a0.trans ht.1
    refine mul_pos ?_ (pow_pos (by linarith) _)
    rcases ts with h | h
    · rw [h, pow_zero]; exact one_pos
    · exact pow_pos (by linarith [ht.2]) _
  have ompos : ∀ t ∈ Set.Icc a b, 0 < angularOm ky kv t := fun t ht => div_pos one_pos (pows t ht)
  have omc : ContinuousOn (angularOm ky kv) (Set.Icc a b) := by
    have h : Continuous fun t : ℝ => (1 - t) ^ ky * (1 + t) ^ kv := by fun_prop
    exact continuousOn_const.div h.continuousOn fun t ht => (pows t ht).ne'
  have volm : Measurable fun _ : ℝ => (1 : ℝ) := measurable_const
  have vol0 : ∀ _ : ℝ, (0 : ℝ) ≤ 1 := fun _ => zero_le_one
  -- the upper rule, from the polynomial and its error
  have upper : ∀ (p : ℝ[X]) (e : ℝ), p.natDegree ≤ angularDeg ky kv n → 0 ≤ e →
      (∀ t ∈ Set.Icc a b, |p.eval t - angularOm ky kv t| ≤ e) →
      (∀ i, 0 < exactWeight a b y c (fun _ => 1) (angularOm ky kv) p e i) ∧
      (∀ G : ℝ → ℝ, Adm a b N (angularDeg ky kv n) (fun _ => 1) (angularOm ky kv) G →
        (∀ t ∈ Set.Ioo a b, 0 ≤ G t) → IntegrableOn G (Set.Ioo a b) ∧
        ∫ t in Set.Ioo a b, G t ≤
          ∑ i, exactWeight a b y c (fun _ => 1) (angularOm ky kv) p e i * G (nodeOn a b y i)) ∧
      UpperRule (exactWeight a b y c (fun _ => 1) (angularOm ky kv) p e) (nodeOn a b y)
        (volume.restrict (Set.Ioo a b)) (Adm a b N (angularDeg ky kv n) (fun _ => 1) (angularOm ky kv)) := by
    intro p e pd e0 close
    have up := upper_core ab gauss volm vol0 (fun _ _ => one_pos) omc ompos pd e0 close
    rw [cellMeasure_one] at up
    exact ⟨up.1, fun G adm G0 => by simpa only [mul_one] using up.2.1 G adm G0, up.2.2⟩
  have signedR : ∀ (p : ℝ[X]) (e E' : ℝ), p.natDegree ≤ angularDeg ky kv n →
      (∀ t ∈ Set.Icc a b, |p.eval t - angularOm ky kv t| ≤ e) → 0 ≤ E' →
      (∀ t ∈ Set.Icc a b, e ≤ E' * angularOm ky kv t) →
      SignedRule (exactWeight a b y c (fun _ => 1) (angularOm ky kv) p 0) (nodeOn a b y)
        (volume.restrict (Set.Ioo a b)) (AdmC a b N (angularDeg ky kv n) (fun _ => 1) (angularOm ky kv)) E' := by
    intro p e E' pd close E0 big
    have s := signed_core ab gauss volm vol0 omc ompos pd close E0 big
    rwa [cellMeasure_one] at s
  by_cases z : ky = 0 ∧ kv = 0
  · rw [if_pos z] at out
    obtain ⟨col', hcol, out⟩ := out
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Prog.mem_pure.1 out)
    have one : ∀ t : ℝ, angularOm ky kv t = 1 := fun t => by unfold angularOm; rw [z.1, z.2]; simp
    have pd : (1 : ℝ[X]).natDegree ≤ angularDeg ky kv n := by rw [natDegree_one]; exact Nat.zero_le _
    have close : ∀ t ∈ Set.Icc a b, |(1 : ℝ[X]).eval t - angularOm ky kv t| ≤ (0 : ℝ) := fun t _ => by
      rw [eval_one, one t, sub_self, abs_zero]
    have weight : ∀ i, exactWeight a b y c (fun _ => 1) (angularOm ky kv) 1 0 i = weightOn a b c i := fun i => by
      unfold exactWeight; rw [eval_one, one, add_zero, mul_one, mul_one, div_one]
    have up := upper 1 0 pd le_rfl close
    have sg := signedR 1 0 0 pd close le_rfl (fun t _ => le_of_eq (zero_mul _).symm)
    refine ⟨1, 0, pd, le_rfl, close, fun _ => ⟨rfl, rfl, rfl⟩, fun i => ?_, fun _ => ⟨rfl, up⟩,
      fun _ => ⟨nonNegOrInf_zero, fun _ => ⟨Or.inl rfl, fun t _ => le_of_eq (zero_mul _).symm, sg⟩⟩⟩
    rw [ite_self, weight]
    exact column_contract M (hcol i)
  rw [if_neg z] at out
  obtain ⟨q, call, col', hcol, E', hE, out⟩ := out
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Prog.mem_pure.1 out)
  have h := majorant_call_bound M ab call ompos
    (fun ρ ρ1 use p pd nodes t ht => angular_bound a0 ab b1 n1 ρ ρ1 use p pd nodes t ht)
  have deg : angularDeg ky kv n = n := if_neg z
  have pd : (inT a b q.1).natDegree ≤ angularDeg ky kv n := h.1.trans deg.ge
  have e0 := h.2.1
  have close := h.2.2.1
  have large := h.2.2.2 n32
  refine ⟨inT a b q.1, q.2, pd, e0, close, fun z' => (z z').elim, fun i => column_contract M (hcol i),
    fun s => ?_, fun s => ?_⟩
  · rw [if_neg (by rw [s]; decide)] at hE
    exact ⟨Prog.mem_pure.1 hE, upper _ _ pd e0 close⟩
  rw [if_pos s] at hE
  have c := up_error_contract M hE
  have a1 : 0 < 1 - a := by linarith
  have b0 : 0 < 1 + b := by linarith
  set m := 1 / ((1 - a) ^ ky * (1 + b) ^ kv) with hm
  have m0 : 0 < m := div_pos one_pos (mul_pos (pow_pos a1 _) (pow_pos b0 _))
  have low : ∀ t ∈ Set.Icc a b, m ≤ angularOm ky kv t := fun t ht => by
    have t0 : 0 ≤ t := a0.trans ht.1
    have s0 : 0 ≤ 1 - t := by linarith [ht.2]
    refine one_div_le_one_div_of_le (pows t ht) ?_
    exact mul_le_mul (pow_le_pow_left₀ s0 (by linarith [ht.1]) _)
      (pow_le_pow_left₀ (by linarith) (by linarith [ht.2]) _) (pow_nonneg (by linarith) _) (pow_nonneg a1.le _)
  have ex : q.2 * (1 - a) ^ ky * (1 + b) ^ kv = q.2 / m := by rw [hm, div_div_eq_mul_div, div_one, mul_assoc]
  rw [ex] at c
  refine ⟨c.1, fun fin => ?_⟩
  have K0 : (0 : ℝ) < 400 ^ 32 * 399 := by positivity
  have am : a ∈ Set.Icc a b := ⟨le_rfl, ab.le⟩
  have x4 : 4 / (400 ^ 32 * 399) ≤ q.2 / m := by
    rw [div_le_div_iff₀ K0 m0]
    exact (mul_le_mul_of_nonneg_left (low a am) (by norm_num)).trans (large a am)
  have tiny : (2 : ℝ) ^ (-1022 : ℤ) ≤ 4 / (400 ^ 32 * 399) := by
    have h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-300 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h2 : (2 : ℝ) ^ (-300 : ℤ) = (1 / 2 ^ 150) ^ 2 := by
      rw [show (-300 : ℤ) = -((150 : ℕ) : ℤ) * ((2 : ℕ) : ℤ) by norm_num, zpow_mul, zpow_neg, zpow_natCast,
        zpow_natCast, one_div]
    refine h1.trans (h2.le.trans ?_)
    norm_num
  have xE := c.2.2 fin (tiny.trans x4)
  have E0 : 0 ≤ E.val := c.1.2 fin
  have big : ∀ t ∈ Set.Icc a b, q.2 ≤ E.val * angularOm ky kv t := fun t ht =>
    calc q.2 = q.2 / m * m := (div_mul_cancel₀ _ m0.ne').symm
      _ ≤ E.val * m := mul_le_mul_of_nonneg_right xE m0.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (low t ht) E0
  refine ⟨Or.inr (lt_of_lt_of_le ?_ (x4.trans xE)), big, signedR _ _ _ pd close E0 big⟩
  norm_num

/-! ### The assumptions can all hold -/

/-- A result of `radial_weights_on_cell` with all three poles, both values of `signed`: cell `[1/4, 1/2]`, `L0 = r_c = 1`,
the rule of one point, the ellipse `ρ = 2`. -/
example (M : ArithModel) (signed : Bool) :
    ∃ r, r ∈ radial_weights_on_cell M (1 / 4) (1 / 2) (fun _ : Fin 1 => 1 / 2) (fun _ => 1) 1 1 1 1 1 8 signed := by
  refine radial_weights_on_cell.exists_result M (by norm_num) (by norm_num) (by norm_num) _ _ 1 1 1 1 1
    (by norm_num) signed ⟨Or.inr (by norm_num), Or.inr (by norm_num)⟩ (Or.inr ⟨2, by simp [ELLIPSES], ?_⟩)
  refine ⟨fun _ => by norm_num, fun _ => by norm_num, fun _ => ?_⟩
  refine add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (lt_max_of_lt_left (by norm_num)) 2)

/-- The same for `angular_weights_on_cell`. -/
example (M : ArithModel) (signed : Bool) :
    ∃ r, r ∈ angular_weights_on_cell M (1 / 4) (1 / 2) (fun _ : Fin 1 => 1 / 2) (fun _ => 1) 1 1 8 signed := by
  refine angular_weights_on_cell.exists_result M (by norm_num) (by norm_num) (by norm_num) _ _ 1 1
    (by norm_num) signed (Or.inr (by norm_num)) (Or.inr ⟨2, by simp [ELLIPSES], ?_⟩)
  exact ⟨fun _ => by norm_num, by norm_num⟩

/-- A function that the upper rule of one point bounds: all exponents `0`, `G = 1 / vol`. -/
example : Adm (1 / 4) (1 / 2) 1 (radialDeg 0 0 0 8) (radialVol 1) (radialOm 1 1 0 0 0)
    (fun t => 1 / radialVol 1 t) := by
  refine ⟨1, by simp [radialDeg], fun t ht => ?_⟩
  have t0 : 0 < t := lt_trans (by norm_num) ht.1
  have s0 : 0 < 1 - t := by linarith [ht.2]
  have v : radialVol 1 t ≠ 0 := by
    unfold radialVol
    exact (div_pos (by positivity) (pow_pos s0 _)).ne'
  rw [eval_one, one_mul, one_div_mul_cancel v]
  simp [radialOm]

end orbit.tables

#print axioms orbit.tables.arb_to_ball.contract
#print axioms orbit.tables.radial_weights_on_cell.contract
#print axioms orbit.tables.angular_weights_on_cell.contract
