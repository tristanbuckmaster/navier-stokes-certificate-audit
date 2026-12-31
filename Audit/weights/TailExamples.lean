import Audit.weights.TailExamplesBase

/-!
# `weights/tail.py`: the assumptions of `pointwise.Contract` hold together

One data set, with a share that passes the test.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd3a NSOrbit.Rnd5a Common
open scoped Classical

namespace weights.tail.tail_tests

open PW

namespace Ex

/-! ### `pointwise.Contract` -/

/-- A mesh cell from the axis to `t = 1/2`, `L0 = 1`, the fourth and the third row 1, all else 0. -/
noncomputable def I0 (M : ArithModel) : Inp :=
  ⟨float64Zero, float64Zero, float64One, float64One, float64Zero, float64Zero, float64Zero, float64Zero,
    float64Zero, float64Zero, float64Zero, float64Zero, float64Zero, float64Zero, float64One, float64Zero,
    lit M (1 / 2), 1⟩

noncomputable def P0 : PIn :=
  ⟨float64Two, float64Zero, float64Zero, float64Zero, float64Zero, float64Zero, float64One, float64Zero,
    float64Zero, float64Zero, float64Zero, float64One, float64Zero, float64Two, 0, 0⟩

/-- All assumptions of `pointwise.Contract` hold for one data set. -/
theorem pointwise_example (M : ArithModel) : ∃ (c w0 : Float64Val) (I : Inp) (P : PIn),
    (c.IsFin ∧ 0 ≤ c.val) ∧ (w0.IsFin ∧ 0 ≤ w0.val) ∧ Ok M c w0 I ∧ PData I P ∧ PointPassed M c w0 I P := by
  have z : float64Zero.IsFin ∧ float64Zero.val = 0 := ⟨trivial, val_float64Zero⟩
  have o : float64One.IsFin ∧ float64One.val = 1 := ⟨trivial, val_float64One⟩
  have two : float64Two.IsFin ∧ float64Two.val = 2 := ⟨trivial, val_float64Two⟩
  have hf : (lit M (1 / 2)).IsFin ∧ (lit M (1 / 2)).val = 1 / 2 := lit_exact M half_float
  have g0 : In M (.f float64Zero) 0 0 := leaf z.1 z.2
  have g1 : In M (.f float64One) 1 1 := leaf o.1 o.2
  have g2 : In M (.f float64Two) 2 2 := leaf two.1 two.2
  have gh : In M (.f (lit M (1 / 2))) (1 / 2) (1 / 2) := leaf hf.1 hf.2
  have mg := margin_facts M
  have mm : In M (.f (NSOrbit.Rnd5a.margin M)) (NSOrbit.Rnd5a.margin M).val (NSOrbit.Rnd5a.margin M).val :=
    leaf mg.1 rfl
  have mg0 : 0 ≤ (NSOrbit.Rnd5a.margin M).val :=
    le_trans (add_nonneg zero_le_one (mul_nonneg (by norm_num) u_nonneg)) mg.2.1
  have q14 := quarter_facts M
  have g14 : In M (.f (lit M (1 / 4))) (1 / 4) (1 / 4) := leaf q14.1 q14.2
  have gsup : In M (.sub (.f float64One) (.f float64Zero)) 1 1 := sub g1 g0 1 1 f1 f1 (by norm_num) (by norm_num)
  have gslo : In M (.sub (.f float64One) (.f (lit M (1 / 2)))) (1 / 2) (1 / 2) :=
    sub g1 gh _ _ f12 f12 (by norm_num) (by norm_num)
  have su : In M (.f (sOf M float64Zero)) 1 1 := leaf gsup.2.1 (le_antisymm gsup.2.2.2 gsup.2.2.1)
  have sl : In M (.f (sOf M (lit M (1 / 2)))) (1 / 2) (1 / 2) := leaf gslo.2.1 (le_antisymm gslo.2.2.2 gslo.2.2.1)
  -- the outputs of `coefficient_bounds`
  have zz : In M (.add (.f float64Zero) (.f float64Zero)) 0 0 := add g0 g0 0 0 f0 f0 (by norm_num) (by norm_num)
  have zs : In M (.sub (.f float64Zero) (.f float64Zero)) 0 0 := sub g0 g0 0 0 f0 f0 (by norm_num) (by norm_num)
  have zm : In M (.mul (.f float64Zero) (.f float64Zero)) 0 0 :=
    mul g0 g0 0 0 f0 f0 le_rfl le_rfl (by norm_num) (by norm_num) (Or.inr rfl)
  have rowsI : In M (.mul (.add (.f float64Zero) (.f float64Zero)) (.f (NSOrbit.Rnd5a.margin M))) 0 0 :=
    mul zz mm 0 0 f0 f0 le_rfl mg0 (by rw [zero_mul]) (by rw [zero_mul]) (Or.inr rfl)
  have m2 := sub g1 rowsI 1 1 f1 f1 (by norm_num) (by norm_num)
  have m3 := sub m2 g0 1 1 f1 f1 (by norm_num) (by norm_num)
  have w1 := add g14 g0 _ _ f14 f14 (le_of_eq (add_zero _).symm) (le_of_eq (add_zero _))
  have w2 := add w1 g0 _ _ f14 f14 (le_of_eq (add_zero _).symm) (le_of_eq (add_zero _))
  have w3 := sub w2 g0 _ _ f14 f14 (le_of_eq (sub_zero _).symm) (le_of_eq (sub_zero _))
  have a1 := sub zs zm 0 0 f0 f0 (by norm_num) (by norm_num)
  have a2 := add a1 g1 1 1 f1 f1 (by norm_num) (by norm_num)
  have a3 := add a2 g0 1 1 f1 f1 (by norm_num) (by norm_num)
  have b1 := add g1 g0 1 1 f1 f1 (by norm_num) (by norm_num)
  have B := sub b1 g0 1 1 f1 f1 (by norm_num) (by norm_num)
  have eh : In M (.f (coeffs M float64Zero float64Zero (I0 M)).h) 0 0 :=
    leaf zs.2.1 (le_antisymm zs.2.2.2 zs.2.2.1)
  have em : In M (.f (coeffs M float64Zero float64Zero (I0 M)).margin) 1 1 :=
    leaf m3.2.1 (le_antisymm m3.2.2.2 m3.2.2.1)
  have ew : In M (.f (coeffs M float64Zero float64Zero (I0 M)).a_omega) (1 / 4) (1 / 4) :=
    leaf w3.2.1 (le_antisymm w3.2.2.2 w3.2.2.1)
  have es : In M (.f (coeffs M float64Zero float64Zero (I0 M)).a_s) 1 1 :=
    leaf a3.2.1 (le_antisymm a3.2.2.2 a3.2.2.1)
  have eB : In M (.f (coeffs M float64Zero float64Zero (I0 M)).B) 1 1 :=
    leaf B.2.1 (le_antisymm B.2.2.2 B.2.2.1)
  -- `hatE` at the two mesh points
  have ssu := mul su su 1 1 f1 f1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inl (by norm_num))
  have ssl := mul sl sl _ _ f14 f14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inl (by norm_num))
  have hup := div (mul eB ssu 1 1 f1 f1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inl (by norm_num))) g1 1 1 f1 f1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inl (by norm_num))
  have hlo := div (mul eB ssl _ _ f14 f14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inl (by norm_num))) g1 _ _ f14 f14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inl (by norm_num))
  have eBh : (coeffs M float64Zero float64Zero (I0 M)).Bhat.IsFin := by
    have Bf : (coeffs M float64Zero float64Zero (I0 M)).B.IsFin := eB.2.1
    have Bv : (1 : ℝ) ≤ (coeffs M float64Zero float64Zero (I0 M)).B.val := eB.2.2.1
    have nl : ¬ (coeffs M float64Zero float64Zero (I0 M)).B.lt float64Zero := by
      rw [lt_fin Bf z.1, z.2]
      exact not_lt.2 (le_trans zero_le_one Bv)
    have e : (coeffs M float64Zero float64Zero (I0 M)).Bhat
        = (hatE (coeffs M float64Zero float64Zero (I0 M)).B (sOf M (lit M (1 / 2))) float64One).ev M := if_neg nl
    rw [e]; exact hlo.2.1
  have ok : Ok M float64Zero float64Zero (I0 M) := by
    refine { ht := ⟨z.1, z.2.ge, by change float64Zero.val ≤ 1; rw [z.2]; norm_num⟩,
             htu := ⟨hf.1, by change 0 ≤ (lit M (1 / 2)).val; rw [hf.2]; norm_num,
               by change (lit M (1 / 2)).val ≤ 1; rw [hf.2]; norm_num⟩,
             hL := by change (0 : ℝ) < 1; norm_num, hq := ⟨o.1, ?_⟩, hU := ⟨z.1, z.1, o.1, o.1⟩,
             hM := ⟨z.1, z.1, z.1, z.1⟩, hfun := ⟨z.1, z.1, z.1, z.1, z.1, z.1⟩,
             rows0 := ⟨z.2.ge, z.2.ge⟩, quiet := ⟨rowsI.1, zm.1, hup.1, hlo.1⟩, fh := eh.2.1, fmargin := em.2.1,
             fomega := ew.2.1, fs := es.2.1, fB := eB.2.1, fBhat := eBh }
    change |float64One.val - 1 ^ 2| ≤ 8 * u * 1 ^ 2
    rw [o.2, show (1 : ℝ) - 1 ^ 2 = 0 by norm_num, abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) u_nonneg) (sq_nonneg _)
  have data : PData (I0 M) P0 := by
    refine { kappa := ⟨two.1, ?_⟩, Q_up := ⟨two.1, by change 0 ≤ float64Two.val; rw [two.2]; norm_num⟩,
             lam := ⟨z.1, z.2.ge⟩, Pn := ⟨z.1, z.2.ge⟩, P0 := ⟨z.1, z.2.ge⟩, g := ⟨z.1, z.2.ge⟩, H := ⟨z.1, z.2.ge⟩,
             Lf := ⟨o.1, o.2⟩, ch := ⟨⟨z.1, z.2.ge⟩, ⟨z.1, z.2.ge⟩, ⟨z.1, z.2.ge⟩⟩,
             ell := ⟨⟨z.1, z.2.ge⟩, o.1, by change 0 < float64One.val; rw [o.2]; norm_num⟩, Omega1 := ⟨z.1, z.2.ge⟩,
             mesh := ?_ }
    · change Real.sqrt (7 / 2) ≤ float64Two.val
      rw [two.2]
      exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    · change float64Zero.val ≤ (lit M (1 / 2)).val ∧ float64Zero.val < 1
      rw [z.2, hf.2]; norm_num
  refine ⟨float64Zero, float64Zero, I0 M, P0, ⟨z.1, z.2.ge⟩, ⟨z.1, z.2.ge⟩, ok, data, ?_⟩
  -- the expressions of the pointwise test
  have tq : In M (tqE (I0 M) P0) 1 1 := by
    have a := mul gh g2 1 1 f1 f1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num))
    exact mul a a 1 1 f1 f1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num))
  have lz : ∀ K : ℕ, K = 0 → In M (.f (lit M ((K : ℝ) ^ 2))) 0 0 := by
    intro K h
    have e : ((K : ℝ)) ^ 2 = 0 := by rw [h]; simp
    rw [e]
    have a := lit_exact M f0
    exact leaf a.1 a.2
  have gn : ∀ K : ℕ, K = 0 → In M (gE M (I0 M) P0 K) 0 0 := fun K h =>
    div (lz K h) tq 0 0 f0 f0 le_rfl one_pos (by rw [zero_div]) (by rw [zero_div]) (Or.inr rfl)
  have s2 : In M (slo2E M (I0 M)) (1 / 4) (1 / 4) := ssl
  have lam : In M (.f (lamD M (I0 M) P0)) 0 0 := by
    have a := mul ssu g0 0 0 f0 f0 zero_le_one le_rfl (by norm_num) (by norm_num) (Or.inr rfl)
    have b := div a g1 0 0 f0 f0 le_rfl one_pos (by rw [zero_div]) (by rw [zero_div]) (Or.inr rfl)
    exact leaf b.2.1 (le_antisymm b.2.2.2 b.2.2.1)
  have mx : In M (.f (max0 (coeffs M float64Zero float64Zero (I0 M)).margin)) 1 1 := by
    have m := max0_val (a := (coeffs M float64Zero float64Zero (I0 M)).margin) em.2.1
    refine leaf m.1 (m.2.trans ?_)
    have v : (coeffs M float64Zero float64Zero (I0 M)).margin.val = 1 := le_antisymm em.2.2.2 em.2.2.1
    rw [v]; exact max_eq_left zero_le_one
  have hx : In M (.f (max0 (coeffs M float64Zero float64Zero (I0 M)).h)) 0 0 := by
    have m := max0_val (a := (coeffs M float64Zero float64Zero (I0 M)).h) eh.2.1
    refine leaf m.1 (m.2.trans ?_)
    have v : (coeffs M float64Zero float64Zero (I0 M)).h.val = 0 := le_antisymm eh.2.2.2 eh.2.2.1
    rw [v]; exact max_self _
  have term : In M (termE M float64Zero float64Zero (I0 M) P0) 0 0 := by
    have a := mul mx (gn (P0.k - 1) rfl) 0 0 f0 f0 zero_le_one le_rfl (by norm_num) (by norm_num) (Or.inr rfl)
    have b := mul a s2 0 0 f0 f0 le_rfl (by norm_num) (by rw [zero_mul]) (by rw [zero_mul]) (Or.inr rfl)
    exact div b g1 0 0 f0 f0 le_rfl one_pos (by rw [zero_div]) (by rw [zero_div]) (Or.inr rfl)
  have th : In M (thE M float64Zero float64Zero (I0 M) P0) 0 0 := by
    have a := mul hx (gn (P0.k - 2) rfl) 0 0 f0 f0 le_rfl le_rfl (by norm_num) (by norm_num) (Or.inr rfl)
    have b := mul a s2 0 0 f0 f0 le_rfl (by norm_num) (by rw [zero_mul]) (by rw [zero_mul]) (Or.inr rfl)
    exact div b g1 0 0 f0 f0 le_rfl one_pos (by rw [zero_div]) (by rw [zero_div]) (Or.inr rfl)
  have Ao : In M (AoE M float64Zero float64Zero (I0 M) P0) (1 / 4) (1 / 4) := by
    have a := sub ew lam _ _ f14 f14 (le_of_eq (sub_zero _).symm) (le_of_eq (sub_zero _))
    have b := add a term _ _ f14 f14 (le_of_eq (add_zero _).symm) (le_of_eq (add_zero _))
    exact sub b g0 _ _ f14 f14 (le_of_eq (sub_zero _).symm) (le_of_eq (sub_zero _))
  have first : (I0 M).t_lo.val = 0 := z.2
  have grad : In M (gradpE M (I0 M) P0) 0 0 := by
    unfold gradpE
    rw [if_pos first]
    exact div g0 sl 0 0 f0 f0 le_rfl (by norm_num) (by rw [zero_div]) (by rw [zero_div]) (Or.inr rfl)
  have gps : In M (gpsE M (I0 M) P0) 0 0 := by
    unfold gpsE scaledE
    simp only [first, decide_true, if_true]
    have a := mul g0 g1 0 0 f0 f0 le_rfl zero_le_one (by rw [zero_mul]) (by rw [zero_mul]) (Or.inr rfl)
    exact div a ssl 0 0 f0 f0 le_rfl (by norm_num) (by rw [zero_div]) (by rw [zero_div]) (Or.inr rfl)
  have half : In M (halfE M P0) 1 1 := by
    have h := lit_exact M half_float
    exact mul (leaf h.1 h.2) g2 1 1 f1 f1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inl (by norm_num))
  have inn : In M (innE M (I0 M) P0) 0 0 := by
    have a := mul half grad 0 0 f0 f0 zero_le_one le_rfl (by norm_num) (by norm_num) (Or.inr rfl)
    exact mul a g0 0 0 f0 f0 le_rfl le_rfl (by norm_num) (by norm_num) (Or.inr rfl)
  have out : In M (outE M (I0 M) P0) 0 0 := by
    have a := mul half su 1 1 f1 f1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num))
    have b := mul a gps 0 0 f0 f0 zero_le_one le_rfl (by norm_num) (by norm_num) (Or.inr rfl)
    exact div b g1 0 0 f0 f0 le_rfl one_pos (by rw [zero_div]) (by rw [zero_div]) (Or.inr rfl)
  have ch : In M (chE M (I0 M) P0) 0 0 := by
    have e : chE M (I0 M) P0 = .f float64Zero := by
      unfold chE
      rw [if_neg]
      change ¬ (0 < float64Zero.val)
      rw [z.2]; exact lt_irrefl _
    rw [e]; exact g0
  have Apt : In M (AptE M float64Zero float64Zero (I0 M) P0) 1 1 := by
    have a := sub es inn 1 1 f1 f1 (by norm_num) (by norm_num)
    have b := sub a g0 1 1 f1 f1 (by norm_num) (by norm_num)
    have m := min0 Ao (by norm_num)
    have c := mul g2 m 0 0 f0 f0 (by norm_num) le_rfl (by norm_num) (by norm_num) (Or.inr rfl)
    have d := add b c 1 1 f1 f1 (by norm_num) (by norm_num)
    exact add d th 1 1 f1 f1 (by norm_num) (by norm_num)
  have Bpt : In M (BptE M float64Zero float64Zero (I0 M) P0) 1 1 := by
    have a := sub eB out 1 1 f1 f1 (by norm_num) (by norm_num)
    exact sub a ch 1 1 f1 f1 (by norm_num) (by norm_num)
  have mA : In M (.f (max0 ((AptE M float64Zero float64Zero (I0 M) P0).ev M))) 1 1 := by
    have m := max0_val Apt.2.1
    refine leaf m.1 (m.2.trans ?_)
    have v : ((AptE M float64Zero float64Zero (I0 M) P0).ev M).val = 1 := le_antisymm Apt.2.2.2 Apt.2.2.1
    rw [v]; exact max_eq_left zero_le_one
  have b0 : In M (b0E M float64Zero float64Zero (I0 M) P0 float64Zero) 0 0 :=
    mul g0 mA 0 0 f0 f0 le_rfl zero_le_one (by rw [zero_mul]) (by rw [zero_mul]) (Or.inr rfl)
  have totA : In M (totAE M float64Zero float64Zero (I0 M) P0 float64Zero) (3 / 2) (3 / 2) := by
    have a := add (abs es zero_le_one) inn 1 1 f1 f1 (by norm_num) (by norm_num)
    have b := add a g0 1 1 f1 f1 (by norm_num) (by norm_num)
    have c := add (abs ew (by norm_num)) lam _ _ f14 f14 (le_of_eq (add_zero _).symm) (le_of_eq (add_zero _))
    have d := add c term _ _ f14 f14 (le_of_eq (add_zero _).symm) (le_of_eq (add_zero _))
    have e := add d g0 _ _ f14 f14 (le_of_eq (add_zero _).symm) (le_of_eq (add_zero _))
    have f := mul g2 e _ _ f12 f12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num))
    have g := add b f _ _ f32 f32 (by norm_num) (by norm_num)
    have h := add g th _ _ f32 f32 (le_of_eq (add_zero _).symm) (le_of_eq (add_zero _))
    exact add h b0 _ _ f32 f32 (le_of_eq (add_zero _).symm) (le_of_eq (add_zero _))
  have g01 : In M (.mul (b0E M float64Zero float64Zero (I0 M) P0 float64Zero) (gE M (I0 M) P0 (P0.k - 1))) 0 0 :=
    mul b0 (gn (P0.k - 1) rfl) 0 0 f0 f0 le_rfl le_rfl (by norm_num) (by norm_num) (Or.inr rfl)
  have totB : In M (totBE M float64Zero float64Zero (I0 M) P0 float64Zero) 1 1 := by
    have a := add (abs eB zero_le_one) out 1 1 f1 f1 (by norm_num) (by norm_num)
    have b := add a ch 1 1 f1 f1 (by norm_num) (by norm_num)
    exact add b g01 1 1 f1 f1 (by norm_num) (by norm_num)
  -- the two constants `10^-11`, `10^-13`
  have lit_in : ∀ (x : ℝ) (lo hi : ℤ), -1074 ≤ lo → lo ≤ 1023 → -1074 ≤ hi → hi ≤ 1023 → (2 : ℝ) ^ lo ≤ x →
      x ≤ (2 : ℝ) ^ hi → In M (.f (lit M x)) ((2 : ℝ) ^ lo) ((2 : ℝ) ^ hi) := by
    intro x lo hi a b c d h1 h2
    have r := of_round M (fz lo a b) (fz hi c d) h1 h2
    exact ⟨trivial, r⟩
  have c11 : In M (c11E M) ((2 : ℝ) ^ (-37 : ℤ)) ((2 : ℝ) ^ (-36 : ℤ)) :=
    lit_in _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c13 : In M (c13E M) ((2 : ℝ) ^ (-44 : ℤ)) ((2 : ℝ) ^ (-43 : ℤ)) :=
    lit_in _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have smA : In M (smAE M float64Zero float64Zero (I0 M)) (9 / 4) (9 / 4) := by
    have a := add (abs es zero_le_one) (abs ew (by norm_num)) (5 / 4) (5 / 4)
      (by
        have h := isFloat64_dyadic (m := 5) (e := -2) (by norm_num) (by norm_num) (by norm_num)
        have e : ((5 : ℤ) : ℝ) * (2 : ℝ) ^ (-2 : ℤ) = 5 / 4 := by norm_num
        rwa [e] at h)
      (by
        have h := isFloat64_dyadic (m := 5) (e := -2) (by norm_num) (by norm_num) (by norm_num)
        have e : ((5 : ℤ) : ℝ) * (2 : ℝ) ^ (-2 : ℤ) = 5 / 4 := by norm_num
        rwa [e] at h)
      (by norm_num) (by norm_num)
    exact add a g1 _ _ f94 f94 (by norm_num) (by norm_num)
  have smB : In M (smBE M float64Zero float64Zero (I0 M) P0) 1 1 := by
    have lv : In M (.f (lit M (P0.v_l : ℝ))) 0 0 := by
      have e : (P0.v_l : ℝ) = 0 := by simp [P0]
      rw [e]
      have a := lit_exact M f0
      exact leaf a.1 a.2
    have a := mul g1 lv 0 0 f0 f0 zero_le_one le_rfl (by norm_num) (by norm_num) (Or.inr rfl)
    have b := mul a g0 0 0 f0 f0 le_rfl le_rfl (by norm_num) (by norm_num) (Or.inr rfl)
    exact add (abs eB zero_le_one) b 1 1 f1 f1 (by norm_num) (by norm_num)
  have As : In M (AsE M float64Zero float64Zero (I0 M) P0 float64Zero) (1 / 4) 1 := by
    have a := sub Apt b0 1 1 f1 f1 (by norm_num) (by norm_num)
    have p := mul c11 smA ((2 : ℝ) ^ (-37 : ℤ)) ((2 : ℝ) ^ (-34 : ℤ)) (fz _) (fz _) (by positivity)
      (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num))
    have q := sub a p (1 / 2) 1 f12 f1 (by norm_num) (by norm_num)
    have r := mul c13 totA ((2 : ℝ) ^ (-44 : ℤ)) ((2 : ℝ) ^ (-42 : ℤ)) (fz _) (fz _) (by positivity)
      (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num))
    exact sub q r _ _ f14 f1 (by norm_num) (by norm_num)
  have Bs : In M (BsE M float64Zero float64Zero (I0 M) P0 float64Zero) (1 / 4) 1 := by
    have a := add Bpt g01 1 1 f1 f1 (by norm_num) (by norm_num)
    have p := mul c11 smB ((2 : ℝ) ^ (-37 : ℤ)) ((2 : ℝ) ^ (-36 : ℤ)) (fz _) (fz _) (by positivity)
      zero_le_one (by norm_num) (by norm_num) (Or.inl (by norm_num))
    have q := sub a p (1 / 2) 1 f12 f1 (by norm_num) (by norm_num)
    have r := mul c13 totB ((2 : ℝ) ^ (-44 : ℤ)) ((2 : ℝ) ^ (-43 : ℤ)) (fz _) (fz _) (by positivity)
      zero_le_one (by norm_num) (by norm_num) (Or.inl (by norm_num))
    exact sub q r _ _ f14 f1 (by norm_num) (by norm_num)
  have low : In M (.div (BsE M float64Zero float64Zero (I0 M) P0 float64Zero) (.f float64One)) (1 / 4) 1 :=
    div Bs g1 _ _ f14 f1 (by norm_num) one_pos (by norm_num) (by norm_num) (Or.inl (by norm_num))
  have cr : In M (crE M (I0 M) P0) 0 0 := by
    have k := mul g2 g2 4 4 f4 f4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num))
    have a := mul g0 g0 0 0 f0 f0 le_rfl le_rfl (by norm_num) (by norm_num) (Or.inr rfl)
    have b := mul a g1 0 0 f0 f0 le_rfl zero_le_one (by rw [zero_mul]) (by rw [zero_mul]) (Or.inr rfl)
    have d := div b ssl 0 0 f0 f0 le_rfl (by norm_num) (by rw [zero_div]) (by rw [zero_div]) (Or.inr rfl)
    have r := mul k d 0 0 f0 f0 (by norm_num) le_rfl (by norm_num) (by norm_num) (Or.inr rfl)
    unfold crE
    rw [if_pos first]
    exact r
  have qu : In M (quE M (AsE M float64Zero float64Zero (I0 M) P0 float64Zero)
      (BsE M float64Zero float64Zero (I0 M) P0 float64Zero) (crE M (I0 M) P0))
      ((2 : ℝ) ^ (993 : ℤ)) ((2 : ℝ) ^ (999 : ℤ)) := by
    have four : In M (.f (lit M 4)) 4 4 := by
      have a := lit_exact M four_float
      exact leaf a.1 a.2
    have p := mul four As 1 4 f1 f4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num))
    have n := mul p Bs (1 / 4) 4 f14 f4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inl (by norm_num))
    have tiny : In M (.f (lit M (1 / 10 ^ 300))) ((2 : ℝ) ^ (-997 : ℤ)) ((2 : ℝ) ^ (-996 : ℤ)) := by
      have up : (10 : ℝ) ^ 300 ≤ 2 ^ 997 := by
        calc (10 : ℝ) ^ 300 = (10 ^ 59) ^ 5 * 10 ^ 5 := by rw [← pow_mul, ← pow_add]
          _ ≤ (2 ^ 196) ^ 5 * 2 ^ 17 := mul_le_mul (pow_le_pow_left₀ (by positivity) (by norm_num) 5)
              (by norm_num) (by positivity) (by positivity)
          _ = 2 ^ 997 := by rw [← pow_mul, ← pow_add]
      have dn : (2 : ℝ) ^ 996 ≤ 10 ^ 300 := by
        calc (2 : ℝ) ^ 996 = (2 ^ 93) ^ 10 * 2 ^ 66 := by rw [← pow_mul, ← pow_add]
          _ ≤ (10 ^ 28) ^ 10 * 10 ^ 20 := mul_le_mul (pow_le_pow_left₀ (by positivity) (by norm_num) 10)
              (by norm_num) (by positivity) (by positivity)
          _ = 10 ^ 300 := by rw [← pow_mul, ← pow_add]
      refine lit_in _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
      · rw [show (-997 : ℤ) = -((997 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, ← one_div]
        exact one_div_le_one_div_of_le (by positivity) up
      · rw [show (-996 : ℤ) = -((996 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, ← one_div]
        exact one_div_le_one_div_of_le (by positivity) dn
    have cm := mul cr mm 0 0 f0 f0 le_rfl mg0 (by rw [zero_mul]) (by rw [zero_mul]) (Or.inr rfl)
    have den := add cm tiny _ _ (fz (-997)) (fz (-996)) (le_of_eq (zero_add _).symm) (le_of_eq (zero_add _))
    have d := div n den ((2 : ℝ) ^ (994 : ℤ)) ((2 : ℝ) ^ (999 : ℤ)) (fz _) (fz _) (by norm_num)
      (zpow_pos two_pos _)
      (le_of_eq (by
        rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) by norm_num, ← zpow_sub₀ (two_ne_zero' ℝ)]
        exact congrArg (fun k : ℤ => (2 : ℝ) ^ k) (by norm_num)))
      (le_of_eq (by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, ← zpow_sub₀ (two_ne_zero' ℝ)]
        exact congrArg (fun k : ℤ => (2 : ℝ) ^ k) (by norm_num)))
      (Or.inl (zpow_le_zpow_right₀ one_le_two (by norm_num)))
    have two : (2 : ℝ) ^ (994 : ℤ) = 2 * (2 : ℝ) ^ (993 : ℤ) := by
      rw [show (994 : ℤ) = 993 + 1 by norm_num, zpow_add_one₀ (two_ne_zero' ℝ), mul_comm]
    have one : (1 : ℝ) ≤ (2 : ℝ) ^ (993 : ℤ) := one_le_zpow₀ one_le_two (by norm_num)
    have step : ∀ x : ℝ, 1 ≤ x → x ≤ 2 * x - 1 := fun x h => by linarith
    exact sub d g1 ((2 : ℝ) ^ (993 : ℤ)) ((2 : ℝ) ^ (999 : ℤ)) (fz _) (fz _) (by rw [two]; exact step _ one)
      (sub_le_self _ zero_le_one)
  have e : PointPassed M float64Zero float64Zero (I0 M) P0 := by
    refine ⟨le_trans zero_le_one em.2.2.1, float64Zero, z.1, by rw [z.2]; exact Set.mem_insert _ _,
      fun _ => z.2, ?_⟩
    have l9 := lit_exact M nine_float
    have cv : cand M ⟨AptE M float64Zero float64Zero (I0 M) P0,
        AsE M float64Zero float64Zero (I0 M) P0 float64Zero, BsE M float64Zero float64Zero (I0 M) P0 float64Zero,
        .div (BsE M float64Zero float64Zero (I0 M) P0 float64Zero) (.f float64One), crE M (I0 M) P0,
        quE M (AsE M float64Zero float64Zero (I0 M) P0 float64Zero)
          (BsE M float64Zero float64Zero (I0 M) P0 float64Zero) (crE M (I0 M) P0)⟩ = lit M 9 := by
      unfold cand
      try simp only
      rw [if_pos, if_neg]
      · rw [not_or]
        refine ⟨ne_nan qu.2.1, ?_⟩
        rw [lt_fin qu.2.1 l9.1, l9.2, not_lt]
        refine le_trans ?_ qu.2.2.1
        have h : (2 : ℝ) ^ (4 : ℤ) ≤ (2 : ℝ) ^ (993 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
        exact le_trans (by norm_num) h
      · constructor
        · rw [le_fin z.1 As.2.1, z.2]; exact le_trans (by norm_num) As.2.2.1
        · rw [le_fin z.1 Bs.2.1, z.2]; exact le_trans (by norm_num) Bs.2.2.1
    refine ⟨Apt.1, As.1, Bs.1, low.1, cr.1, qu.1, As.2.1, Bs.2.1, cr.2.1, ?_, ?_, qu.2.1⟩
    all_goals
      have ee : exprs M float64Zero float64Zero (I0 M) P0 float64Zero
          = ⟨AptE M float64Zero float64Zero (I0 M) P0, AsE M float64Zero float64Zero (I0 M) P0 float64Zero,
            BsE M float64Zero float64Zero (I0 M) P0 float64Zero,
            .div (BsE M float64Zero float64Zero (I0 M) P0 float64Zero) (.f float64One), crE M (I0 M) P0,
            quE M (AsE M float64Zero float64Zero (I0 M) P0 float64Zero)
              (BsE M float64Zero float64Zero (I0 M) P0 float64Zero) (crE M (I0 M) P0)⟩ :=
        exprs_eq M float64Zero float64Zero (I0 M) P0 float64Zero
    · show (cand M (exprs M float64Zero float64Zero (I0 M) P0 float64Zero)).IsFin
      rw [ee, cv]
      exact l9.1
    · show 0 ≤ (cand M (exprs M float64Zero float64Zero (I0 M) P0 float64Zero)).val
      rw [ee, cv, l9.2]
      norm_num
  exact e

end Ex

end weights.tail.tail_tests
