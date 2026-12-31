import Audit.holds.EnclosuresCell

/-!
# `raised_moduli` and the step of `HoldErrors.__init__`: the proofs

Statements and definitions: `EnclosuresCell.lean`.
-/

open NSOrbit NSOrbit.KitFloat Common Assume

namespace holds.enclosures

open models.cell_models (half_diff half_t_of unb_of_grid unb_one_sub grid_of_half)

private lemma lt_fin {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) : Float64Val.lt a b ↔ a.val < b.val := by
  obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin ha
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin hb
  exact Iff.rfl

theorem raised_moduli.real_contract : raised_moduli.RealContract := by
  intro ι v floor b hb i
  obtain ⟨s, hs, e⟩ := Prog.mem_bind.1 (Prog.mem_each.1 hb i)
  change s ∈ (pure (Float64Val.abs (v i)) : Prog _) at hs
  rw [Prog.mem_pure] at hs e
  subst hs
  have keep : ∀ w : Float64Val, ¬Float64Val.IsFin (v i) → Float64Val.abs (v i) = w → (∀ f, ¬Float64Val.lt w f) →
      b i = w := by
    intro w nf ew h
    rw [e, if_neg fun c => nf c.1, ew, clamp_floor, if_neg (h floor)]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine keep _ (by rw [h]; exact id) (by rw [h]; rfl) fun f => ?_
    cases f <;> exact id
  · have nf : ¬Float64Val.IsFin (v i) := by rcases h with h | h <;> rw [h] <;> exact id
    refine keep _ nf (by rcases h with h | h <;> rw [h] <;> rfl) fun f => ?_
    cases f <;> exact id

theorem raised_moduli.contract : raised_moduli.Contract := by
  intro k ι v floor ff fl b hb i
  have hu0 := u_pos
  have hu : u ≤ 1 / 10 ^ 15 := u_le
  obtain ⟨s, hs, e⟩ := Prog.mem_bind.1 (Prog.mem_each.1 hb i)
  rw [Prog.mem_pure] at e
  have facts : NonNegOrInf s ∧ (s.IsFin → (v i).IsFin) ∧ (s.IsFin → (2 : ℝ) ^ (-1022 : ℤ) ≤ ‖(v i).val‖ →
      |s.val - ‖(v i).val‖| ≤ (5 * u + 4 * u ^ 2) * ‖(v i).val‖) := by
    cases k with
    | real =>
      change s ∈ (pure (Float64Val.abs (v i)) : Prog _) at hs
      rw [Prog.mem_pure] at hs
      subst hs
      have key : ∀ x : Float64Val, NonNegOrInf x.abs ∧ (x.abs.IsFin → x.IsFin) ∧
          x.abs.val = ‖((x.val : ℝ) : ℂ)‖ := by
        intro x
        refine ⟨⟨by cases x <;> simp [Float64Val.abs], fun _ => by rw [val_abs]; exact abs_nonneg _⟩,
          isFin_abs_iff.1, by rw [val_abs, Complex.norm_real, Real.norm_eq_abs]⟩
      obtain ⟨k1, k2, k3⟩ := key (v i)
      refine ⟨k1, k2, fun _ _ => ?_⟩
      have n : ‖NumOf.val (k := .real) (v i)‖ = (Float64Val.abs (v i)).val := k3.symm
      rw [n, sub_self, abs_zero]
      exact mul_nonneg (by positivity) (by rw [← n]; exact norm_nonneg _)
    | complex => exact ⟨hs.1, hs.2.1, hs.2.2.2.1⟩
  obtain ⟨nn, sfin, serr⟩ := facts
  have f0 : 0 < floor.val := lt_of_lt_of_le (zpow_pos two_pos _) fl
  have fnn : NonNegOrInf floor := nonNegOrInf_of_fin ff f0.le
  have fz : floor ≠ float64Zero := fun h => by rw [h] at f0; exact lt_irrefl _ f0
  set ε := 5 * u + 4 * u ^ 2 with hε
  have ε0 : 0 ≤ ε := by positivity
  have ε1 : ε ≤ 1 := by
    have : u ^ 2 ≤ u := by rw [sq]; exact mul_le_of_le_one_right hu0.le (by linarith)
    linarith
  by_cases z : (v i).IsFin ∧ (v i).val = 0
  · rw [if_pos z] at e
    refine ⟨e ▸ nonNegOrInf_of_fin isFin_float64Zero le_rfl, ⟨fun _ => z, fun _ => e⟩,
      fun _ => ⟨z.1, fun h => absurd z.2 h⟩⟩
  rw [if_neg z] at e
  have nb : NonNegOrInf (b i) := by
    rw [e, clamp_floor]; split_ifs <;> assumption
  have bz : b i ≠ float64Zero := by
    rw [e, clamp_floor]
    split_ifs with h
    · exact fz
    · intro c
      refine h ?_
      rw [c, lt_fin isFin_float64Zero ff]
      exact f0
  refine ⟨nb, ⟨fun h => absurd h bz, fun h => absurd h z⟩, fun bf => ?_⟩
  have low : s.IsFin → (1 - ε) * ‖(v i).val‖ ≤ max floor.val s.val := by
    intro f
    rcases le_total ‖(v i).val‖ floor.val with h | h
    · refine le_max_of_le_left (le_trans (mul_le_of_le_one_left (norm_nonneg _) (by linarith)) h)
    · have := (abs_le.1 (serr f (fl.trans h))).1
      exact le_max_of_le_right (by linarith)
  rw [clamp_floor] at e
  split_ifs at e with h
  · have sf : s.IsFin := by
      obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin ff
      cases s with
      | finite _ _ => trivial
      | posInf => exact h.elim
      | negInf => exact absurd rfl nn.1
      | nan => exact h.elim
    have lt := (lt_fin sf ff).1 h
    refine ⟨sfin sf, fun _ => ?_⟩
    rw [e]
    refine ⟨le_rfl, (low sf).trans (max_le le_rfl lt.le), fun c => ?_⟩
    exact c.trans (le_mul_of_one_le_left (norm_nonneg _) (by linarith))
  · have sf : s.IsFin := e ▸ bf
    have ge : floor.val ≤ s.val := not_lt.1 fun c => h ((lt_fin sf ff).2 c)
    refine ⟨sfin sf, fun _ => ?_⟩
    rw [e]
    refine ⟨ge, (low sf).trans (max_le ge le_rfl), fun c => ?_⟩
    have := (abs_le.1 (serr sf (fl.trans c))).2
    linarith

/-! ### `HoldErrors.__init__`, one step -/

private lemma unb_two_pow {x : ℝ} (h : IsFloat64Unbounded x) (k : ℕ) : IsFloat64Unbounded (x * 2 ^ k) := by
  obtain ⟨m, e, hm, he, rfl⟩ := h
  refine ⟨m, e + k, hm, by omega, ?_⟩
  rw [zpow_add₀ (two_ne_zero' ℝ), zpow_natCast, mul_assoc]

private lemma small_lit (M : ArithModel) {x : ℝ} (h : |x| ≤ 1000) : (lit M x).IsFin ∧ (lit M x).val = M.rn x := by
  refine lit_val M (h.trans (le_trans ?_ (two_zpow_le_omegaMax (e := 10) (by norm_num))))
  norm_num

private lemma normal_small {x : ℝ} (h : 1 / 10 ^ 30 ≤ x) : (2 : ℝ) ^ (-1022 : ℤ) ≤ x := by
  refine le_trans (le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1022 : ℤ) ≤ -100)) ?_) h
  rw [zpow_neg, one_div]
  exact inv_anti₀ (by positivity) (by norm_num)

private lemma between (M : ArithModel) {x lo hi : ℝ} (l : lo ≤ x) (h : x ≤ hi) (l0 : 1 / 10 ^ 30 ≤ lo) :
    (1 - u) * lo ≤ M.rn x ∧ M.rn x ≤ (1 + u) * hi := by
  have n := normal_small (l0.trans l)
  exact ⟨(mul_le_mul_of_nonneg_left l one_sub_u_pos.le).trans (rn_ge_of_normal M n),
    (rn_le_of_normal M n).trans (mul_le_mul_of_nonneg_left h one_add_u_pos.le)⟩

/-- `log 19 = 4 log 2 + log (19 / 16)`, the second term by four terms of its series. -/
private lemma log19 : (2944 : ℝ) / 1000 ≤ Real.log 19 ∧ Real.log 19 ≤ 2945 / 1000 := by
  have h2 := Real.log_two_gt_d9
  have h3 := Real.log_two_lt_d9
  have split : Real.log 19 = 4 * Real.log 2 + Real.log (19 / 16) := by
    have h16 : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    rw [← h16, ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have s := Real.abs_log_sub_add_sum_range_le (x := -3 / 16) (by rw [abs_lt]; constructor <;> norm_num) 4
  have a : |(-3 / 16 : ℝ)| = 3 / 16 := by rw [abs_of_nonpos (by norm_num)]; norm_num
  have e : (1 : ℝ) - -3 / 16 = 19 / 16 := by norm_num
  rw [a, e, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, abs_le] at s
  generalize Real.log (19 / 16) = L at s split
  norm_num at s
  constructor <;> linarith [s.1, s.2]

theorem HoldErrors.__init__.contract : HoldErrors.__init__.Contract := by
  intro M d K mode hd out call
  have hu0 := u_pos
  have hu : u ≤ 1 / 10 ^ 15 := u_le
  unfold HoldErrors.__init__ at call
  obtain ⟨p2, hp2, call⟩ := Prog.mem_bind.1 call
  obtain ⟨lg, hlg, call⟩ := Prog.mem_bind.1 call
  rw [Prog.mem_pure] at call
  subst call
  have pl := Real.pi_gt_d4
  have ph := Real.pi_lt_d4
  have pib : |Real.pi| ≤ 1000 := by rw [abs_of_pos Real.pi_pos]; linarith
  obtain ⟨pif, piv⟩ := small_lit M pib
  have pin : (2 : ℝ) ^ (-1022 : ℤ) ≤ Real.pi := normal_small (le_trans (by norm_num) pl.le)
  have pilo := rn_ge_of_normal M pin
  have pihi := rn_le_of_normal M pin
  have pil : 31414 / 10000 ≤ M.rn Real.pi := by
    have h := between M pl.le ph.le (by norm_num)
    have : (31414 : ℝ) / 10000 ≤ (1 - u) * 3.1415 := by norm_num; linarith
    exact this.trans h.1
  have pih : M.rn Real.pi ≤ 31417 / 10000 := by
    have h := between M pl.le ph.le (by norm_num)
    have : (1 + u) * 3.1416 ≤ (31417 : ℝ) / 10000 := by norm_num; linarith
    exact h.2.trans this
  have four : (lit M 4).IsFin ∧ (lit M 4).val = 4 := by
    have h := small_lit M (x := 4) (by norm_num)
    exact ⟨h.1, h.2.trans (rn_of_isFloat64 M (by
      have := isFloat64_natCast (n := 4) (by norm_num); simpa using this))⟩
  refine ⟨fun i => ?_, ?_, fun a => ?_⟩
  · have hi : i.val ≤ 12 := by have := i.isLt; omega
    have hi' : (i.val : ℝ) ≤ 12 := by exact_mod_cast hi
    have i0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
    have n : (lit M (2 * (i.val : ℝ) + 1)).IsFin ∧ (lit M (2 * (i.val : ℝ) + 1)).val = 2 * (i.val : ℝ) + 1 := by
      have h := small_lit M (x := 2 * (i.val : ℝ) + 1) (by rw [abs_of_nonneg (by linarith)]; linarith)
      refine ⟨h.1, h.2.trans (rn_of_isFloat64 M ?_)⟩
      have := isFloat64_natCast (n := 2 * i.val + 1) (le_trans (by omega : 2 * i.val + 1 ≤ 25) (by norm_num))
      simpa using this
    have s1 : 1 ≤ Real.sqrt (2 * (i.val : ℝ) + 1) := Real.one_le_sqrt.2 (by linarith)
    have s2 : Real.sqrt (2 * (i.val : ℝ) + 1) ≤ 5 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith
    have e : M.sqrt_rn (lit M (2 * (i.val : ℝ) + 1)) = lit M (Real.sqrt (2 * (i.val : ℝ) + 1)) := by
      rw [sqrt_rn_finite M n.1 (by rw [n.2]; linarith), n.2]; rfl
    obtain ⟨f, v⟩ := small_lit M (x := Real.sqrt (2 * (i.val : ℝ) + 1)) (by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]; linarith)
    change (M.sqrt_rn _).IsFin ∧ |(M.sqrt_rn _).val - _| ≤ _
    rw [e, v]
    refine ⟨f, ?_⟩
    have h := rn_rel_err_of_ge M (x := Real.sqrt (2 * (i.val : ℝ) + 1)) (by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact normal_small (le_trans (by norm_num) s1))
    rwa [abs_of_nonneg (Real.sqrt_nonneg _)] at h
  · set P := (lit M Real.pi).val with hP
    have Pl : 31414 / 10000 ≤ P := by rw [piv]; exact pil
    have Ph : P ≤ 31417 / 10000 := by rw [piv]; exact pih
    have Q1 : (9868 : ℝ) / 1000 ≤ P ^ 2 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) Pl 2)
    have Q2 : P ^ 2 ≤ (9871 : ℝ) / 1000 :=
      (pow_le_pow_left₀ (by linarith) Ph 2).trans (by norm_num)
    have om : (1000 : ℝ) ≤ omegaMax / 2 := by
      have := two_zpow_le_omegaMax (e := 11) (by norm_num)
      norm_num at this; linarith
    have y2 : |P ^ 2| = P ^ 2 := abs_of_nonneg (sq_nonneg _)
    obtain ⟨f2, e2⟩ := hp2 trivial (Or.inr (by rw [y2]; exact normal_small (le_trans (by norm_num) Q1)))
      (by rw [y2]; linarith)
    rw [y2, abs_le] at e2
    have uQ : 8 * u * P ^ 2 ≤ 1 / 10 ^ 13 := by
      have := mul_le_mul (show 8 * u ≤ 8 / 10 ^ 15 by linarith) Q2 (sq_nonneg _) (by positivity)
      exact this.trans (by norm_num)
    have p2l : (9867 : ℝ) / 1000 ≤ p2.val := by linarith [e2.1]
    have p2h : p2.val ≤ 9872 / 1000 := by linarith [e2.2]
    have l19 : Real.log (((18 : ℕ) : ℝ) + 1) = Real.log 19 := by norm_num
    rw [l19] at hlg
    obtain ⟨a1, a2⟩ := log19
    have ly : |Real.log 19| = Real.log 19 := abs_of_nonneg (by linarith)
    obtain ⟨fg, eg⟩ := hlg trivial (Or.inr (by rw [ly]; exact normal_small (le_trans (by norm_num) a1)))
      (by rw [ly]; linarith)
    rw [ly, abs_le] at eg
    have uG : 8 * u * Real.log 19 ≤ 1 / 10 ^ 13 := by
      have := mul_le_mul (show 8 * u ≤ 8 / 10 ^ 15 by linarith) a2 (by linarith) (by positivity)
      exact this.trans (by norm_num)
    have gl : (2943 : ℝ) / 1000 ≤ lg.val := by linarith [eg.1]
    have gh : lg.val ≤ 2946 / 1000 := by linarith [eg.2]
    have p20 : 0 < p2.val := by linarith
    have q1 : (4051 : ℝ) / 10000 ≤ 4 / p2.val := by rw [le_div_iff₀ p20]; linarith
    have q2 : 4 / p2.val ≤ 4055 / 10000 := by rw [div_le_iff₀ p20]; linarith
    have q := between M q1 q2 (by norm_num)
    have ql : (405 : ℝ) / 1000 ≤ M.rn (4 / p2.val) := le_trans (by unfold u; norm_num) q.1
    have qh : M.rn (4 / p2.val) ≤ 406 / 1000 := q.2.trans (by unfold u; norm_num)
    obtain ⟨qf, qv⟩ := small_lit M (x := 4 / p2.val) (by rw [abs_of_nonneg (by linarith)]; linarith)
    have eq1 : M.div_rn (lit M 4) p2 = lit M (4 / p2.val) := by
      rw [div_rn_finite M four.1 f2 p20.ne', four.2]; rfl
    have r1 : (11919 : ℝ) / 10000 ≤ M.rn (4 / p2.val) * lg.val :=
      le_trans (by norm_num) (mul_le_mul ql gl (by norm_num) (by linarith))
    have r2 : M.rn (4 / p2.val) * lg.val ≤ 1197 / 1000 :=
      (mul_le_mul qh gh (by linarith) (by norm_num)).trans (by norm_num)
    have r := between M r1 r2 (by norm_num)
    have rl : (1191 : ℝ) / 1000 ≤ M.rn (M.rn (4 / p2.val) * lg.val) := le_trans (by unfold u; norm_num) r.1
    have rh : M.rn (M.rn (4 / p2.val) * lg.val) ≤ 1198 / 1000 := r.2.trans (by unfold u; norm_num)
    obtain ⟨rf, rv⟩ := small_lit M (x := M.rn (4 / p2.val) * lg.val) (by
      rw [abs_of_nonneg (by linarith)]; linarith)
    have eq2 : M.mul_rn (lit M (4 / p2.val)) lg = lit M (M.rn (4 / p2.val) * lg.val) := by
      rw [mul_rn_finite M qf fg, qv]; rfl
    have s := between M (x := 4 + M.rn (M.rn (4 / p2.val) * lg.val))
      (lo := 5191 / 1000) (hi := 5198 / 1000) (by linarith) (by linarith) (by norm_num)
    obtain ⟨sf, sv⟩ := small_lit M (x := 4 + M.rn (M.rn (4 / p2.val) * lg.val)) (by
      rw [abs_of_nonneg (by linarith)]; linarith)
    have eq3 : M.add_rn (lit M 4) (lit M (M.rn (4 / p2.val) * lg.val))
        = lit M (4 + M.rn (M.rn (4 / p2.val) * lg.val)) := by
      rw [add_rn_finite M four.1 rf, four.2, rv]; rfl
    change (M.add_rn (lit M 4) (M.mul_rn (M.div_rn (lit M 4) p2) lg)).IsFin ∧ _ ∧
      (M.add_rn (lit M 4) (M.mul_rn (M.div_rn (lit M 4) p2) lg)).val ≤ _
    rw [eq1, eq2, eq3, sv]
    exact ⟨sf, le_trans (by unfold u; norm_num) s.1, s.2.trans (by unfold u; norm_num)⟩
  · set P := M.rn Real.pi with hP
    obtain ⟨k, hk, mk⟩ : ∃ k : ℕ, k ≤ 1 ∧ mult (mode a) = 2 ^ k := by
      unfold mult; split_ifs
      exacts [⟨0, by norm_num, rfl⟩, ⟨1, le_rfl, rfl⟩]
    set m : ℝ := (mult (mode a) : ℝ) with hm
    have m2 : m = 2 ^ k := by rw [hm, mk]; push_cast; rfl
    have m1 : 1 ≤ m := by rw [m2]; exact one_le_pow₀ one_le_two
    have mle : m ≤ 2 := by
      rw [m2]; exact le_trans (pow_le_pow_right₀ one_le_two hk) (by norm_num)
    have ml : (lit M m).IsFin ∧ (lit M m).val = m := by
      have h := small_lit M (x := m) (by rw [abs_of_nonneg (by linarith)]; linarith)
      refine ⟨h.1, h.2.trans (rn_of_isFloat64 M ?_)⟩
      rw [hm]
      refine isFloat64_natCast (le_trans (?_ : mult (mode a) ≤ 2) (by norm_num))
      unfold mult; split_ifs <;> norm_num
    have Pu : IsFloat64Unbounded P := M.rn_mem _
    have P4 : IsFloat64Unbounded (4 * P) := by
      have := unb_two_pow Pu 2; convert this using 1; ring
    have P4m : IsFloat64Unbounded (4 * P * m) := by rw [m2]; exact unb_two_pow P4 k
    have Pp : 0 < P := lt_of_lt_of_le (by norm_num) pil
    obtain ⟨f4, v4⟩ := small_lit M (x := 4 * P) (by rw [abs_of_nonneg (by linarith)]; linarith)
    rw [rn_of_unbounded M P4] at v4
    have big : 4 * P * m ≤ 30 := by
      have := mul_le_mul (show 4 * P ≤ 15 by linarith) mle (by linarith) (by norm_num)
      linarith
    have big0 : 0 ≤ 4 * P * m := mul_nonneg (by linarith) (by linarith)
    obtain ⟨f5, v5⟩ := small_lit M (x := 4 * P * m) (by rw [abs_of_nonneg big0]; linarith)
    rw [rn_of_unbounded M P4m] at v5
    have eq4 : M.mul_rn (lit M 4) (lit M Real.pi) = lit M (4 * P) := by
      rw [mul_rn_finite M four.1 pif, four.2, piv]; rfl
    have eq5 : M.mul_rn (lit M (4 * P)) (lit M m) = lit M (4 * P * m) := by
      rw [mul_rn_finite M f4 ml.1, v4, ml.2]; rfl
    have cbig : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 10 ^ 15 := normal_small (by norm_num)
    obtain ⟨cf, cv⟩ := small_lit M (x := 1 / 10 ^ 15) (by
      rw [abs_of_nonneg (by positivity)]; norm_num)
    set c := M.rn (1 / 10 ^ 15) with hc
    have clo : 8 * u ≤ c :=
      le_trans (by unfold u; norm_num) (rn_ge_of_normal M cbig)
    have chi : c ≤ 12 * u := (rn_le_of_normal M cbig).trans (by unfold u; norm_num)
    have c80 : IsFloat64Unbounded (1 + 8 * u) := by
      have h := isFloat64Unbounded_dyadic (m := 2 ^ 50 + 1) (e := -50) (by norm_num) (by norm_num)
      have e : (((2 ^ 50 + 1 : ℤ)) : ℝ) * 2 ^ (-50 : ℤ) = 1 + 8 * u := by unfold u; norm_num
      rwa [e] at h
    have c120 : IsFloat64Unbounded (1 + 12 * u) := by
      have h := isFloat64Unbounded_dyadic (m := 2 ^ 51 + 3) (e := -51) (by norm_num) (by norm_num)
      have e : (((2 ^ 51 + 3 : ℤ)) : ℝ) * 2 ^ (-51 : ℤ) = 1 + 12 * u := by unfold u; norm_num
      rwa [e] at h
    have c1l : 1 + 8 * u ≤ M.rn (1 + c) := le_rn_of_le M c80 (by linarith)
    have c1h : M.rn (1 + c) ≤ 1 + 12 * u := rn_le_of_le M c120 (by linarith)
    set c1 := M.rn (1 + c) with hc1
    obtain ⟨c1f, c1v⟩ := small_lit M (x := 1 + c) (by
      rw [abs_of_nonneg (by linarith)]; linarith)
    have eq6 : M.add_rn float64One (lit M (1 / 10 ^ 15)) = lit M (1 + c) := by
      rw [add_rn_finite M isFin_float64One cf, cv]; rfl
    have y1 : 4 * P * m * (1 + 8 * u) ≤ 4 * P * m * c1 := mul_le_mul_of_nonneg_left c1l big0
    have y2 : 4 * P * m * c1 ≤ 4 * P * m * (1 + 12 * u) := mul_le_mul_of_nonneg_left c1h big0
    have low4 : (4 : ℝ) ≤ 4 * P * m := by
      have := mul_le_mul (show 4 ≤ 4 * P by linarith [pil]) m1 zero_le_one (by linarith)
      linarith
    have y0 : (4 : ℝ) ≤ 4 * P * m * c1 :=
      le_trans (low4.trans (le_mul_of_one_le_right big0 (by linarith))) y1
    have ybig : 4 * P * m * c1 ≤ 40 := by
      refine y2.trans (le_trans (mul_le_mul big (show 1 + 12 * u ≤ 13 / 10 by linarith) (by linarith)
        (by norm_num)) (by norm_num))
    obtain ⟨wf, wv⟩ := small_lit M (x := 4 * P * m * c1) (by
      rw [abs_of_nonneg (by linarith)]; linarith)
    have eq7 : M.mul_rn (lit M (4 * P * m)) (lit M (1 + c)) = lit M (4 * P * m * c1) := by
      rw [mul_rn_finite M f5 c1f, v5, c1v]; rfl
    change (M.mul_rn (M.mul_rn (M.mul_rn (lit M 4) (lit M Real.pi)) (lit M m))
        (M.add_rn float64One (lit M (1 / 10 ^ 15)))).IsFin ∧ _ ≤ (M.mul_rn (M.mul_rn (M.mul_rn (lit M 4)
        (lit M Real.pi)) (lit M m)) (M.add_rn float64One (lit M (1 / 10 ^ 15)))).val ∧
        (M.mul_rn (M.mul_rn (M.mul_rn (lit M 4) (lit M Real.pi)) (lit M m))
          (M.add_rn float64One (lit M (1 / 10 ^ 15)))).val ≤ 4 * Real.pi * m * (1 + 2 / 10 ^ 15)
    rw [eq4, eq5, eq6, eq7, wv]
    have w := between M y1 y2 (by
      refine le_trans ?_ (low4.trans (le_mul_of_one_le_right big0 (by linarith)))
      norm_num)
    refine ⟨wf, le_trans ?_ w.1, w.2.trans ?_⟩
    · have key : 1 ≤ (1 - u) * (1 - u) * (1 + 8 * u) := by
        have e : (1 - u) * (1 - u) * (1 + 8 * u) = 1 + u * (6 - 15 * u + 8 * u ^ 2) := by ring
        have : 0 ≤ u * (6 - 15 * u + 8 * u ^ 2) :=
          mul_nonneg hu0.le (by have := sq_nonneg u; linarith)
        linarith
      have h1 : 4 * ((1 - u) * Real.pi) * m ≤ 4 * P * m :=
        mul_le_mul_of_nonneg_right (by linarith [pilo]) (by linarith)
      have h2 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right h1 (show 0 ≤ 1 + 8 * u by linarith)) one_sub_u_pos.le
      have h3 := mul_le_mul_of_nonneg_left key (show 0 ≤ 4 * Real.pi * m from
        mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (by linarith))
      rw [mul_one] at h3
      refine h3.trans (le_trans (le_of_eq ?_) h2)
      ring
    · have key : (1 + u) * (1 + u) * (1 + 12 * u) ≤ 1 + 2 / 10 ^ 15 := by
        have e : (1 + u) * (1 + u) * (1 + 12 * u) = 1 + u * (14 + 25 * u + 12 * u ^ 2) := by ring
        have : u * (14 + 25 * u + 12 * u ^ 2) ≤ u * 15 := by
          refine mul_le_mul_of_nonneg_left ?_ hu0.le
          have : u ^ 2 ≤ u := by rw [sq]; exact mul_le_of_le_one_right hu0.le (by linarith)
          linarith
        have : u * 15 ≤ 2 / 10 ^ 15 := by unfold u; norm_num
        linarith
      have h1 : 4 * P * m ≤ 4 * ((1 + u) * Real.pi) * m :=
        mul_le_mul_of_nonneg_right (by linarith [pihi]) (by linarith)
      have h2 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right h1 (show 0 ≤ 1 + 12 * u by linarith)) one_add_u_pos.le
      have h3 := mul_le_mul_of_nonneg_left key (show 0 ≤ 4 * Real.pi * m from
        mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (by linarith))
      refine h2.trans (le_trans (le_of_eq ?_) h3)
      ring

end holds.enclosures

#print axioms holds.enclosures.raised_moduli.contract
#print axioms holds.enclosures.raised_moduli.real_contract
#print axioms holds.enclosures.HoldErrors.__init__.contract
