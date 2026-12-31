import Audit.holds.EnclosuresCellExists
import Audit.holds.EnclosuresCellShort

/-!
# `holds/enclosures.py`, `HoldErrors.cell`: the held tables

Helper file of `enclosures.lean`. The scaled tables (lines 294-299), the raised moduli, the derivative matrices and
their powers: how near the held entries are to the exact ones, and how many entries of one line are not 0.
-/

open NSOrbit NSOrbit.KitFloat Common Assume Polynomial
open NSOrbit.OutsideFactsV3 (IsMatmulRealResult)
open holds.enclosures.celltree
open holds.fields (torch_quotient legP basis vertex vertex_rows bubble jacobi)

namespace holds.enclosures.cellproof

lemma val_notfin {x : Float64Val} (h : ¬x.IsFin) : x.val = 0 := by
  cases x with
  | finite v hv => exact absurd trivial h
  | posInf => rfl
  | negInf => rfl
  | nan => rfl

lemma fin_of_val_ne {x : Float64Val} (h : x.val ≠ 0) : x.IsFin := by
  by_contra c; exact h (val_notfin c)

/-! ## The factors `(half / scale)^m` -/

/-- The exact factor of a column. -/
noncomputable def kappa {p K k : ℕ} (A : CellArgs p K k) (H : Fin 2 → ℝ) (o side : Fin 2) (m : ℕ) : ℝ :=
  match column p o m with
  | none => 1
  | some none => 0
  | some (some (e, n)) => (H side / (A.scale side e).val) ^ n

lemma scaledExact_eq {p K k : ℕ} (A : CellArgs p K k) (X : Fin 2 → Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ)
    (H : Fin 2 → ℝ) (o side : Fin 2) (r m : Fin (p + 2)) :
    scaledExact A X H o side r m = X o r m * kappa A H o side m.val := by
  unfold scaledExact kappa
  rfl

lemma column_exp {p m n : ℕ} {o e : Fin 2} (h : column p o m = some (some (e, n))) : n ≤ 2 := by
  have := o.isLt
  unfold column at h
  split_ifs at h with h1 h2 h3
  all_goals simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  all_goals omega

section
variable (M : ArithModel) {p K k : ℕ} {A : CellArgs p K k} {X : Fin 2 → Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
  {H : Fin 2 → ℝ}

/-- The computed factor of one column. -/
def FactorOf (A : CellArgs p K k) (o side : Fin 2) (m : ℕ) (c : Float64Val) : Prop :=
  c ∈ (match column p o m with
    | none => (pure float64One : Prog Float64Val)
    | some none => pure float64Zero
    | some (some (e, n)) =>
      let q := M.div_rn (A.half side) (A.scale side e)
      Lib.rel q.IsFin (8 * u) (q.val ^ n))

lemma scaled_entry {o side : Fin 2} {T : Fin (p + 2) → Fin (p + 2) → Float64Val} (h : T ∈ scaled M A o side)
    (r m : Fin (p + 2)) : ∃ c, FactorOf M A o side m.val c ∧ T r m = M.mul_rn (A.hermite o r m) c := by
  unfold scaled at h
  obtain ⟨c, hc, hT⟩ := Prog.mem_bind.1 h
  rw [Prog.mem_pure] at hT
  exact ⟨c m, Prog.mem_each.1 hc m, by rw [hT]⟩

lemma factor (facts : CellFacts M A X H) {o side : Fin 2} {m : ℕ} {c : Float64Val} (h : FactorOf M A o side m c) :
    c.IsFin ∧ |c.val - kappa A H o side m| ≤ 13 * u * kappa A H o side m ∧
      (kappa A H o side m = 0 ∨ (2 : ℝ) ^ (-800 : ℤ) ≤ kappa A H o side m) ∧
      ((∀ e, H side / (A.scale side e).val ≤ 2 ^ (100 : ℤ)) → kappa A H o side m ≤ 2 ^ (200 : ℤ)) := by
  have hu : u ≤ 1 / 10 ^ 15 := u_le
  have hu0 := u_nonneg
  have one : (2 : ℝ) ^ (-800 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ one_le_two (by norm_num)
  have one' : (1 : ℝ) ≤ 2 ^ (200 : ℤ) := one_le_zpow₀ one_le_two (by norm_num)
  unfold FactorOf at h
  unfold kappa
  rcases hc : column p o m with _ | (_ | ⟨e, n⟩)
  · simp only [hc] at h ⊢
    rw [Prog.mem_pure] at h
    subst h
    refine ⟨isFin_float64One, ?_, Or.inr one, fun _ => one'⟩
    rw [val_float64One, sub_self, abs_zero]; linarith
  · simp only [hc] at h ⊢
    rw [Prog.mem_pure] at h
    subst h
    refine ⟨isFin_float64Zero, ?_, Or.inl trivial, fun _ => zpow_nonneg zero_le_two _⟩
    rw [val_float64Zero, sub_self, abs_zero, mul_zero]
  · simp only [hc] at h ⊢
    have n2 := column_exp hc
    set s := (A.scale side e).val with hs
    obtain ⟨sf, s0⟩ := facts.scale_fin side e
    rw [← hs] at s0
    obtain ⟨H1, H2⟩ := facts.H_range side
    have Hpos : 0 < H side := lt_of_lt_of_le (zpow_pos two_pos _) H1
    obtain ⟨r1, r2⟩ := facts.ratio side e
    rw [← hs] at r1 r2
    set t := H side / s with ht
    have t0 : 0 < t := div_pos Hpos s0
    have hh := facts.half_err side
    rw [abs_le] at hh
    -- the quotient of the held numbers
    have qex : |(A.half side).val / s - t| ≤ u * t := by
      have e1 : (A.half side).val / s - t = ((A.half side).val - H side) / s := by rw [ht]; ring
      rw [e1, abs_div, abs_of_pos s0, ht, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (facts.half_err side) s0.le
    rw [abs_le] at qex
    have ut : u * t ≤ 1 / 4 * t := mul_le_mul_of_nonneg_right (by linarith) t0.le
    set y := (A.half side).val / s with hy
    have y0 : 0 < y := by linarith [qex.1]
    have p401 : (2 : ℝ) ^ (-401 : ℤ) ≤ y := by
      have e1 : (2 : ℝ) ^ (-401 : ℤ) = 1 / 2 * 2 ^ (-400 : ℤ) := by
        rw [show (-401 : ℤ) = -1 + -400 by norm_num, zpow_add₀ two_ne_zero]; norm_num
      rw [e1]; linarith [qex.1]
    have p401' : y ≤ 2 ^ (401 : ℤ) := by
      have e1 : (2 : ℝ) ^ (401 : ℤ) = 2 * 2 ^ (400 : ℤ) := by
        rw [show (401 : ℤ) = 1 + 400 by norm_num, zpow_add₀ two_ne_zero]; norm_num
      exact (show y ≤ 2 * t by linarith [qex.2]).trans (by rw [e1]; exact mul_le_mul_of_nonneg_left r2 zero_le_two)
    have ynorm : (2 : ℝ) ^ (-1022 : ℤ) ≤ y := (zpow_le_zpow_right₀ one_le_two (by norm_num)).trans p401
    have rq : |M.rn y - y| ≤ u * y := rn_rel_err_pos M ynorm
    have qfin : (M.div_rn (A.half side) (A.scale side e)).IsFin ∧
        (M.div_rn (A.half side) (A.scale side e)).val = M.rn y := by
      rw [div_rn_finite M (facts.half_fin side) sf (by rw [← hs]; exact s0.ne'), ← hs, ← hy]
      have f : (roundRNVal M.rn M.rn_mem y).IsFin := by
        refine (roundRNVal_isFin_iff M).2 (abs_rn_le_omegaMax M ?_)
        rw [abs_of_pos y0]
        exact p401'.trans (two_zpow_le_omegaMax (by norm_num))
      exact ⟨f, roundRNVal_val M f⟩
    obtain ⟨qf, qv⟩ := qfin
    set q := (M.div_rn (A.half side) (A.scale side e)).val with hq
    rw [← qv] at rq
    rw [abs_le] at rq
    have uy : u * y ≤ 2 * (u * t) := by
      have h1 := mul_le_mul_of_nonneg_left qex.2 hu0
      have h2 := mul_le_mul_of_nonneg_right (show u ≤ 1 by linarith) (mul_nonneg hu0 t0.le)
      linarith
    have uyt : u * y ≤ u * t + u * (u * t) := by
      have := mul_le_mul_of_nonneg_left (show y ≤ t + u * t by linarith [qex.2]) hu0
      linarith
    have uut : u * (u * t) ≤ 1 / 100 * (u * t) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hu0 t0.le)
    have qlo : (1 - 201 / 100 * u) * t ≤ q := by linarith [rq.1, qex.1]
    have qhi : q ≤ (1 + 201 / 100 * u) * t := by linarith [rq.2, qex.2]
    have q0 : 0 ≤ q := le_trans (mul_nonneg (by linarith) t0.le) qlo
    -- the power
    have low : (1 - 201 / 100 * u) ^ n * t ^ n ≤ q ^ n := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (mul_nonneg (by linarith) t0.le) qlo n
    have high : q ^ n ≤ (1 + 201 / 100 * u) ^ n * t ^ n := by
      rw [← mul_pow]; exact pow_le_pow_left₀ q0 qhi n
    have lown : 1 - 41 / 10 * u ≤ (1 - 201 / 100 * u) ^ n := by
      have h2 : (1 - 201 / 100 * u) ^ 2 ≤ (1 - 201 / 100 * u) ^ n :=
        pow_le_pow_of_le_one (by linarith) (by linarith) n2
      have l3 : 1 - 41 / 10 * u ≤ (1 - 201 / 100 * u) ^ 2 := by unfold u; norm_num
      exact l3.trans h2
    have highn : (1 + 201 / 100 * u) ^ n ≤ 1 + 41 / 10 * u := by
      have h2 : (1 + 201 / 100 * u) ^ 2 ≤ 1 + 41 / 10 * u := by unfold u; norm_num
      exact (pow_le_pow_right₀ (by linarith) n2).trans h2
    have tn0 : 0 ≤ t ^ n := pow_nonneg t0.le n
    have a1 : (1 - 41 / 10 * u) * t ^ n ≤ q ^ n := (mul_le_mul_of_nonneg_right lown tn0).trans low
    have a2 : q ^ n ≤ (1 + 41 / 10 * u) * t ^ n := high.trans (mul_le_mul_of_nonneg_right highn tn0)
    have tlo : (2 : ℝ) ^ (-800 : ℤ) ≤ t ^ n := by
      have h1 : (2 : ℝ) ^ (-400 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ one_le_two (by norm_num)
      have h3 : ((2 : ℝ) ^ (-400 : ℤ)) ^ 2 = 2 ^ (-800 : ℤ) := by
        rw [sq, ← zpow_add₀ two_ne_zero]; norm_num
      rw [← h3]
      exact (pow_le_pow_of_le_one (zpow_nonneg zero_le_two _) h1 n2).trans
        (pow_le_pow_left₀ (zpow_nonneg zero_le_two _) r1 n)
    have thi : t ^ n ≤ 2 ^ (800 : ℤ) := by
      have h1 : (1 : ℝ) ≤ 2 ^ (400 : ℤ) := one_le_zpow₀ one_le_two (by norm_num)
      have h3 : ((2 : ℝ) ^ (400 : ℤ)) ^ 2 = 2 ^ (800 : ℤ) := by
        rw [sq, ← zpow_add₀ two_ne_zero]; norm_num
      rw [← h3]
      exact (pow_le_pow_left₀ t0.le r2 n).trans (pow_le_pow_right₀ h1 n2)
    have qn0 : 0 ≤ q ^ n := pow_nonneg q0 n
    have qnlo : (2 : ℝ) ^ (-1022 : ℤ) ≤ |q ^ n| := by
      rw [abs_of_nonneg qn0]
      refine le_trans ?_ a1
      have e1 : (2 : ℝ) ^ (-801 : ℤ) = 1 / 2 * 2 ^ (-800 : ℤ) := by
        rw [show (-801 : ℤ) = -1 + -800 by norm_num, zpow_add₀ two_ne_zero]; norm_num
      refine (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1022 : ℤ) ≤ -801)).trans ?_
      rw [e1]
      exact mul_le_mul (by linarith) tlo (zpow_nonneg zero_le_two _) (by linarith)
    have qnhi : |q ^ n| ≤ omegaMax / 2 := by
      rw [abs_of_nonneg qn0]
      have e1 : (2 : ℝ) ^ (801 : ℤ) = 2 * 2 ^ (800 : ℤ) := by
        rw [show (801 : ℤ) = 1 + 800 by norm_num, zpow_add₀ two_ne_zero]; norm_num
      have h1 : q ^ n ≤ 2 ^ (801 : ℤ) := by
        rw [e1]
        exact a2.trans (mul_le_mul (by linarith) thi tn0 zero_le_two)
      have h2' : (2 : ℝ) ^ (802 : ℤ) ≤ omegaMax := two_zpow_le_omegaMax (by norm_num)
      have e2 : (2 : ℝ) ^ (802 : ℤ) = 2 * 2 ^ (801 : ℤ) := by
        rw [show (802 : ℤ) = 1 + 801 by norm_num, zpow_add₀ two_ne_zero]; norm_num
      rw [le_div_iff₀ two_pos]
      exact (mul_le_mul_of_nonneg_right h1 zero_le_two).trans (((mul_comm _ _).trans e2.symm).le.trans h2')
    obtain ⟨cf, ce⟩ := (Prog.mem_any.1 h) qf (Or.inr qnlo) qnhi
    rw [abs_of_nonneg qn0, abs_le] at ce
    refine ⟨cf, ?_, Or.inr tlo, fun cap => ?_⟩
    · have k1 : (1 : ℝ) - 13 * u ≤ (1 - 8 * u) * (1 - 41 / 10 * u) := by unfold u; norm_num
      have k2 : (1 + 8 * u) * (1 + 41 / 10 * u) ≤ 1 + 13 * u := by unfold u; norm_num
      have b1 : (1 - 13 * u) * t ^ n ≤ c.val := by
        have l7 : (1 - 8 * u) * ((1 - 41 / 10 * u) * t ^ n) ≤ (1 - 8 * u) * q ^ n :=
          mul_le_mul_of_nonneg_left a1 (by linarith)
        have l9 := mul_le_mul_of_nonneg_right k1 tn0
        rw [mul_assoc] at l9
        linarith [ce.1]
      have b2 : c.val ≤ (1 + 13 * u) * t ^ n := by
        have l7 : (1 + 8 * u) * q ^ n ≤ (1 + 8 * u) * ((1 + 41 / 10 * u) * t ^ n) :=
          mul_le_mul_of_nonneg_left a2 (by linarith)
        have l9 := mul_le_mul_of_nonneg_right k2 tn0
        rw [mul_assoc] at l9
        linarith [ce.2]
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    · have h1 : t ≤ 2 ^ (100 : ℤ) := cap e
      have h3 : ((2 : ℝ) ^ (100 : ℤ)) ^ 2 = 2 ^ (200 : ℤ) := by
        rw [sq, ← zpow_add₀ two_ne_zero]; norm_num
      rw [← h3]
      exact (pow_le_pow_left₀ t0.le h1 n).trans (pow_le_pow_right₀ (one_le_zpow₀ one_le_two (by norm_num)) n2)

/-! ## The scaled tables -/

lemma table_value (facts : CellFacts M A X H) {o side : Fin 2} {T : Fin (p + 2) → Fin (p + 2) → Float64Val}
    (h : T ∈ scaled M A o side) (r m : Fin (p + 2)) :
    ((T r m).IsFin → |(T r m).val - scaledExact A X H o side r m| ≤ 17 * u * |scaledExact A X H o side r m|) ∧
    ((T r m).val ≠ 0 → X o r m ≠ 0) ∧
    (|(A.hermite o r m).val| ≤ 2 ^ (100 : ℤ) → (∀ side e, H side / (A.scale side e).val ≤ 2 ^ (100 : ℤ)) →
      (T r m).IsFin ∧ |(T r m).val| ≤ 2 ^ (302 : ℤ)) := by
  have hu : u ≤ 1 / 10 ^ 15 := u_le
  have hu0 := u_nonneg
  obtain ⟨c, hc, e⟩ := scaled_entry M h r m
  obtain ⟨cf, cerr, kz, kcap⟩ := factor M facts hc
  obtain ⟨hf, herr, hz⟩ := facts.table_err o r m
  have hs := facts.table_size o r m
  rw [scaledExact_eq, e]
  set k := kappa A H o side m.val with hk
  set x := X o r m with hx
  set t := (A.hermite o r m).val with ht
  have k0 : 0 ≤ k := kz.elim (fun w => w.ge) fun w => (zpow_nonneg zero_le_two _).trans w
  have small : 13 * u * k ≤ 1 / 100 * k := mul_le_mul_of_nonneg_right (by linarith) k0
  refine ⟨fun fin => ?_, fun ne => ?_, fun tcap scap => ?_⟩
  · have args := mul_rn_isFin_args M fin
    rw [mul_rn_val M fin, ← ht]
    by_cases z : t * c.val = 0
    · have xk : x * k = 0 := by
        rcases mul_eq_zero.1 z with w | w
        · have h1 : |x| ≤ 2 * u * |x| := by
            have := herr; rwa [w, zero_sub, abs_neg] at this
          have h2 : 2 * u * |x| ≤ 1 / 2 * |x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          have h3 : |x| = 0 := le_antisymm (by linarith) (abs_nonneg _)
          rw [abs_eq_zero.1 h3, zero_mul]
        · have h1 := cerr
          rw [w, zero_sub, abs_neg, abs_of_nonneg k0] at h1
          have h3 : k = 0 := le_antisymm (by linarith) k0
          rw [h3, mul_zero]
      rw [z, xk, rn_zero, sub_self, abs_zero, mul_zero]
    · obtain ⟨t0, c0⟩ := mul_ne_zero_iff.1 z
      have tbig : 1 / 10 ^ 20 < |t| := hs.resolve_left t0
      have knz : k ≠ 0 := by
        intro w
        rw [w, sub_zero, mul_zero] at cerr
        exact c0 (abs_nonpos_iff.1 cerr)
      have kbig := kz.resolve_left knz
      rw [abs_le] at cerr
      have cbig : (2 : ℝ) ^ (-801 : ℤ) ≤ |c.val| := by
        have e1 : (2 : ℝ) ^ (-801 : ℤ) = 1 / 2 * 2 ^ (-800 : ℤ) := by
          rw [show (-801 : ℤ) = -1 + -800 by norm_num, zpow_add₀ two_ne_zero]; norm_num
        refine le_trans ?_ (le_abs_self _)
        rw [e1]; linarith [cerr.1]
      have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ |t * c.val| := by
        rw [abs_mul]
        have a : (2 : ℝ) ^ (-70 : ℤ) ≤ |t| := le_trans (by norm_num) tbig.le
        have b := mul_le_mul a cbig (zpow_nonneg zero_le_two _) (abs_nonneg _)
        rw [← zpow_add₀ two_ne_zero] at b
        exact (zpow_le_zpow_right₀ one_le_two (by norm_num)).trans b
      have err := rn_rel_err_of_ge M normal
      have d : |t * c.val - x * k| ≤ 1525 / 100 * u * (|x| * k) := by
        have e1 : t * c.val - x * k = (t - x) * c.val + x * (c.val - k) := by ring
        have cabs : |c.val| ≤ (1 + 13 * u) * k := by
          rw [abs_le]; exact ⟨by linarith [cerr.1], by linarith [cerr.2]⟩
        have h1 : |(t - x) * c.val| ≤ 2 * u * |x| * ((1 + 13 * u) * k) := by
          rw [abs_mul]
          exact mul_le_mul herr cabs (abs_nonneg _) (mul_nonneg (by linarith) (abs_nonneg _))
        have h2 : |x * (c.val - k)| ≤ |x| * (13 * u * k) := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_le.2 cerr) (abs_nonneg _)
        rw [e1]
        refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
        have num : 2 * u * (1 + 13 * u) + 13 * u ≤ 1525 / 100 * u := by unfold u; norm_num
        have := mul_le_mul_of_nonneg_right num (mul_nonneg (abs_nonneg x) k0)
        refine le_trans (le_of_eq ?_) this
        ring
      have axk : |x * k| = |x| * k := by rw [abs_mul, abs_of_nonneg k0]
      have tc : |t * c.val| ≤ |x| * k + |t * c.val - x * k| := by
        have := abs_sub_abs_le_abs_sub (t * c.val) (x * k)
        linarith
      have err2 : |M.rn (t * c.val) - x * k| ≤ u * |t * c.val| + |t * c.val - x * k| :=
        (abs_sub_le _ (t * c.val) _).trans (add_le_add err le_rfl)
      rw [axk]
      have P0 : 0 ≤ |x| * k := mul_nonneg (abs_nonneg _) k0
      have num : u * (1 + 1525 / 100 * u) + 1525 / 100 * u ≤ 17 * u := by unfold u; norm_num
      have h3 := mul_le_mul_of_nonneg_left (tc.trans (add_le_add le_rfl d)) hu0
      have h4 := mul_le_mul_of_nonneg_right num P0
      have e4 : (u * (1 + 1525 / 100 * u) + 1525 / 100 * u) * (|x| * k)
          = u * (|x| * k + 1525 / 100 * u * (|x| * k)) + 1525 / 100 * u * (|x| * k) := by ring
      linarith
  · intro w
    apply ne
    have e1 : A.hermite o r m = float64Zero := hz w
    rw [e1, mul_rn_finite M isFin_float64Zero cf, val_float64Zero, zero_mul, round_zero, val_float64Zero]
  · have k200 := kcap (scap side)
    have cabs : |c.val| ≤ 2 * 2 ^ (200 : ℤ) := by
      rw [abs_le] at cerr ⊢
      exact ⟨by linarith [cerr.1], by linarith [cerr.2]⟩
    have prod : |t * c.val| ≤ 2 ^ (301 : ℤ) := by
      rw [abs_mul]
      have e1 : (2 : ℝ) ^ (301 : ℤ) = 2 ^ (100 : ℤ) * (2 * 2 ^ (200 : ℤ)) := by
        rw [show (301 : ℤ) = 100 + (1 + 200) by norm_num, zpow_add₀ two_ne_zero, zpow_add₀ two_ne_zero, zpow_one]
      rw [e1]
      exact mul_le_mul tcap cabs (abs_nonneg _) (zpow_nonneg zero_le_two _)
    have rb : |M.rn (t * c.val)| ≤ 2 ^ (301 : ℤ) :=
      abs_rn_le_of_abs_le M (isFloat64Unbounded_zpow (by norm_num)) prod
    rw [mul_rn_finite M hf cf, ← ht]
    have f : (roundRNVal M.rn M.rn_mem (t * c.val)).IsFin :=
      (roundRNVal_isFin_iff M).2 (rb.trans (two_zpow_le_omegaMax (by norm_num)))
    refine ⟨f, ?_⟩
    rw [roundRNVal_val M f]
    exact rb.trans (zpow_le_zpow_right₀ one_le_two (by norm_num))

/-! ## The raised moduli -/

lemma floor80 : (lit M (1 / 10 ^ 80)).IsFin ∧ (2 : ℝ) ^ (-300 : ℤ) ≤ (lit M (1 / 10 ^ 80)).val ∧
    (lit M (1 / 10 ^ 80)).val ≤ 1 := by
  have hu : u ≤ 1 / 10 ^ 15 := u_le
  have pos : (0 : ℝ) < 1 / 10 ^ 80 := by positivity
  obtain ⟨f, v⟩ := lit_val M (x := 1 / 10 ^ 80) (by
    rw [abs_of_pos pos]; exact le_trans (by norm_num) one_le_omegaMax)
  have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 10 ^ 80 :=
    calc (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 ^ (-70 : ℤ)) ^ 4 := by
          rw [← zpow_natCast, ← zpow_mul]; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
      _ ≤ (1 / 10 ^ 20) ^ 4 := pow_le_pow_left₀ (zpow_nonneg zero_le_two _) (by norm_num) 4
      _ = 1 / 10 ^ 80 := by norm_num
  have err := rn_rel_err_pos M normal
  rw [abs_le] at err
  have low : (1 - u) * (1 / 10 ^ 80) ≤ M.rn (1 / 10 ^ 80) := by linarith [err.1]
  refine ⟨f, ?_, ?_⟩
  · rw [v]
    refine le_trans ?_ low
    have h1 : (2 : ℝ) ^ (-300 : ℤ) ≤ 1 / 2 * (1 / 10 ^ 80) := by
      have a : (2 : ℝ) ^ (-300 : ℤ) = 2 ^ (-12 : ℤ) * (2 ^ (-72 : ℤ)) ^ 4 := by
        rw [← zpow_natCast (2 ^ (-72 : ℤ) : ℝ) 4, ← zpow_mul, ← zpow_add₀ two_ne_zero]; norm_num
      rw [a]
      refine mul_le_mul (by norm_num) ?_ (pow_nonneg (zpow_nonneg zero_le_two _) _) (by norm_num)
      exact (pow_le_pow_left₀ (zpow_nonneg zero_le_two _) (show (2 : ℝ) ^ (-72 : ℤ) ≤ 1 / 10 ^ 20 by norm_num)
        4).trans (le_of_eq (by norm_num))
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) pos.le)
  · rw [v]
    exact rn_le_of_le M isFloat64Unbounded_one (by norm_num)

/-- One entry of `raised_moduli` of a finite complex number. -/
lemma raised_value {ι : Type} (z : ι → ComplexF) {w : ι → Float64Val}
    (h : w ∈ raised_moduli (k := .complex) z (lit M (1 / 10 ^ 80))) (i : ι) (zf : ComplexF.IsFin (z i)) :
    NonNegOrInf (w i) ∧
    ((w i).IsFin → ‖ComplexF.val (z i)‖ ≤ (1 + 8 * u) * (w i).val) ∧
    (ComplexF.val (z i) = 0 → w i = float64Zero) ∧
    (‖ComplexF.val (z i)‖ ≤ 10 ^ 21 → (w i).IsFin ∧ (w i).val ≤ 2 ^ (71 : ℤ)) := by
  have hu : u ≤ 1 / 10 ^ 15 := u_le
  have hu0 := u_nonneg
  obtain ⟨ff, flo, fhi⟩ := floor80 M
  have fl : (2 : ℝ) ^ (-1022 : ℤ) ≤ (lit M (1 / 10 ^ 80)).val :=
    (zpow_le_zpow_right₀ one_le_two (by norm_num)).trans flo
  have c := raised_moduli.contract .complex ι z _ ff fl w h i
  obtain ⟨nn, zero, rest⟩ := c
  have zf' : NumOf.IsFin (k := .complex) (z i) := zf
  refine ⟨nn, fun wf => ?_, fun e => zero.2 ⟨zf', e⟩, fun size => ?_⟩
  · have w0 := val_nonneg nn
    by_cases e : ComplexF.val (z i) = 0
    · rw [e, norm_zero]; exact mul_nonneg (by linarith) w0
    · obtain ⟨_, low, _⟩ := (rest wf).2 e
      change (1 - (5 * u + 4 * u ^ 2)) * ‖ComplexF.val (z i)‖ ≤ (w i).val at low
      have num : 1 ≤ (1 + 8 * u) * (1 - (5 * u + 4 * u ^ 2)) := by unfold u; norm_num
      have h1 := mul_le_mul_of_nonneg_right num (norm_nonneg (ComplexF.val (z i)))
      have h2 := mul_le_mul_of_nonneg_left low (show 0 ≤ 1 + 8 * u by linarith)
      rw [one_mul, mul_assoc] at h1
      exact h1.trans h2
  · obtain ⟨s, hs, e⟩ := Prog.mem_bind.1 (Prog.mem_each.1 h i)
    rw [Prog.mem_pure] at e
    change NonNegOrInf s ∧ _ ∧ _ ∧ _ ∧ _ at hs
    obtain ⟨_, _, sfin, srel, ssmall⟩ := hs
    have big : ‖ComplexF.val (z i)‖ ≤ omegaMax / 2 := by
      refine size.trans ?_
      have h1 : (2 : ℝ) ^ (100 : ℤ) ≤ omegaMax := two_zpow_le_omegaMax (by norm_num)
      have h2 : (2 : ℝ) * 10 ^ 21 ≤ 2 ^ (100 : ℤ) := by norm_num
      linarith
    have sf := sfin zf big
    have sv : s.val ≤ 2 ^ (71 : ℤ) := by
      by_cases t : (2 : ℝ) ^ (-1022 : ℤ) ≤ ‖ComplexF.val (z i)‖
      · have err := srel sf t
        rw [abs_le] at err
        have h1 : (5 * u + 4 * u ^ 2) * ‖ComplexF.val (z i)‖ ≤ 1 / 100 * ‖ComplexF.val (z i)‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          unfold u; norm_num
        have h2 : (101 / 100 : ℝ) * 10 ^ 21 ≤ 2 ^ (71 : ℤ) := by norm_num
        linarith [err.2]
      · have err := ssmall sf (not_le.1 t)
        rw [abs_le] at err
        have h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ one_le_two (by norm_num)
        have h2 : etaMin ≤ 1 := holds.fields.eta_le_one
        have h3 : (4 : ℝ) ≤ 2 ^ (71 : ℤ) := by norm_num
        linarith [err.2, not_le.1 t]
    rw [e]
    split_ifs with w0
    · exact ⟨isFin_float64Zero, by rw [val_float64Zero]; exact zpow_nonneg zero_le_two _⟩
    · unfold clamp_floor
      split_ifs
      · exact ⟨ff, fhi.trans (one_le_zpow₀ one_le_two (by norm_num))⟩
      · exact ⟨sf, sv⟩

end

end holds.enclosures.cellproof
