import Audit.holds.EnclosuresErrors
import Audit.holds.EnclosuresErrorsHelp
import Audit.holds.EnclosuresFormUpper

/-!
# `holds/enclosures.py`, `HoldErrors.form`: the real `form` gives a `form.Upper`

`upper M : Upper M` is what a proof about `_majorants` uses. `run` is `HoldErrors.form` in the version for bounds
(`rounded` on `tree`), with the arguments of lines 340-354 as leaves. `FU` is the same formula with moduli and plus
signs in exact arithmetic. `exact` is the formula of the values (`sgn a = -a`, `unit = i`).

Outside Lean: that the program calls `form` with these arguments, and the split of the arrays into modes and places.
`eps0` is 1 for the mean family and 2 else; `1. / k_theta` is one call of the division, `eps0 + gamma` one call of the
sum. In the mean family `k_theta` and `1. / k_theta` are not used; the leaves hold 0.
-/

open NSOrbit NSOrbit.KitFloat Common Assume

namespace holds.enclosures.HoldErrors.form

/-- The leaves of `form` in the version for bounds, from the computed arguments. -/
noncomputable def leafEnv (M : ArithModel) (mean : Bool) (a : Args Float64Val) (J : Jets Float64Val) :
    Leaf → Float64Val
  | .t => a.t
  | .s => a.s
  | .x => a.x
  | .Q => a.Q
  | .ri => a.ri
  | .chi => a.chi
  | .ch1 => a.ch1
  | .sg => a.sg
  | .unit => float64One
  | .w => a.w
  | .beta => a.beta
  | .iok => if mean then float64Zero else M.div_rn float64One a.k
  | .k => if mean then float64Zero else a.k
  | .two => float64Two
  | .four => lit M 4
  | .eight => lit M 8
  | .eps0 => if mean then float64One else float64Two
  | .gamma => a.gamma
  | .epsgam => M.add_rn (if mean then float64One else float64Two) a.gamma
  | .jet i j f => J i j f

/-- The reference values of the leaves. -/
noncomputable def leafRef (mean : Bool) (B : Args ℝ) (Je : Jets ℝ) : Leaf → ℝ
  | .t => B.t
  | .s => B.s
  | .x => B.x
  | .Q => B.Q
  | .ri => B.ri
  | .chi => B.chi
  | .ch1 => B.ch1
  | .sg => B.sg
  | .unit => 1
  | .w => B.w
  | .beta => B.beta
  | .iok => if mean then 0 else B.k⁻¹
  | .k => if mean then 0 else B.k
  | .two => 2
  | .four => 4
  | .eight => 8
  | .eps0 => if mean then 1 else 2
  | .gamma => B.gamma
  | .epsgam => (if mean then 1 else 2) + B.gamma
  | .jet i j f => Je i j f

/-- The complex values of the leaves. -/
noncomputable def leafExact (mean : Bool) (z : ExactArgs) (Z : Jets ℂ) : Leaf → ℂ
  | .t => z.t
  | .s => z.s
  | .x => z.x
  | .Q => z.Q
  | .ri => z.ri
  | .chi => z.chi
  | .ch1 => z.ch1
  | .sg => z.sg
  | .unit => Complex.I
  | .w => (z.w : ℂ)
  | .beta => (z.beta : ℂ)
  | .iok => if mean then 0 else Complex.I / (z.k : ℂ)
  | .k => if mean then 0 else (z.k : ℂ)
  | .two => 2
  | .four => 4
  | .eight => 8
  | .eps0 => if mean then 1 else 2
  | .gamma => (z.gamma : ℂ)
  | .epsgam => (if mean then 1 else 2) + (z.gamma : ℂ)
  | .jet i j f => Z i j f

lemma leafRef_nonneg (mean : Bool) {B : Args ℝ} {Je : Jets ℝ} (hB : B.Nonneg) (hJ : ∀ i j f, 0 ≤ Je i j f) :
    ∀ l, 0 ≤ leafRef mean B Je l := by
  have hk : 0 ≤ B.k⁻¹ := inv_nonneg.2 hB.k
  have hg := hB.gamma
  intro l
  cases l <;> cases mean <;>
    first
    | exact hB.t | exact hB.s | exact hB.x | exact hB.Q | exact hB.ri | exact hB.chi | exact hB.ch1
    | exact hB.sg | exact hB.w | exact hB.beta | exact hB.k | exact hk | exact hg | exact hJ _ _ _
    | (norm_num [leafRef]; done)
    | (norm_num [leafRef]; linarith)

lemma dom_mono {B B' : Leaf → ℝ} (h0 : ∀ l, 0 ≤ B l) (h : ∀ l, B l ≤ B' l) (e : Expr) : dom B e ≤ dom B' e := by
  have h0' : ∀ l, 0 ≤ B' l := fun l => (h0 l).trans (h l)
  induction e with
  | v l => exact h l
  | add a b iha ihb => exact add_le_add iha ihb
  | mul a b iha ihb => exact mul_le_mul iha ihb (dom_nonneg h0 b) (dom_nonneg h0' a)
  | sgn a ih => exact ih

/-- `dom` is homogeneous in the jets. -/
lemma dom_smul (c : ℝ) (B B' : Leaf → ℝ) (hn : ∀ l, isJet l = false → B' l = B l)
    (hj : ∀ a b f, B' (.jet a b f) = c * B (.jet a b f)) (e : Expr) (he : homog e = true) :
    dom B' e = c ^ (cnt e).2.1 * dom B e := by
  induction e with
  | v l =>
    cases l
    case jet a b f => simp [dom, cnt, hj]
    all_goals
      show B' _ = c ^ 0 * B _
      rw [pow_zero, one_mul]; exact hn _ rfl
  | add a b iha ihb =>
    simp only [homog, Bool.and_eq_true, beq_iff_eq] at he
    obtain ⟨⟨ha, hb⟩, h⟩ := he
    have hc : (cnt (a.add b)).2.1 = (cnt a).2.1 := by simp [cnt, ← h]
    simp only [dom]
    rw [iha ha, ihb hb, hc, ← h]; ring
  | mul a b iha ihb =>
    simp only [homog, Bool.and_eq_true, decide_eq_true_eq] at he
    obtain ⟨⟨ha, hb⟩, -⟩ := he
    have hc : (cnt (a.mul b)).2.1 = (cnt a).2.1 + (cnt b).2.1 := rfl
    simp only [dom]
    rw [iha ha, ihb hb, hc, pow_add]; ring
  | sgn a ih => exact ih he

lemma FU_scale (mean : Bool) (B : Args ℝ) (Je : Jets ℝ) (c : ℝ) (o : Entry) :
    dom (leafRef mean B (fun i j f => c * Je i j f)) (tree mean o) = c * dom (leafRef mean B Je) (tree mean o) := by
  obtain ⟨-, c2, -, -, c5⟩ := cnt_tree mean o
  rw [dom_smul c (leafRef mean B Je) (leafRef mean B (fun i j f => c * Je i j f)) (fun l hl => ?_)
    (fun _ _ _ => rfl) _ c5, c2, pow_one]
  cases l
  case jet => simp [isJet] at hl
  all_goals rfl

lemma rounded_nni (M : ArithModel) (env : Leaf → Float64Val) (h : ∀ l, NonNegOrInf (env l)) (e : Expr) :
    NonNegOrInf (rounded M env e) := by
  induction e with
  | v l => exact h l
  | add a b iha ihb => exact nonNegOrInf_add_rn M iha ihb
  | mul a b iha ihb => exact nonNegOrInf_mul_rn M iha ihb
  | sgn a ih => exact ih

lemma lit_nat (M : ArithModel) (n : ℕ) (hn : n ≤ 1000) : (lit M n).IsFin ∧ (lit M n).val = n := by
  have h := err.lit_spec M (x := (n : ℝ)) (Nat.cast_nonneg n)
    (le_trans (show (n : ℝ) ≤ 1000 by exact_mod_cast hn) (le_trans (by norm_num : (1000 : ℝ) ≤ 10 ^ 3)
      (pow_le_pow_right₀ (by norm_num) (by norm_num))))
  exact ⟨h.1, h.2.trans (rn_of_isFloat64 M (isFloat64_natCast (le_trans hn (by norm_num))))⟩

lemma lit4 (M : ArithModel) : (lit M 4).IsFin ∧ (lit M 4).val = 4 := by
  simpa using lit_nat M 4 (by norm_num)

lemma lit8 (M : ArithModel) : (lit M 8).IsFin ∧ (lit M 8).val = 8 := by
  simpa using lit_nat M 8 (by norm_num)

lemma eps0_spec (mean : Bool) : (if mean then float64One else float64Two).IsFin ∧
    (if mean then float64One else float64Two).val = (if mean then 1 else 2) := by
  cases mean
  · exact ⟨isFin_float64Two, val_float64Two⟩
  · exact ⟨isFin_float64One, val_float64One⟩

/-- `1. / k_theta` for `1 ≤ k_theta ≤ 4000`. -/
lemma iok_spec (M : ArithModel) {k : Float64Val} (hf : k.IsFin) (h1 : 1 ≤ k.val) :
    (M.div_rn float64One k).IsFin ∧ (M.div_rn float64One k).val = M.rn (1 / k.val) := by
  have h0 : k.val ≠ 0 := (zero_lt_one.trans_le h1).ne'
  have hb : |1 / k.val| ≤ omegaMax := by
    rw [abs_of_nonneg (by positivity)]
    have : 1 / k.val ≤ 1 := by rw [div_le_one (by linarith)]; exact h1
    exact this.trans (le_trans (by norm_num) (two_zpow_le_omegaMax (e := 0) (by norm_num)))
  have e : M.div_rn float64One k = roundRNVal M.rn M.rn_mem (1 / k.val) := by
    rw [div_rn_finite M isFin_float64One hf h0, val_float64One]
  have f : (roundRNVal M.rn M.rn_mem (1 / k.val)).IsFin := (roundRNVal_isFin_iff M).2 (abs_rn_le_omegaMax M hb)
  rw [e]
  exact ⟨f, roundRNVal_val M f⟩

lemma leaf_nni (M : ArithModel) (mean : Bool) (a : Args Float64Val) (J : Jets Float64Val) (ha : a.NonNegOrInf)
    (hk : mean = false → a.k.IsFin ∧ 1 ≤ a.k.val) (hJ : ∀ i j f, KitFloat.NonNegOrInf (J i j f)) :
    ∀ l, KitFloat.NonNegOrInf (leafEnv M mean a J l) := by
  have he : KitFloat.NonNegOrInf (if mean then float64One else float64Two) := by
    refine nonNegOrInf_of_fin (eps0_spec mean).1 ?_
    rw [(eps0_spec mean).2]; split_ifs <;> norm_num
  have h4 := lit4 M
  have h8 := lit8 M
  intro l
  cases l
  case t => exact ha.t
  case s => exact ha.s
  case x => exact ha.x
  case Q => exact ha.Q
  case ri => exact ha.ri
  case chi => exact ha.chi
  case ch1 => exact ha.ch1
  case sg => exact ha.sg
  case unit => exact nonNegOrInf_one
  case w => exact ha.w
  case beta => exact ha.beta
  case iok =>
    cases mean
    · obtain ⟨kf, k1⟩ := hk rfl
      have h := iok_spec M kf k1
      refine nonNegOrInf_of_fin (x := M.div_rn float64One a.k) h.1 ?_
      rw [h.2]
      have : 0 ≤ a.k.val := zero_le_one.trans k1
      exact rn_nonneg M (by positivity)
    · exact nonNegOrInf_zero
  case k =>
    cases mean
    · exact ha.k
    · exact nonNegOrInf_zero
  case two => exact nonNegOrInf_of_fin (x := float64Two) isFin_float64Two (by rw [val_float64Two]; norm_num)
  case four => exact nonNegOrInf_of_fin (x := lit M 4) h4.1 (by rw [h4.2]; norm_num)
  case eight => exact nonNegOrInf_of_fin (x := lit M 8) h8.1 (by rw [h8.2]; norm_num)
  case eps0 => exact he
  case gamma => exact ha.gamma
  case epsgam => exact nonNegOrInf_add_rn M he ha.gamma
  case jet i j f => exact hJ i j f

/-- The arguments of `_majorants` supply the hypothesis on the leaves of the statement on bounds. -/
lemma leaf_supplied (M : ArithModel) (mean : Bool) (a : Args Float64Val) (J : Jets Float64Val) (B : Args ℝ)
    (Je : Jets ℝ) (hB : B.Nonneg) (hs : a.Supplies mean B)
    (hJs : ∀ i j f, (J i j f).IsFin → Je i j f ≤ (J i j f).val) :
    ∀ l, (leafEnv M mean a J l).IsFin → (1 - u) ^ leafCost l * leafRef mean B Je l ≤ (leafEnv M mean a J l).val := by
  have h4 := lit4 M
  have h8 := lit8 M
  have he := eps0_spec mean
  have h0 := one_sub_u_nonneg
  have h1 := one_sub_u_le_one
  have plain : ∀ {x y : ℝ}, x ≤ y → (1 - u) ^ 0 * x ≤ y := fun h => by rwa [pow_zero, one_mul]
  intro l hf
  cases l
  case t => exact plain (hs.t hf)
  case s => exact plain (hs.s hf)
  case x => exact plain (hs.x hf)
  case Q => exact plain (hs.Q hf)
  case ri => exact plain (hs.ri hf)
  case chi => exact plain (hs.chi hf)
  case ch1 => exact plain (hs.ch1 hf)
  case sg => exact (mul_le_mul_of_nonneg_right supply_sg hB.sg).trans (hs.sg hf)
  case unit => exact plain (le_of_eq val_float64One.symm)
  case w => exact plain (hs.w hf)
  case beta => exact plain (hs.beta hf)
  case iok =>
    cases mean
    · obtain ⟨kf, kv, k1, k4⟩ := hs.k rfl
      have h := iok_spec M kf (kv ▸ k1)
      show (1 - u) ^ 17 * B.k⁻¹ ≤ (M.div_rn float64One a.k).val
      rw [h.2, kv, one_div]
      have hn : (2 : ℝ) ^ (-1022 : ℤ) ≤ B.k⁻¹ := by
        refine err.tiny_le ?_
        rw [inv_eq_one_div]
        exact one_div_le_one_div_of_le (by linarith) (k4.trans (le_trans (by norm_num : (4000 : ℝ) ≤ 10 ^ 4)
          (pow_le_pow_right₀ (by norm_num) (by norm_num))))
      refine le_trans ?_ (rn_ge_of_normal M hn)
      refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 hB.k)
      exact (pow_le_pow_of_le_one h0 h1 (show 1 ≤ 17 by norm_num)).trans_eq (pow_one _)
    · show (1 - u) ^ 17 * (0 : ℝ) ≤ float64Zero.val
      rw [mul_zero, val_float64Zero]
  case k =>
    cases mean
    · obtain ⟨-, kv, -, -⟩ := hs.k rfl
      exact plain (le_of_eq kv.symm)
    · exact plain (le_of_eq val_float64Zero.symm)
  case two => exact plain (le_of_eq val_float64Two.symm)
  case four => exact plain (le_of_eq h4.2.symm)
  case eight => exact plain (le_of_eq h8.2.symm)
  case eps0 => exact plain (le_of_eq he.2.symm)
  case gamma => exact plain (hs.gamma hf)
  case epsgam =>
    have hf' : (M.add_rn (if mean then float64One else float64Two) a.gamma).IsFin := hf
    have hargs := add_rn_isFin_args M hf'
    show (1 - u) ^ 1 * ((if mean then 1 else 2) + B.gamma)
      ≤ (M.add_rn (if mean then float64One else float64Two) a.gamma).val
    rw [pow_one, add_rn_val M hf', he.2]
    have hg := hs.gamma hargs.2
    have hg0 := hB.gamma
    have e0 : (0 : ℝ) ≤ (if mean then 1 else 2) := by split_ifs <;> norm_num
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hg) h0) ?_
    have := rn_add_ge M (isFloat64Unbounded_val hargs.1) (isFloat64Unbounded_val hargs.2)
      (by rw [he.2]; exact add_nonneg e0 (hg0.trans hg))
    rwa [he.2] at this
  case jet i j f => exact plain (hJs i j f hf)

lemma hundred (mean : Bool) (o : Entry) : 1 - 100 * u ≤ (1 - u) ^ depth (tree mean o) := by
  refine le_trans ?_ (pow_le_pow_of_le_one one_sub_u_nonneg one_sub_u_le_one (depth_tree mean o))
  refine le_trans ?_ (bernoulli_one_sub_u 100)
  push_cast; linarith

lemma field_leaf (mean : Bool) {B : Args ℝ} (Je : Jets ℝ) (hB : B.Nonneg) {z : ExactArgs} (hd : B.Dominates z)
    (Z : Jets ℂ) : ∀ l, isJet l = false → ‖leafExact mean z Z l‖ ≤ leafRef mean B Je l := by
  have real : ∀ x : ℝ, 0 ≤ x → ‖(x : ℂ)‖ ≤ x := fun x hx => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]
  intro l hl
  cases l
  case t => exact hd.t
  case s => exact hd.s
  case x => exact hd.x
  case Q => exact hd.Q
  case ri => exact hd.ri
  case chi => exact hd.chi
  case ch1 => exact hd.ch1
  case sg => exact hd.sg
  case unit => exact le_of_eq Complex.norm_I
  case w =>
    show ‖(z.w : ℂ)‖ ≤ B.w
    rw [Complex.norm_real, Real.norm_eq_abs, hd.w]
  case beta =>
    show ‖(z.beta : ℂ)‖ ≤ B.beta
    rw [hd.beta]; exact real _ hB.beta
  case iok =>
    cases mean
    · show ‖Complex.I / (z.k : ℂ)‖ ≤ B.k⁻¹
      rw [norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, hd.k, one_div]
    · show ‖(0 : ℂ)‖ ≤ (0 : ℝ)
      rw [norm_zero]
  case k =>
    cases mean
    · show ‖(z.k : ℂ)‖ ≤ B.k
      rw [Complex.norm_real, Real.norm_eq_abs, hd.k]
    · show ‖(0 : ℂ)‖ ≤ (0 : ℝ)
      rw [norm_zero]
  case two => show ‖(2 : ℂ)‖ ≤ (2 : ℝ); norm_num
  case four => show ‖(4 : ℂ)‖ ≤ (4 : ℝ); norm_num
  case eight => show ‖(8 : ℂ)‖ ≤ (8 : ℝ); norm_num
  case eps0 =>
    cases mean
    · show ‖(2 : ℂ)‖ ≤ (2 : ℝ); norm_num
    · show ‖(1 : ℂ)‖ ≤ (1 : ℝ); norm_num
  case gamma =>
    show ‖(z.gamma : ℂ)‖ ≤ B.gamma
    rw [hd.gamma]; exact real _ hB.gamma
  case epsgam =>
    have hg := hB.gamma
    cases mean
    · show ‖(2 : ℂ) + (z.gamma : ℂ)‖ ≤ 2 + B.gamma
      rw [hd.gamma]
      refine (norm_add_le _ _).trans (add_le_add (by norm_num) (real _ hg))
    · show ‖(1 : ℂ) + (z.gamma : ℂ)‖ ≤ 1 + B.gamma
      rw [hd.gamma]
      refine (norm_add_le _ _).trans (add_le_add (by norm_num) (real _ hg))
  case jet => simp [isJet] at hl

/-- `HoldErrors.form` gives what `_majorants` needs of it. -/
noncomputable def upper (M : ArithModel) : Upper M where
  run mean a J o := rounded M (leafEnv M mean a J) (tree mean o)
  quiet mean a J o := Quiet M (leafEnv M mean a J) (tree mean o)
  FU mean B Je o := dom (leafRef mean B Je) (tree mean o)
  exact mean z Z o := holds.enclosures.HoldErrors.form.exact (leafExact mean z Z) (tree mean o)
  run_nonneg mean a J ha hk hJ o := rounded_nni M _ (leaf_nni M mean a J ha hk hJ) _
  FU_nonneg mean B Je hB hJ o := dom_nonneg (leafRef_nonneg mean hB hJ) _
  FU_mono mean B B' Je Je' hB hle hJ hJJ o := by
    refine dom_mono (leafRef_nonneg mean hB hJ) (fun l => ?_) _
    have hg := hle.gamma
    cases l <;> cases mean <;>
      first
      | exact hle.t | exact hle.s | exact hle.x | exact hle.Q | exact hle.ri | exact hle.chi
      | exact hle.ch1 | exact hle.sg | exact hle.w | exact hle.beta | exact hg | exact hJJ _ _ _
      | exact le_of_eq hle.k | exact le_of_eq (congrArg Inv.inv hle.k) | exact add_le_add le_rfl hg
      | exact le_rfl
  FU_smul mean B Je c o := FU_scale mean B Je c o
  run_ge mean a J B Je ρ hB hJ hρ _ ha hJn hs hJs o q hf := by
    have hk : mean = false → a.k.IsFin ∧ 1 ≤ a.k.val := fun h =>
      ⟨(hs.k h).1, (hs.k h).2.1 ▸ (hs.k h).2.2.1⟩
    have hJρ : ∀ i j f, 0 ≤ ρ * Je i j f := fun i j f => mul_nonneg hρ (hJ i j f)
    have h := (rounded_bound M (leafEnv M mean a J) (leafRef mean B (fun i j f => ρ * Je i j f))
      (leafRef_nonneg mean hB hJρ)
      (fun l => ⟨leaf_nni M mean a J ha hk hJn l, leaf_supplied M mean a J B _ hB hs hJs l⟩) (tree mean o)).2 q hf
    rw [FU_scale] at h
    exact (mul_le_mul_of_nonneg_right (hundred mean o)
      (mul_nonneg hρ (dom_nonneg (leafRef_nonneg mean hB hJ) _))).trans h
  field mean H B Je z Z hB _ hd hZ o := by
    have hJ : ∀ i j f, 0 ≤ Je i j f := fun i j f => (Real.sqrt_nonneg _).trans (hZ i j f)
    obtain ⟨-, c2, -, -, c5⟩ := cnt_tree mean o
    exact (norm_bound (leafRef mean B Je) (fun h => leafExact mean (z h) (Z h)) (leafRef_nonneg mean hB hJ)
      (fun h l hl => field_leaf mean Je hB (hd h) (Z h) l hl) hZ (tree mean o) c5).2 c2

/-! ## The hypotheses of `run_ge` can hold, with quiet and finite results -/

/-- The value of a formula on natural numbers. -/
def natVal (n : Leaf → ℕ) : Expr → ℕ
  | .v l => n l
  | .add a b => natVal n a + natVal n b
  | .mul a b => natVal n a * natVal n b
  | .sgn a => natVal n a

/-- All partial results are at most 100. -/
def allSmall (n : Leaf → ℕ) : Expr → Bool
  | .v l => decide (n l ≤ 100)
  | .add a b => allSmall n a && allSmall n b && decide (natVal n a + natVal n b ≤ 100)
  | .mul a b => allSmall n a && allSmall n b && decide (natVal n a * natVal n b ≤ 100)
  | .sgn a => allSmall n a

lemma nat_run (M : ArithModel) (env : Leaf → Float64Val) (n : Leaf → ℕ)
    (henv : ∀ l, (env l).IsFin ∧ (env l).val = n l) (e : Expr) (h : allSmall n e = true) :
    Quiet M env e ∧ (rounded M env e).IsFin ∧ (rounded M env e).val = natVal n e ∧ natVal n e ≤ 100 := by
  have exact_nat : ∀ k : ℕ, k ≤ 100 → M.rn k = k ∧ |M.rn (k : ℝ)| ≤ omegaMax := fun k hk => by
    have h1 : M.rn k = k := rn_of_isFloat64 M (isFloat64_natCast (le_trans hk (by norm_num)))
    refine ⟨h1, ?_⟩
    rw [h1, abs_of_nonneg (Nat.cast_nonneg k)]
    refine le_trans (show (k : ℝ) ≤ 100 by exact_mod_cast hk) (le_trans ?_ (two_zpow_le_omegaMax (e := 10)
      (by norm_num)))
    norm_num
  induction e with
  | v l => exact ⟨trivial, (henv l).1, (henv l).2, of_decide_eq_true h⟩
  | add a b iha ihb =>
    simp only [allSmall, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨ha, hb⟩, hs⟩ := h
    have va := iha ha
    have vb := ihb hb
    have hv : (rounded M env a).val + (rounded M env b).val = ((natVal n a + natVal n b : ℕ) : ℝ) := by
      rw [va.2.2.1, vb.2.2.1, Nat.cast_add]
    have hf : (M.add_rn (rounded M env a) (rounded M env b)).IsFin :=
      (add_rn_isFin_iff M).2 ⟨va.2.1, vb.2.1, by rw [hv]; exact (exact_nat _ hs).2⟩
    refine ⟨⟨va.1, vb.1⟩, hf, ?_, hs⟩
    rw [rounded, add_rn_val M hf, hv]
    exact (exact_nat _ hs).1
  | mul a b iha ihb =>
    simp only [allSmall, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨ha, hb⟩, hs⟩ := h
    have va := iha ha
    have vb := ihb hb
    have hv : (rounded M env a).val * (rounded M env b).val = ((natVal n a * natVal n b : ℕ) : ℝ) := by
      rw [va.2.2.1, vb.2.2.1, Nat.cast_mul]
    have hf : (M.mul_rn (rounded M env a) (rounded M env b)).IsFin :=
      (mul_rn_isFin_iff M).2 ⟨va.2.1, vb.2.1, by rw [hv]; exact (exact_nat _ hs).2⟩
    have hval : (M.mul_rn (rounded M env a) (rounded M env b)).val = ((natVal n a * natVal n b : ℕ) : ℝ) := by
      rw [mul_rn_val M hf, hv]
      exact (exact_nat _ hs).1
    refine ⟨⟨va.1, vb.1, ?_⟩, hf, hval, hs⟩
    rw [Monitor.small_eq_false, hv, hval]
    intro _ hsmall
    rcases Nat.eq_zero_or_pos (natVal n a * natVal n b) with h0 | h0
    · rw [h0, Nat.cast_zero]
    · exfalso
      have h1 : (1 : ℝ) ≤ ((natVal n a * natVal n b : ℕ) : ℝ) := by exact_mod_cast h0
      rw [abs_of_nonneg (Nat.cast_nonneg _)] at hsmall
      have h2 : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 :=
        (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-1000 : ℤ) ≤ 0)).trans_eq (zpow_zero 2)
      linarith
  | sgn a ih => exact ih h

/-- The leaves for all arguments 0, mean family. -/
def zeroNat : Leaf → ℕ
  | .unit => 1
  | .two => 2
  | .four => 4
  | .eight => 8
  | .eps0 => 1
  | .epsgam => 1
  | _ => 0

lemma zero_small : ∀ o : Fin 3 ⊕ Fin 3 × Fin 3, allSmall zeroNat (tree true o) = true := by
  decide +kernel

example (M : ArithModel) : ∃ (a : Args Float64Val) (J : Jets Float64Val) (B : Args ℝ) (Je : Jets ℝ),
    B.Nonneg ∧ (∀ i j f, 0 ≤ Je i j f) ∧ a.NonNegOrInf ∧ (∀ i j f, KitFloat.NonNegOrInf (J i j f)) ∧
    a.Supplies true B ∧ (∀ i j f, (J i j f).IsFin → 1 * Je i j f ≤ (J i j f).val) ∧
    ∀ o, (upper M).quiet true a J o ∧ ((upper M).run true a J o).IsFin := by
  have z := nonNegOrInf_zero
  have zb : ∀ x : Float64Val, x = float64Zero → x.IsFin → (0 : ℝ) ≤ x.val := fun x h _ => by
    rw [h, val_float64Zero]
  refine ⟨⟨float64Zero, float64Zero, float64Zero, float64Zero, float64Zero, float64Zero, float64Zero, float64Zero,
    float64Zero, float64Zero, float64Zero, float64Zero⟩, fun _ _ _ => float64Zero,
    ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, fun _ _ _ => 0,
    ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩,
    fun _ _ _ => le_rfl, ⟨z, z, z, z, z, z, z, z, z, z, z, z⟩, fun _ _ _ => z,
    ⟨zb _ rfl, zb _ rfl, zb _ rfl, zb _ rfl, zb _ rfl, zb _ rfl, zb _ rfl,
      fun _ => by simp [val_float64Zero],
      zb _ rfl, fun h => by simp at h, zb _ rfl, zb _ rfl⟩,
    fun _ _ _ _ => by simp [val_float64Zero], fun o => ?_⟩
  have key := nat_run M (leafEnv M true ⟨float64Zero, float64Zero, float64Zero, float64Zero, float64Zero,
    float64Zero, float64Zero, float64Zero, float64Zero, float64Zero, float64Zero, float64Zero⟩
    (fun _ _ _ => float64Zero)) zeroNat (fun l => ?_) (tree true o) (zero_small o)
  · exact ⟨key.1, key.2.1⟩
  have h0 : float64Zero.IsFin ∧ float64Zero.val = ((0 : ℕ) : ℝ) :=
    ⟨isFin_float64Zero, by rw [val_float64Zero, Nat.cast_zero]⟩
  have h1 : float64One.IsFin ∧ float64One.val = ((1 : ℕ) : ℝ) :=
    ⟨isFin_float64One, by rw [val_float64One, Nat.cast_one]⟩
  cases l
  case unit => exact h1
  case eps0 => exact h1
  case two => exact ⟨isFin_float64Two, by show float64Two.val = ((2 : ℕ) : ℝ); rw [val_float64Two]; norm_num⟩
  case four => exact lit4 M
  case eight => exact lit8 M
  case epsgam =>
    have hv : float64One.val + float64Zero.val = 1 := by rw [val_float64One, val_float64Zero, add_zero]
    have hf : (M.add_rn float64One float64Zero).IsFin :=
      (add_rn_isFin_iff M).2 ⟨isFin_float64One, isFin_float64Zero, by
        rw [hv, rn_one, abs_one]; exact le_trans (by norm_num) (two_zpow_le_omegaMax (e := 0) (by norm_num))⟩
    refine ⟨hf, ?_⟩
    show (M.add_rn float64One float64Zero).val = ((1 : ℕ) : ℝ)
    rw [add_rn_val M hf, hv, rn_one, Nat.cast_one]
  all_goals exact h0

end holds.enclosures.HoldErrors.form

#print axioms holds.enclosures.HoldErrors.form.upper
