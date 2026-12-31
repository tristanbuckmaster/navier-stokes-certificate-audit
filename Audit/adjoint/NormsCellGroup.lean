import Audit.adjoint.NormsCellMath
import Audit.adjoint.norms_round

/-!
# `l3_bound` of `adjoint/norms.py`: the library steps and the rounding of one group

Page: `norms.md`, `l3_bound`. Here: the two library operations that `l3_bound` uses and that
`Common/Assumptions.lean` does not list (the mean over one axis, a power with a real exponent), the lower bounds for
single rounded steps, and the estimate for one group of modes from the computed sizes `h` to the root.

**Mean** (`torch_mean`): the sum in an unknown order, then one product with the rounded `1/N`, or one quotient by
`N` (`Assumptions.md`, section 5). **Power** (`torch_power`): `Assumptions.md`, section 8, L5 (other powers at most
`5.1 u`); here `6 u`, and `2^-1000` for a small result, on the lower side only, and only for a finite exponent above 0.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace adjoint.norms.NC

/-- `x.mean(0)` of a real array on the card. -/
def torch_mean (M : ArithModel) {N : ℕ} (x : Fin N → Float64Val) : Prog Float64Val := do
  let s ← Assume.torch.sum M x
  Prog.any fun r => r = M.mul_rn s (lit M (1 / N)) ∨ r = M.div_rn s (lit M N)

/-- `x ** y` of a real array on the card, for a number `y` of Python. Nothing is assumed unless `y` is finite and
above 0 (the program takes `y = 1/3`). -/
def torch_power (x y : Float64Val) : Prog Float64Val := Prog.any fun r => y.IsFin → 0 < y.val →
  (NonNegOrInf x → NonNegOrInf r) ∧
    (r.IsFin → x.IsFin ∧ (0 ≤ x.val → (1 - 6 * u) * x.val ^ y.val - (2 : ℝ) ^ (-1000 : ℤ) ≤ r.val))

theorem torch_mean.exists_result (M : ArithModel) {N : ℕ} (x : Fin N → Float64Val) :
    ∃ r, r ∈ torch_mean M x := by
  unfold torch_mean
  exact Prog.exists_bind (Assume.torch.exists_sum M x) fun s _ => ⟨_, Or.inl rfl⟩

theorem torch_power.exists_result (x y : Float64Val) : ∃ r, r ∈ torch_power x y :=
  ⟨.posInf, fun _ _ => ⟨fun _ => by simp [NonNegOrInf, Float64Val.IsFin], fun c => c.elim⟩⟩

lemma e259 : (10 : ℝ) ^ 259 = 10 ^ 129 * 10 ^ 130 := pow_add 10 129 130
lemma e263 : (10 : ℝ) ^ 263 = 10 ^ 131 * 10 ^ 132 := pow_add 10 131 132
lemma e278 : (10 : ℝ) ^ 278 = 10 ^ 139 * 10 ^ 139 := pow_add 10 139 139
lemma e300 : (10 : ℝ) ^ 300 = 10 ^ 150 * 10 ^ 150 := pow_add 10 150 150
lemma e301 : (10 : ℝ) ^ 301 = 10 ^ 150 * 10 ^ 151 := pow_add 10 150 151
lemma e302 : (10 : ℝ) ^ 302 = 10 ^ 151 * 10 ^ 151 := pow_add 10 151 151
lemma e323 : (10 : ℝ) ^ 323 = 10 ^ 161 * 10 ^ 162 := pow_add 10 161 162
lemma e500 : (10 : ℝ) ^ 500 = 10 ^ 250 * 10 ^ 250 := pow_add 10 250 250

/-- `norm_num` does not evaluate a power with an exponent above 256; split it first. -/
scoped macro "bnum" : tactic =>
  `(tactic| ((try simp only [e259, e263, e278, e300, e301, e302, e323, e500]) <;> norm_num))

lemma u_val : u = 1 / 9007199254740992 := by rw [u_eq]; norm_num

lemma eta_small : etaMin ≤ 1 / 10 ^ 323 := by
  rw [etaMin_eq, show (-1074 : ℤ) = -((1074 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, one_div]
  refine inv_anti₀ (pow_pos (by norm_num) _) ?_
  calc (10 : ℝ) ^ 323 = (10 ^ 59) ^ 5 * 10 ^ 28 := by rw [← pow_mul, ← pow_add]
    _ ≤ (2 ^ 196) ^ 5 * 2 ^ 94 :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) (by norm_num) _) (by norm_num) (by positivity) (by positivity)
    _ = 2 ^ 1074 := by rw [← pow_mul, ← pow_add]

/-! ## Single steps, from below -/

/-- A product with itself is never below 0. -/
lemma sq_nni (M : ArithModel) (x : Float64Val) : NonNegOrInf (M.mul_rn x x) := by
  refine ⟨?_, fun f => ?_⟩
  · rw [M.mul_rn_eq]
    rcases x with ⟨v, hv⟩ | _ | _ | _
    · change roundRNVal M.rn M.rn_mem (v * v) ≠ .negInf
      unfold roundRNVal
      split_ifs with a b
      · simp
      · simp
      · exfalso
        have h0 : v * v = 0 := le_antisymm (le_of_not_gt b) (mul_self_nonneg v)
        rw [h0, rn_zero, abs_zero] at a
        exact a omegaMax_nonneg
    all_goals simp [ieeeMul]
  · rw [mul_rn_val M f]
    exact rn_nonneg M (mul_self_nonneg _)

lemma sqrt_nni (M : ArithModel) {x : Float64Val} (hx : NonNegOrInf x) : NonNegOrInf (M.sqrt_rn x) := by
  refine ⟨?_, fun f => ?_⟩
  · rw [M.sqrt_rn_eq]
    rcases x with ⟨v, hv⟩ | _ | _ | _
    · change (if 0 ≤ v then roundRNVal M.rn M.rn_mem (Real.sqrt v) else .nan) ≠ .negInf
      split_ifs with h
      · unfold roundRNVal
        split_ifs with a b
        · simp
        · simp
        · exfalso
          have h0 : Real.sqrt v = 0 := le_antisymm (le_of_not_gt b) (Real.sqrt_nonneg _)
          rw [h0, rn_zero, abs_zero] at a
          exact a omegaMax_nonneg
      · simp
    all_goals simp
  · rw [sqrt_rn_val M f]
    exact rn_nonneg M (Real.sqrt_nonneg _)

lemma add_low (M : ArithModel) {a b : Float64Val} (f : (M.add_rn a b).IsFin) (ha : NonNegOrInf a)
    (hb : NonNegOrInf b) :
    a.IsFin ∧ b.IsFin ∧ 0 ≤ a.val ∧ 0 ≤ b.val ∧ (1 - u) * (a.val + b.val) ≤ (M.add_rn a b).val := by
  obtain ⟨fa, fb⟩ := add_rn_isFin_args M f
  exact ⟨fa, fb, ha.2 fa, hb.2 fb, one_sub_mul_le_add_rn M f (add_nonneg (ha.2 fa) (hb.2 fb))⟩

lemma mul_low (M : ArithModel) {a b : Float64Val} (f : (M.mul_rn a b).IsFin) {x y : ℝ} (x0 : 0 ≤ x)
    (y0 : 0 ≤ y) (ha : x ≤ a.val) (hb : y ≤ b.val) : (1 - u) * (x * y) - etaMin / 2 ≤ (M.mul_rn a b).val :=
  (fin_mul_low M f x0 y0 ha hb).1

/-- The root of a stored number is 0 or in the normal range. -/
lemma sqrt_low (M : ArithModel) {x : Float64Val} (f : (M.sqrt_rn x).IsFin) :
    x.IsFin ∧ 0 ≤ x.val ∧ (1 - u) * Real.sqrt x.val ≤ (M.sqrt_rn x).val := by
  obtain ⟨fx, x0⟩ := sqrt_rn_isFin_args M f
  refine ⟨fx, x0, ?_⟩
  rw [sqrt_rn_val M f]
  rcases x0.eq_or_lt with h | h
  · rw [← h, Real.sqrt_zero, rn_zero, mul_zero]
  have low := pos_float fx h
  refine rn_ge_of_normal M ?_
  refine Real.le_sqrt_of_sq_le (le_trans ?_ low)
  rw [← zpow_natCast, ← zpow_mul]
  exact zpow_le_zpow_right₀ one_le_two (by bnum)

lemma mean_low (M : ArithModel) {N : ℕ} (N0 : 0 < N) (N401 : N ≤ 401) {x : Fin N → Float64Val} {r : Float64Val}
    (h : r ∈ torch_mean M x) (hx : ∀ i, NonNegOrInf (x i)) :
    NonNegOrInf r ∧ (r.IsFin → (∀ i, (x i).IsFin) ∧
      (1 - 1 / 10 ^ 13) * ((∑ i, (x i).val) / N) - etaMin ≤ r.val) := by
  unfold torch_mean at h
  obtain ⟨s, hs, h⟩ := Prog.mem_bind.1 h
  have S := Assume.torch.sum_lower M hs hx
  have NR : (0 : ℝ) < N := Nat.cast_pos.2 N0
  have N1 : (1 : ℝ) ≤ N := by exact_mod_cast N0
  have N4 : (N : ℝ) ≤ 401 := by exact_mod_cast N401
  have big : ∀ c : ℝ, 0 ≤ c → c ≤ 401 → c ≤ (2 : ℝ) ^ (400 : ℤ) := fun c _ c1 => by
    have := zpow_le_zpow_right₀ (show (1 : ℝ) ≤ 2 by bnum) (show (9 : ℤ) ≤ 400 by bnum)
    exact c1.trans (le_trans (by bnum) this)
  have inv0 : (0 : ℝ) ≤ 1 / N := by positivity
  have inv1 : (1 : ℝ) / N ≤ 1 := by rw [div_le_one NR]; exact N1
  obtain ⟨cf, cv⟩ := lit_small M inv0 (big _ inv0 (inv1.trans (by bnum)))
  have en := lit_nat M (n := N) (by omega)
  have clow : (1 - u) * (1 / N) ≤ M.rn (1 / N) := by
    refine rn_ge_of_normal M (le_trans ?_ (one_div_le_one_div_of_le NR N4))
    exact le_trans (zpow_le_zpow_right₀ one_le_two (show (-1022 : ℤ) ≤ -10 by bnum)) (by bnum)
  have u1 := one_sub_u_nonneg
  have c0 : 0 ≤ M.rn (1 / N) := rn_nonneg M inv0
  have k : (1 : ℝ) - 1 / 10 ^ 13 ≤ (1 - u) ^ (N - 1) * (1 - u) * (1 - u) := by
    rw [← pow_succ, ← pow_succ]
    refine le_trans ?_ (bernoulli_one_sub_u _)
    have : ((N - 1 + 1 + 1 : ℕ) : ℝ) ≤ 402 := by exact_mod_cast (show N - 1 + 1 + 1 ≤ 402 by omega)
    have := mul_le_mul_of_nonneg_right this u_nonneg
    have e : (402 : ℝ) * u ≤ 1 / 10 ^ 13 := by rw [u_eq]; bnum
    linarith
  have main : NonNegOrInf r ∧ (r.IsFin → s.IsFin ∧
      (1 - u) * (s.val * ((1 - u) * (1 / N))) - etaMin / 2 ≤ r.val) := by
    rcases h with h | h
    · subst h
      refine ⟨nonNegOrInf_mul_rn M S.1 (nonNegOrInf_of_fin cf (cv ▸ c0)), fun f => ?_⟩
      have fs := (mul_rn_isFin_args M f).1
      refine ⟨fs, mul_low M f (S.1.2 fs) (mul_nonneg u1 inv0) le_rfl (cv ▸ clow)⟩
    · subst h
      refine ⟨nonNegOrInf_div M S.1 en.1 (by rw [en.2]; exact NR), fun f => ?_⟩
      have fs := div_rn_isFin_left M f
      refine ⟨fs, ?_⟩
      have s0 := S.1.2 fs
      rw [div_rn_val M fs en.1 f, en.2]
      have q0 : 0 ≤ s.val / N := div_nonneg s0 NR.le
      have a := rn_ge M q0
      have e : s.val * ((1 - u) * (1 / N)) = (1 - u) * (s.val / N) := by ring
      rw [e]
      have b : (1 - u) * ((1 - u) * (s.val / N)) ≤ (1 - u) * (s.val / N) :=
        mul_le_of_le_one_left (mul_nonneg u1 q0) one_sub_u_le_one
      linarith
  refine ⟨main.1, fun f => ?_⟩
  obtain ⟨fs, low⟩ := main.2 f
  obtain ⟨fx, sl⟩ := S.2 fs
  refine ⟨fx, ?_⟩
  have X0 : 0 ≤ ∑ i, (x i).val := Finset.sum_nonneg fun i _ => (hx i).2 (fx i)
  have m := mul_le_mul_of_nonneg_right sl (show 0 ≤ (1 - u) * ((1 - u) * (1 / N)) from
    mul_nonneg u1 (mul_nonneg u1 inv0))
  have m' := mul_le_mul_of_nonneg_right k (div_nonneg X0 NR.le)
  have e : (1 - u) ^ (N - 1) * (∑ i, (x i).val) * ((1 - u) * ((1 - u) * (1 / N))) =
      (1 - u) * ((1 - u) ^ (N - 1) * (∑ i, (x i).val) * ((1 - u) * (1 / N))) := by ring
  have e' : (1 - u) ^ (N - 1) * (1 - u) * (1 - u) * ((∑ i, (x i).val) / N) =
      (1 - u) ^ (N - 1) * (∑ i, (x i).val) * ((1 - u) * ((1 - u) * (1 / N))) := by ring
  have mono : (1 - u) * ((1 - u) ^ (N - 1) * (∑ i, (x i).val) * ((1 - u) * (1 / N))) ≤
      (1 - u) * (s.val * ((1 - u) * (1 / N))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right sl (mul_nonneg u1 inv0)) u1
  have e0 := etaMin_nonneg
  linarith

/-! ## One group of modes -/

/-- The sum over at most `10^4` terms. -/
lemma long_sum (M : ArithModel) {n : ℕ} (hn : n ≤ 10000) {x : Fin n → Float64Val} {r : Float64Val}
    (h : r ∈ Assume.torch.sum M x) (hx : ∀ i, NonNegOrInf (x i)) (f : r.IsFin) :
    (∀ i, (x i).IsFin ∧ 0 ≤ (x i).val) ∧ (∑ i, (x i).val) ≤ (1 + 1 / 10 ^ 11) * r.val ∧
      ∀ i, (x i).val ≤ (1 + 1 / 10 ^ 11) * r.val := by
  obtain ⟨fx, low⟩ := (Assume.torch.sum_lower M h hx).2 f
  have nn : ∀ i, 0 ≤ (x i).val := fun i => (hx i).2 (fx i)
  have X0 : 0 ≤ ∑ i, (x i).val := Finset.sum_nonneg fun i _ => nn i
  have k : (1 : ℝ) - 2 / 10 ^ 12 ≤ (1 - u) ^ (n - 1) := by
    refine le_trans ?_ (bernoulli_one_sub_u _)
    have : ((n - 1 : ℕ) : ℝ) ≤ 10000 := by exact_mod_cast (show n - 1 ≤ 10000 by omega)
    have := mul_le_mul_of_nonneg_right this u_nonneg
    have e : (10000 : ℝ) * u ≤ 2 / 10 ^ 12 := by rw [u_eq]; bnum
    linarith
  have a := (mul_le_mul_of_nonneg_right k X0).trans low
  have all : (∑ i, (x i).val) ≤ (1 + 1 / 10 ^ 11) * r.val := by
    have r0 : 0 ≤ r.val := le_trans (mul_nonneg (by bnum) X0) a
    have b := mul_le_mul_of_nonneg_left a (show (0 : ℝ) ≤ 1 + 1 / 10 ^ 11 by bnum)
    have c : ∑ i, (x i).val ≤ (1 + 1 / 10 ^ 11) * ((1 - 2 / 10 ^ 12) * ∑ i, (x i).val) := by
      rw [← mul_assoc]
      exact le_mul_of_one_le_left X0 (by bnum)
    exact c.trans b
  exact ⟨fun i => ⟨fx i, nn i⟩, all, fun i =>
    (Finset.single_le_sum (fun j _ => nn j) (Finset.mem_univ i)).trans all⟩

/-- What the size `G` gives on its second power through the stored square `F`. -/
lemma second_power {G h F : ℝ} (G0 : 0 ≤ G) (h0 : 0 ≤ h) (hG : G ≤ (1 + 2 * u) * h + 2 / 10 ^ 150)
    (hF : (1 - u) * (h * h) - etaMin / 2 ≤ F) : G ^ 2 ≤ (1 + 1 / 10 ^ 14) * F + 1 / 10 ^ 278 := by
  have hu := u_val
  have e := eta_small
  have e0 := etaMin_nonneg
  have a : G ^ 2 ≤ (1 + 1 / 10 ^ 20) * ((1 + 2 * u) * h) ^ 2 + (1 + 10 ^ 20) * (2 / 10 ^ 150) ^ 2 := by
    refine (pow_le_pow_left₀ G0 hG 2).trans ?_
    nlinarith [sq_nonneg ((1 / 10 ^ 10) * ((1 + 2 * u) * h) - 10 ^ 10 * (2 / 10 ^ 150 : ℝ))]
  have b : h * h ≤ (1 + 2 * u) * (F + etaMin / 2) := by
    have c : (1 : ℝ) ≤ (1 + 2 * u) * (1 - u) := by rw [hu]; bnum
    have d := mul_le_mul_of_nonneg_right c (mul_nonneg h0 h0)
    have g := mul_le_mul_of_nonneg_left (show (1 - u) * (h * h) ≤ F + etaMin / 2 by linarith)
      (show 0 ≤ 1 + 2 * u by rw [hu]; bnum)
    linarith
  have F0 : 0 ≤ F + etaMin / 2 := le_trans (mul_nonneg one_sub_u_nonneg (mul_nonneg h0 h0)) (by linarith)
  have k : (1 + 1 / 10 ^ 20) * (1 + 2 * u) ^ 2 * (1 + 2 * u) ≤ 1 + 1 / 10 ^ 14 := by rw [hu]; bnum
  have c : (1 + 1 / 10 ^ 20) * ((1 + 2 * u) * h) ^ 2 ≤ (1 + 1 / 10 ^ 14) * (F + etaMin / 2) := by
    have d := mul_le_mul_of_nonneg_left b (show 0 ≤ (1 + 1 / 10 ^ 20) * (1 + 2 * u) ^ 2 by positivity)
    have g := mul_le_mul_of_nonneg_right k F0
    calc (1 + 1 / 10 ^ 20) * ((1 + 2 * u) * h) ^ 2 = (1 + 1 / 10 ^ 20) * (1 + 2 * u) ^ 2 * (h * h) := by ring
      _ ≤ (1 + 1 / 10 ^ 20) * (1 + 2 * u) ^ 2 * ((1 + 2 * u) * (F + etaMin / 2)) := d
      _ = (1 + 1 / 10 ^ 20) * (1 + 2 * u) ^ 2 * (1 + 2 * u) * (F + etaMin / 2) := by ring
      _ ≤ _ := g
  have small : (1 + 1 / 10 ^ 14) * (etaMin / 2) + (1 + 10 ^ 20) * (2 / 10 ^ 150) ^ 2 ≤ (1 / 10 ^ 278 : ℝ) := by
    have s : (1 + 1 / 10 ^ 14) * (etaMin / 2) ≤ (1 : ℝ) / 10 ^ 323 := by
      have : (1 + 1 / 10 ^ 14 : ℝ) * (etaMin / 2) ≤ 2 * (etaMin / 2) :=
        mul_le_mul_of_nonneg_right (by bnum) (by linarith)
      linarith
    refine (add_le_add s le_rfl).trans ?_
    bnum
  linarith

lemma fourth_power {G F B : ℝ} (hF : G ^ 2 ≤ (1 + 1 / 10 ^ 14) * F + 1 / 10 ^ 278) (F0 : 0 ≤ F)
    (hB : (1 - u) * (F * F) - etaMin / 2 ≤ B) : G ^ 4 ≤ (1 + 4 / 10 ^ 14) * B + etaMin := by
  have hu := u_val
  have e0 := etaMin_nonneg
  have a : G ^ 4 ≤ (1 + 1 / 10 ^ 20) * ((1 + 1 / 10 ^ 14) * F) ^ 2 + (1 + 10 ^ 20) * (1 / 10 ^ 278) ^ 2 := by
    have h := pow_le_pow_left₀ (sq_nonneg G) hF 2
    rw [← pow_mul] at h
    refine h.trans ?_
    nlinarith [sq_nonneg ((1 / 10 ^ 10) * ((1 + 1 / 10 ^ 14) * F) - 10 ^ 10 * (1 / 10 ^ 278 : ℝ))]
  have b : F * F ≤ (1 + 2 * u) * (B + etaMin / 2) := by
    have c : (1 : ℝ) ≤ (1 + 2 * u) * (1 - u) := by rw [hu]; bnum
    have d := mul_le_mul_of_nonneg_right c (mul_nonneg F0 F0)
    have g := mul_le_mul_of_nonneg_left (show (1 - u) * (F * F) ≤ B + etaMin / 2 by linarith)
      (show 0 ≤ 1 + 2 * u by rw [hu]; bnum)
    linarith
  have B0 : 0 ≤ B + etaMin / 2 := le_trans (mul_nonneg one_sub_u_nonneg (mul_nonneg F0 F0)) (by linarith)
  have k : (1 + 1 / 10 ^ 20) * (1 + 1 / 10 ^ 14) ^ 2 * (1 + 2 * u) ≤ 1 + 4 / 10 ^ 14 := by rw [hu]; bnum
  have c : (1 + 1 / 10 ^ 20) * ((1 + 1 / 10 ^ 14) * F) ^ 2 ≤ (1 + 4 / 10 ^ 14) * (B + etaMin / 2) := by
    have d := mul_le_mul_of_nonneg_left b (show (0 : ℝ) ≤ (1 + 1 / 10 ^ 20) * (1 + 1 / 10 ^ 14) ^ 2 by positivity)
    have g := mul_le_mul_of_nonneg_right k B0
    calc (1 + 1 / 10 ^ 20) * ((1 + 1 / 10 ^ 14) * F) ^ 2 =
          (1 + 1 / 10 ^ 20) * (1 + 1 / 10 ^ 14) ^ 2 * (F * F) := by ring
      _ ≤ (1 + 1 / 10 ^ 20) * (1 + 1 / 10 ^ 14) ^ 2 * ((1 + 2 * u) * (B + etaMin / 2)) := d
      _ = (1 + 1 / 10 ^ 20) * (1 + 1 / 10 ^ 14) ^ 2 * (1 + 2 * u) * (B + etaMin / 2) := by ring
      _ ≤ _ := g
  have small : (1 + 10 ^ 20) * (1 / 10 ^ 278) ^ 2 ≤ (1 : ℝ) / 10 ^ 500 := by bnum
  have tiny : (1 : ℝ) / 10 ^ 500 ≤ etaMin / 4 := by
    have e : etaMin / 4 = 1 / 2 ^ 1076 := by
      rw [etaMin_eq, show (-1074 : ℤ) = -((1074 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast,
        show (1076 : ℕ) = 1074 + 2 from rfl, pow_add]
      ring
    rw [e]
    refine one_div_le_one_div_of_le (pow_pos two_pos _) ?_
    calc (2 : ℝ) ^ 1076 ≤ 2 ^ 1080 := pow_le_pow_right₀ one_le_two (by bnum)
      _ = (2 ^ 10) ^ 108 := by rw [← pow_mul]
      _ ≤ (10 ^ 4) ^ 108 := pow_le_pow_left₀ (by positivity) (by bnum) _
      _ ≤ 10 ^ 500 := by rw [← pow_mul]; exact pow_le_pow_right₀ (by bnum) (by bnum)
  have s : (1 + 4 / 10 ^ 14) * (etaMin / 2) ≤ etaMin * (3 / 4) := by
    have : (1 + 4 / 10 ^ 14 : ℝ) * (etaMin / 2) ≤ (3 / 2) * (etaMin / 2) :=
      mul_le_mul_of_nonneg_right (by bnum) (by linarith)
    linarith
  linarith

end adjoint.norms.NC
