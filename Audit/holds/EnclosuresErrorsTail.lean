import Audit.holds.EnclosuresErrorsDefs

/-!
# `holds/enclosures.py`: the field `tail` over all its additions (lines 594 and 752)

Page: `enclosures.md`, `_quadrature`, "Changed fields" and "What `holds/merge.py` needs of them": `tail` is at least
`(1 - 10^-3) * T`, and with 0 events it is 0 or at least `2^-1000`.

`tail.Contract` speaks of one call of line 752 and takes the old value of `tail` as exact. Its factor `1 - 10^-3`
cannot be used twice, so it does not give the line of the page for more than one cell. And line 594 (a cell inside
`R_3`) adds to `tail` too. Here: each kind of step keeps the factor `1 - u` once for each addition
(`tail.chain_contract`, `stored_tail.contract`), and `tail.chain` puts any number of steps together.
-/

open NSOrbit NSOrbit.KitFloat Common Assume
open NSOrbit.OutsideFactsV2 (SumTree)
open NSOrbit.OutsideFactsV3 (IsSumTreeResult)

namespace holds.enclosures

/-- A finite number is 0 or at least `2^-1000`. -/
def ZeroOrBig (x : Float64Val) : Prop := x.IsFin → x.val = 0 ∨ (2 : ℝ) ^ (-1000 : ℤ) ≤ x.val

namespace err

private lemma add_zb (M : ArithModel) {a b : Float64Val} (na : NonNegOrInf a) (nb : NonNegOrInf b)
    (za : ZeroOrBig a) (zb : ZeroOrBig b) : ZeroOrBig (M.add_rn a b) := by
  intro hf
  have args := add_rn_isFin_args M hf
  have a0 := na.2 args.1
  have b0 := nb.2 args.2
  have big : IsFloat64Unbounded ((2 : ℝ) ^ (-1000 : ℤ)) := isFloat64Unbounded_zpow (by norm_num)
  rw [add_rn_val M hf]
  rcases za args.1 with h1 | h1
  · rcases zb args.2 with h2 | h2
    · exact Or.inl (by rw [h1, h2, add_zero, rn_zero])
    · exact Or.inr (le_rn_of_le M big (by linarith))
  · exact Or.inr (le_rn_of_le M big (by linarith))

private lemma tree_zb (M : ArithModel) (T : SumTree) (h : ∀ v ∈ T.leafVals, NonNegOrInf v ∧ ZeroOrBig v) :
    NonNegOrInf (T.evalRN M) ∧ ZeroOrBig (T.evalRN M) := by
  induction T with
  | leaf v => exact h v (by simp [SumTree.leafVals])
  | add t1 t2 ih1 ih2 =>
    have h1 := ih1 fun v hv => h v (by simp [SumTree.leafVals, hv])
    have h2 := ih2 fun v hv => h v (by simp [SumTree.leafVals, hv])
    exact ⟨nonNegOrInf_add_rn M h1.1 h2.1, add_zb M h1.1 h2.1 h1.2 h2.2⟩

private lemma sum_zb (M : ArithModel) {n : ℕ} {x : Fin n → Float64Val} {r : Float64Val} (h : r ∈ torch.sum M x)
    (hx : ∀ i, NonNegOrInf (x i) ∧ ZeroOrBig (x i)) : ZeroOrBig r := by
  rcases h with ⟨T, hp, rfl⟩ | ⟨rfl, rfl⟩
  swap
  · exact fun _ => Or.inl val_float64Zero
  exact (tree_zb M T fun v hv => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (hp.mem_iff.1 hv); exact hx i).2

/-- The end of both kinds of step: a sum of terms that each keep the factor `(1 - u)^3`, added to the old value. -/
private lemma step_end (M : ArithModel) {m : ℕ} {term : Fin m → Float64Val} {sm old : Float64Val}
    (hsm : sm ∈ torch.sum M term) (tn : ∀ k, NonNegOrInf (term k)) (hold : NonNegOrInf old)
    (exact : Fin m → ℝ) (ex0 : ∀ k, (term k).IsFin → 0 ≤ exact k)
    (per : ∀ k, (term k).IsFin → (1 - u) ^ 3 * exact k ≤ (term k).val)
    (tz : ∀ k, ZeroOrBig (term k)) (hf : (M.add_rn old sm).IsFin) :
    old.IsFin ∧ (1 - u) ^ (m + 4) * (old.val + ∑ k, exact k) ≤ (M.add_rn old sm).val ∧
      (ZeroOrBig old → ZeroOrBig (M.add_rn old sm)) := by
  have hu0 := one_sub_u_nonneg
  have hu1 := one_sub_u_le_one
  have sl := torch.sum_lower M hsm tn
  have a := add_rn_isFin_args M hf
  have tf := (sl.2 a.2).1
  have ssum := (sl.2 a.2).2
  have s0 : 0 ≤ sm.val := sl.1.2 a.2
  have o0 : 0 ≤ old.val := hold.2 a.1
  refine ⟨a.1, ?_, fun zo => add_zb M hold sl.1 zo (sum_zb M hsm fun k => ⟨tn k, tz k⟩)⟩
  set E := ∑ k, exact k with hE
  have E0 : 0 ≤ E := Finset.sum_nonneg fun k _ => ex0 k (tf k)
  have sumt : (1 - u) ^ 3 * E ≤ ∑ k, (term k).val := by
    rw [hE, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => per k (tf k)
  have s1 : (1 - u) ^ (m - 1) * ((1 - u) ^ 3 * E) ≤ sm.val :=
    le_trans (mul_le_mul_of_nonneg_left sumt (pow_nonneg hu0 _)) ssum
  have outge : (1 - u) * (old.val + sm.val) ≤ (M.add_rn old sm).val := by
    rw [add_rn_val M hf]
    exact rn_add_ge M (isFloat64Unbounded_val a.1) (isFloat64Unbounded_val a.2) (add_nonneg o0 s0)
  have s2 : (1 - u) ^ (m - 1 + 3) * E ≤ sm.val := by rw [pow_add, mul_assoc]; exact s1
  have o2 : (1 - u) ^ (m - 1 + 3) * old.val ≤ old.val := mul_le_of_le_one_left o0 (pow_le_one₀ hu0 hu1)
  have s3 : (1 - u) ^ (m - 1 + 3 + 1) * (old.val + E) ≤ (1 - u) * (old.val + sm.val) := by
    rw [pow_succ', mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hu0
    rw [mul_add]; exact add_le_add o2 s2
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (add_nonneg o0 E0)) (s3.trans outge)
  exact pow_le_pow_of_le_one hu0 hu1 (by omega)

end err

namespace HoldErrors.cell_errors

/-- Line 594, one kind: for a cell inside `R_3` the numbers `e2` of the modes, times the mode weights, are added to
`tail`. -/
noncomputable def stored_tail (M : ArithModel) {nm : ℕ} (old : Float64Val) (stored mu : Fin nm → Float64Val) :
    Prog Float64Val := do
  let s ← torch.sum M fun a => M.mul_rn (stored a) (mu a)
  pure (M.add_rn old s)

/-- `stored` are the numbers of `stored_sq` (0 or at least `10^-121`, `stored_sq.floor_contract`), `mu` the mode
weights (at least 12, `HoldErrors.__init__`). -/
def stored_tail.Contract : Prop :=
  ∀ (M : ArithModel) (nm : ℕ) (old : Float64Val) (stored mu : Fin nm → Float64Val),
    NonNegOrInf old → (∀ a, NonNegOrInf (stored a)) → (∀ a, NonNegOrInf (mu a)) →
    (∀ a, (stored a).IsFin → (stored a).val = 0 ∨ 1 / 10 ^ 121 ≤ (stored a).val) →
    (∀ a, (mu a).IsFin → 1 ≤ (mu a).val) →
    ∀ out ∈ stored_tail M old stored mu, out.IsFin →
      old.IsFin ∧ (1 - u) ^ (nm + 4) * (old.val + ∑ a, (stored a).val * (mu a).val) ≤ out.val ∧
      (ZeroOrBig old → ZeroOrBig out)

theorem stored_tail.contract : stored_tail.Contract := by
  intro M nm old stored mu hold hs hmu least one out hout hf
  have hu0 := one_sub_u_nonneg
  have hu1 := one_sub_u_le_one
  have low : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 10 ^ 121 := by
    have h : (10 : ℝ) ^ 121 ≤ 2 ^ 1000 := by
      refine (pow_le_pow_left₀ (by positivity) (show (10 : ℝ) ≤ 2 ^ 4 by norm_num) 121).trans ?_
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    rw [zpow_neg, inv_eq_one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    exact_mod_cast h
  have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 : ℝ) ^ (-1000 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  unfold stored_tail at hout
  rw [Prog.mem_bind] at hout
  obtain ⟨sm, hsm, hout⟩ := hout
  rw [Prog.mem_pure] at hout
  subst hout
  have args : ∀ a, (M.mul_rn (stored a) (mu a)).IsFin → (stored a).IsFin ∧ (mu a).IsFin :=
    fun a h => mul_rn_isFin_args M h
  have nn : ∀ a, (M.mul_rn (stored a) (mu a)).IsFin → 0 ≤ (stored a).val * (mu a).val := fun a h =>
    mul_nonneg ((hs a).2 (args a h).1) ((hmu a).2 (args a h).2)
  have big : ∀ a, (M.mul_rn (stored a) (mu a)).IsFin → (stored a).val * (mu a).val = 0 ∨
      (2 : ℝ) ^ (-1000 : ℤ) ≤ (stored a).val * (mu a).val := by
    intro a h
    rcases least a (args a h).1 with c | c
    · exact Or.inl (by rw [c, zero_mul])
    · exact Or.inr ((low.trans c).trans (le_mul_of_one_le_right ((hs a).2 (args a h).1) (one a (args a h).2)))
  have h := err.step_end M hsm (fun a => nonNegOrInf_mul_rn M (hs a) (hmu a)) hold
    (fun a => (stored a).val * (mu a).val) nn
    (fun a h => by
      rw [mul_rn_val M h]
      have p : (1 - u) ^ 3 ≤ 1 - u := by
        have := pow_le_pow_of_le_one hu0 hu1 (show 1 ≤ 3 by norm_num)
        rwa [pow_one] at this
      refine (mul_le_mul_of_nonneg_right p (nn a h)).trans ?_
      rcases big a h with c | c
      · rw [c, mul_zero, rn_zero]
      · exact rn_ge_of_normal M (normal.trans c))
    (fun a h => by
      rw [mul_rn_val M h]
      rcases big a h with c | c
      · exact Or.inl (by rw [c, rn_zero])
      · exact Or.inr (le_rn_of_le M (isFloat64Unbounded_zpow (by norm_num)) c))
    hf
  exact h

theorem stored_tail.exists_result (M : ArithModel) {nm : ℕ} (old : Float64Val) (stored mu : Fin nm → Float64Val) :
    ∃ r, r ∈ stored_tail M old stored mu := by
  unfold stored_tail
  exact Prog.exists_bind (torch.exists_sum M _) fun _ _ => Prog.exists_pure _

/-- The hypotheses of `stored_tail.Contract` can hold together: one mode, `e2 = 1`, weight 1. -/
example : NonNegOrInf float64Zero ∧ NonNegOrInf float64One ∧
    (float64One.IsFin → float64One.val = 0 ∨ 1 / 10 ^ 121 ≤ float64One.val) ∧
    (float64One.IsFin → 1 ≤ float64One.val) := by
  refine ⟨nonNegOrInf_zero, nonNegOrInf_one, fun _ => Or.inr ?_, fun _ => by rw [val_float64One]⟩
  rw [val_float64One, div_le_one (by positivity)]
  exact one_le_pow₀ (by norm_num)

end HoldErrors.cell_errors

namespace HoldErrors._quadrature

private lemma watched (M : ArithModel) (a b : Float64Val) (h : (M.mul_rn a b).IsFin)
    (q : Monitor.small (a.val * b.val) (M.mul_rn a b) = false) (h0 : 0 ≤ a.val * b.val) :
    (1 - u) * (a.val * b.val) ≤ (M.mul_rn a b).val ∧
      ((M.mul_rn a b).val = 0 ∨ (2 : ℝ) ^ (-1000 : ℤ) ≤ (M.mul_rn a b).val) := by
  have hv := mul_rn_val M h
  rcases eq_or_ne (a.val * b.val) 0 with hp | hp
  · rw [hv, hp, mul_zero, rn_zero]; exact ⟨le_rfl, Or.inl rfl⟩
  rw [Monitor.small_eq_false] at q
  have big : (2 : ℝ) ^ (-1000 : ℤ) ≤ (M.mul_rn a b).val := by
    refine le_of_not_gt fun hc => hp (q h ?_)
    rw [abs_of_nonneg (by rw [hv]; exact rn_nonneg M h0)]
    exact hc
  refine ⟨?_, Or.inr big⟩
  rw [hv]
  refine rn_ge_of_normal M (le_of_not_gt fun hc => ?_)
  have h1 : M.rn (a.val * b.val) ≤ (2 : ℝ) ^ (-1022 : ℤ) :=
    (rn_mono M hc.le).trans (le_of_eq (rn_of_unbounded M (isFloat64Unbounded_zpow (by norm_num))))
  rw [← hv] at h1
  exact absurd (le_trans big h1) (not_le.2 (zpow_lt_zpow_right₀ (by norm_num) (by norm_num)))

/-- One call of line 752, in the form that can be chained: the old value and each new term keep the factor `1 - u`
once for each addition. The hypotheses are those of `tail.Contract` without the size. -/
def tail.ChainContract : Prop :=
  ∀ (M : ArithModel) (n nm : ℕ) (old : Float64Val) (rem : Fin n → Fin nm → Float64Val) (W : Fin n → Float64Val)
    (mu : Fin nm → Float64Val),
    NonNegOrInf old → (∀ p a, NonNegOrInf (rem p a)) → (∀ p, NonNegOrInf (W p)) → (∀ a, NonNegOrInf (mu a)) →
    (∀ p a, Monitor.small ((rem p a).val * (rem p a).val) (M.mul_rn (rem p a) (rem p a)) = false ∧
      Monitor.small ((M.mul_rn (rem p a) (rem p a)).val * (W p).val) (M.mul_rn (M.mul_rn (rem p a) (rem p a)) (W p))
        = false ∧
      Monitor.small ((M.mul_rn (M.mul_rn (rem p a) (rem p a)) (W p)).val * (mu a).val)
        (tail_term M (rem p a) (W p) (mu a)) = false) →
    ∀ out ∈ tail M old rem W mu, out.IsFin →
      old.IsFin ∧
      (1 - u) ^ (n * nm + 4) * (old.val + ∑ p, ∑ a, (rem p a).val ^ 2 * (W p).val * (mu a).val) ≤ out.val ∧
      (ZeroOrBig old → ZeroOrBig out)

theorem tail.chain_contract : tail.ChainContract := by
  intro M n nm old rem W mu hold hr hW hmu quiet out hout hf
  have hu0 := one_sub_u_nonneg
  unfold tail at hout
  rw [Prog.mem_bind] at hout
  obtain ⟨sm, hsm, hout⟩ := hout
  rw [Prog.mem_pure] at hout
  subst hout
  set term : Fin (n * nm) → Float64Val := fun k =>
    tail_term M (rem (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) (W (finProdFinEquiv.symm k).1)
      (mu (finProdFinEquiv.symm k).2) with hterm
  set ex : Fin (n * nm) → ℝ := fun k => (rem (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2).val ^ 2
    * (W (finProdFinEquiv.symm k).1).val * (mu (finProdFinEquiv.symm k).2).val with hex
  have tn : ∀ k, NonNegOrInf (term k) := fun k =>
    nonNegOrInf_mul_rn M (nonNegOrInf_mul_rn M (nonNegOrInf_mul_rn M (hr _ _) (hr _ _)) (hW _)) (hmu _)
  have one : ∀ k, (term k).IsFin → 0 ≤ ex k ∧ (1 - u) ^ 3 * ex k ≤ (term k).val ∧
      ((term k).val = 0 ∨ (2 : ℝ) ^ (-1000 : ℤ) ≤ (term k).val) := by
    intro k hk
    set p := (finProdFinEquiv.symm k).1 with hp
    set b := (finProdFinEquiv.symm k).2 with hb
    have q := quiet p b
    have f3 : (tail_term M (rem p b) (W p) (mu b)).IsFin := hk
    have f2 := mul_rn_isFin_args M f3
    have f1 := mul_rn_isFin_args M f2.1
    have r0 : 0 ≤ (rem p b).val := (hr p b).2 (mul_rn_isFin_args M f1.1).1
    have W0 : 0 ≤ (W p).val := (hW p).2 f1.2
    have m0 : 0 ≤ (mu b).val := (hmu b).2 f2.2
    have q1 := (watched M _ _ f1.1 q.1 (mul_nonneg r0 r0)).1
    have n1 : 0 ≤ (M.mul_rn (rem p b) (rem p b)).val := by
      rw [mul_rn_val M f1.1]; exact rn_nonneg M (mul_nonneg r0 r0)
    have q2 := (watched M _ _ f2.1 q.2.1 (mul_nonneg n1 W0)).1
    have n2 : 0 ≤ (M.mul_rn (M.mul_rn (rem p b) (rem p b)) (W p)).val := by
      rw [mul_rn_val M f2.1]; exact rn_nonneg M (mul_nonneg n1 W0)
    have q3 := watched M _ _ f3 q.2.2 (mul_nonneg n2 m0)
    refine ⟨mul_nonneg (mul_nonneg (sq_nonneg _) W0) m0, ?_, q3.2⟩
    have e : (term k).val = (M.mul_rn (M.mul_rn (M.mul_rn (rem p b) (rem p b)) (W p)) (mu b)).val := rfl
    rw [e]
    refine le_trans ?_ q3.1
    have c1 := mul_le_mul_of_nonneg_right q1 W0
    have c2 := le_trans (mul_le_mul_of_nonneg_left c1 hu0) q2
    have c3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c2 m0) hu0
    refine le_trans (le_of_eq ?_) c3
    have ek : ex k = (rem p b).val ^ 2 * (W p).val * (mu b).val := rfl
    rw [ek]; ring
  have split : ∑ k, ex k = ∑ p, ∑ a, (rem p a).val ^ 2 * (W p).val * (mu a).val := by
    rw [← finProdFinEquiv.sum_comp ex]
    simp only [hex, Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type]
  rw [← split]
  exact err.step_end M hsm tn hold ex (fun k h => (one k h).1) (fun k h => (one k h).2.1)
    (fun k h => (one k h).2.2) hf

/-- Any number of steps one after the other: the factors `1 - u` add up. `t k` is `tail` after `k` steps, `E k` the
exact sum of the terms of step `k`, `N k` the exponent of its contract. With at most `8 * 10^12` in all, `tail` is at
least `1 - 10^-3` times its first value plus the exact sum of all terms. -/
theorem tail.chain (K : ℕ) (t E : ℕ → ℝ) (N : ℕ → ℕ) (hE : ∀ k, 0 ≤ E k) (h0 : 0 ≤ t 0)
    (step : ∀ k < K, (1 - u) ^ N k * (t k + E k) ≤ t (k + 1)) (hN : ∑ k ∈ Finset.range K, N k ≤ 8 * 10 ^ 12) :
    (1 - 1 / 10 ^ 3) * (t 0 + ∑ k ∈ Finset.range K, E k) ≤ t K := by
  have hu0 := one_sub_u_nonneg
  have hu1 := one_sub_u_le_one
  have key : ∀ k ≤ K, (1 - u) ^ (∑ j ∈ Finset.range k, N j) * (t 0 + ∑ j ∈ Finset.range k, E j) ≤ t k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Finset.sum_range_succ, Finset.sum_range_succ, pow_add]
      set S := ∑ j ∈ Finset.range k, N j
      set F := ∑ j ∈ Finset.range k, E j
      have i := ih (by omega)
      refine le_trans ?_ (step k (by omega))
      have e : (1 - u) ^ S * (1 - u) ^ N k * (t 0 + (F + E k))
          = (1 - u) ^ N k * ((1 - u) ^ S * (t 0 + F) + (1 - u) ^ S * E k) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (add_le_add i (mul_le_of_le_one_left (hE k) (pow_le_one₀ hu0 hu1)))
        (pow_nonneg hu0 _)
  refine le_trans ?_ (key K le_rfl)
  refine mul_le_mul_of_nonneg_right ?_ (add_nonneg h0 (Finset.sum_nonneg fun k _ => hE k))
  refine le_trans ?_ (bernoulli_one_sub_u _)
  have h1 : ((∑ k ∈ Finset.range K, N k : ℕ) : ℝ) ≤ 8 * 10 ^ 12 := by exact_mod_cast hN
  have h2 := mul_le_mul_of_nonneg_right h1 u_nonneg
  have c : (8 * 10 ^ 12 : ℝ) * u ≤ 1 / 10 ^ 3 := by unfold u; norm_num
  linarith

/-- The hypotheses of `tail.ChainContract` can hold together: one piece, one mode, all numbers 0. -/
example (M : ArithModel) : NonNegOrInf float64Zero ∧
    Monitor.small (float64Zero.val * float64Zero.val) (M.mul_rn float64Zero float64Zero) = false ∧
    Monitor.small ((M.mul_rn float64Zero float64Zero).val * float64Zero.val)
      (M.mul_rn (M.mul_rn float64Zero float64Zero) float64Zero) = false := by
  refine ⟨nonNegOrInf_zero, ?_, ?_⟩
  · rw [Monitor.small_eq_false, val_float64Zero, mul_zero]; exact fun _ _ => rfl
  · rw [Monitor.small_eq_false, val_float64Zero, mul_zero]; exact fun _ _ => rfl

end HoldErrors._quadrature

end holds.enclosures

#print axioms holds.enclosures.HoldErrors.cell_errors.stored_tail.contract
#print axioms holds.enclosures.HoldErrors.cell_errors.stored_tail.exists_result
#print axioms holds.enclosures.HoldErrors._quadrature.tail.chain_contract
#print axioms holds.enclosures.HoldErrors._quadrature.tail.chain
