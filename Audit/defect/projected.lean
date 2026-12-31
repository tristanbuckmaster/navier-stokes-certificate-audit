import Audit.Common.Library
import Batteries.Tactic.OpenPrivate
import NSOrbit.Proofs.Rnd330Main
import Audit.defect.ProjectedKappaMain
import Audit.defect.ProjectedGram
import Audit.defect.ProjectedPiecesReaderRuns
import Audit.defect.ProjectedPiecesCells
import Audit.defect.ProjectedPiecesMajorant

/-!
# `defect/projected.py`: the Legendre polynomials and the Gauss rule on the card

Page: `projected.md`. Here: `legendre`, `gauss_on_card`, `fit_residual`, `centre_half`, `rounding_per_bound` and
`gram_factors`. `ring_pieces` and parts of `cell_pieces` and `piece_rules` are in the files `ProjectedPieces*.lean`, which
are imported here. These files import this one: `ProjectedMajorantExact.lean` (`log_majorant`, in exact arithmetic),
`ProjectedRulesContract.lean` (`piece_rules`), `ProjectedMoments*.lean` (`piece_moments`), `ProjectedDefect*.lean`
(`projected_defect`), `ProjectedBound*.lean` and `ProjectedCentreContract.lean` (`projected_bound`, `centre_harmonics`).

`legendre`: the exact polynomials, their growth outside `[-1, 1]`, the answers of the recurrence to an error and the
bound of the error of one step are those of the old proof of `RND-330` (`NSOrbit.Proofs.Rnd330Main`, lemmas that are
private there). `RND-330` itself assumes that no step underflows; the page does not. So the step is taken again here,
with an absolute error for every rounding.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd4a Common
open private poly_chebyshev_growth growth_factor_le legPoly legPoly_eval legPoly_natDegree_le
  legendreExact_bound_closed respShift respShift_natDegree_le resp_bound_closed error_eq_sum_resp
  source_crude_bound source_sharp_bound from NSOrbit.Proofs.Rnd330Main

namespace defect.projected

/-! ### To be replaced by `Audit/Common`: an array of real doubles divided by a number of Python -/

/-- `x / c` for one entry `x` of a real array on the card and a number `c` of Python (`Assumptions.md`, section 8, L5):
two roundings, as if `x` were multiplied by the rounded reciprocal. A true division (one rounding) is allowed, too. -/
def torch_div_number (M : ArithModel) (x c : Float64Val) : Prog Float64Val :=
  Prog.any fun r => r = M.mul_rn x (M.div_rn float64One c) ∨ r = M.div_rn x c

theorem exists_torch_div_number (M : ArithModel) (x c : Float64Val) : ∃ r, r ∈ torch_div_number M x c :=
  ⟨_, Or.inl rfl⟩

/-! ### `legendre` -/

/-- Line 45, one entry: `((2k+1) z p_k - k p_(k-1)) / (k+1)`, with `pm` for `p_(k-1)` and `p` for `p_k`. -/
noncomputable def legendre_step (M : ArithModel) (z : Float64Val) (k : ℕ) (pm p : Float64Val) : Prog Float64Val :=
  torch_div_number M
    (M.sub_rn (M.mul_rn (M.mul_rn (lit M ((2 * k + 1 : ℕ) : ℝ)) z) p) (M.mul_rn (lit M (k : ℝ)) pm))
    (lit M ((k + 1 : ℕ) : ℝ))

/-- `legendre`, lines 41-46. `z` is the array, `out i k` is the entry `i` of the number `p_k`. -/
noncomputable irreducible_def legendre {ι : Type} (M : ArithModel) (z : ι → Float64Val) (n : ℕ) :
    Prog (ι → Fin (n + 1) → Float64Val) := do
  let p ← (List.range' 1 (n - 1)).foldlM
    (fun (p : ℕ → ι → Float64Val) (k : ℕ) => do
      let next ← Prog.each fun i => legendre_step M (z i) k (p (k - 1) i) (p k i)
      pure (Function.update p (k + 1) next))
    (Function.update (fun _ _ => float64One) 1 z)
  pure fun i j => p j.val i

private lemma exists_foldlM {σ α : Type} {f : σ → α → Prog σ} (h : ∀ s x, ∃ t, t ∈ f s x) :
    ∀ (l : List α) (s : σ), ∃ r, r ∈ l.foldlM f s
  | [], s => ⟨s, rfl⟩
  | x :: l, s => by
    rw [List.foldlM_cons]
    exact Prog.exists_bind (h s x) fun t _ => exists_foldlM h l t

theorem legendre.exists_result {ι : Type} (M : ArithModel) (z : ι → Float64Val) (n : ℕ) :
    ∃ r, r ∈ legendre M z n := by
  rw [legendre_def]
  refine Prog.exists_bind (exists_foldlM (fun p k => ?_) _ _) fun _ _ => Prog.exists_pure _
  exact Prog.exists_bind (Prog.exists_each fun i => exists_torch_div_number M _ _) fun _ _ => Prog.exists_pure _

/-- One entry of a result is one run of the recurrence. -/
private lemma legendre_run {ι : Type} (M : ArithModel) (z : ι → Float64Val) (n : ℕ)
    {out : ι → Fin (n + 1) → Float64Val} (h : out ∈ legendre M z n) (i : ι) :
    ∃ q : ℕ → Float64Val, q 0 = float64One ∧ q 1 = z i ∧
      (∀ k, 1 ≤ k → k < n → q (k + 1) ∈ legendre_step M (z i) k (q (k - 1)) (q k)) ∧
      ∀ j : Fin (n + 1), out i j = q j.val := by
  rw [legendre_def] at h
  obtain ⟨p, hp, hout⟩ := Prog.mem_bind.1 h
  have inv := Prog.foldlM_inv
    (fun (l : List ℕ) (p : ℕ → ι → Float64Val) => p 0 = (fun _ => float64One) ∧ p 1 = z ∧
      ∀ k, 1 ≤ k → k ≤ l.length → p (k + 1) i ∈ legendre_step M (z i) k (p (k - 1) i) (p k i))
    _ _ p ?step ?start hp
  case start =>
    refine ⟨by simp [Function.update], by simp, fun k h1 h2 => ?_⟩
    simp only [List.length_nil] at h2
    omega
  case step =>
    intro l₁ x l₂ t t' hl hI ht'
    have hlen : l₁.length < n - 1 := by
      have := congrArg List.length hl
      simp only [List.length_range', List.length_append, List.length_cons] at this
      omega
    have hx : x = l₁.length + 1 := by
      have := congrArg (fun l => l[l₁.length]?) hl
      simp only [List.getElem?_range' hlen, List.getElem?_append_right le_rfl, Nat.sub_self,
        List.getElem?_cons_zero, Option.some.injEq] at this
      omega
    obtain ⟨next, hnext, ht'⟩ := Prog.mem_bind.1 ht'
    have e : t' = Function.update t (x + 1) next := ht'
    have old : ∀ j, j ≠ x + 1 → t' j = t j := fun j hj => by rw [e, Function.update_of_ne hj]
    refine ⟨by rw [old 0 (by omega)]; exact hI.1, by rw [old 1 (by omega)]; exact hI.2.1, fun k h1 h2 => ?_⟩
    simp only [List.length_append, List.length_cons, List.length_nil] at h2
    rw [old (k - 1) (by omega), old k (by omega)]
    by_cases hk : k = x
    · subst hk
      rw [e, Function.update_self]
      exact hnext i
    · rw [old (k + 1) (by omega)]
      exact hI.2.2 k h1 (by omega)
  refine ⟨fun j => p j i, congrFun inv.1 i, congrFun inv.2.1 i, fun k h1 h2 => ?_, fun j => ?_⟩
  · exact inv.2.2 k h1 (by rw [List.length_range']; omega)
  · have e : out = fun i (j : Fin (n + 1)) => p j.val i := hout
    rw [e]

/-- A number that is not finite stays in the recurrence. -/
private lemma step_not_fin (M : ArithModel) {z pm p out : Float64Val} {k : ℕ} (h : out ∈ legendre_step M z k pm p)
    (hp : ¬ p.IsFin) : ¬ out.IsFin := by
  have hd : ¬ (M.sub_rn (M.mul_rn (M.mul_rn (lit M ((2 * k + 1 : ℕ) : ℝ)) z) p)
      (M.mul_rn (lit M (k : ℝ)) pm)).IsFin :=
    fun h => hp (mul_rn_isFin_args M (sub_rn_isFin_args M h).1).2
  rcases h with rfl | rfl
  · exact fun h => hd (mul_rn_isFin_args M h).1
  · exact fun h => hd (div_rn_isFin_left M h)

/-- A product and a difference of finite numbers are one rounding of the exact value. -/
private lemma mul_lit (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) :
    M.mul_rn a b = lit M (a.val * b.val) := mul_rn_finite M ha hb

private lemma sub_lit (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) :
    M.sub_rn a b = lit M (a.val - b.val) := sub_rn_finite M ha hb

/-- Rounding of any real number: a relative and an absolute part. -/
private lemma rn_split (M : ArithModel) (x : ℝ) :
    ∃ d e : ℝ, |d| ≤ u ∧ |e| ≤ etaMin ∧ M.rn x = x * (1 + d) + e := by
  by_cases h : (2 : ℝ) ^ (-1022 : ℤ) ≤ |x|
  · have hx : x ≠ 0 := by
      intro hx
      rw [hx, abs_zero] at h
      exact absurd h (not_le.2 (zpow_pos two_pos _))
    refine ⟨(M.rn x - x) / x, 0, ?_, by simpa using etaMin_nonneg, ?_⟩
    · rw [abs_div, div_le_iff₀ (abs_pos.2 hx)]
      exact rn_rel_err_of_ge M h
    · rw [mul_add, mul_one, mul_div_cancel₀ _ hx]; ring
  · refine ⟨0, M.rn x - x, by simpa using u_nonneg, ?_, by ring⟩
    have h1 := abs_rn_sub_le M x
    have h2 : u * |x| ≤ etaMin / 2 := by
      rw [etaMin_half_eq_u_mul]
      exact mul_le_mul_of_nonneg_left (le_of_not_ge h) u_nonneg
    linarith [etaMin_nonneg]

/-- A rounding of a number of size at most the whole number `m`. -/
private lemma round_fin (M : ArithModel) {x : ℝ} {m : ℕ} (hm : m ≤ 10000) (h : |x| ≤ m) :
    (lit M x).IsFin ∧ (lit M x).val = M.rn x ∧ |(lit M x).val| ≤ m := by
  have f := isFloat64_natCast (n := m) (by omega)
  have h3 : |x| ≤ omegaMax := h.trans (by simpa using f.2)
  obtain ⟨h1, h2⟩ := lit_val M h3
  exact ⟨h1, h2, h2 ▸ abs_rn_le_of_abs_le M f.1 h⟩

/-- A small whole number of Python is stored exactly. -/
private lemma whole (M : ArithModel) {m : ℕ} (hm : m ≤ 10000) :
    (lit M (m : ℝ)).IsFin ∧ (lit M (m : ℝ)).val = m := by
  obtain ⟨h1, h2, -⟩ := round_fin M (x := (m : ℝ)) hm (by rw [Nat.abs_cast])
  exact ⟨h1, by rw [h2, rn_of_isFloat64 M (isFloat64_natCast (by omega))]⟩

private lemma abs_one_add_le {d : ℝ} (h : |d| ≤ u) : |1 + d| ≤ 2 := by
  have h1 := abs_add_le (1 : ℝ) d
  rw [abs_one] at h1
  linarith [u_le]

/-- The quotient of line 45: two roundings (or one), and what underflow adds. -/
private lemma quot_spec (M : ArithModel) {D out : Float64Val} {k : ℕ} (hk : k ≤ 60) (hD : D.IsFin)
    (hDb : |D.val| ≤ 604) (h : out ∈ torch_div_number M D (lit M ((k + 1 : ℕ) : ℝ))) :
    out.IsFin ∧ ∃ d₅ d₆ e₆ : ℝ, |d₅| ≤ u ∧ |d₆| ≤ u ∧ |e₆| ≤ etaMin ∧
      ((k + 1 : ℕ) : ℝ) * out.val = D.val * (1 + d₅) * (1 + d₆) + ((k + 1 : ℕ) : ℝ) * e₆ := by
  obtain ⟨f2, v2⟩ := whole M (m := k + 1) (by omega)
  have c2 : ((k + 1 : ℕ) : ℝ) ≤ 61 := by exact_mod_cast (show k + 1 ≤ 61 by omega)
  have c2pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have c2one : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 k
  have hne : (lit M ((k + 1 : ℕ) : ℝ)).val ≠ 0 := by rw [v2]; exact c2pos.ne'
  rcases h with rfl | rfl
  · have hx : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≠ 0 := one_div_ne_zero c2pos.ne'
    have hinv : |(1 : ℝ) / ((k + 1 : ℕ) : ℝ)| = 1 / ((k + 1 : ℕ) : ℝ) := abs_of_pos (one_div_pos.2 c2pos)
    have inv1 : |(1 : ℝ) / ((k + 1 : ℕ) : ℝ)| ≤ ((1 : ℕ) : ℝ) := by
      rw [hinv, Nat.cast_one, div_le_one c2pos]; exact c2one
    have b1 := round_fin M (m := 1) (by omega) inv1
    have er : M.div_rn float64One (lit M ((k + 1 : ℕ) : ℝ)) = lit M (1 / ((k + 1 : ℕ) : ℝ)) := by
      rw [div_rn_finite M isFin_float64One f2 hne, val_float64One, v2]; rfl
    rw [er]
    have big : (2 : ℝ) ^ (-1022 : ℤ) ≤ |(1 : ℝ) / ((k + 1 : ℕ) : ℝ)| := by
      rw [hinv]
      have h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-6 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
      have h2 : (2 : ℝ) ^ (-6 : ℤ) ≤ 1 / 61 := by norm_num
      exact h1.trans (h2.trans (one_div_le_one_div_of_le c2pos c2))
    have h5 : |(M.rn (1 / ((k + 1 : ℕ) : ℝ)) - 1 / ((k + 1 : ℕ) : ℝ)) / (1 / ((k + 1 : ℕ) : ℝ))| ≤ u := by
      rw [abs_div, div_le_iff₀ (abs_pos.2 hx)]
      exact rn_rel_err_of_ge M big
    have vr : (lit M (1 / ((k + 1 : ℕ) : ℝ))).val = 1 / ((k + 1 : ℕ) : ℝ) *
        (1 + (M.rn (1 / ((k + 1 : ℕ) : ℝ)) - 1 / ((k + 1 : ℕ) : ℝ)) / (1 / ((k + 1 : ℕ) : ℝ))) := by
      rw [b1.2.1, mul_add, mul_one, mul_div_cancel₀ _ hx]; ring
    generalize (M.rn (1 / ((k + 1 : ℕ) : ℝ)) - 1 / ((k + 1 : ℕ) : ℝ)) / (1 / ((k + 1 : ℕ) : ℝ)) = d₅ at h5 vr
    have prod : |D.val * (lit M (1 / ((k + 1 : ℕ) : ℝ))).val| ≤ ((604 : ℕ) : ℝ) := by
      rw [abs_mul]
      have r1 : |(lit M (1 / ((k + 1 : ℕ) : ℝ))).val| ≤ 1 := by simpa using b1.2.2
      exact (mul_le_mul hDb r1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have b2 := round_fin M (m := 604) (by omega) prod
    rw [← mul_lit M hD b1.1] at b2
    obtain ⟨d₆, e₆, hd₆, he₆, r6⟩ := rn_split M (D.val * (lit M (1 / ((k + 1 : ℕ) : ℝ))).val)
    refine ⟨b2.1, d₅, d₆, e₆, h5, hd₆, he₆, ?_⟩
    rw [b2.2.1, r6, vr]
    field_simp
  · have quo : |D.val / ((k + 1 : ℕ) : ℝ)| ≤ ((604 : ℕ) : ℝ) := by
      rw [abs_div, abs_of_pos c2pos]
      exact (div_le_self (abs_nonneg _) c2one).trans (by exact_mod_cast hDb)
    have b2 := round_fin M (m := 604) (by omega) quo
    have er : M.div_rn D (lit M ((k + 1 : ℕ) : ℝ)) = lit M (D.val / ((k + 1 : ℕ) : ℝ)) := by
      rw [div_rn_finite M hD f2 hne, v2]; rfl
    rw [er]
    obtain ⟨d₅, e₆, hd₅, he₆, r5⟩ := rn_split M (D.val / ((k + 1 : ℕ) : ℝ))
    refine ⟨b2.1, d₅, 0, e₆, hd₅, by simpa using u_nonneg, he₆, ?_⟩
    rw [b2.2.1, r5]
    field_simp
    ring

/-- What the absolute errors of one step add up to. -/
private lemma underflow_sum {e₁ e₂ e₃ e₄ e₆ d₂ d₄ d₅ d₆ p c : ℝ} (he₁ : |e₁| ≤ etaMin) (he₂ : |e₂| ≤ etaMin)
    (he₃ : |e₃| ≤ etaMin) (he₄ : |e₄| ≤ etaMin) (he₆ : |e₆| ≤ etaMin) (hd₂ : |d₂| ≤ u) (hd₄ : |d₄| ≤ u)
    (hd₅ : |d₅| ≤ u) (hd₆ : |d₆| ≤ u) (hp : |p| ≤ 2) (hc : |c| ≤ 61) :
    |((e₁ * p * (1 + d₂) + e₂ - e₃) * (1 + d₄) + e₄) * (1 + d₅) * (1 + d₆) + c * e₆| ≤ 1000 * etaMin := by
  have e0 := etaMin_nonneg
  have t1 : |e₁ * p * (1 + d₂)| ≤ etaMin * 2 * 2 := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul he₁ hp (abs_nonneg _) e0) (abs_one_add_le hd₂) (abs_nonneg _)
      (mul_nonneg e0 zero_le_two)
  have t2 : |e₁ * p * (1 + d₂) + e₂ - e₃| ≤ 6 * etaMin := by
    have h1 := abs_sub (e₁ * p * (1 + d₂) + e₂) e₃
    have h2 := abs_add_le (e₁ * p * (1 + d₂)) e₂
    linarith
  have t3 : |(e₁ * p * (1 + d₂) + e₂ - e₃) * (1 + d₄) + e₄| ≤ 13 * etaMin := by
    have h1 := abs_add_le ((e₁ * p * (1 + d₂) + e₂ - e₃) * (1 + d₄)) e₄
    rw [abs_mul] at h1
    have h2 := mul_le_mul t2 (abs_one_add_le hd₄) (abs_nonneg _) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) e0)
    linarith
  have t4 : |((e₁ * p * (1 + d₂) + e₂ - e₃) * (1 + d₄) + e₄) * (1 + d₅) * (1 + d₆)| ≤ 13 * etaMin * 2 * 2 := by
    rw [abs_mul, abs_mul]
    have n13 : (0 : ℝ) ≤ 13 * etaMin := mul_nonneg (by norm_num) e0
    exact mul_le_mul (mul_le_mul t3 (abs_one_add_le hd₅) (abs_nonneg _) n13) (abs_one_add_le hd₆) (abs_nonneg _)
      (mul_nonneg n13 zero_le_two)
  have t5 : |c * e₆| ≤ 61 * etaMin := by
    rw [abs_mul]
    exact mul_le_mul hc he₆ (abs_nonneg _) (by norm_num)
  have := abs_add_le (((e₁ * p * (1 + d₂) + e₂ - e₃) * (1 + d₄) + e₄) * (1 + d₅) * (1 + d₆)) (c * e₆)
  linarith

/-- One step on finite numbers: the six roundings of the page, and what underflow adds. -/
private lemma step_spec (M : ArithModel) {z pm p out : Float64Val} {k : ℕ} (hk : k ≤ 60)
    (hz : z.IsFin) (hz2 : |z.val| ≤ 2) (hpm : pm.IsFin) (hpm2 : |pm.val| ≤ 2) (hp : p.IsFin) (hp2 : |p.val| ≤ 2)
    (h : out ∈ legendre_step M z k pm p) :
    out.IsFin ∧ ∃ d₁ d₂ d₃ d₄ d₅ d₆ ρ : ℝ, |d₁| ≤ u ∧ |d₂| ≤ u ∧ |d₃| ≤ u ∧ |d₄| ≤ u ∧ |d₅| ≤ u ∧ |d₆| ≤ u ∧
      |ρ| ≤ 1000 * etaMin ∧
      ((k + 1 : ℕ) : ℝ) * out.val =
        (((2 * k + 1 : ℕ) : ℝ) * z.val * p.val * (1 + d₁) * (1 + d₂) - (k : ℝ) * pm.val * (1 + d₃)) *
          ((1 + d₄) * (1 + d₅) * (1 + d₆)) + ρ := by
  obtain ⟨f1, v1⟩ := whole M (m := 2 * k + 1) (by omega)
  obtain ⟨fk, vk⟩ := whole M (m := k) (by omega)
  have c1 : ((2 * k + 1 : ℕ) : ℝ) ≤ 121 := by exact_mod_cast (show 2 * k + 1 ≤ 121 by omega)
  have ck : (k : ℝ) ≤ 60 := by exact_mod_cast hk
  have c2 : |((k + 1 : ℕ) : ℝ)| ≤ 61 := by
    rw [Nat.abs_cast]; exact_mod_cast (show k + 1 ≤ 61 by omega)
  unfold legendre_step at h
  -- `(2k+1) z`
  have b1 : |(lit M ((2 * k + 1 : ℕ) : ℝ)).val * z.val| ≤ ((242 : ℕ) : ℝ) := by
    rw [v1, abs_mul, Nat.abs_cast]
    exact (mul_le_mul c1 hz2 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have a1 := round_fin M (m := 242) (by omega) b1
  rw [← mul_lit M f1 hz] at a1
  have w1 : ∃ d e : ℝ, |d| ≤ u ∧ |e| ≤ etaMin ∧
      (M.mul_rn (lit M ((2 * k + 1 : ℕ) : ℝ)) z).val = ((2 * k + 1 : ℕ) : ℝ) * z.val * (1 + d) + e := by
    obtain ⟨d, e, hd, he, r⟩ := rn_split M (((2 * k + 1 : ℕ) : ℝ) * z.val)
    refine ⟨d, e, hd, he, ?_⟩
    rw [mul_lit M f1 hz, (lit_val M (b1.trans ?_)).2, v1, r]
    exact (by simpa using (isFloat64_natCast (n := 242) (by norm_num)).2)
  generalize M.mul_rn (lit M ((2 * k + 1 : ℕ) : ℝ)) z = A at h a1 w1
  obtain ⟨d₁, e₁, hd₁, he₁, w1⟩ := w1
  -- `... p_k`
  have b2 : |A.val * p.val| ≤ ((484 : ℕ) : ℝ) := by
    rw [abs_mul]
    exact (mul_le_mul a1.2.2 hp2 (abs_nonneg _) (by positivity)).trans (by norm_num)
  have a2 := round_fin M (m := 484) (by omega) b2
  rw [← mul_lit M a1.1 hp] at a2
  obtain ⟨d₂, e₂, hd₂, he₂, r2⟩ := rn_split M (A.val * p.val)
  have w2 : (M.mul_rn A p).val = A.val * p.val * (1 + d₂) + e₂ := by
    rw [← r2, mul_lit M a1.1 hp]
    exact (lit_val M (b2.trans (by simpa using (isFloat64_natCast (n := 484) (by norm_num)).2))).2
  generalize M.mul_rn A p = a at h a2 w2
  -- `k p_(k-1)`
  have b3 : |(lit M (k : ℝ)).val * pm.val| ≤ ((120 : ℕ) : ℝ) := by
    rw [vk, abs_mul, Nat.abs_cast]
    exact (mul_le_mul ck hpm2 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have a3 := round_fin M (m := 120) (by omega) b3
  rw [← mul_lit M fk hpm] at a3
  obtain ⟨d₃, e₃, hd₃, he₃, r3⟩ := rn_split M ((k : ℝ) * pm.val)
  have w3 : (M.mul_rn (lit M (k : ℝ)) pm).val = (k : ℝ) * pm.val * (1 + d₃) + e₃ := by
    have q := (lit_val M (b3.trans (by simpa using (isFloat64_natCast (n := 120) (by norm_num)).2))).2
    rw [← r3, mul_lit M fk hpm, q, vk]
  generalize M.mul_rn (lit M (k : ℝ)) pm = b at h a3 w3
  -- the difference
  have b4 : |a.val - b.val| ≤ ((604 : ℕ) : ℝ) := by
    have h1 := abs_sub a.val b.val
    have h2 := a2.2.2
    have h3 := a3.2.2
    push_cast at h2 h3 ⊢
    linarith
  have a4 := round_fin M (m := 604) (by omega) b4
  rw [← sub_lit M a2.1 a3.1] at a4
  obtain ⟨d₄, e₄, hd₄, he₄, r4⟩ := rn_split M (a.val - b.val)
  have w4 : (M.sub_rn a b).val = (a.val - b.val) * (1 + d₄) + e₄ := by
    rw [← r4, sub_lit M a2.1 a3.1]
    exact (lit_val M (b4.trans (by simpa using (isFloat64_natCast (n := 604) (by norm_num)).2))).2
  generalize M.sub_rn a b = D at h a4 w4
  -- the quotient
  have hDb : |D.val| ≤ 604 := by simpa using a4.2.2
  obtain ⟨fo, d₅, d₆, e₆, hd₅, hd₆, he₆, hq⟩ := quot_spec M hk a4.1 hDb h
  refine ⟨fo, d₁, d₂, d₃, d₄, d₅, d₆,
    ((e₁ * p.val * (1 + d₂) + e₂ - e₃) * (1 + d₄) + e₄) * (1 + d₅) * (1 + d₆) + ((k + 1 : ℕ) : ℝ) * e₆,
    hd₁, hd₂, hd₃, hd₄, hd₅, hd₆, underflow_sum he₁ he₂ he₃ he₄ he₆ hd₂ hd₄ hd₅ hd₆ hp2 c2, ?_⟩
  rw [hq, w4, w2, w3, w1]
  ring

/-- `Σ_(k=1)^(m-1) (m - k) = m (m-1) / 2`. -/
private lemma sum_down : ∀ m : ℕ, ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) - k) = m * (m - 1) / 2
  | 0 => by simp
  | 1 => by simp
  | m + 2 => by
    rw [Finset.sum_Ico_succ_top (by omega)]
    have one : ∀ k : ℕ, ((m + 2 : ℕ) : ℝ) - k = (((m + 1 : ℕ) : ℝ) - k) + 1 := fun k => by push_cast; ring
    have e : ∑ k ∈ Finset.Ico 1 (m + 1), (((m + 2 : ℕ) : ℝ) - k) =
        ∑ k ∈ Finset.Ico 1 (m + 1), (((m + 1 : ℕ) : ℝ) - k) + (m : ℝ) := by
      simp only [one, Finset.sum_add_distrib]
      simp
    rw [e, sum_down (m + 1)]
    push_cast
    ring

/-- The page's `legendre`: `P_k` is `NSOrbit.Rnd4a.legendreExact`, defined by
`(k+1) P_(k+1) = (2k+1) x P_k - k P_(k-1)`, `P_0 = 1`, `P_1 = x`. -/
theorem legendre.contract (M : ArithModel) {ι : Type} (z : ι → Float64Val) (n : ℕ) (δ : ℝ)
    (n_pos : 1 ≤ n) (n_le : n ≤ 60) (delta_nonneg : 0 ≤ δ)
    (small : (n : ℝ) * (δ + Real.sqrt (2 * δ + δ ^ 2)) ≤ 1 / 150)
    {out : ι → Fin (n + 1) → Float64Val} (h : out ∈ legendre M z n) (i : ι) :
    ((z i).IsFin → |(z i).val| ≤ 1 + δ → ∀ k : Fin (n + 1),
      (out i k).IsFin ∧
      |(out i k).val - legendreExact (z i).val k.val| ≤ 5.7 * (k.val : ℝ) * ((k.val : ℝ) - 1) * u ∧
      |legendreExact (z i).val k.val| ≤ 1.0067) ∧
    (¬ (z i).IsFin → ∀ k : Fin (n + 1), 1 ≤ k.val → ¬ (out i k).IsFin) := by
  obtain ⟨q, q0, q1, hstep, hout⟩ := legendre_run M z n h i
  refine ⟨fun hz hz_bd m => ?_, fun hz m hm => ?_⟩
  swap
  · rw [hout]
    have all : ∀ j, 1 ≤ j → j ≤ n → ¬ (q j).IsFin := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => intro _; rw [q1]; exact hz
      | succ j hj ih => intro hjn; exact step_not_fin M (hstep j hj (by omega)) (ih (by omega))
    exact all m.val hm (by have := m.isLt; omega)
  set x := (z i).val with hxdef
  have hu := u_nonneg
  have eta : 1000 * etaMin ≤ u / 1000 := by
    have h1 : etaMin ≤ (2 : ℝ) ^ (-80 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
    refine (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans ?_
    unfold u; norm_num
  have eta' : 1000 * etaMin ≤ 1 / 10 ^ 9 := eta.trans (by linarith [u_le])
  have d150 : δ + Real.sqrt (2 * δ + δ ^ 2) ≤ 1 / 150 :=
    le_trans (le_mul_of_one_le_left (add_nonneg delta_nonneg (Real.sqrt_nonneg _)) (by exact_mod_cast n_pos)) small
  have hx : |x| ≤ 10067 / 10000 :=
    hz_bd.trans (by linarith [Real.sqrt_nonneg (2 * δ + δ ^ 2)])
  have growth := growth_factor_le delta_nonneg small
  have pow_le : ∀ j : ℕ, j ≤ n → (1 + δ + Real.sqrt (2 * δ + δ ^ 2)) ^ j ≤ 10067 / 10000 := fun j hj =>
    (pow_le_pow_right₀ (by linarith [Real.sqrt_nonneg (2 * δ + δ ^ 2)]) hj).trans growth
  have hP : ∀ j : ℕ, j ≤ n → |legendreExact x j| ≤ 10067 / 10000 := by
    intro j hj
    by_cases hj0 : j = 0
    · subst hj0; simp [legendreExact]; norm_num
    · rw [← legPoly_eval]
      have hcheb := poly_chebyshev_growth (Nat.pos_of_ne_zero hj0) (legPoly_natDegree_le j)
        zero_le_one delta_nonneg (fun y hy => by rw [legPoly_eval]; exact legendreExact_bound_closed j hy) hz_bd
      linarith [pow_le j hj]
  have hresp : ∀ k j : ℕ, k ≤ j → j ≤ n →
      |(respShift k (j - k)).eval x| ≤ (10067 / 10000) * (((j - k : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
    intro k j hkj hjn
    by_cases hjeq : j = k
    · subst hjeq; simp [respShift]
    · have hcheb := poly_chebyshev_growth (show 1 ≤ j - k by omega) (respShift_natDegree_le k (j - k))
        (by positivity) delta_nonneg (fun y hy => resp_bound_closed k (j - k) hy) hz_bd
      refine hcheb.trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le (j - k) (by omega)) (by positivity)
  have dsmall : 2 ≤ n → δ ≤ 1 / 180000 := by
    intro n2
    have h1 : (n : ℝ) * Real.sqrt (2 * δ) ≤ 1 / 150 := by
      have : Real.sqrt (2 * δ) ≤ δ + Real.sqrt (2 * δ + δ ^ 2) := by
        linarith [Real.sqrt_le_sqrt (show 2 * δ ≤ 2 * δ + δ ^ 2 by nlinarith)]
      exact (mul_le_mul_of_nonneg_left this (by positivity)).trans small
    have hsq := pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    have n4 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n2
      nlinarith
    have := mul_le_mul_of_nonneg_right n4 delta_nonneg
    nlinarith
  -- the error and the source of the error
  set e : ℕ → ℝ := fun j => (q j).val - legendreExact x j with hedef
  set s : ℕ → ℝ := fun k =>
    ((k + 1 : ℕ) : ℝ) * (q (k + 1)).val - (((2 * k + 1 : ℕ) : ℝ) * x * (q k).val - (k : ℝ) * (q (k - 1)).val)
    with hsdef
  have he0 : e 0 = 0 := by simp [hedef, q0, val_float64One, legendreExact]
  have he1 : e 1 = 0 := by simp [hedef, q1, legendreExact, hxdef]
  have he_rec : ∀ k : ℕ, 1 ≤ k →
      ((k + 1 : ℕ) : ℝ) * e (k + 1) = ((2 * k + 1 : ℕ) : ℝ) * x * e k - (k : ℝ) * e (k - 1) + s k := by
    intro k hk
    cases k with
    | zero => omega
    | succ k' =>
      simp only [hedef, hsdef]
      have hrec : ((k' + 2 : ℕ) : ℝ) * legendreExact x (k' + 2) =
          ((2 * (k' + 1) + 1 : ℕ) : ℝ) * x * legendreExact x (k' + 1) - ((k' + 1 : ℕ) : ℝ) * legendreExact x k' := by
        dsimp only [legendreExact]
        have hne : ((k' + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hne]
      simp only [Nat.add_sub_cancel] at hrec ⊢
      linarith
  have total : ∀ C : ℝ, 0 ≤ C → ∀ m : ℕ, m ≤ n →
      (∀ k, 1 ≤ k → k < m → |s k| ≤ C * ((k + 1 : ℕ) : ℝ) * u * (10068 / 10000)) →
      |e m| ≤ C * (10068 / 10000) * (10067 / 10000) * u * (m * (m - 1) / 2) := by
    intro C hC m hm hs
    rw [error_eq_sum_resp x e s he0 he1 he_rec m, ← sum_down m, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    simp only [Finset.mem_Ico] at hk
    rw [abs_mul]
    refine le_trans (mul_le_mul (hs k hk.1 hk.2) (hresp k m (by omega) hm) (abs_nonneg _)
      (by positivity)) (le_of_eq ?_)
    have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_sub (by omega : k ≤ m)]
    field_simp
  have src : ∀ k, 1 ≤ k → k < n →
      (q (k - 1)).IsFin → |(q (k - 1)).val| ≤ 10067 / 10000 + 1 / 10 ^ 9 →
      (q k).IsFin → |(q k).val| ≤ 10067 / 10000 + 1 / 10 ^ 9 →
      (q (k + 1)).IsFin ∧ |s k| ≤ 15 * ((k + 1 : ℕ) : ℝ) * u * (10068 / 10000) ∧
        (|(q (k + 1)).val| ≤ 10067 / 10000 + 1 / 10 ^ 9 →
          |s k| ≤ (1101 / 100) * ((k + 1 : ℕ) : ℝ) * u * (10068 / 10000)) := by
    intro k hk1 hkn fm bm fk bk
    obtain ⟨fo, d₁, d₂, d₃, d₄, d₅, d₆, ρ, hd₁, hd₂, hd₃, hd₄, hd₅, hd₆, hρ, heq⟩ :=
      step_spec M (show k ≤ 60 by omega) hz (le_trans hx (by norm_num)) fm (le_trans bm (by norm_num))
        fk (le_trans bk (by norm_num)) (hstep k hk1 hkn)
    rw [← hxdef] at heq
    have c2 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 k
    have c2pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    set w := (q (k + 1)).val - ρ / ((k + 1 : ℕ) : ℝ) with hw
    have hw_eq : ((k + 1 : ℕ) : ℝ) * w = ((k + 1 : ℕ) : ℝ) * (q (k + 1)).val - ρ := by
      rw [hw, mul_sub, mul_div_cancel₀ _ c2pos.ne']
    have heq' : ((k + 1 : ℕ) : ℝ) * w =
        (((2 * k + 1 : ℕ) : ℝ) * x * (q k).val * (1 + d₁) * (1 + d₂) - (k : ℝ) * (q (k - 1)).val * (1 + d₃)) *
          ((1 + d₄) * (1 + d₅) * (1 + d₆)) := by
      rw [hw_eq, heq]; ring
    have es : s k = (((k + 1 : ℕ) : ℝ) * w -
        (((2 * k + 1 : ℕ) : ℝ) * x * (q k).val - (k : ℝ) * (q (k - 1)).val)) + ρ := by
      rw [hw_eq, hsdef]; ring
    have hρ' : |ρ| ≤ (1 / 100) * ((k + 1 : ℕ) : ℝ) * u * (10068 / 10000) := by
      refine hρ.trans (eta.trans ?_)
      have := mul_le_mul_of_nonneg_right c2 hu
      linarith
    have m0 : |(q (k - 1)).val| ≤ 10068 / 10000 := bm.trans (by norm_num)
    have m1 : |(q k).val| ≤ 10068 / 10000 := bk.trans (by norm_num)
    have tri : |s k| ≤ |((k + 1 : ℕ) : ℝ) * w -
        (((2 * k + 1 : ℕ) : ℝ) * x * (q k).val - (k : ℝ) * (q (k - 1)).val)| + |ρ| := by
      rw [es]; exact abs_add_le _ _
    have d' := dsmall (by omega)
    refine ⟨fo, ?_, fun bo => ?_⟩
    · have := source_crude_bound (show k ≤ 60 by omega) delta_nonneg d' (by norm_num) hz_bd m0 m1
        hd₁ hd₂ hd₃ hd₄ hd₅ hd₆ heq'
      have p0 : 0 ≤ ((k + 1 : ℕ) : ℝ) * u := mul_nonneg c2pos.le hu
      linarith
    · have mw : |w| ≤ 10068 / 10000 := by
        have h1 : |ρ / ((k + 1 : ℕ) : ℝ)| ≤ |ρ| := by
          rw [abs_div, Nat.abs_cast]; exact div_le_self (abs_nonneg _) c2
        refine (abs_sub _ _).trans ?_
        linarith
      have := source_sharp_bound hk1 delta_nonneg d' (by norm_num) hz_bd m0 m1 mw
        hd₁ hd₂ hd₃ hd₄ hd₅ hd₆ heq'
      linarith
  have bounded : ∀ j, j ≤ n → (q j).IsFin ∧ |(q j).val| ≤ 10067 / 10000 + 1 / 10 ^ 9 := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      match j, ih, hj with
      | 0, _, _ =>
        rw [q0]
        exact ⟨isFin_float64One, by rw [val_float64One, abs_one]; norm_num⟩
      | 1, _, _ =>
        rw [q1]
        exact ⟨hz, by rw [← hxdef]; linarith⟩
      | j + 2, ih, hj =>
        have srck := fun k (hk1 : 1 ≤ k) (hk : k < j + 2) =>
          src k hk1 (by omega) (ih (k - 1) (by omega) (by omega)).1 (ih (k - 1) (by omega) (by omega)).2
            (ih k hk (by omega)).1 (ih k hk (by omega)).2
        have fin := (srck (j + 1) (by omega) (by omega)).1
        refine ⟨fin, ?_⟩
        have he := total 15 (by norm_num) (j + 2) hj (fun k hk1 hk => (srck k hk1 hk).2.1)
        have hm : (((j + 2 : ℕ) : ℝ)) ≤ 60 := by exact_mod_cast (show j + 2 ≤ 60 by omega)
        have hm1 : (1 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ j + 2 by omega)
        have hmm : ((j + 2 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) - 1) / 2 ≤ 1800 := by nlinarith
        have he' : |e (j + 2)| ≤ 1 / 10 ^ 9 := by
          refine he.trans (le_trans (mul_le_mul_of_nonneg_left hmm (by positivity)) ?_)
          have := u_le
          linarith
        have split : (q (j + 2)).val = legendreExact x (j + 2) + e (j + 2) := by simp [hedef]
        rw [split]
        exact (abs_add_le _ _).trans (add_le_add (hP (j + 2) hj) he')
  have hm : m.val ≤ n := by have := m.isLt; omega
  have sharp : ∀ k, 1 ≤ k → k < m.val →
      |s k| ≤ (1101 / 100) * ((k + 1 : ℕ) : ℝ) * u * (10068 / 10000) := fun k hk1 hk =>
    (src k hk1 (by omega) (bounded (k - 1) (by omega)).1 (bounded (k - 1) (by omega)).2
      (bounded k (by omega)).1 (bounded k (by omega)).2).2.2 (bounded (k + 1) (by omega)).2
  have he := total (1101 / 100) (by norm_num) m.val hm sharp
  have hmm : (0 : ℝ) ≤ (m.val : ℝ) * ((m.val : ℝ) - 1) := by
    rcases Nat.eq_zero_or_pos m.val with h0 | h0
    · simp [h0]
    · have : (1 : ℝ) ≤ (m.val : ℝ) := by exact_mod_cast h0
      exact mul_nonneg (by linarith) (by linarith)
  rw [hout]
  refine ⟨(bounded m.val hm).1, ?_, (hP m.val hm).trans (by norm_num)⟩
  change |e m.val| ≤ _
  refine he.trans ?_
  have := mul_nonneg hmm hu
  linarith

/-- The assumptions can be met: two steps at `z = 1`. -/
example (M : ArithModel) : ∃ out, out ∈ legendre M (fun _ : Unit => float64One) 2 ∧ (out () 2).IsFin := by
  obtain ⟨out, h⟩ := legendre.exists_result M (fun _ : Unit => float64One) 2
  have c := legendre.contract M (fun _ : Unit => float64One) 2 0 (by norm_num) (by norm_num) le_rfl (by simp) h ()
  exact ⟨out, h, (c.1 isFin_float64One (by simp [val_float64One]) 2).1⟩

/-! ### `gauss_on_card` -/

/-- `gauss_on_card`, lines 52-60: the nodes and the weights on `[-1, 1]`, one rounding each. `Y k` and `W k` are the Arb
numbers `2v-1` and `2v` of lines 57-58 (300 bits); `float` of a midpoint errs by a relative `1.01 u` (L3). The move to
the card and the store `_GAUSS_RULES` are glue, `Assumptions.md` N27. -/
noncomputable irreducible_def gauss_on_card {N : ℕ} (Y W : Fin N → Arb) :
    Prog ((Fin N → Float64Val) × (Fin N → Float64Val)) := do
  let nodes ← Prog.each fun k => Lib.rel True (1.01 * u) (Y k).mid
  let weights ← Prog.each fun k => Lib.rel True (1.01 * u) (W k).mid
  pure (nodes, weights)

theorem gauss_on_card.exists_result {N : ℕ} (Y W : Fin N → Arb) : ∃ r, r ∈ gauss_on_card Y W := by
  rw [gauss_on_card_def]
  have h : u ≤ 1.01 * u := by linarith [u_nonneg]
  exact Prog.exists_bind (Prog.exists_each fun _ => Lib.exists_rel h) fun _ _ =>
    Prog.exists_bind (Prog.exists_each fun _ => Lib.exists_rel h) fun _ _ => Prog.exists_pure _

/-- The midpoint of a narrow ball around `y`, as a double. -/
private lemma near {a : Arb} {y : ℝ} (h : a.Contains y) (narrow : a.rad ≤ 1.01 * 2 ^ (-60 : ℤ) * |y|)
    (lo : (2 : ℝ) ^ (-1000 : ℤ) ≤ |y|) (hi : |y| ≤ 2) {f : Float64Val} (hf : f ∈ Lib.rel True (1.01 * u) a.mid) :
    f.IsFin ∧ |f.val - y| ≤ 2 * u * |y| := by
  have hu := u_nonneg
  have y0 := abs_nonneg y
  have small : (1.01 : ℝ) * 2 ^ (-60 : ℤ) ≤ u / 100 * 2 := by unfold u; norm_num
  have r1 : a.rad ≤ u / 50 * |y| := by
    refine narrow.trans (mul_le_mul_of_nonneg_right (small.trans (le_of_eq (by ring))) y0)
  have r2 : a.rad ≤ |y| / 2 := by
    refine r1.trans ?_
    have := mul_le_mul_of_nonneg_right u_le y0
    linarith
  have dm : |a.mid - y| ≤ a.rad := by rw [abs_sub_comm]; exact h
  have m1 : |a.mid| ≤ |y| + a.rad := by
    have := abs_sub_abs_le_abs_sub a.mid y
    linarith
  have m2 : |y| - a.rad ≤ |a.mid| := by
    have := abs_sub_abs_le_abs_sub y a.mid
    rw [abs_sub_comm] at this
    linarith
  have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ |a.mid| := by
    have h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-1000 : ℤ) / 2 := by
      rw [le_div_iff₀ two_pos, ← zpow_add_one₀ two_ne_zero]
      exact zpow_le_zpow_right₀ one_le_two (by norm_num)
    linarith
  have top : |a.mid| ≤ omegaMax / 2 := by
    have := two_zpow_le_omegaMax (e := 3) (by norm_num)
    have e8 : (2 : ℝ) ^ (3 : ℤ) = 8 := by norm_num
    linarith
  obtain ⟨ff, er⟩ := hf trivial (Or.inr normal) top
  refine ⟨ff, ?_⟩
  have tri := abs_sub_le f.val a.mid y
  have h1 : 1.01 * u * |a.mid| ≤ 1.01 * u * (|y| + |y| / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2 : 1.01 * u * |a.mid| ≤ 1.01 * u * (|y| + u / 50 * |y|) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h3 : u * |y| * u ≤ u * |y| * (1 / 10 ^ 15) := mul_le_mul_of_nonneg_left u_le (mul_nonneg hu y0)
  have h4 := mul_nonneg hu y0
  linarith

/-- The page's `gauss_on_card`. `x k` and `c k` are the exact nodes on `[-1, 1]` and their weights.
* `nodes`, `weights`, `narrow*`: what the page assumes about the Arb numbers (contract of `gauss_legendre_01`,
  `orbit/tables.py:75-82`, and L4). The factor `1.01` allows to take the radius relative to the midpoint.
* `gaps`, `inner`, `size`: facts about the Gauss-Legendre rule that are not proved here (page, `gauss_on_card`,
  Assumes, last point). -/
theorem gauss_on_card.contract {N : ℕ} {Y W : Fin N → Arb} {x c : Fin N → ℝ}
    (nodes : ∀ k, (Y k).Contains (x k)) (weights : ∀ k, (W k).Contains (c k))
    (narrowY : ∀ k, (Y k).rad ≤ 1.01 * 2 ^ (-60 : ℤ) * |x k|)
    (narrowW : ∀ k, (W k).rad ≤ 1.01 * 2 ^ (-60 : ℤ) * c k)
    (gaps : ∀ j k, j < k → x j + 8 * u ≤ x k)
    (inner : ∀ k, (2 : ℝ) ^ (-1000 : ℤ) ≤ |x k| ∧ |x k| ≤ 1 - 8 * u)
    (size : ∀ k, (2 : ℝ) ^ (-1000 : ℤ) ≤ c k ∧ c k ≤ 2)
    {out : (Fin N → Float64Val) × (Fin N → Float64Val)} (h : out ∈ gauss_on_card Y W) :
    StrictMono (fun k => (out.1 k).val) ∧
    (∀ k, (out.1 k).IsFin ∧ |(out.1 k).val - x k| ≤ 2 * u * |x k| ∧ |(out.1 k).val| < 1) ∧
    (∀ k, (out.2 k).IsFin ∧ |(out.2 k).val - c k| ≤ 2 * u * c k ∧ 0 < (out.2 k).val) := by
  rw [gauss_on_card_def] at h
  obtain ⟨a, ha, h⟩ := Prog.mem_bind.1 h
  obtain ⟨b, hb, h⟩ := Prog.mem_bind.1 h
  have e : out = (a, b) := h
  subst e
  have hu := u_nonneg
  have hu1 := u_le
  have hx : ∀ k, (a k).IsFin ∧ |(a k).val - x k| ≤ 2 * u * |x k| := fun k =>
    near (nodes k) (narrowY k) (inner k).1 (by linarith [(inner k).2]) (ha k)
  have c0 : ∀ k, 0 < c k := fun k => lt_of_lt_of_le (zpow_pos two_pos _) (size k).1
  have hc : ∀ k, (b k).IsFin ∧ |(b k).val - c k| ≤ 2 * u * c k := by
    intro k
    have ac : |c k| = c k := abs_of_pos (c0 k)
    have := near (weights k) (by rw [ac]; exact narrowW k) (by rw [ac]; exact (size k).1)
      (by rw [ac]; exact (size k).2) (hb k)
    rwa [ac] at this
  have near1 : ∀ k, |(a k).val - x k| ≤ 2 * u := fun k =>
    (hx k).2.trans (mul_le_of_le_one_right (by positivity) (by linarith [(inner k).2]))
  refine ⟨fun j k jk => ?_, fun k => ⟨(hx k).1, (hx k).2, ?_⟩, fun k => ⟨(hc k).1, (hc k).2, ?_⟩⟩
  · change (a j).val < (a k).val
    have h1 := (abs_le.1 (near1 j)).2
    have h2 := (abs_le.1 (near1 k)).1
    have h3 := gaps j k jk
    have u0 : 0 < u := u_pos
    linarith
  · have h1 := abs_sub_abs_le_abs_sub (a k).val (x k)
    have h2 := near1 k
    have h3 := (inner k).2
    have u0 : 0 < u := u_pos
    linarith
  · have h1 := (abs_le.1 (hc k).2).1
    have h2 : 0 < (1 - 2 * u) * c k := mul_pos (by linarith) (c0 k)
    linarith

/-- The assumptions can be met: two nodes. -/
example : ∃ (Y W : Fin 2 → Arb) (out : (Fin 2 → Float64Val) × (Fin 2 → Float64Val)),
    out ∈ gauss_on_card Y W ∧ StrictMono (fun k => (out.1 k).val) := by
  let x : Fin 2 → ℝ := ![-(1 / 2), 1 / 2]
  let Y : Fin 2 → Arb := fun k => ⟨x k, 0, le_rfl⟩
  let W : Fin 2 → Arb := fun _ => ⟨1, 0, le_rfl⟩
  obtain ⟨out, h⟩ := gauss_on_card.exists_result Y W
  have tiny : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2 :=
    le_trans (zpow_le_zpow_right₀ one_le_two (show (-1000 : ℤ) ≤ -1 by norm_num)) (by norm_num)
  have hu := u_le
  have ax : ∀ k, |x k| = 1 / 2 := by
    intro k; fin_cases k <;> norm_num [x, abs_of_pos, abs_of_neg]
  have c := gauss_on_card.contract (Y := Y) (W := W) (x := x) (c := fun _ => 1)
    (fun k => by change |x k - x k| ≤ (0 : ℝ); simp) (fun _ => by change |(1 : ℝ) - 1| ≤ (0 : ℝ); simp)
    (fun k => mul_nonneg (by positivity) (abs_nonneg _)) (fun _ => by change (0 : ℝ) ≤ _ * 1; positivity)
    (fun j k jk => by
      fin_cases j <;> fin_cases k <;> simp [x] at jk ⊢
      linarith)
    (fun k => by rw [ax k]; exact ⟨tiny, by linarith⟩)
    (fun _ => ⟨tiny.trans (by norm_num), by norm_num⟩) h
  exact ⟨Y, W, out, h, c.1⟩

/-! ### `fit_residual` -/

/-- To be replaced by `Audit/Common`: the modulus of one entry `re + i im` of a complex array on the card
(`Assumptions.md`, section 8, L1). The page allows a relative error of `30 u`; `4 η` is allowed besides. A finite
modulus comes only from two finite parts. -/
def torch_abs (re im : Float64Val) : Prog Float64Val := Prog.any fun m =>
  m.IsFin → re.IsFin ∧ im.IsFin ∧ 0 ≤ m.val ∧
    |m.val - ‖(⟨re.val, im.val⟩ : ℂ)‖| ≤ 30 * u * ‖(⟨re.val, im.val⟩ : ℂ)‖ + 4 * etaMin

/-- `fit_residual`, lines 440-445, one entry (one node, one label, one component). `Vre + i Vim` is the entry of `V`,
`Rre + i Rim` that of `refit`, the others are the entries of the arrays of the same names. -/
noncomputable def fit_residual (M : ArithModel) (Vre Vim Rre Rim Rd prefactor sum_c shift : Float64Val)
    (D_t D_x : ℕ) : Prog Float64Val := do
  let ops : ℕ := 8 * (D_t * D_t + D_x * D_x) + 100
  let per_node := M.mul_rn (M.mul_rn prefactor sum_c) (M.add_rn shift (lit M ((ops : ℝ) * u)))
  let m ← torch_abs (M.sub_rn Vre Rre) (M.sub_rn Vim Rim)
  let gap := M.add_rn (M.mul_rn m (lit M (1 + 8 * u))) Rd
  pure (M.add_rn gap per_node)

/-- Line 622: the stored node `t` of a polar cell between the breaks `t0`, `t1`, from the stored Gauss node `x`. -/
noncomputable def node_t (M : ArithModel) (t0 t1 x : Float64Val) : Float64Val :=
  M.add_rn (M.div_rn (M.add_rn t0 t1) (lit M 2)) (M.mul_rn (M.div_rn (M.sub_rn t1 t0) (lit M 2)) x)

/-- Line 623: the stored factor `(1 - t)^2 / t`. -/
noncomputable def node_prefactor (M : ArithModel) (t : Float64Val) : Float64Val :=
  M.div_rn (M.mul_rn (M.sub_rn float64One t) (M.sub_rn float64One t)) t

/-- Line 635: the stored number `(1 - t) t`, of which the smallest over the nodes is taken. -/
noncomputable def node_p (M : ArithModel) (t : Float64Val) : Float64Val := M.mul_rn (M.sub_rn float64One t) t

/-- The exact node: `mid + half * τ`. -/
noncomputable def node_exact (t0 t1 τ : ℝ) : ℝ := (t0 + t1) / 2 + (t1 - t0) / 2 * τ

/-- A sum of products of a real and a complex array, by the card: the bound of conclusion (P) of
`batched_product` (`arith/fma_products.py:80-123`), "complex times real", for the modulus. It restates
`arith.fma_products.BoundP.one_real` (which speaks of each part); no lemma links the two here: the bound is a
hypothesis of `fit_residual.contract`. -/
def ProductSum {ι : Type} [Fintype ι] (a : ι → ℝ) (b : ι → ℂ) (y : ℂ) : Prop :=
  ‖y - ∑ i, (a i : ℂ) * b i‖ ≤
    (Fintype.card ι * u / (1 - Fintype.card ι * u)) * (∑ i, |a i| * ‖b i‖) + 3 * Fintype.card ι * etaMin

/-- Line 634 before the factor `prefactor`: the value `X` of `Σ_ab Pt_a C_ab Px_b` in one of the three possible orders
of the two products (the order is not known, L2). -/
def RefitProduct (M : ArithModel) {m n : ℕ} (Pt : Fin m → ℝ) (Px : Fin n → ℝ) (C : Fin m → Fin n → ℂ) (X : ℂ) : Prop :=
  (∃ Y : Fin n → ℂ, (∀ b, ProductSum Pt (fun a => C a b) (Y b)) ∧ ProductSum Px Y X) ∨
  (∃ Y : Fin m → ℂ, (∀ a, ProductSum Px (C a) (Y a)) ∧ ProductSum Pt Y X) ∨
  ProductSum (fun p : Fin m × Fin n => (lit M (Pt p.1 * Px p.2)).val) (fun p => C p.1 p.2) X

private lemma gamma_le {K : ℕ} (hK : K ≤ 3721) :
    0 ≤ (K : ℝ) * u / (1 - K * u) ∧ (K : ℝ) * u / (1 - K * u) ≤ (1001 / 1000) * (K * u) := by
  have hu := u_nonneg
  have k0 : (0 : ℝ) ≤ (K : ℝ) * u := mul_nonneg (Nat.cast_nonneg _) hu
  have k1 : (K : ℝ) * u ≤ 1 / 10000 := by
    have h1 : (K : ℝ) ≤ 3721 := by exact_mod_cast hK
    have := mul_le_mul h1 u_le hu (by norm_num : (0 : ℝ) ≤ 3721)
    linarith
  have d : (0 : ℝ) < 1 - K * u := by linarith
  refine ⟨div_nonneg k0 d.le, ?_⟩
  rw [div_le_iff₀ d]
  nlinarith

/-- Two products one after the other. -/
private lemma two_stage {m n : ℕ} (hm : m ≤ 61) (hn : n ≤ 61) (P : Fin m → ℝ) (Q : Fin n → ℝ)
    (C : Fin m → Fin n → ℂ) (Y : Fin n → ℂ) (X : ℂ) (hP : ∀ a, |P a| ≤ 1001 / 1000) (hQ : ∀ b, |Q b| ≤ 1001 / 1000)
    (first : ∀ b, ProductSum P (fun a => C a b) (Y b)) (second : ProductSum Q Y X) :
    ‖X - ∑ a, ∑ b, C a b * (P a : ℂ) * (Q b : ℂ)‖ ≤
      (101 / 100) * ((m : ℝ) + n) * u * (∑ a, ∑ b, ‖C a b‖) + 12000 * etaMin := by
  have hu := u_nonneg
  have e0 := etaMin_nonneg
  set S : ℝ := ∑ a, ∑ b, ‖C a b‖ with hS
  have S0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  unfold ProductSum at first second
  simp only [Fintype.card_fin] at first second
  obtain ⟨gm0, gm1⟩ := gamma_le (K := m) (by omega)
  obtain ⟨gn0, gn1⟩ := gamma_le (K := n) (by omega)
  set gm : ℝ := (m : ℝ) * u / (1 - m * u) with hgm
  set gn : ℝ := (n : ℝ) * u / (1 - n * u) with hgn
  have mr : (m : ℝ) ≤ 61 := by exact_mod_cast hm
  have nr : (n : ℝ) ≤ 61 := by exact_mod_cast hn
  have m0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
  have n0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  set B : ℝ := 1001 / 1000 with hB
  have B0 : (0 : ℝ) ≤ B := by rw [hB]; norm_num
  rw [hB] at gm1 gn1
  set A : Fin n → ℝ := fun b => ∑ a, |P a| * ‖C a b‖ with hA
  have A0 : ∀ b, 0 ≤ A b := fun b => Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (norm_nonneg _)
  have sumA : ∑ b, A b ≤ B * S := by
    rw [hS, Finset.sum_comm (f := fun (a : Fin m) (b : Fin n) => ‖C a b‖), Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hP a) (norm_nonneg _)
  -- the errors of the first product
  have d1 : ∀ b, ‖Y b - ∑ a, (P a : ℂ) * C a b‖ ≤ gm * A b + 3 * m * etaMin := first
  have y1 : ∀ b, ‖Y b‖ ≤ (1 + gm) * A b + 3 * m * etaMin := by
    intro b
    have h1 : ‖∑ a, (P a : ℂ) * C a b‖ ≤ A b := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => le_of_eq ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h2 := norm_le_norm_add_norm_sub' (Y b) (∑ a, (P a : ℂ) * C a b)
    linarith [d1 b]
  have s2 : ∑ b, |Q b| * ‖Y b‖ ≤ B * ((1 + gm) * (B * S) + n * (3 * m * etaMin)) := by
    have h1 : ∑ b, |Q b| * ‖Y b‖ ≤ ∑ b, B * ((1 + gm) * A b + 3 * m * etaMin) :=
      Finset.sum_le_sum fun b _ => mul_le_mul (hQ b) (y1 b) (norm_nonneg _) B0
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ B0)
    exact add_le_add (mul_le_mul_of_nonneg_left sumA (by linarith)) le_rfl
  have s3 : ‖∑ b, (Q b : ℂ) * Y b - ∑ a, ∑ b, C a b * (P a : ℂ) * (Q b : ℂ)‖ ≤
      B * (gm * (B * S) + n * (3 * m * etaMin)) := by
    have e : ∑ b, (Q b : ℂ) * Y b - ∑ a, ∑ b, C a b * (P a : ℂ) * (Q b : ℂ) =
        ∑ b, (Q b : ℂ) * (Y b - ∑ a, (P a : ℂ) * C a b) := by
      rw [Finset.sum_comm (f := fun a b => C a b * (P a : ℂ) * (Q b : ℂ)), ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [mul_sub, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [e]
    have h1 : ‖∑ b, (Q b : ℂ) * (Y b - ∑ a, (P a : ℂ) * C a b)‖ ≤ ∑ b, B * (gm * A b + 3 * m * etaMin) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hQ b) (d1 b) (norm_nonneg _) B0
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ B0)
    exact add_le_add (mul_le_mul_of_nonneg_left sumA gm0) le_rfl
  have tri := norm_sub_le_norm_sub_add_norm_sub X (∑ b, (Q b : ℂ) * Y b)
    (∑ a, ∑ b, C a b * (P a : ℂ) * (Q b : ℂ))
  have s4 := second.trans (add_le_add (mul_le_mul_of_nonneg_left s2 gn0) le_rfl)
  have total := tri.trans (add_le_add s4 s3)
  refine total.trans ?_
  -- numbers
  have gms : gm ≤ 1 / 10 ^ 12 := by
    have := mul_le_mul mr u_le hu (by norm_num : (0 : ℝ) ≤ 61)
    linarith
  have gns : gn ≤ 1 / 10 ^ 12 := by
    have := mul_le_mul nr u_le hu (by norm_num : (0 : ℝ) ≤ 61)
    linarith
  have rel : B * B * (gn * (1 + gm) + gm) ≤ (101 / 100) * ((m : ℝ) + n) * u := by
    have h1 : gn * (1 + gm) ≤ (1001 / 1000) * (n * u) * (1 + 1 / 10 ^ 12) :=
      mul_le_mul gn1 (by linarith) (by linarith) (mul_nonneg (by norm_num) (mul_nonneg n0 hu))
    have h2 := mul_nonneg m0 hu
    have h3 := mul_nonneg n0 hu
    rw [hB]
    linarith
  have mn : (n : ℝ) * (3 * m * etaMin) ≤ 11163 * etaMin := by
    have h1 : (n : ℝ) * m ≤ 61 * 61 := mul_le_mul nr mr m0 (by norm_num)
    have := mul_le_mul_of_nonneg_right h1 e0
    linarith
  have mn0 : 0 ≤ (n : ℝ) * (3 * m * etaMin) := mul_nonneg n0 (mul_nonneg (mul_nonneg (by norm_num) m0) e0)
  have under : B * (1 + gn) * ((n : ℝ) * (3 * m * etaMin)) + 3 * n * etaMin ≤ 12000 * etaMin := by
    have h1 : B * (1 + gn) ≤ 1002 / 1000 := by rw [hB]; linarith
    have h2 := mul_le_mul h1 mn mn0 (by norm_num : (0 : ℝ) ≤ 1002 / 1000)
    have h3 : 3 * (n : ℝ) * etaMin ≤ 183 * etaMin := mul_le_mul_of_nonneg_right (by linarith) e0
    refine (add_le_add h2 h3).trans ?_
    linarith
  have r := mul_le_mul_of_nonneg_right rel S0
  have split : gn * (B * ((1 + gm) * (B * S) + n * (3 * m * etaMin))) + 3 * n * etaMin +
      B * (gm * (B * S) + n * (3 * m * etaMin)) =
      B * B * (gn * (1 + gm) + gm) * S + (B * (1 + gn) * ((n : ℝ) * (3 * m * etaMin)) + 3 * n * etaMin) := by ring
  rw [split]
  exact add_le_add r under

/-- The error of the product in every order, and the error of the polynomials. -/
private lemma refit_error (M : ArithModel) {D_t D_x : ℕ} (t1 : 1 ≤ D_t) (t60 : D_t ≤ 60) (x1 : 1 ≤ D_x) (x60 : D_x ≤ 60)
    (Pt Pe : Fin (D_t + 1) → ℝ) (Px Qe : Fin (D_x + 1) → ℝ) (C : Fin (D_t + 1) → Fin (D_x + 1) → ℂ) (X : ℂ)
    (Pe1 : ∀ a, |Pe a| ≤ 1) (Qe1 : ∀ b, |Qe b| ≤ 1)
    (errt : ∀ a : Fin (D_t + 1), |Pt a - Pe a| ≤ (6.7 * (a.val : ℝ) ^ 2 - 4.7 * a.val) * u)
    (errx : ∀ b : Fin (D_x + 1), |Px b - Qe b| ≤ (6.7 * (b.val : ℝ) ^ 2 - 4.7 * b.val) * u)
    (run : RefitProduct M Pt Px C X) :
    ‖X - ∑ a, ∑ b, C a b * (Pe a : ℂ) * (Qe b : ℂ)‖ ≤
      (8 * ((D_t : ℝ) ^ 2 + (D_x : ℝ) ^ 2) + 10) * u * (∑ a, ∑ b, ‖C a b‖) + 12000 * etaMin := by
  have hu := u_nonneg
  have e0 := etaMin_nonneg
  set S : ℝ := ∑ a, ∑ b, ‖C a b‖ with hS
  have S0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have dt1 : (1 : ℝ) ≤ (D_t : ℝ) := by exact_mod_cast t1
  have dx1 : (1 : ℝ) ≤ (D_x : ℝ) := by exact_mod_cast x1
  have dt60 : (D_t : ℝ) ≤ 60 := by exact_mod_cast t60
  have dx60 : (D_x : ℝ) ≤ 60 := by exact_mod_cast x60
  -- the largest error of a polynomial value
  have grow : ∀ (D a : ℕ), 1 ≤ D → a ≤ D → 6.7 * (a : ℝ) ^ 2 - 4.7 * a ≤ 6.7 * (D : ℝ) ^ 2 - 4.7 * D := by
    intro D a hD ha
    have h1 : (a : ℝ) ≤ D := by exact_mod_cast ha
    have h2 : (1 : ℝ) ≤ D := by exact_mod_cast hD
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · subst h0
      have h3 := mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ D by linarith)
      have e : (D : ℝ) ^ 2 = D * D := sq _
      simp only [Nat.cast_zero]
      linarith
    · have h3 : (1 : ℝ) ≤ a := by exact_mod_cast h0
      have h4 := mul_nonneg (sub_nonneg.2 h1) (show (0 : ℝ) ≤ 6.7 * ((D : ℝ) + a) - 4.7 by linarith)
      have e : ((D : ℝ) - a) * (6.7 * ((D : ℝ) + a) - 4.7) =
          (6.7 * (D : ℝ) ^ 2 - 4.7 * D) - (6.7 * (a : ℝ) ^ 2 - 4.7 * a) := by ring
      linarith
  set δt : ℝ := (6.7 * (D_t : ℝ) ^ 2 - 4.7 * D_t) * u with hδt
  set δx : ℝ := (6.7 * (D_x : ℝ) ^ 2 - 4.7 * D_x) * u with hδx
  have et : ∀ a : Fin (D_t + 1), |Pt a - Pe a| ≤ δt := fun a =>
    (errt a).trans (mul_le_mul_of_nonneg_right (grow D_t a.val t1 (by have := a.isLt; omega)) hu)
  have ex : ∀ b : Fin (D_x + 1), |Px b - Qe b| ≤ δx := fun b =>
    (errx b).trans (mul_le_mul_of_nonneg_right (grow D_x b.val x1 (by have := b.isLt; omega)) hu)
  have δt0 : 0 ≤ δt := (abs_nonneg _).trans (et 0)
  have δx0 : 0 ≤ δx := (abs_nonneg _).trans (ex 0)
  have small : ∀ D : ℝ, 1 ≤ D → D ≤ 60 → (6.7 * D ^ 2 - 4.7 * D) * u ≤ 1 / 10 ^ 10 := by
    intro D h1 h2
    have e : D ^ 2 = D * D := sq _
    have h5 := mul_le_mul h2 h2 (show (0 : ℝ) ≤ D by linarith) (by norm_num : (0 : ℝ) ≤ 60)
    have h6 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ D by linarith)
    have h3 : 6.7 * D ^ 2 - 4.7 * D ≤ 30000 := by linarith
    have h4 : 0 ≤ 6.7 * D ^ 2 - 4.7 * D := by linarith
    have := mul_le_mul h3 u_le hu (by norm_num : (0 : ℝ) ≤ 30000)
    linarith
  have δts : δt ≤ 1 / 10 ^ 10 := small _ dt1 dt60
  have δxs : δx ≤ 1 / 10 ^ 10 := small _ dx1 dx60
  have big : ∀ (p q d : ℝ), |q| ≤ 1 → |p - q| ≤ d → d ≤ 1 / 10 ^ 10 → |p| ≤ 1001 / 1000 := by
    intro p q d h1 h2 h3
    have := abs_sub_abs_le_abs_sub p q
    linarith
  have Pb : ∀ a, |Pt a| ≤ 1001 / 1000 := fun a => big _ _ _ (Pe1 a) (et a) δts
  have Qb : ∀ b, |Px b| ≤ 1001 / 1000 := fun b => big _ _ _ (Qe1 b) (ex b) δxs
  -- stored polynomials against exact polynomials
  have poly : ‖∑ a, ∑ b, C a b * (Pt a : ℂ) * (Px b : ℂ) - ∑ a, ∑ b, C a b * (Pe a : ℂ) * (Qe b : ℂ)‖ ≤
      (δt * (1001 / 1000) + δx) * S := by
    rw [← Finset.sum_sub_distrib, hS, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    have e : C a b * (Pt a : ℂ) * (Px b : ℂ) - C a b * (Pe a : ℂ) * (Qe b : ℂ) =
        C a b * ((((Pt a - Pe a) * Px b + Pe a * (Px b - Qe b) : ℝ)) : ℂ) := by
      push_cast; ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul (et a) (Qb b) (abs_nonneg _) δt0
    · rw [abs_mul]
      exact (mul_le_mul (Pe1 a) (ex b) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
  set κ : ℝ := (8 * ((D_t : ℝ) ^ 2 + (D_x : ℝ) ^ 2) + 10) * u with hκ
  have finish : ∀ r : ℝ, ‖X - ∑ a, ∑ b, C a b * (Pt a : ℂ) * (Px b : ℂ)‖ ≤ r * S + 12000 * etaMin →
      r + (δt * (1001 / 1000) + δx) ≤ κ →
      ‖X - ∑ a, ∑ b, C a b * (Pe a : ℂ) * (Qe b : ℂ)‖ ≤ κ * S + 12000 * etaMin := by
    intro r h1 h2
    have tri := norm_sub_le_norm_sub_add_norm_sub X (∑ a, ∑ b, C a b * (Pt a : ℂ) * (Px b : ℂ))
      (∑ a, ∑ b, C a b * (Pe a : ℂ) * (Qe b : ℂ))
    have := mul_le_mul_of_nonneg_right h2 S0
    linarith
  have mr : ((D_t + 1 : ℕ) : ℝ) = (D_t : ℝ) + 1 := by push_cast; ring
  have nr : ((D_x + 1 : ℕ) : ℝ) = (D_x : ℝ) + 1 := by push_cast; ring
  have tsq : (D_t : ℝ) ≤ (D_t : ℝ) ^ 2 := le_self_pow₀ dt1 two_ne_zero
  have xsq : (D_x : ℝ) ≤ (D_x : ℝ) ^ 2 := le_self_pow₀ dx1 two_ne_zero
  have twoWay : (101 / 100) * (((D_t + 1 : ℕ) : ℝ) + ((D_x + 1 : ℕ) : ℝ)) * u + (δt * (1001 / 1000) + δx) ≤ κ := by
    have h : (101 / 100) * (((D_t : ℝ) + 1) + ((D_x : ℝ) + 1)) +
        ((6.7 * (D_t : ℝ) ^ 2 - 4.7 * D_t) * (1001 / 1000) + (6.7 * (D_x : ℝ) ^ 2 - 4.7 * D_x)) ≤
        8 * ((D_t : ℝ) ^ 2 + (D_x : ℝ) ^ 2) + 10 := by linarith
    have := mul_le_mul_of_nonneg_right h hu
    rw [hκ, hδt, hδx, mr, nr]
    linarith
  rcases run with ⟨Y, first, second⟩ | ⟨Y, first, second⟩ | direct
  · exact finish _ (two_stage (by omega) (by omega) Pt Px C Y X Pb Qb first second) twoWay
  · have h := two_stage (m := D_x + 1) (n := D_t + 1) (by omega) (by omega) Px Pt (fun b a => C a b) Y X Qb Pb
      first second
    have e : ∑ b, ∑ a, C a b * (Px b : ℂ) * (Pt a : ℂ) = ∑ a, ∑ b, C a b * (Pt a : ℂ) * (Px b : ℂ) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have eS : ∑ b, ∑ a, ‖C a b‖ = S := by rw [hS, Finset.sum_comm]
    rw [e, eS, add_comm ((D_x + 1 : ℕ) : ℝ)] at h
    exact finish _ h twoWay
  · -- the products `Pt_a Px_b` first, then one sum
    unfold ProductSum at direct
    set K : Fin (D_t + 1) × Fin (D_x + 1) → ℝ := fun p => (lit M (Pt p.1 * Px p.2)).val with hK
    set N : ℕ := Fintype.card (Fin (D_t + 1) × Fin (D_x + 1)) with hN
    have eN : N = (D_t + 1) * (D_x + 1) := by simp [hN]
    have N3721 : N ≤ 3721 := by
      rw [eN]
      exact (Nat.mul_le_mul (show D_t + 1 ≤ 61 by omega) (show D_x + 1 ≤ 61 by omega))
    obtain ⟨g0, g1⟩ := gamma_le N3721
    set g : ℝ := (N : ℝ) * u / (1 - N * u) with hg
    have Kerr : ∀ p : Fin (D_t + 1) × Fin (D_x + 1), |K p - Pt p.1 * Px p.2| ≤ (1003 / 1000) * u + etaMin ∧
        |K p| ≤ 101 / 100 := by
      intro p
      have prod : |Pt p.1 * Px p.2| ≤ 1003 / 1000 := by
        rw [abs_mul]
        exact (mul_le_mul (Pb p.1) (Qb p.2) (abs_nonneg _) (by norm_num)).trans (by norm_num)
      have two : |Pt p.1 * Px p.2| ≤ ((2 : ℕ) : ℝ) := prod.trans (by norm_num)
      have v := (round_fin M (m := 2) (by omega) two).2.1
      have er := abs_rn_sub_le M (Pt p.1 * Px p.2)
      have h1 := mul_le_mul_of_nonneg_left prod hu
      have h2 : |K p - Pt p.1 * Px p.2| ≤ (1003 / 1000) * u + etaMin := by
        rw [hK]
        dsimp only
        rw [v]
        linarith
      refine ⟨h2, ?_⟩
      have h3 := abs_sub_abs_le_abs_sub (K p) (Pt p.1 * Px p.2)
      have h4 : etaMin ≤ 1 / 10 ^ 6 := by
        refine (zpow_le_zpow_right₀ one_le_two (show (-1074 : ℤ) ≤ -20 by norm_num)).trans ?_
        norm_num
      have := u_le
      linarith
    have sumC : ∑ p : Fin (D_t + 1) × Fin (D_x + 1), ‖C p.1 p.2‖ = S := by rw [hS, Fintype.sum_prod_type]
    have s1 : ∑ p, |K p| * ‖C p.1 p.2‖ ≤ (101 / 100) * S := by
      rw [← sumC, Finset.mul_sum]
      exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (Kerr p).2 (norm_nonneg _)
    have s2 : ‖∑ p, (K p : ℂ) * C p.1 p.2 - ∑ a, ∑ b, C a b * (Pt a : ℂ) * (Px b : ℂ)‖ ≤
        ((1003 / 1000) * u + etaMin) * S := by
      have e : ∑ a, ∑ b, C a b * (Pt a : ℂ) * (Px b : ℂ) =
          ∑ p : Fin (D_t + 1) × Fin (D_x + 1), C p.1 p.2 * (Pt p.1 : ℂ) * (Px p.2 : ℂ) := by
        rw [Fintype.sum_prod_type]
      rw [e, ← Finset.sum_sub_distrib, ← sumC, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
      have e' : (K p : ℂ) * C p.1 p.2 - C p.1 p.2 * (Pt p.1 : ℂ) * (Px p.2 : ℂ) =
          (((K p - Pt p.1 * Px p.2 : ℝ)) : ℂ) * C p.1 p.2 := by
        push_cast; ring
      rw [e', norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (Kerr p).1 (norm_nonneg _)
    have d := direct.trans (add_le_add (mul_le_mul_of_nonneg_left s1 g0) le_rfl)
    have tri := norm_sub_le_norm_sub_add_norm_sub X (∑ p, (K p : ℂ) * C p.1 p.2)
      (∑ a, ∑ b, C a b * (Pt a : ℂ) * (Px b : ℂ))
    refine finish (g * (101 / 100) + ((1003 / 1000) * u + etaMin)) ?_ ?_
    · have under : 3 * (N : ℝ) * etaMin ≤ 12000 * etaMin :=
        mul_le_mul_of_nonneg_right (by
          have : (N : ℝ) ≤ 3721 := by exact_mod_cast N3721
          linarith) e0
      have h := tri.trans (add_le_add d s2)
      linarith
    · have etau : etaMin ≤ u / 1000 := by
        have h1 : etaMin ≤ (2 : ℝ) ^ (-80 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
        refine h1.trans ?_
        unfold u; norm_num
      have Nr : (N : ℝ) = ((D_t : ℝ) + 1) * ((D_x : ℝ) + 1) := by rw [eN]; push_cast; ring
      have h : (N : ℝ) * (101203 / 100000) + 1005 / 1000 +
          ((6.7 * (D_t : ℝ) ^ 2 - 4.7 * D_t) * (1001 / 1000) + (6.7 * (D_x : ℝ) ^ 2 - 4.7 * D_x)) ≤
          8 * ((D_t : ℝ) ^ 2 + (D_x : ℝ) ^ 2) + 10 := by
        have am : 2 * ((D_t : ℝ) * D_x) ≤ (D_t : ℝ) ^ 2 + (D_x : ℝ) ^ 2 := by
          have h1 := sq_nonneg ((D_t : ℝ) - D_x)
          have e : ((D_t : ℝ) - D_x) ^ 2 = (D_t : ℝ) ^ 2 + (D_x : ℝ) ^ 2 - 2 * ((D_t : ℝ) * D_x) := by ring
          linarith
        have eN' : ((D_t : ℝ) + 1) * ((D_x : ℝ) + 1) = (D_t : ℝ) * D_x + D_t + D_x + 1 := by ring
        rw [Nr, eN']
        linarith
      have g2 : g * (101 / 100) ≤ (N : ℝ) * (101203 / 100000) * u := by
        have := mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hu
        linarith
      have := mul_le_mul_of_nonneg_right h hu
      rw [hκ, hδt, hδx]
      linarith

private lemma mul_close {x y a b : ℝ} (hx : |x - 1| ≤ a) (hy : |y - 1| ≤ b) : |x * y - 1| ≤ a + b + a * b := by
  have e : x * y - 1 = (x - 1) + (y - 1) + (x - 1) * (y - 1) := by ring
  have h1 := abs_add_le ((x - 1) + (y - 1)) ((x - 1) * (y - 1))
  have h2 := abs_add_le (x - 1) (y - 1)
  have h3 := mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  rw [abs_mul] at h1
  rw [e]
  linarith

private lemma mul_step {x y a b : ℝ} (hx : |x - 1| ≤ a) (hy : |y - 1| ≤ b) (ha : a ≤ 1 / 1000) (hb : 0 ≤ b) :
    |x * y - 1| ≤ a + 1001 / 1000 * b := by
  have h := mul_le_mul_of_nonneg_right ha hb
  exact (mul_close hx hy).trans (by linarith)

private lemma eta_tiny : etaMin ≤ u / 10 ^ 6 := by
  have h1 : etaMin ≤ (2 : ℝ) ^ (-100 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
  refine h1.trans ?_
  unfold u; norm_num

private lemma normal_of {y : ℝ} (hy : (1 : ℝ) / 10 ^ 30 ≤ y) : (2 : ℝ) ^ (-1022 : ℤ) ≤ y := by
  refine (zpow_le_zpow_right₀ one_le_two (show (-1022 : ℤ) ≤ -100 by norm_num)).trans (le_trans ?_ hy)
  norm_num

private lemma rn_factor (M : ArithModel) {y : ℝ} (hy : (1 : ℝ) / 10 ^ 30 ≤ y) : |M.rn y / y - 1| ≤ u := by
  have y0 : 0 < y := lt_of_lt_of_le (by norm_num) hy
  have h := rn_rel_err_pos M (normal_of hy)
  have e : M.rn y / y - 1 = (M.rn y - y) / y := by field_simp
  rw [e, abs_div, abs_of_pos y0, div_le_iff₀ y0]
  exact h

private lemma round_err (M : ArithModel) {y b : ℝ} (h : |y| ≤ b) : |M.rn y - y| ≤ u * b + etaMin := by
  have h1 := abs_rn_sub_le M y
  have h2 := mul_le_mul_of_nonneg_left h u_nonneg
  linarith [etaMin_nonneg]

/-- A difference, a sum or a product of two finite numbers that is finite is one rounding of the exact value. -/
private lemma add_val (M : ArithModel) {a b : Float64Val} (h : (M.add_rn a b).IsFin) :
    (M.add_rn a b).val = M.rn (a.val + b.val) := by
  obtain ⟨ha, hb⟩ := add_rn_isFin_args M h
  have e : M.add_rn a b = lit M (a.val + b.val) := add_rn_finite M ha hb
  rw [e] at h ⊢
  exact roundRNVal_val M h

private lemma sub_val (M : ArithModel) {a b : Float64Val} (h : (M.sub_rn a b).IsFin) :
    (M.sub_rn a b).val = M.rn (a.val - b.val) := by
  obtain ⟨ha, hb⟩ := sub_rn_isFin_args M h
  have e : M.sub_rn a b = lit M (a.val - b.val) := sub_rn_finite M ha hb
  rw [e] at h ⊢
  exact roundRNVal_val M h

private lemma mul_val (M : ArithModel) {a b : Float64Val} (h : (M.mul_rn a b).IsFin) :
    (M.mul_rn a b).val = M.rn (a.val * b.val) := by
  obtain ⟨ha, hb⟩ := mul_rn_isFin_args M h
  have e : M.mul_rn a b = lit M (a.val * b.val) := mul_rn_finite M ha hb
  rw [e] at h ⊢
  exact roundRNVal_val M h

/-- Line 621 at one node: the stored `t`. -/
private lemma node_t_spec (M : ArithModel) {t0 t1 x : Float64Val} {τ t : ℝ} (f0 : t0.IsFin) (f1 : t1.IsFin)
    (order : 0 ≤ t0.val ∧ t0.val ≤ t1.val ∧ t1.val ≤ 1) (fx : x.IsFin) (node : |τ| ≤ 1)
    (near : |x.val - τ| ≤ 2 * u * |τ|) (ht : t = node_exact t0.val t1.val τ) :
    (node_t M t0 t1 x).IsFin ∧ |(node_t M t0 t1 x).val - t| ≤ 14 * u := by
  obtain ⟨o0, o01, o1⟩ := order
  have hu := u_nonneg
  have hu1 := u_le
  have e0 := etaMin_nonneg
  have etau := eta_tiny
  have two : (lit M 2).IsFin ∧ (lit M 2).val = 2 := by
    have h := whole M (m := 2) (by omega)
    rwa [Nat.cast_ofNat] at h
  have t2 : (2 : ℝ) ≠ 0 := two_ne_zero
  have s1 : (M.add_rn t0 t1).IsFin ∧ |(M.add_rn t0 t1).val| ≤ 2 ∧
      |(M.add_rn t0 t1).val - (t0.val + t1.val)| ≤ u * 2 + etaMin := by
    have b : |t0.val + t1.val| ≤ ((2 : ℕ) : ℝ) := by
      rw [abs_of_nonneg (by linarith)]; push_cast; linarith
    have h := round_fin M (m := 2) (by omega) b
    rw [show lit M (t0.val + t1.val) = M.add_rn t0 t1 from (add_rn_finite M f0 f1).symm] at h
    refine ⟨h.1, by simpa using h.2.2, ?_⟩
    rw [h.2.1]
    exact round_err M (by simpa using b)
  have s3 : (M.sub_rn t1 t0).IsFin ∧ |(M.sub_rn t1 t0).val| ≤ 1 ∧
      |(M.sub_rn t1 t0).val - (t1.val - t0.val)| ≤ u * 1 + etaMin := by
    have b : |t1.val - t0.val| ≤ ((1 : ℕ) : ℝ) := by
      rw [abs_of_nonneg (by linarith)]; push_cast; linarith
    have h := round_fin M (m := 1) (by omega) b
    rw [show lit M (t1.val - t0.val) = M.sub_rn t1 t0 from (sub_rn_finite M f1 f0).symm] at h
    refine ⟨h.1, by simpa using h.2.2, ?_⟩
    rw [h.2.1]
    exact round_err M (by simpa using b)
  have halve : ∀ (a : Float64Val) (m : ℕ) (c : ℝ), m ≤ 2 → a.IsFin → |a.val| ≤ 2 * m → |a.val / 2| ≤ c →
      (M.div_rn a (lit M 2)).IsFin ∧ |(M.div_rn a (lit M 2)).val| ≤ m ∧
        |(M.div_rn a (lit M 2)).val - a.val / 2| ≤ u * c + etaMin := by
    intro a m c hm ha hb hc
    have b : |a.val / 2| ≤ (m : ℝ) := by rw [abs_div, abs_two]; linarith
    have h := round_fin M (m := m) (by omega) b
    rw [show lit M (a.val / 2) = M.div_rn a (lit M 2) by
      rw [div_rn_finite M ha two.1 (by rw [two.2]; exact t2), two.2]; rfl] at h
    refine ⟨h.1, h.2.2, ?_⟩
    rw [h.2.1]
    exact round_err M hc
  have s2 := halve _ 2 1 le_rfl s1.1 (by push_cast; linarith [s1.2.1]) (by rw [abs_div, abs_two]; linarith [s1.2.1])
  have s4 := halve _ 1 1 (by omega) s3.1 (by push_cast; linarith [s3.2.1])
    (by rw [abs_div, abs_two]; linarith [s3.2.1])
  have es1 := s1.2.2
  have es3 := s3.2.2
  have eq1 : node_t M t0 t1 x =
      M.add_rn (M.div_rn (M.add_rn t0 t1) (lit M 2)) (M.mul_rn (M.div_rn (M.sub_rn t1 t0) (lit M 2)) x) := rfl
  rw [eq1]
  generalize M.div_rn (M.add_rn t0 t1) (lit M 2) = mid at s2 ⊢
  generalize M.div_rn (M.sub_rn t1 t0) (lit M 2) = half at s4 ⊢
  generalize M.add_rn t0 t1 = sm at s2 es1
  generalize M.sub_rn t1 t0 = df at s4 es3
  have emid : |mid.val - (t0.val + t1.val) / 2| ≤ 2 * u + 2 * etaMin := by
    have h1 := abs_sub_le mid.val (sm.val / 2) ((t0.val + t1.val) / 2)
    have h2 : |sm.val / 2 - (t0.val + t1.val) / 2| ≤ u + etaMin / 2 := by
      rw [← sub_div, abs_div, abs_two]
      linarith
    linarith [s2.2.2]
  have ehalf : |half.val - (t1.val - t0.val) / 2| ≤ 2 * u + 2 * etaMin := by
    have h1 := abs_sub_le half.val (df.val / 2) ((t1.val - t0.val) / 2)
    have h2 : |df.val / 2 - (t1.val - t0.val) / 2| ≤ u + etaMin := by
      rw [← sub_div, abs_div, abs_two]
      linarith
    linarith [s4.2.2]
  have xb : |x.val| ≤ 101 / 100 := by
    have h1 := abs_sub_abs_le_abs_sub x.val τ
    have h2 := mul_le_mul_of_nonneg_left node (show (0 : ℝ) ≤ 2 * u by linarith)
    linarith
  have hb : |half.val| ≤ 1 := by simpa using s4.2.1
  have mb : |mid.val| ≤ 2 := by simpa using s2.2.1
  have prod : |half.val * x.val| ≤ ((2 : ℕ) : ℝ) := by
    rw [abs_mul]
    exact (mul_le_mul hb xb (abs_nonneg _) zero_le_one).trans (by norm_num)
  have s5 : (M.mul_rn half x).IsFin ∧ |(M.mul_rn half x).val| ≤ 2 ∧
      |(M.mul_rn half x).val - half.val * x.val| ≤ u * 2 + etaMin := by
    have h := round_fin M (m := 2) (by omega) prod
    rw [show lit M (half.val * x.val) = M.mul_rn half x from (mul_rn_finite M s4.1 fx).symm] at h
    refine ⟨h.1, by simpa using h.2.2, ?_⟩
    rw [h.2.1]
    exact round_err M (by simpa using prod)
  have es5 := s5.2.2
  generalize M.mul_rn half x = pr at s5 es5 ⊢
  have eprod : |pr.val - (t1.val - t0.val) / 2 * τ| ≤ 6 * u := by
    have h1 := abs_sub_le pr.val (half.val * x.val) ((t1.val - t0.val) / 2 * τ)
    have e : half.val * x.val - (t1.val - t0.val) / 2 * τ =
        (half.val - (t1.val - t0.val) / 2) * x.val + (t1.val - t0.val) / 2 * (x.val - τ) := by ring
    have h2 := abs_add_le ((half.val - (t1.val - t0.val) / 2) * x.val) ((t1.val - t0.val) / 2 * (x.val - τ))
    rw [← e, abs_mul, abs_mul] at h2
    have h3 := mul_le_mul ehalf xb (abs_nonneg _) (show (0 : ℝ) ≤ 2 * u + 2 * etaMin by linarith)
    have h4 : |(t1.val - t0.val) / 2| ≤ 1 / 2 := by
      rw [abs_of_nonneg (by linarith)]; linarith
    have h5 : |x.val - τ| ≤ 2 * u := near.trans (mul_le_of_le_one_right (by linarith) node)
    have h6 := mul_le_mul h4 h5 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    linarith
  have sumb : |mid.val + pr.val| ≤ ((4 : ℕ) : ℝ) := by
    have h1 := abs_add_le mid.val pr.val
    have h2 := s5.2.1
    push_cast
    linarith
  have h := round_fin M (m := 4) (by omega) sumb
  rw [show lit M (mid.val + pr.val) = M.add_rn mid pr from (add_rn_finite M s2.1 s5.1).symm] at h
  refine ⟨h.1, ?_⟩
  have es6 := round_err M (show |mid.val + pr.val| ≤ 4 by simpa using sumb)
  rw [← h.2.1] at es6
  have h1 := abs_sub_le (M.add_rn mid pr).val (mid.val + pr.val) t
  have e : mid.val + pr.val - t =
      (mid.val - (t0.val + t1.val) / 2) + (pr.val - (t1.val - t0.val) / 2 * τ) := by
    rw [ht, node_exact]; ring
  have h2 := abs_add_le (mid.val - (t0.val + t1.val) / 2) (pr.val - (t1.val - t0.val) / 2 * τ)
  rw [← e] at h2
  linarith

/-- The exact node lies inside `(0, 1)`, not nearer to the ends than `t (1 - t)`. -/
private lemma node_inside {a b τ t : ℝ} (order : 0 ≤ a ∧ a ≤ b ∧ b ≤ 1) (node : |τ| ≤ 1)
    (ht : t = node_exact a b τ) (away : (1 : ℝ) / 10 ^ 10 ≤ t * (1 - t)) :
    0 < t ∧ 0 < 1 - t ∧ 1 / 10 ^ 10 ≤ t ∧ 1 / 10 ^ 10 ≤ 1 - t ∧ t * (1 - t) ≤ 1 / 4 := by
  obtain ⟨o0, o01, o1⟩ := order
  have T0 : (0 : ℝ) < t * (1 - t) := lt_of_lt_of_le (by norm_num) away
  have inside : 0 ≤ t := by
    have ab := abs_le.1 node
    have e : t = a * ((1 - τ) / 2) + b * ((1 + τ) / 2) := by rw [ht, node_exact]; ring
    rw [e]
    exact add_nonneg (mul_nonneg o0 (by linarith [ab.2])) (mul_nonneg (by linarith) (by linarith [ab.1]))
  have t_pos : 0 < t := by
    rcases inside.lt_or_eq with h | h
    · exact h
    · rw [← h] at T0; norm_num at T0
  have t_lt : 0 < 1 - t := by
    by_contra h
    exact absurd T0 (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos t_pos.le (le_of_not_gt h)))
  refine ⟨t_pos, t_lt, away.trans (mul_le_of_le_one_right t_pos.le (by linarith)),
    away.trans (mul_le_of_le_one_left t_lt.le (by linarith)), ?_⟩
  have h := sq_nonneg (t - 1 / 2)
  have e : (t - 1 / 2) ^ 2 = 1 / 4 - t * (1 - t) := by ring
  linarith

/-- `q = u / (t (1 - t))` is small. -/
private lemma q_small {T q : ℝ} (away : (1 : ℝ) / 10 ^ 10 ≤ T) (T4 : T ≤ 1 / 4) (hq : q = u / T) :
    0 ≤ q ∧ q * T = u ∧ q ≤ 2 / 10 ^ 6 ∧ 4 * u ≤ q := by
  have T0 : (0 : ℝ) < T := lt_of_lt_of_le (by norm_num) away
  have q0 : 0 ≤ q := hq ▸ div_nonneg u_nonneg T0.le
  have qT : q * T = u := by rw [hq]; exact div_mul_cancel₀ u T0.ne'
  refine ⟨q0, qT, ?_, ?_⟩
  · rw [hq, div_le_iff₀ T0]
    have h1 := mul_le_mul_of_nonneg_left away (show (0 : ℝ) ≤ 2 / 10 ^ 6 by norm_num)
    have h2 := u_lt_two
    linarith
  · have := mul_le_mul_of_nonneg_left T4 q0
    linarith

/-- The relative errors of the stored `t` and `1 - t`. -/
private lemma node_rel {t th q : ℝ} (t_pos : 0 < t) (t_lt : 0 < 1 - t) (qT : q * (t * (1 - t)) = u)
    (et : |th - t| ≤ 14 * u) :
    |(1 - th) / (1 - t) - 1| ≤ 14 * q * t ∧ |th / t - 1| ≤ 14 * q * (1 - t) := by
  constructor
  · have e : (1 - th) / (1 - t) - 1 = -(th - t) / (1 - t) := by
      have h := t_lt.ne'
      field_simp
      ring
    rw [e, abs_div, abs_neg, abs_of_pos t_lt, div_le_iff₀ t_lt]
    have : 14 * q * t * (1 - t) = 14 * u := by rw [← qT]; ring
    linarith
  · have e : th / t - 1 = (th - t) / t := by
      have h := t_pos.ne'
      field_simp
    rw [e, abs_div, abs_of_pos t_pos, div_le_iff₀ t_pos]
    have : 14 * q * (1 - t) * t = 14 * u := by rw [← qT]; ring
    linarith

/-- The factor: the product of its relative errors. -/
private lemma factor_product {t q a b c d e : ℝ} (t_pos : 0 < t) (t_lt : 0 < 1 - t) (q0 : 0 ≤ q)
    (qs : q ≤ 2 / 10 ^ 6) (uq : 4 * u ≤ q)
    (alpha : |a - 1| ≤ 14 * q * t) (beta : |b - 1| ≤ 14 * q * (1 - t))
    (hc : |c - 1| ≤ u) (hd : |d - 1| ≤ u) (he : |e - 1| ≤ u) :
    |a * a * c * c * d * e * b⁻¹ - 1| ≤ 30 * q := by
  have hu := u_nonneg
  have q14 : 14 * q * t ≤ 14 * q := mul_le_of_le_one_right (by linarith) (by linarith)
  have q14' : 14 * q * (1 - t) ≤ 14 * q := mul_le_of_le_one_right (by linarith) (by linarith)
  have A0 : 0 ≤ 14 * q * t := mul_nonneg (by linarith) t_pos.le
  have B0 : 0 ≤ 14 * q * (1 - t) * (1001 / 1000) :=
    mul_nonneg (mul_nonneg (by linarith) t_lt.le) (by norm_num)
  have B14 : 14 * q * (1 - t) * (1001 / 1000) ≤ 15 * q := by linarith
  have bpos : 0 < b := by
    have h := (abs_le.1 beta).1
    linarith
  have binv : |b⁻¹ - 1| ≤ 14 * q * (1 - t) * (1001 / 1000) := by
    have h1 := abs_le.1 beta
    have low : (1000 : ℝ) / 1001 ≤ b := by linarith [h1.1]
    have e' : b⁻¹ - 1 = -(b - 1) / b := by
      have h := bpos.ne'
      field_simp
      ring
    rw [e', abs_div, abs_neg, abs_of_pos bpos, div_le_iff₀ bpos]
    have h2 := mul_le_mul_of_nonneg_left low B0
    linarith
  have AA : (14 * q * t) * (14 * q * t) ≤ q / 1000 := by
    have h := mul_le_mul q14 q14 A0 (show (0 : ℝ) ≤ 14 * q by linarith)
    have h' := mul_le_mul_of_nonneg_left qs q0
    linarith
  have k1 : |a * a - 1| ≤ 2 * (14 * q * t) + q / 1000 := (mul_close alpha alpha).trans (by linarith)
  have k1s : 2 * (14 * q * t) + q / 1000 ≤ 1 / 1000 := by linarith
  have k2 := mul_step k1 hc k1s hu
  have k3 := mul_step k2 hc (by linarith) hu
  have k4 := mul_step k3 hd (by linarith) hu
  have k5 := mul_step k4 he (by linarith) hu
  have k6 := mul_close k5 binv
  refine k6.trans ?_
  have h5 : 2 * (14 * q * t) + q / 1000 + 1001 / 1000 * u + 1001 / 1000 * u + 1001 / 1000 * u +
      1001 / 1000 * u ≤ 30 * q := by linarith
  have cross := mul_le_mul h5 B14 B0 (show (0 : ℝ) ≤ 30 * q by linarith)
  have q2 : 30 * q * (15 * q) ≤ q / 1000 := by
    have h' := mul_le_mul_of_nonneg_left qs q0
    linarith
  have lin : 2 * (14 * q * t) + 14 * q * (1 - t) * (1001 / 1000) ≤ 2802 / 100 * q := by
    have h1 := mul_nonneg q0 t_lt.le
    linarith
  linarith

/-- Lines 621, 622 and 635 at one node: the factor, and the number of which the smallest is taken. -/
private lemma node_spec (M : ArithModel) {t0 t1 x : Float64Val} {τ t : ℝ} (f0 : t0.IsFin) (f1 : t1.IsFin)
    (order : 0 ≤ t0.val ∧ t0.val ≤ t1.val ∧ t1.val ≤ 1) (fx : x.IsFin) (node : |τ| ≤ 1)
    (near : |x.val - τ| ≤ 2 * u * |τ|) (ht : t = node_exact t0.val t1.val τ)
    (away : (1 : ℝ) / 10 ^ 10 ≤ t * (1 - t)) :
    (node_prefactor M (node_t M t0 t1 x)).IsFin ∧
    |(node_prefactor M (node_t M t0 t1 x)).val - (1 - t) ^ 2 / t| ≤ 30 * u / (t * (1 - t)) * ((1 - t) ^ 2 / t) ∧
    (node_p M (node_t M t0 t1 x)).IsFin ∧
    |(node_p M (node_t M t0 t1 x)).val - t * (1 - t)| ≤ t * (1 - t) / 100 := by
  have hu := u_nonneg
  have hu1 := u_le
  obtain ⟨t_pos, t_lt, tlow, slow, T4⟩ := node_inside order node ht away
  obtain ⟨thf, et⟩ := node_t_spec M f0 f1 order fx node near ht
  generalize node_t M t0 t1 x = th at thf et ⊢
  have T0 : (0 : ℝ) < t * (1 - t) := lt_of_lt_of_le (by norm_num) away
  obtain ⟨q0, qT, qs, uq⟩ := q_small (q := u / (t * (1 - t))) away T4 rfl
  have e30 : 30 * u / (t * (1 - t)) = 30 * (u / (t * (1 - t))) := by rw [mul_div_assoc]
  rw [e30]
  generalize u / (t * (1 - t)) = q at q0 qT qs uq ⊢
  obtain ⟨alpha, beta⟩ := node_rel t_pos t_lt qT et
  have etb := abs_le.1 et
  have thb : (1 : ℝ) / (2 * 10 ^ 10) ≤ th.val := by linarith [etb.1]
  have thb2 : th.val ≤ 2 := by linarith [etb.2]
  have thpos : (0 : ℝ) < th.val := lt_of_lt_of_le (by norm_num) thb
  have comp : (1 : ℝ) / (2 * 10 ^ 10) ≤ 1 - th.val := by linarith [etb.2]
  have comp2 : 1 - th.val ≤ 2 := by linarith [etb.1]
  have cpos : (0 : ℝ) < 1 - th.val := lt_of_lt_of_le (by norm_num) comp
  -- `w = 1 - t`
  have w1 : (M.sub_rn float64One th).IsFin ∧ |(M.sub_rn float64One th).val| ≤ 2 ∧
      (M.sub_rn float64One th).val = M.rn (1 - th.val) := by
    have b : |1 - th.val| ≤ ((2 : ℕ) : ℝ) := by
      rw [abs_of_nonneg cpos.le]; exact_mod_cast comp2
    have h := round_fin M (m := 2) (by omega) b
    rw [show lit M (1 - th.val) = M.sub_rn float64One th by
      rw [sub_rn_finite M isFin_float64One thf, val_float64One]; rfl] at h
    exact ⟨h.1, by simpa using h.2.2, h.2.1⟩
  have epre : node_prefactor M th =
      M.div_rn (M.mul_rn (M.sub_rn float64One th) (M.sub_rn float64One th)) th := rfl
  have ep : node_p M th = M.mul_rn (M.sub_rn float64One th) th := rfl
  rw [epre, ep]
  have d1 := rn_factor M (y := 1 - th.val) (le_trans (by norm_num) comp)
  rw [← w1.2.2] at d1
  generalize M.sub_rn float64One th = w at w1 d1 ⊢
  have wlow : (1 : ℝ) / (4 * 10 ^ 10) ≤ w.val := by
    have h := (abs_le.1 d1).1
    have h2 : (1 - u) ≤ w.val / (1 - th.val) := by linarith
    rw [le_div_iff₀ cpos] at h2
    have h3 := mul_le_mul (show (1 / 2 : ℝ) ≤ 1 - u by linarith) comp (by norm_num) (by linarith)
    linarith
  have wb : |w.val| ≤ 2 := w1.2.1
  have w0 : (0 : ℝ) < w.val := lt_of_lt_of_le (by norm_num) wlow
  -- `w^2`
  have s7 : (M.mul_rn w w).IsFin ∧ |(M.mul_rn w w).val| ≤ 4 ∧ (M.mul_rn w w).val = M.rn (w.val * w.val) := by
    have b : |w.val * w.val| ≤ ((4 : ℕ) : ℝ) := by
      rw [abs_mul]
      exact (mul_le_mul wb wb (abs_nonneg _) zero_le_two).trans (by norm_num)
    have h := round_fin M (m := 4) (by omega) b
    rw [show lit M (w.val * w.val) = M.mul_rn w w from (mul_rn_finite M w1.1 w1.1).symm] at h
    exact ⟨h.1, by simpa using h.2.2, h.2.1⟩
  have wwlow : (1 : ℝ) / (16 * 10 ^ 20) ≤ w.val * w.val := by
    have := mul_le_mul wlow wlow (by norm_num) w0.le
    linarith
  have d2 := rn_factor M (y := w.val * w.val) (le_trans (by norm_num) wwlow)
  rw [← s7.2.2] at d2
  -- the product `p`
  have s8 : (M.mul_rn w th).IsFin ∧ (M.mul_rn w th).val = M.rn (w.val * th.val) := by
    have b : |w.val * th.val| ≤ ((4 : ℕ) : ℝ) := by
      rw [abs_mul, abs_of_pos thpos]
      exact (mul_le_mul wb thb2 thpos.le zero_le_two).trans (by norm_num)
    have h := round_fin M (m := 4) (by omega) b
    rw [show lit M (w.val * th.val) = M.mul_rn w th from (mul_rn_finite M w1.1 thf).symm] at h
    exact ⟨h.1, h.2.1⟩
  have d4 := rn_factor M (y := w.val * th.val) (by
    have := mul_le_mul wlow thb (by norm_num) w0.le
    linarith)
  rw [← s8.2] at d4
  have spos : (0 : ℝ) < w.val * w.val := mul_pos w0 w0
  generalize M.mul_rn w w = s at s7 d2 ⊢
  generalize M.mul_rn w th = p at s8 d4 ⊢
  have slow2 : (1 : ℝ) / (32 * 10 ^ 20) ≤ s.val := by
    have h := (abs_le.1 d2).1
    have h2 : (1 - u) ≤ s.val / (w.val * w.val) := by linarith
    rw [le_div_iff₀ spos] at h2
    have h3 := mul_le_mul (show (1 / 2 : ℝ) ≤ 1 - u by linarith) wwlow (by norm_num) (by linarith)
    linarith
  -- the quotient
  have s0 : (0 : ℝ) < s.val := lt_of_lt_of_le (by norm_num) slow2
  have sb : s.val ≤ 4 := (le_abs_self _).trans s7.2.1
  have quo : |s.val / th.val| ≤ omegaMax := by
    rw [abs_of_nonneg (div_nonneg s0.le thpos.le)]
    refine le_trans ?_ (two_zpow_le_omegaMax (e := 100) (by norm_num))
    rw [div_le_iff₀ thpos]
    have h := mul_le_mul_of_nonneg_left thb (show (0 : ℝ) ≤ (2 : ℝ) ^ (100 : ℤ) by positivity)
    refine sb.trans (le_trans ?_ h)
    norm_num
  have pre : (M.div_rn s th).IsFin ∧ (M.div_rn s th).val = M.rn (s.val / th.val) := by
    have h := lit_val M quo
    rw [show lit M (s.val / th.val) = M.div_rn s th by
      rw [div_rn_finite M s7.1 thf thpos.ne']; rfl] at h
    exact h
  have d3 := rn_factor M (y := s.val / th.val) (by
    rw [le_div_iff₀ thpos]
    linarith)
  rw [← pre.2] at d3
  generalize M.div_rn s th = pref at pre d3 ⊢
  refine ⟨pre.1, ?_, s8.1, ?_⟩
  · -- the factor
    have fp := factor_product t_pos t_lt q0 qs uq alpha beta d1 d2 d3
    have value : pref.val = (1 - t) ^ 2 / t * ((1 - th.val) / (1 - t) * ((1 - th.val) / (1 - t)) *
        (w.val / (1 - th.val)) * (w.val / (1 - th.val)) * (s.val / (w.val * w.val)) *
        (pref.val / (s.val / th.val)) * (th.val / t)⁻¹) := by
      have h1 := t_pos.ne'
      have h2 := t_lt.ne'
      have h3 := cpos.ne'
      have h4 := w0.ne'
      have h5 := thpos.ne'
      have h6 := s0.ne'
      field_simp
    have f0' : (0 : ℝ) ≤ (1 - t) ^ 2 / t := div_nonneg (sq_nonneg _) t_pos.le
    generalize (1 - th.val) / (1 - t) * ((1 - th.val) / (1 - t)) * (w.val / (1 - th.val)) *
      (w.val / (1 - th.val)) * (s.val / (w.val * w.val)) * (pref.val / (s.val / th.val)) * (th.val / t)⁻¹ = E
      at fp value
    generalize (1 - t) ^ 2 / t = f at value f0' ⊢
    rw [value, show f * E - f = f * (E - 1) by ring, abs_mul, abs_of_nonneg f0', mul_comm (30 * q)]
    exact mul_le_mul_of_nonneg_left fp f0'
  · have q14 : 14 * q * t ≤ 14 * q := mul_le_of_le_one_right (by linarith) (by linarith)
    have q14' : 14 * q * (1 - t) ≤ 14 * q := mul_le_of_le_one_right (by linarith) (by linarith)
    have q28 : 14 * q ≤ 1 / 1000 := by linarith
    have k1 := mul_step (alpha.trans q14) (beta.trans q14') q28 (show (0 : ℝ) ≤ 14 * q by linarith)
    have k2 := mul_step k1 d1 (by linarith) hu
    have k3 := mul_step k2 d4 (by linarith) hu
    have value : p.val = t * (1 - t) * ((1 - th.val) / (1 - t) * (th.val / t) * (w.val / (1 - th.val)) *
        (p.val / (w.val * th.val))) := by
      have h1 := t_pos.ne'
      have h2 := t_lt.ne'
      have h3 := cpos.ne'
      have h4 := w0.ne'
      have h5 := thpos.ne'
      field_simp
    have final : |(1 - th.val) / (1 - t) * (th.val / t) * (w.val / (1 - th.val)) *
        (p.val / (w.val * th.val)) - 1| ≤ 1 / 100 := k3.trans (by linarith)
    generalize (1 - th.val) / (1 - t) * (th.val / t) * (w.val / (1 - th.val)) * (p.val / (w.val * th.val)) = E
      at final value
    generalize t * (1 - t) = T at value T0 ⊢
    rw [value, show T * E - T = T * (E - 1) by ring, abs_mul, abs_of_pos T0, div_eq_mul_one_div T]
    exact mul_le_mul_of_nonneg_left final T0.le

/-- Line 635: the quotient `32 U / min`, rounded once or twice. -/
private lemma shift_spec (M : ArithModel) {pmin shift : Float64Val} {q : ℝ} (qf : pmin.IsFin)
    (low : 9 / 10 ^ 11 ≤ pmin.val) (up : pmin.val ≤ 26 / 100) (q0 : 0 ≤ q) (zq : 316 / 10 * q ≤ 32 * u * (1 / pmin.val))
    (quot : shift ∈ torch_div_number M (lit M (32 * u)) pmin) (shf : shift.IsFin) :
    315 / 10 * q ≤ shift.val ∧ shift.val ≤ 2 / 10 ^ 4 := by
  have hu := u_nonneg
  have hu1 := u_le
  have pmin_pos : 0 < pmin.val := lt_of_lt_of_le (by norm_num) low
  have c32 : (lit M (32 * u)).IsFin ∧ (lit M (32 * u)).val = 32 * u := by
    have d : IsFloat64 (32 * u) := by
      have e : 32 * u = (2 : ℝ) ^ (-48 : ℤ) := by unfold u; norm_num
      rw [e]; exact isFloat64_zpow (by norm_num) (by norm_num)
    obtain ⟨h1, h2⟩ := lit_val M (x := 32 * u) (by
      rw [abs_of_nonneg (by linarith)]; linarith [one_le_omegaMax])
    exact ⟨h1, by rw [h2, rn_of_isFloat64 M d]⟩
  have inv_pmin : 1 / pmin.val ≤ 2 * 10 ^ 10 := by
    rw [div_le_iff₀ pmin_pos]
    linarith
  have inv_low : 1 ≤ 1 / pmin.val := by
    rw [le_div_iff₀ pmin_pos]
    linarith
  have z5 : 32 * u * (1 / pmin.val) ≤ 1 / 10 ^ 4 := by
    have h1 := mul_le_mul_of_nonneg_left inv_pmin (show (0 : ℝ) ≤ 32 * u by linarith)
    exact h1.trans (by unfold u; norm_num)
  have z_min : 32 * u ≤ 32 * u * (1 / pmin.val) := by
    have h := mul_le_mul_of_nonneg_left inv_low (show (0 : ℝ) ≤ 32 * u by linarith)
    linarith
  have u30 : (1 : ℝ) / 10 ^ 30 ≤ u := by unfold u; norm_num
  have zz : ∀ y : ℝ, (1 : ℝ) / 10 ^ 30 ≤ y → y ≤ 1 →
      (lit M y).IsFin ∧ (1 - u) * y ≤ (lit M y).val ∧ (lit M y).val ≤ (1 + u) * y := by
    intro y h1 h2
    have y0 : 0 ≤ y := le_trans (by norm_num) h1
    obtain ⟨a, b⟩ := lit_val M (x := y) (by
      rw [abs_of_nonneg y0]; linarith [one_le_omegaMax])
    exact ⟨a, by rw [b]; exact rn_ge_of_normal M (normal_of h1), by rw [b]; exact rn_le_of_normal M (normal_of h1)⟩
  have inv : (M.div_rn float64One pmin).IsFin ∧ (1 - u) * (1 / pmin.val) ≤ (M.div_rn float64One pmin).val ∧
      (M.div_rn float64One pmin).val ≤ (1 + u) * (1 / pmin.val) := by
    have inv0 : (0 : ℝ) ≤ 1 / pmin.val := le_trans zero_le_one inv_low
    obtain ⟨i1, i2⟩ := lit_val M (x := 1 / pmin.val) (by
      rw [abs_of_nonneg inv0]
      refine le_trans inv_pmin (le_trans ?_ (two_zpow_le_omegaMax (e := 100) (by norm_num)))
      norm_num)
    have ei : M.div_rn float64One pmin = lit M (1 / pmin.val) := by
      rw [div_rn_finite M isFin_float64One qf pmin_pos.ne', val_float64One]; rfl
    have big : (1 : ℝ) / 10 ^ 30 ≤ 1 / pmin.val := le_trans (by norm_num) inv_low
    rw [ei]
    exact ⟨i1, by rw [i2]; exact rn_ge_of_normal M (normal_of big), by rw [i2]; exact rn_le_of_normal M (normal_of big)⟩
  have ed : (M.div_rn (lit M (32 * u)) pmin) = lit M (32 * u * (1 / pmin.val)) := by
    rw [div_rn_finite M c32.1 qf pmin_pos.ne', c32.2, mul_one_div]; rfl
  generalize hz : 32 * u * (1 / pmin.val) = z at z5 z_min zq ed
  have z0 : 0 ≤ z := by linarith
  have finish : ∀ y : ℝ, (1 - u) * (1 - u) * z ≤ y → y ≤ (1 + u) * (1 + u) * z →
      315 / 10 * q ≤ y ∧ y ≤ 2 / 10 ^ 4 := by
    intro y hl hr
    constructor
    · refine le_trans ?_ hl
      have h1 : (1 - 2 * u) * (316 / 10 * q) ≤ (1 - u) * (1 - u) * z := by
        have h0 : 1 - 2 * u ≤ (1 - u) * (1 - u) := by
          have h' := mul_self_nonneg u
          linarith
        exact mul_le_mul h0 zq (by linarith) (mul_nonneg (by linarith) (by linarith))
      have h2 := mul_le_mul_of_nonneg_right hu1 q0
      linarith
    · refine hr.trans ?_
      have h1 : (1 + u) * (1 + u) ≤ 2 := by
        have h2 := mul_le_mul (show 1 + u ≤ 14 / 10 by linarith) (show 1 + u ≤ 14 / 10 by linarith)
          (by linarith) (by norm_num : (0 : ℝ) ≤ 14 / 10)
        linarith
      have h3 := mul_le_mul_of_nonneg_right h1 z0
      linarith
  have uz : u * z ≤ 1 / 10 ^ 15 * z := mul_le_mul_of_nonneg_right hu1 z0
  have u2 : (0 : ℝ) ≤ u * u := mul_nonneg hu hu
  have u2z := mul_nonneg u2 z0
  rcases quot with rfl | rfl
  · generalize M.div_rn float64One pmin = r at inv shf ⊢
    have ylow : (1 - u) * z ≤ 32 * u * r.val := by
      have h := mul_le_mul_of_nonneg_left inv.2.1 (show (0 : ℝ) ≤ 32 * u by linarith)
      rw [← hz]; linarith
    have yup : 32 * u * r.val ≤ (1 + u) * z := by
      have h := mul_le_mul_of_nonneg_left inv.2.2 (show (0 : ℝ) ≤ 32 * u by linarith)
      rw [← hz]; linarith
    have y30 : (1 : ℝ) / 10 ^ 30 ≤ 32 * u * r.val := by linarith
    have y1 : 32 * u * r.val ≤ 1 := by linarith
    obtain ⟨-, b, c⟩ := zz _ y30 y1
    have em : M.mul_rn (lit M (32 * u)) r = lit M (32 * u * r.val) := by
      rw [mul_rn_finite M c32.1 inv.1, c32.2]; rfl
    rw [em]
    refine finish _ (le_trans ?_ b) (c.trans ?_)
    · have := mul_le_mul_of_nonneg_left ylow (show (0 : ℝ) ≤ 1 - u by linarith)
      linarith
    · have := mul_le_mul_of_nonneg_left yup (show (0 : ℝ) ≤ 1 + u by linarith)
      linarith
  · have z30 : (1 : ℝ) / 10 ^ 30 ≤ z := by linarith
    obtain ⟨-, b, c⟩ := zz z z30 (by linarith)
    rw [ed]
    refine finish _ (le_trans ?_ b) (c.trans ?_)
    · have h0 : (1 - u) * (1 - u) ≤ 1 - u := by
        have := mul_le_of_le_one_left (show (0 : ℝ) ≤ 1 - u by linarith) (show 1 - u ≤ 1 by linarith)
        linarith
      exact mul_le_mul_of_nonneg_right h0 z0
    · have h0 : 1 + u ≤ (1 + u) * (1 + u) :=
        le_mul_of_one_le_left (by linarith) (by linarith)
      exact mul_le_mul_of_nonneg_right h0 z0

/-- `shift + ops * U` of line 439. -/
private lemma sum_spec (M : ArithModel) {shift : Float64Val} {q Q : ℝ} (ops : ℕ) (eops : (ops : ℝ) = 8 * Q + 100)
    (Q0 : 0 ≤ Q) (Q7 : Q ≤ 7200) (q0 : 0 ≤ q)
    (sh : 315 / 10 * q ≤ shift.val ∧ shift.val ≤ 2 / 10 ^ 4) (f : (M.add_rn shift (lit M ((ops : ℝ) * u))).IsFin) :
    0 ≤ (M.add_rn shift (lit M ((ops : ℝ) * u))).val ∧ (M.add_rn shift (lit M ((ops : ℝ) * u))).val ≤ 1 / 1000 ∧
    314 / 10 * q + (8 * Q + 98) * u ≤ (1 - 2 * u) * (M.add_rn shift (lit M ((ops : ℝ) * u))).val := by
  have hu := u_nonneg
  have hu1 := u_le
  have e0 := etaMin_nonneg
  have etau := eta_tiny
  have v := add_val M f
  obtain ⟨shf, cuf⟩ := add_rn_isFin_args M f
  have ops_u : (ops : ℝ) * u ≤ 1 / 10 ^ 10 := by
    rw [eops]
    have h := mul_le_mul (show 8 * Q + 100 ≤ 60000 by linarith) hu1 hu (by norm_num : (0 : ℝ) ≤ 60000)
    linarith
  have opsu0 : 0 ≤ (ops : ℝ) * u := mul_nonneg (Nat.cast_nonneg _) hu
  have cuv : (lit M ((ops : ℝ) * u)).val = M.rn ((ops : ℝ) * u) := roundRNVal_val M cuf
  have cu_low : (8 * Q + 99) * u ≤ (lit M ((ops : ℝ) * u)).val := by
    rw [cuv]
    refine le_trans ?_ (rn_ge M opsu0)
    rw [eops]
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu1 hu)
      (show (0 : ℝ) ≤ 8 * Q + 100 by linarith)
    have h2 : (8 * Q + 100) * u ≤ 60000 * u := mul_le_mul_of_nonneg_right (by linarith) hu
    have h3 := mul_le_mul_of_nonneg_left h2 hu
    have h4 := mul_le_mul_of_nonneg_right hu1 hu
    linarith
  have cu_up : (lit M ((ops : ℝ) * u)).val ≤ 2 / 10 ^ 10 := by
    rw [cuv]
    have h := rn_le M opsu0
    have h2 := mul_le_mul_of_nonneg_right hu1 opsu0
    have := u_lt_two
    linarith
  have cu0 : 0 ≤ (lit M ((ops : ℝ) * u)).val := cuv ▸ rn_nonneg M opsu0
  generalize M.add_rn shift (lit M ((ops : ℝ) * u)) = s1 at v ⊢
  generalize lit M ((ops : ℝ) * u) = cu at cu_low cu_up cu0 v cuf
  have sh0 : 0 ≤ shift.val := le_trans (mul_nonneg (by norm_num) q0) sh.1
  have s0 : 0 ≤ shift.val + cu.val := add_nonneg sh0 cu0
  have h' : (1 - u) * (shift.val + cu.val) ≤ s1.val := by
    rw [v]
    have := rn_add_ge M (isFloat64Unbounded_val shf) (isFloat64Unbounded_val cuf) s0
    linarith
  refine ⟨v ▸ rn_nonneg M s0, ?_, ?_⟩
  · rw [v]
    have h := rn_le M s0
    have h2 := mul_le_mul_of_nonneg_right hu1 s0
    have := u_lt_two
    linarith [sh.2]
  · have sum_low : 315 / 10 * q + (8 * Q + 99) * u ≤ shift.val + cu.val := add_le_add sh.1 cu_low
    have m1 := mul_le_mul_of_nonneg_left sum_low (show (0 : ℝ) ≤ 1 - u by linarith)
    have m2 := mul_le_mul_of_nonneg_left (m1.trans h') (show (0 : ℝ) ≤ 1 - 2 * u by linarith)
    refine le_trans ?_ m2
    have a1 := mul_le_mul_of_nonneg_right hu1 q0
    have a2 : (8 * Q + 99) * u ≤ 1 / 10 ^ 10 := by
      have := mul_le_mul (show 8 * Q + 99 ≤ 60000 by linarith) hu1 hu (by norm_num : (0 : ℝ) ≤ 60000)
      linarith
    have a3 := mul_le_mul_of_nonneg_left a2 hu
    have a4 : 0 ≤ u * u * (315 / 10 * q + (8 * Q + 99) * u) := by
      have : 0 ≤ (8 * Q + 99) * u := mul_nonneg (by linarith) hu
      exact mul_nonneg (mul_nonneg hu hu) (by linarith)
    have e : (1 - 2 * u) * ((1 - u) * (315 / 10 * q + (8 * Q + 99) * u)) =
        315 / 10 * q + (8 * Q + 99) * u - 3 * (315 / 10) * (u * q) - 3 * (u * ((8 * Q + 99) * u)) +
          2 * (u * u * (315 / 10 * q + (8 * Q + 99) * u)) := by ring
    rw [e]
    linarith

/-- The product `prefactor * sum_c * (shift + ops * U)`. -/
private lemma per_spec (M : ArithModel) {fh sumc s1 : Float64Val} (fh0 : 0 ≤ fh.val) (sum0 : 0 ≤ sumc.val)
    (s0 : 0 ≤ s1.val) (s1k : s1.val ≤ 1 / 1000) (f : (M.mul_rn (M.mul_rn fh sumc) s1).IsFin) :
    0 ≤ (M.mul_rn (M.mul_rn fh sumc) s1).val ∧
    (1 - 2 * u) * (fh.val * sumc.val * s1.val) - 2 * etaMin ≤ (M.mul_rn (M.mul_rn fh sumc) s1).val := by
  have hu := u_nonneg
  have hu1 := u_le
  have e0 := etaMin_nonneg
  have v := mul_val M f
  have pf := (mul_rn_isFin_args M f).1
  have pv := mul_val M pf
  generalize M.mul_rn (M.mul_rn fh sumc) s1 = per at v ⊢
  generalize M.mul_rn fh sumc = p1 at v pv
  have prod0 : 0 ≤ fh.val * sumc.val := mul_nonneg fh0 sum0
  have p10 : 0 ≤ p1.val := pv ▸ rn_nonneg M prod0
  refine ⟨v ▸ rn_nonneg M (mul_nonneg p10 s0), ?_⟩
  have a := rn_ge M prod0
  rw [← pv] at a
  have b := rn_ge M (mul_nonneg p10 s0)
  rw [← v] at b
  have c := mul_le_mul_of_nonneg_right a s0
  have d := mul_le_mul_of_nonneg_left c (show (0 : ℝ) ≤ 1 - u by linarith)
  have e : (1 - u) * (etaMin / 2 * s1.val) ≤ 1 * (etaMin / 2 * (1 / 1000)) :=
    mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left s1k (by linarith)) (mul_nonneg (by linarith) s0) zero_le_one
  have g' : 0 ≤ u * u * (fh.val * sumc.val * s1.val) := mul_nonneg (mul_nonneg hu hu) (mul_nonneg prod0 s0)
  have e1 : (1 - u) * (((1 - u) * (fh.val * sumc.val) - etaMin / 2) * s1.val) =
      (1 - 2 * u) * (fh.val * sumc.val * s1.val) + u * u * (fh.val * sumc.val * s1.val) -
        (1 - u) * (etaMin / 2 * s1.val) := by ring
  rw [e1] at d
  linarith

/-- The third part of the page: `|refit - G| ≤ e` up to lost small numbers. -/
private lemma third_spec {R X Sig : ℂ} {fh f S q κ A s per : ℝ} (fh0 : 0 < fh) (fh_le : fh ≤ 11 * 10 ^ 9) (S0 : 0 ≤ S)
    (q0 : 0 ≤ q) (κs : κ ≤ 1 / 10 ^ 10) (A0 : A = 12000 * etaMin)
    (ferr : |fh - f| ≤ 31 * q * fh) (SigS : ‖Sig‖ ≤ S) (XS : ‖X - Sig‖ ≤ κ * S + A)
    (last : ‖R - (fh : ℂ) * X‖ ≤ 3 * u * (fh * ‖X‖) + 4 * etaMin)
    (s0 : 0 ≤ s) (s1k : s ≤ 1 / 1000) (main : 31 * q + κ + 4 * u ≤ (1 - 2 * u) * s)
    {sumc : ℝ} (sum_low : S - 20000 * etaMin ≤ sumc)
    (per_low : (1 - 2 * u) * (fh * sumc * s) - 2 * etaMin ≤ per) :
    ‖R - (f : ℂ) * Sig‖ ≤ per + 2 * 10 ^ 14 * etaMin := by
  have hu := u_nonneg
  have hu1 := u_le
  have e0 := etaMin_nonneg
  have A00 : 0 ≤ A := by rw [A0]; exact mul_nonneg (by norm_num) e0
  have Xn : ‖X‖ ≤ (1 + κ) * S + A := by
    have h1 := norm_le_norm_add_norm_sub' X Sig
    linarith
  have third : ‖R - (f : ℂ) * Sig‖ ≤ fh * S * (31 * q + κ + 4 * u) + 13000 * (fh * etaMin) + 4 * etaMin := by
    have e : R - (f : ℂ) * Sig = (R - (fh : ℂ) * X) + (fh : ℂ) * (X - Sig) + ((fh - f : ℝ) : ℂ) * Sig := by
      push_cast; ring
    have n1 : ‖(fh : ℂ) * (X - Sig)‖ ≤ fh * (κ * S + A) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos fh0]
      exact mul_le_mul_of_nonneg_left XS fh0.le
    have n2 : ‖((fh - f : ℝ) : ℂ) * Sig‖ ≤ 31 * q * fh * S := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul ferr SigS (norm_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) q0) fh0.le)
    have n0 := last.trans (add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left Xn fh0.le) (show (0 : ℝ) ≤ 3 * u by linarith)) le_rfl)
    rw [e]
    refine (norm_add_le _ _).trans (le_trans (add_le_add ((norm_add_le _ _).trans (add_le_add n0 n1)) n2) ?_)
    have fS : 0 ≤ fh * S := mul_nonneg fh0.le S0
    have fA : 0 ≤ fh * A := mul_nonneg fh0.le A00
    have a1 : u * κ ≤ u * (1 / 10 ^ 10) := mul_le_mul_of_nonneg_left κs hu
    have a2 : 3 * u * (1 + κ) ≤ 4 * u := by linarith
    have a3 := mul_le_mul_of_nonneg_right a2 fS
    have a4 : 3 * u * (fh * A) ≤ 1 / 100 * (fh * A) := mul_le_mul_of_nonneg_right (by linarith) fA
    have a5 : 0 ≤ fh * etaMin := mul_nonneg fh0.le e0
    have a6 : fh * A = 12000 * (fh * etaMin) := by rw [A0]; ring
    linarith
  refine third.trans ?_
  have fhe : fh * etaMin ≤ 11 * 10 ^ 9 * etaMin := mul_le_mul_of_nonneg_right fh_le e0
  have fs1 : 0 ≤ fh * ((1 - 2 * u) * s) := mul_nonneg fh0.le (mul_nonneg (by linarith) s0)
  have b1 := mul_le_mul_of_nonneg_left sum_low fs1
  have b2 : fh * ((1 - 2 * u) * s) * (20000 * etaMin) ≤ 20 * (fh * etaMin) := by
    have h1 : (1 - 2 * u) * s ≤ 1 / 1000 := le_trans (mul_le_of_le_one_left s0 (by linarith)) s1k
    have h2 := mul_le_mul_of_nonneg_right h1
      (show 0 ≤ fh * (20000 * etaMin) from mul_nonneg fh0.le (mul_nonneg (by norm_num) e0))
    linarith
  have b4 := mul_le_mul_of_nonneg_left main (mul_nonneg fh0.le S0)
  linarith

/-- Lines 444-445: the difference, its modulus, the factor `1 + 8 U`, and the two sums. -/
private lemma collect_spec (M : ArithModel) {Vre Vim Rre Rim Rd m c8 per : Float64Val}
    (hm : m ∈ torch_abs (M.sub_rn Vre Rre) (M.sub_rn Vim Rim)) (c8e : c8 = lit M (1 + 8 * u))
    (fin : (M.add_rn (M.add_rn (M.mul_rn m c8) Rd) per).IsFin) (Rd0 : 0 ≤ Rd.val) (per0 : 0 ≤ per.val) :
    ‖(⟨Vre.val, Vim.val⟩ : ℂ) - ⟨Rre.val, Rim.val⟩‖ + Rd.val * (1 + 8 * u) + per.val - 20 * etaMin ≤
      (M.add_rn (M.add_rn (M.mul_rn m c8) Rd) per).val * (1 + 40 * u) := by
  have hu := u_nonneg
  have hu1 := u_le
  have e0 := etaMin_nonneg
  have rv := add_val M fin
  have gapf := (add_rn_isFin_args M fin).1
  have gapv := add_val M gapf
  have gf := (add_rn_isFin_args M gapf).1
  have gv := mul_val M gf
  obtain ⟨mf, c8f⟩ := mul_rn_isFin_args M gf
  obtain ⟨dref, dimf, m0, merr⟩ := hm mf
  have r1 := sub_val M dref
  have r2 := sub_val M dimf
  generalize M.add_rn (M.add_rn (M.mul_rn m c8) Rd) per = rr at rv ⊢
  generalize M.add_rn (M.mul_rn m c8) Rd = gap at rv gapv
  generalize M.mul_rn m c8 = g at gv gapv
  generalize M.sub_rn Vre Rre = dre at r1 merr
  generalize M.sub_rn Vim Rim = dim at r2 merr
  generalize hdd : (⟨Vre.val, Vim.val⟩ : ℂ) - ⟨Rre.val, Rim.val⟩ = d
  have dre' : d.re = Vre.val - Rre.val := by rw [← hdd]; rfl
  have dim' : d.im = Vim.val - Rim.val := by rw [← hdd]; rfl
  generalize hdh : (⟨dre.val, dim.val⟩ : ℂ) = dh at merr
  have hre : dh.re = dre.val := by rw [← hdh]
  have him : dh.im = dim.val := by rw [← hdh]
  have dd : ‖d‖ - 2 * u * ‖d‖ - 2 * etaMin ≤ ‖dh‖ := by
    have a1 : |Vre.val - Rre.val| ≤ ‖d‖ := dre' ▸ Complex.abs_re_le_norm d
    have a2 : |Vim.val - Rim.val| ≤ ‖d‖ := dim' ▸ Complex.abs_im_le_norm d
    have q1 := round_err M (le_refl |Vre.val - Rre.val|)
    rw [← r1] at q1
    have q2 := round_err M (le_refl |Vim.val - Rim.val|)
    rw [← r2] at q2
    have h1 := Complex.norm_le_abs_re_add_abs_im (d - dh)
    have re : (d - dh).re = -(dre.val - (Vre.val - Rre.val)) := by rw [Complex.sub_re, dre', hre]; ring
    have im : (d - dh).im = -(dim.val - (Vim.val - Rim.val)) := by rw [Complex.sub_im, dim', him]; ring
    rw [re, im, abs_neg, abs_neg] at h1
    have h2 := norm_le_norm_add_norm_sub' d dh
    have b1 := mul_le_mul_of_nonneg_left a1 hu
    have b2 := mul_le_mul_of_nonneg_left a2 hu
    linarith
  have n := norm_nonneg d
  have uu : u * u ≤ 1 / 10 ^ 15 * u := mul_le_mul_of_nonneg_right hu1 hu
  have ue : u * etaMin ≤ 1 / 10 ^ 15 * etaMin := mul_le_mul_of_nonneg_right hu1 e0
  have uun : u * u * ‖d‖ ≤ 1 / 10 ^ 15 * (u * ‖d‖) := by
    have := mul_le_mul_of_nonneg_right uu n
    linarith
  have un : 0 ≤ u * ‖d‖ := mul_nonneg hu n
  have mlow : ‖d‖ - 32 * u * ‖d‖ - 7 * etaMin ≤ m.val := by
    have h := (abs_le.1 merr).1
    have h2 := mul_le_mul_of_nonneg_left dd (show (0 : ℝ) ≤ 1 - 30 * u by linarith)
    have e : (1 - 30 * u) * (‖d‖ - 2 * u * ‖d‖ - 2 * etaMin) =
        ‖d‖ - 32 * u * ‖d‖ - 2 * etaMin + 60 * (u * u * ‖d‖) + 60 * (u * etaMin) := by ring
    rw [e] at h2
    have p1 : 0 ≤ u * u * ‖d‖ := mul_nonneg (mul_nonneg hu hu) n
    have p2 : 0 ≤ u * etaMin := mul_nonneg hu e0
    linarith
  have c8v : 1 + 6 * u ≤ c8.val := by
    have v : c8.val = M.rn (1 + 8 * u) := by rw [c8e] at c8f ⊢; exact roundRNVal_val M c8f
    have h := rn_ge_of_normal M (x := 1 + 8 * u) (normal_of (by linarith))
    rw [v]
    refine le_trans ?_ h
    linarith
  have c80 : 0 ≤ c8.val := by linarith
  have mc0 : 0 ≤ m.val * c8.val := mul_nonneg m0 c80
  have g0 : 0 ≤ g.val := gv ▸ rn_nonneg M mc0
  have g_low : m.val - etaMin ≤ g.val := by
    have a := rn_ge M mc0
    rw [← gv] at a
    have b := mul_le_mul_of_nonneg_left c8v (mul_nonneg (show (0 : ℝ) ≤ 1 - u by linarith) m0)
    have c' : m.val * 1 ≤ m.val * ((1 - u) * (1 + 6 * u)) := by
      refine mul_le_mul_of_nonneg_left ?_ m0
      linarith
    linarith
  have gR0 : 0 ≤ g.val + Rd.val := add_nonneg g0 Rd0
  have gap0 : 0 ≤ gap.val := gapv ▸ rn_nonneg M gR0
  have gap_low : (1 - u) * (g.val + Rd.val) - etaMin / 2 ≤ gap.val := by
    rw [gapv]; exact rn_ge M gR0
  have gp0 : 0 ≤ gap.val + per.val := add_nonneg gap0 per0
  have r_low : (1 - u) * (gap.val + per.val) - etaMin / 2 ≤ rr.val := by
    rw [rv]; exact rn_ge M gp0
  have k : (0 : ℝ) ≤ 1 - u := by linarith
  have a := mul_le_mul_of_nonneg_left gap_low k
  have b : (1 - u) * (1 - u) * (g.val + Rd.val) + (1 - u) * per.val - 2 * etaMin ≤ rr.val := by
    have h1 : (1 - u) * (etaMin / 2) ≤ 1 * (etaMin / 2) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have c := mul_le_mul_of_nonneg_right b (show (0 : ℝ) ≤ 1 + 40 * u by linarith)
  have d1 : 1 + 37 * u ≤ (1 - u) * (1 - u) * (1 + 40 * u) := by
    have h2 : 0 ≤ u * u * u := mul_nonneg (mul_nonneg hu hu) hu
    have e : (1 - u) * (1 - u) * (1 + 40 * u) = 1 + 38 * u - 79 * (u * u) + 40 * (u * u * u) := by ring
    linarith
  have d2 : 1 + 38 * u ≤ (1 - u) * (1 + 40 * u) := by
    have e : (1 - u) * (1 + 40 * u) = 1 + 39 * u - 40 * (u * u) := by ring
    linarith
  have e1 := mul_le_mul_of_nonneg_right d1 gR0
  have e2 := mul_le_mul_of_nonneg_right d2 per0
  have m1 := mul_le_mul_of_nonneg_left (show ‖d‖ - 32 * u * ‖d‖ - 8 * etaMin ≤ g.val by linarith)
    (show (0 : ℝ) ≤ 1 + 37 * u by linarith)
  have m2 : ‖d‖ - 10 * etaMin ≤ (1 + 37 * u) * (‖d‖ - 32 * u * ‖d‖ - 8 * etaMin) := by
    have e : (1 + 37 * u) * (‖d‖ - 32 * u * ‖d‖ - 8 * etaMin) =
        ‖d‖ + 5 * (u * ‖d‖) - 1184 * (u * u * ‖d‖) - 8 * etaMin - 296 * (u * etaMin) := by ring
    linarith
  have m3 : Rd.val * (1 + 8 * u) ≤ (1 + 37 * u) * Rd.val := by
    have := mul_le_mul_of_nonneg_right (show 1 + 8 * u ≤ 1 + 37 * u by linarith) Rd0
    linarith
  have m4 : per.val ≤ (1 + 38 * u) * per.val := le_mul_of_one_le_left per0 (by linarith)
  have esum : ((1 - u) * (1 - u) * (g.val + Rd.val) + (1 - u) * per.val - 2 * etaMin) * (1 + 40 * u) =
      (1 - u) * (1 - u) * (1 + 40 * u) * (g.val + Rd.val) + (1 - u) * (1 + 40 * u) * per.val -
        2 * etaMin - 80 * (u * etaMin) := by ring
  have esum2 : (1 + 37 * u) * (g.val + Rd.val) = (1 + 37 * u) * g.val + (1 + 37 * u) * Rd.val := by ring
  linarith

/-- `10^323 ≤ 2^1074`, with exponents that Lean computes. -/
private lemma ten_two : (10 : ℝ) ^ (14 + 309) ≤ 2 ^ 1074 := by
  have h1 : (21 * 10 ^ 39 : ℝ) ≤ 2 ^ 134 := by norm_num
  have h2 := pow_le_pow_left₀ (by positivity) h1 8
  have h3 : (10 : ℝ) ^ (14 + 309) ≤ (21 * 10 ^ 39) ^ 8 * 4 := by
    have e : (10 : ℝ) ^ (14 + 309) = 10 ^ 11 * (10 ^ 39) ^ 8 := by
      rw [← pow_mul, ← pow_add]
    have f : (10 : ℝ) ^ 11 ≤ 21 ^ 8 * 4 := by norm_num
    rw [e, mul_pow]
    refine (mul_le_mul_of_nonneg_right f (pow_nonneg (pow_nonneg (by norm_num) _) _)).trans (le_of_eq ?_)
    ring
  have h4 : ((2 : ℝ) ^ 134) ^ 8 * 4 = 2 ^ 1074 := by
    rw [← pow_mul, show (1074 : ℕ) = 134 * 8 + 2 from rfl, pow_add (2 : ℝ) (134 * 8) 2,
      show (2 : ℝ) ^ 2 = 4 by norm_num]
  exact h3.trans (h4 ▸ mul_le_mul_of_nonneg_right h2 (by norm_num))

/-- The page's `fit_residual`: for a finite result `r`, `|F - G| ≤ r (1 + 40u) + 3*10^-309` (one entry). `F` is the
exact coefficient, `G = f(t) Σ_ab C_ab P_a(τ) P_b(ξ)` the fit at the exact Gauss node, with `f(t) = (1 - t)^2 / t`
and `t = node_exact t0 t1 τ`. All other hypotheses are items of the page, section `fit_residual`, "Assumes":
* `t0`, `t1`: two neighbouring breaks in `t`, `0 ≤ t0 ≤ t1 ≤ 1`;
* `x`, `near`: the stored node and its error (contract of `gauss_on_card`); `away`: `t (1 - t) ≥ 10^-10`, data check
  `defect/ranges.py:57, 302`, made in a later stage;
* `x'` and the like: the node at which the minimum of line 635 is taken; `smallest` says that it is not above ours;
* `quot`: line 635, `32 U / min` (one rounding, or two);
* `errt`, `errx`: the stored values of the polynomials (page: from `legendre` and `gauss_on_card`);
* `sum_nonneg`, `sum_ge`: `sum_c` of line 633 is at least `Σ|C_ab|` (the allowance covers lost small numbers);
* `data`: `|F - V| ≤ Rd (1 + 8u) + 2^-1070` (contract of `centre_harmonics`), and `Rd` is a radius;
* `product`: `refit` (line 634) is the product by `batched_product` in some order (`RefitProduct`), times
  `prefactor` with a relative error `3u`. -/
theorem fit_residual.contract (M : ArithModel) {D_t D_x : ℕ} (Dt1 : 1 ≤ D_t) (Dt60 : D_t ≤ 60) (Dx1 : 1 ≤ D_x)
    (Dx60 : D_x ≤ 60)
    {t0 t1 x x' shift : Float64Val} {τ τ' ξ : ℝ}
    (f0 : t0.IsFin) (f1 : t1.IsFin) (order : 0 ≤ t0.val ∧ t0.val ≤ t1.val ∧ t1.val ≤ 1)
    (fx : x.IsFin) (node : |τ| ≤ 1) (near : |x.val - τ| ≤ 2 * u * |τ|)
    (away : (1 : ℝ) / 10 ^ 10 ≤ node_exact t0.val t1.val τ * (1 - node_exact t0.val t1.val τ))
    (fx' : x'.IsFin) (node' : |τ'| ≤ 1) (near' : |x'.val - τ'| ≤ 2 * u * |τ'|)
    (away' : (1 : ℝ) / 10 ^ 10 ≤ node_exact t0.val t1.val τ' * (1 - node_exact t0.val t1.val τ'))
    (smallest : (node_p M (node_t M t0 t1 x')).val ≤ (node_p M (node_t M t0 t1 x)).val)
    (quot : shift ∈ torch_div_number M (lit M (32 * u)) (node_p M (node_t M t0 t1 x')))
    (xnode : |ξ| ≤ 1)
    (Pt : Fin (D_t + 1) → ℝ) (Px : Fin (D_x + 1) → ℝ)
    (errt : ∀ a : Fin (D_t + 1), |Pt a - legendreExact τ a.val| ≤ (6.7 * (a.val : ℝ) ^ 2 - 4.7 * a.val) * u)
    (errx : ∀ b : Fin (D_x + 1), |Px b - legendreExact ξ b.val| ≤ (6.7 * (b.val : ℝ) ^ 2 - 4.7 * b.val) * u)
    (C : Fin (D_t + 1) → Fin (D_x + 1) → ℂ) {sum_c : Float64Val} (sum_nonneg : sum_c.IsFin → 0 ≤ sum_c.val)
    (sum_ge : sum_c.IsFin → ∑ a, ∑ b, ‖C a b‖ ≤ sum_c.val + 20000 * etaMin)
    {Vre Vim Rd Rre Rim : Float64Val} (F : ℂ)
    (data : Vre.IsFin → Vim.IsFin → Rd.IsFin →
      0 ≤ Rd.val ∧ ‖F - ⟨Vre.val, Vim.val⟩‖ ≤ Rd.val * (1 + 8 * u) + (2 : ℝ) ^ (-1070 : ℤ))
    (product : Rre.IsFin → Rim.IsFin → ∃ X : ℂ, RefitProduct M Pt Px C X ∧
      ‖(⟨Rre.val, Rim.val⟩ : ℂ) - ((node_prefactor M (node_t M t0 t1 x)).val : ℂ) * X‖ ≤
        3 * u * ((node_prefactor M (node_t M t0 t1 x)).val * ‖X‖) + 4 * etaMin)
    {r : Float64Val}
    (h : r ∈ fit_residual M Vre Vim Rre Rim Rd (node_prefactor M (node_t M t0 t1 x)) sum_c shift D_t D_x)
    (fin : r.IsFin) :
    ‖F - ((((1 - node_exact t0.val t1.val τ) ^ 2 / node_exact t0.val t1.val τ : ℝ)) : ℂ) *
        ∑ a : Fin (D_t + 1), ∑ b : Fin (D_x + 1),
          C a b * (legendreExact τ a.val : ℂ) * (legendreExact ξ b.val : ℂ)‖ ≤
      r.val * (1 + 40 * u) + 3 / 10 ^ 309 := by
  have hu := u_nonneg
  have hu1 := u_le
  have e0 := etaMin_nonneg
  obtain ⟨t_pos, t_lt, tlow, -, T4⟩ := node_inside order node rfl away
  obtain ⟨-, -, -, -, T4'⟩ := node_inside order node' rfl away'
  obtain ⟨pf, perr, -, pval⟩ := node_spec M f0 f1 order fx node near rfl away
  obtain ⟨-, -, qf, qval⟩ := node_spec M f0 f1 order fx' node' near' rfl away'
  generalize node_exact t0.val t1.val τ = t at *
  generalize node_exact t0.val t1.val τ' = t' at *
  generalize node_prefactor M (node_t M t0 t1 x) = fh at *
  generalize node_p M (node_t M t0 t1 x) = p at *
  generalize node_p M (node_t M t0 t1 x') = pmin at *
  have T0 : (0 : ℝ) < t * (1 - t) := lt_of_lt_of_le (by norm_num) away
  obtain ⟨q0, qT, qs, uq⟩ := q_small (q := u / (t * (1 - t))) away T4 rfl
  have e30 : 30 * u / (t * (1 - t)) = 30 * (u / (t * (1 - t))) := by rw [mul_div_assoc]
  rw [e30] at perr
  have zdef : 316 / 10 * (u / (t * (1 - t))) ≤ 3200 / 101 * (u / (t * (1 - t))) := by linarith
  have zq0 : 32 * u * (1 / (101 / 100 * (t * (1 - t)))) = 3200 / 101 * (u / (t * (1 - t))) := by
    have h1 := T0.ne'
    have h2 := t_pos.ne'
    have h3 := t_lt.ne'
    field_simp
    ring
  generalize u / (t * (1 - t)) = q at *
  -- the factor
  have f_pos : 0 < (1 - t) ^ 2 / t := div_pos (pow_pos t_lt 2) t_pos
  have f_le : (1 - t) ^ 2 / t ≤ 10 ^ 10 := by
    rw [div_le_iff₀ t_pos]
    have h1 : (1 - t) ^ 2 ≤ 1 := pow_le_one₀ t_lt.le (by linarith)
    linarith
  generalize (1 - t) ^ 2 / t = f at *
  have fh_err := abs_le.1 perr
  have qf6 : 30 * q * f ≤ 1 / 1000 * f := mul_le_mul_of_nonneg_right (by linarith) f_pos.le
  have fh_pos : 0 < fh.val := by linarith [fh_err.1]
  have fh_le : fh.val ≤ 11 * 10 ^ 9 := by linarith [fh_err.2]
  have f_fh : f ≤ 1002 / 1000 * fh.val := by linarith [fh_err.1]
  have ferr : |fh.val - f| ≤ 31 * q * fh.val := by
    refine perr.trans ?_
    have h1 := mul_le_mul_of_nonneg_left f_fh (show (0 : ℝ) ≤ 30 * q by linarith)
    have h2 := mul_nonneg q0 fh_pos.le
    linarith
  -- the smallest `(1 - t) t`
  have pmin_low : 9 / 10 ^ 11 ≤ pmin.val := by
    have h := (abs_le.1 qval).1
    have : (1 : ℝ) / 10 ^ 10 ≤ t' * (1 - t') := away'
    linarith
  have pmin_pos : 0 < pmin.val := lt_of_lt_of_le (by norm_num) pmin_low
  have pmin_up : pmin.val ≤ 101 / 100 * (t * (1 - t)) := by
    have h := (abs_le.1 pval).2
    linarith
  have pmin_q : pmin.val ≤ 26 / 100 := by
    have h := (abs_le.1 qval).2
    linarith
  have z_low : 316 / 10 * q ≤ 32 * u * (1 / pmin.val) := by
    have h1 := one_div_le_one_div_of_le pmin_pos pmin_up
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 32 * u by linarith)
    rw [zq0] at h2
    linarith
  -- unfold the run
  unfold fit_residual at h
  obtain ⟨m, hm, h⟩ := Prog.mem_bind.1 h
  have er : r = M.add_rn (M.add_rn (M.mul_rn m (lit M (1 + 8 * u))) Rd)
      (M.mul_rn (M.mul_rn fh sum_c) (M.add_rn shift
        (lit M (((8 * (D_t * D_t + D_x * D_x) + 100 : ℕ) : ℝ) * u)))) := h
  have eops : ((8 * (D_t * D_t + D_x * D_x) + 100 : ℕ) : ℝ) =
      8 * ((D_t : ℝ) ^ 2 + (D_x : ℝ) ^ 2) + 100 := by push_cast; ring
  generalize (8 * (D_t * D_t + D_x * D_x) + 100 : ℕ) = ops at er eops
  rw [er] at fin ⊢
  obtain ⟨gapf, perf⟩ := add_rn_isFin_args M fin
  obtain ⟨gf, Rdf⟩ := add_rn_isFin_args M gapf
  have mf := (mul_rn_isFin_args M gf).1
  obtain ⟨p1f, s1f⟩ := mul_rn_isFin_args M perf
  have sumf := (mul_rn_isFin_args M p1f).2
  have shf := (add_rn_isFin_args M s1f).1
  obtain ⟨dref, dimf, -, -⟩ := hm mf
  obtain ⟨Vref, Rref⟩ := sub_rn_isFin_args M dref
  obtain ⟨Vimf, Rimf⟩ := sub_rn_isFin_args M dimf
  obtain ⟨Rd0, FV⟩ := data Vref Vimf Rdf
  obtain ⟨X, run, last⟩ := product Rref Rimf
  have sh := shift_spec M qf pmin_low pmin_q q0 z_low quot shf
  -- `shift + ops U`
  have dt60 : (D_t : ℝ) ≤ 60 := by exact_mod_cast Dt60
  have dx60 : (D_x : ℝ) ≤ 60 := by exact_mod_cast Dx60
  have Q0 : (0 : ℝ) ≤ (D_t : ℝ) ^ 2 + (D_x : ℝ) ^ 2 := by positivity
  have Q7 : (D_t : ℝ) ^ 2 + (D_x : ℝ) ^ 2 ≤ 7200 := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg D_t) dt60 2
    have h2 := pow_le_pow_left₀ (Nat.cast_nonneg D_x) dx60 2
    linarith
  have XS := refit_error M Dt1 Dt60 Dx1 Dx60 Pt (fun a => legendreExact τ a.val) Px
    (fun b => legendreExact ξ b.val) C X
    (fun a => legendreExact_bound_closed a.val (abs_le.1 node))
    (fun b => legendreExact_bound_closed b.val (abs_le.1 xnode)) errt errx run
  have SigS : ‖∑ a : Fin (D_t + 1), ∑ b : Fin (D_x + 1),
      C a b * (legendreExact τ a.val : ℂ) * (legendreExact ξ b.val : ℂ)‖ ≤ ∑ a, ∑ b, ‖C a b‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    have Pa : |legendreExact τ a.val| ≤ 1 := legendreExact_bound_closed a.val (abs_le.1 node)
    have Qb : |legendreExact ξ b.val| ≤ 1 := legendreExact_bound_closed b.val (abs_le.1 xnode)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left Pa (norm_nonneg _)) Qb (abs_nonneg _)
      (mul_nonneg (norm_nonneg _) zero_le_one)).trans (by rw [mul_one, mul_one])
  generalize (∑ a : Fin (D_t + 1), ∑ b : Fin (D_x + 1),
    C a b * (legendreExact τ a.val : ℂ) * (legendreExact ξ b.val : ℂ)) = Sig at XS SigS ⊢
  have S0 : 0 ≤ ∑ a, ∑ b, ‖C a b‖ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have sum_low : (∑ a, ∑ b, ‖C a b‖) - 20000 * etaMin ≤ sum_c.val := by
    have := sum_ge sumf
    linarith
  generalize (∑ a, ∑ b, ‖C a b‖) = S at XS SigS S0 sum_low
  generalize (D_t : ℝ) ^ 2 + (D_x : ℝ) ^ 2 = Q at XS Q0 Q7 eops
  obtain ⟨s0, s1k, slow⟩ := sum_spec M ops eops Q0 Q7 q0 sh s1f
  obtain ⟨per0, per_low⟩ := per_spec M fh_pos.le (sum_nonneg sumf) s0 s1k perf
  have κs : (8 * Q + 10) * u ≤ 1 / 10 ^ 10 := by
    have := mul_le_mul (show 8 * Q + 10 ≤ 60000 by linarith) hu1 hu (by norm_num : (0 : ℝ) ≤ 60000)
    linarith
  have main : 31 * q + (8 * Q + 10) * u + 4 * u ≤
      (1 - 2 * u) * (M.add_rn shift (lit M ((ops : ℝ) * u))).val := by
    refine le_trans ?_ slow
    linarith
  have third := third_spec fh_pos fh_le S0 q0 κs rfl ferr SigS XS last s0 s1k main sum_low per_low
  have total := collect_spec M hm rfl fin Rd0 per0
  have tri : ‖F - (f : ℂ) * Sig‖ ≤ ‖F - ⟨Vre.val, Vim.val⟩‖ +
      ‖(⟨Vre.val, Vim.val⟩ : ℂ) - ⟨Rre.val, Rim.val⟩‖ + ‖(⟨Rre.val, Rim.val⟩ : ℂ) - (f : ℂ) * Sig‖ := by
    have h1 := norm_sub_le_norm_sub_add_norm_sub F ⟨Vre.val, Vim.val⟩ ((f : ℂ) * Sig)
    have h2 := norm_sub_le_norm_sub_add_norm_sub ⟨Vre.val, Vim.val⟩ ⟨Rre.val, Rim.val⟩ ((f : ℂ) * Sig)
    linarith
  have small : (2 : ℝ) ^ (-1070 : ℤ) + 2 * 10 ^ 14 * etaMin + 20 * etaMin ≤ 3 / 10 ^ 309 := by
    have e1 : (2 : ℝ) ^ (-1070 : ℤ) = 16 * etaMin := by
      rw [etaMin_eq, show (-1070 : ℤ) = 4 + -1074 by norm_num, zpow_add₀ two_ne_zero]
      norm_num
    have e2 : (3 * 10 ^ 14 : ℝ) * etaMin ≤ 3 / 10 ^ 309 := by
      rw [etaMin_eq, zpow_neg, ← div_eq_mul_inv, show (1074 : ℤ) = ((1074 : ℕ) : ℤ) from rfl, zpow_natCast,
        div_le_div_iff₀ (by positivity) (by positivity), mul_assoc, ← pow_add]
      exact mul_le_mul_of_nonneg_left ten_two (by norm_num)
    linarith
  linarith

/-- The assumptions of `fit_residual.contract` can be met together: one polar cell `[0, 1]` in `t`, its middle node,
degrees 1, the exact polynomial values and all data 0; the call has a finite result, and the contract applies to it. -/
example (M : ArithModel) : ∃ shift r,
    shift ∈ torch_div_number M (lit M (32 * u)) (node_p M (node_t M float64Zero float64One float64Zero)) ∧
    r ∈ fit_residual M float64Zero float64Zero float64Zero float64Zero float64Zero
      (node_prefactor M (node_t M float64Zero float64One float64Zero)) float64Zero shift 1 1 ∧ r.IsFin ∧
    ‖(0 : ℂ) - ((((1 - node_exact float64Zero.val float64One.val 0) ^ 2 /
          node_exact float64Zero.val float64One.val 0 : ℝ)) : ℂ) *
        ∑ a : Fin (1 + 1), ∑ b : Fin (1 + 1),
          (0 : ℂ) * (legendreExact 0 a.val : ℂ) * (legendreExact 0 b.val : ℂ)‖ ≤
      r.val * (1 + 40 * u) + 3 / 10 ^ 309 := by
  have ht : (1 / 2 : ℝ) = node_exact float64Zero.val float64One.val 0 := by
    rw [val_float64Zero, val_float64One, node_exact]; norm_num
  obtain ⟨pf, -, qf, qv⟩ := node_spec M (t0 := float64Zero) (t1 := float64One) (x := float64Zero) (τ := 0)
    isFin_float64Zero isFin_float64One (by rw [val_float64Zero, val_float64One]; norm_num) isFin_float64Zero
    (by rw [abs_zero]; exact zero_le_one) (by simp [val_float64Zero]) ht (by norm_num)
  set p := node_p M (node_t M float64Zero float64One float64Zero) with hp
  set fh := node_prefactor M (node_t M float64Zero float64One float64Zero) with hfh
  have pmin : 1 / 5 ≤ p.val := by
    have h := (abs_le.1 qv).1
    linarith
  have c32 : (lit M (32 * u)).IsFin ∧ |(lit M (32 * u)).val| ≤ 1 := by
    have h := round_fin M (x := 32 * u) (m := 1) (by omega)
      (by rw [abs_of_nonneg (by linarith [u_nonneg])]; push_cast; linarith [u_le])
    exact ⟨h.1, by simpa using h.2.2⟩
  have quo : |(lit M (32 * u)).val / p.val| ≤ ((5 : ℕ) : ℝ) := by
    rw [abs_div, abs_of_pos (show 0 < p.val by linarith), div_le_iff₀ (by linarith)]
    refine c32.2.trans ?_
    push_cast
    linarith
  have sh := round_fin M (m := 5) (by omega) quo
  rw [show lit M ((lit M (32 * u)).val / p.val) = M.div_rn (lit M (32 * u)) p by
    rw [div_rn_finite M c32.1 qf (by linarith)]; rfl] at sh
  set shift := M.div_rn (lit M (32 * u)) p with hshift
  have zero : ∀ a b : Float64Val, a.IsFin → b.IsFin → a.val * b.val = 0 →
      (M.mul_rn a b).IsFin ∧ (M.mul_rn a b).val = 0 := by
    intro a b ha hb h
    have h' := round_fin M (x := a.val * b.val) (m := 0) (by omega) (by rw [h, abs_zero]; simp)
    rw [← mul_lit M ha hb] at h'
    exact ⟨h'.1, by rw [h'.2.1, h, rn_zero]⟩
  have zadd : ∀ a b : Float64Val, a.IsFin → b.IsFin → a.val + b.val = 0 →
      (M.add_rn a b).IsFin ∧ (M.add_rn a b).val = 0 := by
    intro a b ha hb h
    have h' := round_fin M (x := a.val + b.val) (m := 0) (by omega) (by rw [h, abs_zero]; simp)
    rw [show lit M (a.val + b.val) = M.add_rn a b from (add_rn_finite M ha hb).symm] at h'
    exact ⟨h'.1, by rw [h'.2.1, h, rn_zero]⟩
  have zsub : (M.sub_rn float64Zero float64Zero).IsFin ∧ (M.sub_rn float64Zero float64Zero).val = 0 := by
    have h' := round_fin M (x := float64Zero.val - float64Zero.val) (m := 0) (by omega) (by simp)
    rw [← sub_lit M isFin_float64Zero isFin_float64Zero] at h'
    exact ⟨h'.1, by rw [h'.2.1, sub_self, rn_zero]⟩
  have m0 : float64Zero ∈ torch_abs (M.sub_rn float64Zero float64Zero) (M.sub_rn float64Zero float64Zero) := by
    intro _
    refine ⟨zsub.1, zsub.1, val_float64Zero.ge, ?_⟩
    have e : (⟨(M.sub_rn float64Zero float64Zero).val, (M.sub_rn float64Zero float64Zero).val⟩ : ℂ) = 0 := by
      rw [zsub.2]; rfl
    rw [e, norm_zero, val_float64Zero, sub_zero, abs_zero]
    linarith [etaMin_nonneg]
  -- the constants
  have cu : (lit M ((((8 * (1 * 1 + 1 * 1) + 100 : ℕ)) : ℝ) * u)).IsFin ∧
      |(lit M ((((8 * (1 * 1 + 1 * 1) + 100 : ℕ)) : ℝ) * u)).val| ≤ 1 := by
    have h := round_fin M (x := (((8 * (1 * 1 + 1 * 1) + 100 : ℕ)) : ℝ) * u) (m := 1) (by omega)
      (by rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) u_nonneg)]; push_cast; linarith [u_le])
    exact ⟨h.1, by simpa using h.2.2⟩
  have s1 := round_fin M (x := shift.val + (lit M ((((8 * (1 * 1 + 1 * 1) + 100 : ℕ)) : ℝ) * u)).val) (m := 6)
    (by omega) (by
      refine (abs_add_le _ _).trans ?_
      have h1 := sh.2.2
      have h2 := cu.2
      push_cast at h1 h2 ⊢
      linarith)
  rw [show lit M (shift.val + (lit M ((((8 * (1 * 1 + 1 * 1) + 100 : ℕ)) : ℝ) * u)).val) =
    M.add_rn shift (lit M ((((8 * (1 * 1 + 1 * 1) + 100 : ℕ)) : ℝ) * u)) from
    (add_rn_finite M sh.1 cu.1).symm] at s1
  have p1 := zero fh float64Zero pf isFin_float64Zero (by rw [val_float64Zero, mul_zero])
  have per := zero _ _ p1.1 s1.1 (by rw [p1.2, zero_mul])
  have c8 : (lit M (1 + 8 * u)).IsFin :=
    (round_fin M (x := 1 + 8 * u) (m := 2) (by omega)
      (by rw [abs_of_nonneg (by linarith [u_nonneg])]; push_cast; linarith [u_le])).1
  have g := zero float64Zero _ isFin_float64Zero c8 (by rw [val_float64Zero, zero_mul])
  have gap := zadd _ float64Zero g.1 isFin_float64Zero (by rw [g.2, val_float64Zero, add_zero])
  have res := zadd _ _ gap.1 per.1 (by rw [gap.2, per.2, add_zero])
  -- the contract applies
  have run : M.add_rn (M.add_rn (M.mul_rn float64Zero (lit M (1 + 8 * u))) float64Zero)
        (M.mul_rn (M.mul_rn fh float64Zero)
          (M.add_rn shift (lit M ((((8 * (1 * 1 + 1 * 1) + 100 : ℕ)) : ℝ) * u)))) ∈
      fit_residual M float64Zero float64Zero float64Zero float64Zero float64Zero fh float64Zero shift 1 1 :=
    Prog.mem_bind.2 ⟨float64Zero, m0, rfl⟩
  refine ⟨shift, _, Or.inr rfl, run, res.1, ?_⟩
  have away : (1 : ℝ) / 10 ^ 10 ≤ node_exact float64Zero.val float64One.val 0 *
      (1 - node_exact float64Zero.val float64One.val 0) := by
    rw [← ht]; norm_num
  have tau : |(0 : ℝ)| ≤ 1 := by rw [abs_zero]; exact zero_le_one
  have near0 : |float64Zero.val - 0| ≤ 2 * u * |(0 : ℝ)| := by simp [val_float64Zero]
  have err : ∀ a : Fin (1 + 1),
      |legendreExact 0 a.val - legendreExact 0 a.val| ≤ (6.7 * (a.val : ℝ) ^ 2 - 4.7 * a.val) * u := by
    intro a
    rw [sub_self, abs_zero]
    refine mul_nonneg ?_ u_nonneg
    have h0 : (0 : ℝ) ≤ (a.val : ℝ) := Nat.cast_nonneg _
    rcases Nat.eq_zero_or_pos a.val with h | h
    · rw [h]; norm_num
    · have h1 : (1 : ℝ) ≤ (a.val : ℝ) := by exact_mod_cast h
      nlinarith
  have z0 : (⟨float64Zero.val, float64Zero.val⟩ : ℂ) = 0 := by rw [val_float64Zero]; rfl
  have prod : RefitProduct M (fun a : Fin (1 + 1) => legendreExact 0 a.val)
      (fun b : Fin (1 + 1) => legendreExact 0 b.val) (fun _ _ => (0 : ℂ)) 0 := by
    have zero_sum : ∀ {ι : Type} [Fintype ι] (a : ι → ℝ), ProductSum a (fun _ => (0 : ℂ)) 0 := by
      intro ι _ a
      unfold ProductSum
      simp only [mul_zero, Finset.sum_const_zero, sub_zero, norm_zero, zero_add]
      exact mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) etaMin_nonneg
    exact Or.inl ⟨fun _ => 0, fun _ => zero_sum _, zero_sum _⟩
  exact fit_residual.contract M (D_t := 1) (D_x := 1) (t0 := float64Zero) (t1 := float64One) (x := float64Zero)
    (x' := float64Zero) (shift := shift) (τ := 0) (τ' := 0) (ξ := 0)
    le_rfl (by norm_num) le_rfl (by norm_num)
    isFin_float64Zero isFin_float64One (by rw [val_float64Zero, val_float64One]; norm_num)
    isFin_float64Zero tau near0 away isFin_float64Zero tau near0 away le_rfl (Or.inr rfl) tau
    (fun a => legendreExact 0 a.val) (fun b => legendreExact 0 b.val) err err (fun _ _ => 0)
    (sum_c := float64Zero) (fun _ => val_float64Zero.ge)
    (fun _ => by
      simp only [norm_zero, Finset.sum_const_zero, val_float64Zero, zero_add]
      exact mul_nonneg (by norm_num) etaMin_nonneg)
    (Vre := float64Zero) (Vim := float64Zero) (Rd := float64Zero) (Rre := float64Zero) (Rim := float64Zero) 0
    (fun _ _ _ => ⟨val_float64Zero.ge, by
      rw [z0, sub_zero, norm_zero, val_float64Zero, zero_mul, zero_add]
      exact zpow_nonneg zero_le_two _⟩)
    (fun _ _ => ⟨0, prod, by
      rw [z0, mul_zero, sub_zero, norm_zero, mul_zero, mul_zero, zero_add]
      exact mul_nonneg (by norm_num) etaMin_nonneg⟩)
    run res.1

/-! ### `centre_half` -/

/-- Lines 152-153, one entry: the centre `(lo + hi) / 2` and the half width `(hi - lo) / 2`. -/
noncomputable def centre_half (M : ArithModel) (lo hi : Float64Val) : Float64Val × Float64Val :=
  (M.div_rn (M.add_rn lo hi) float64Two, M.div_rn (M.sub_rn hi lo) float64Two)

/-- A double of size at least `10^-12` or 0 is a multiple of `2^-92`. -/
private lemma centre_grid {a : ℝ} (ha : IsFloat64Unbounded a) (h : a = 0 ∨ 1 / 10 ^ 12 ≤ |a|) :
    ∃ n : ℤ, a = (n : ℝ) * (2 : ℝ) ^ (-92 : ℤ) := by
  rcases h with h | h
  · exact ⟨0, by simpa using h⟩
  · have low : (2 : ℝ) ^ (-40 : ℤ) ≤ |a| := le_trans (by norm_num) h
    obtain ⟨n, hn⟩ := Rel.grid ha low
    exact ⟨n, by rwa [show (-40 - 52 : ℤ) = -92 by norm_num] at hn⟩

/-- One entry: `x + y` rounded and halved, where `x`, `y` are multiples of `2^-92`. -/
private lemma centre_half_one (M : ArithModel) {a b : ℝ} (ha : IsFloat64Unbounded a) (hb : IsFloat64Unbounded b)
    (ga : ∃ n : ℤ, a = (n : ℝ) * (2 : ℝ) ^ (-92 : ℤ)) (gb : ∃ n : ℤ, b = (n : ℝ) * (2 : ℝ) ^ (-92 : ℤ))
    (size : |a + b| ≤ 10 ^ 13) :
    (M.div_rn (lit M (a + b)) float64Two).IsFin ∧
    |(M.div_rn (lit M (a + b)) float64Two).val - (a + b) / 2| ≤ u * |a + b| / 2 ∧
    (M.div_rn (lit M (a + b)) float64Two).val = M.rn (a + b) / 2 := by
  have big := ten_pow_100_le_omegaMax
  have n13 : (10 : ℝ) ^ 13 ≤ 10 ^ 100 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have om : |a + b| ≤ omegaMax := size.trans (n13.trans big)
  obtain ⟨sf, sv⟩ := lit_val M om
  have err := rn_add_err M ha hb
  have grid : a + b = 0 ∨ (2 : ℝ) ^ (-92 : ℤ) ≤ |a + b| := by
    obtain ⟨n, hn⟩ := ga
    obtain ⟨m, hm⟩ := gb
    have e : a + b = ((n + m : ℤ) : ℝ) * (2 : ℝ) ^ (-92 : ℤ) := by
      rw [hn, hm]
      push_cast
      ring
    by_cases h : a + b = 0
    · exact Or.inl h
    · rw [e] at h ⊢
      exact Or.inr (Rel.grid_size h)
  have half : M.rn (a + b) = 0 ∨ (2 : ℝ) ^ (-1000 : ℤ) ≤ |M.rn (a + b)| := by
    rcases grid with h | h
    · rw [h, rn_zero]
      exact Or.inl rfl
    · right
      have u2 : u * |a + b| ≤ 1 / 2 * |a + b| :=
        mul_le_mul_of_nonneg_right (le_trans u_le (by norm_num)) (abs_nonneg _)
      have tri := abs_sub_abs_le_abs_sub (a + b) (M.rn (a + b))
      rw [abs_sub_comm (a + b)] at tri
      have low : |a + b| / 2 ≤ |M.rn (a + b)| := by linarith only [tri, err, u2]
      have p93 : (2 : ℝ) ^ (-1000 : ℤ) ≤ (2 : ℝ) ^ (-92 : ℤ) / 2 := by
        rw [div_eq_mul_inv, ← zpow_sub_one₀ two_ne_zero]
        exact zpow_le_zpow_right₀ one_le_two (by norm_num)
      exact p93.trans (le_trans ((div_le_div_iff_of_pos_right two_pos).2 h) low)
  have hf : IsFloat64Unbounded (M.rn (a + b) / 2) := Rel.half_float (M.rn_mem _) half
  have two0 : float64Two.val ≠ 0 := by
    rw [val_float64Two]
    norm_num
  have om2 : |M.rn (a + b) / 2| ≤ omegaMax := by
    have h : |M.rn (a + b)| ≤ |a + b| + u * |a + b| := by
      have := abs_sub_abs_le_abs_sub (M.rn (a + b)) (a + b)
      linarith only [this, err]
    have h2 : u * |a + b| ≤ |a + b| := mul_le_of_le_one_left (abs_nonneg _) u_lt_one.le
    rw [abs_div, abs_two]
    have n : (10 : ℝ) ^ 13 ≤ omegaMax := n13.trans big
    linarith only [h, h2, size, n]
  obtain ⟨qf, qv⟩ := lit_val M om2
  have e : M.div_rn (lit M (a + b)) float64Two = lit M (M.rn (a + b) / 2) := by
    rw [div_rn_finite M sf isFin_float64Two two0, sv, val_float64Two]
    rfl
  have v : (M.div_rn (lit M (a + b)) float64Two).val = M.rn (a + b) / 2 := by
    rw [e, qv, rn_of_unbounded M hf]
  refine ⟨by rw [e]; exact qf, ?_, v⟩
  have h : M.rn (a + b) / 2 - (a + b) / 2 = (M.rn (a + b) - (a + b)) / 2 := by ring
  rw [v, h, abs_div, abs_two]
  exact (div_le_div_iff_of_pos_right two_pos).2 err

/-- `lo < hi` are finite doubles of size between `10^-12` and `10^12`, or 0 (the angles of a piece; neighbouring
breaks and the sides of a cell: (L) of the page). -/
theorem centre_half.contract (M : ArithModel) {lo hi : Float64Val} (lo_fin : lo.IsFin) (hi_fin : hi.IsFin)
    (lt : lo.val < hi.val) (lo_size : lo.val = 0 ∨ 1 / 10 ^ 12 ≤ |lo.val| ∧ |lo.val| ≤ 10 ^ 12)
    (hi_size : hi.val = 0 ∨ 1 / 10 ^ 12 ≤ |hi.val| ∧ |hi.val| ≤ 10 ^ 12) :
    (centre_half M lo hi).1.IsFin ∧ (centre_half M lo hi).2.IsFin ∧
    |(centre_half M lo hi).1.val - (lo.val + hi.val) / 2| ≤ u * |lo.val + hi.val| / 2 ∧
    |(centre_half M lo hi).2.val - (hi.val - lo.val) / 2| ≤ u * (hi.val - lo.val) / 2 ∧
    0 < (centre_half M lo hi).2.val := by
  have fl : IsFloat64Unbounded lo.val := isFloat64Unbounded_val lo_fin
  have fh : IsFloat64Unbounded hi.val := isFloat64Unbounded_val hi_fin
  have fneg : IsFloat64Unbounded (-lo.val) := by
    obtain ⟨n, e, hn, he, h⟩ := fl
    refine ⟨-n, e, by rwa [abs_neg], he, ?_⟩
    rw [h]
    push_cast
    ring
  have up : ∀ a : ℝ, (a = 0 ∨ 1 / 10 ^ 12 ≤ |a| ∧ |a| ≤ 10 ^ 12) → |a| ≤ 10 ^ 12 := by
    rintro a (h | h)
    · rw [h, abs_zero]
      positivity
    · exact h.2
  have dn : ∀ a : ℝ, (a = 0 ∨ 1 / 10 ^ 12 ≤ |a| ∧ |a| ≤ 10 ^ 12) → a = 0 ∨ 1 / 10 ^ 12 ≤ |a| :=
    fun a h => h.imp id And.left
  have two12 : (10 : ℝ) ^ 12 + 10 ^ 12 ≤ 10 ^ 13 := by norm_num
  have gl := centre_grid fl (dn _ lo_size)
  have gh := centre_grid fh (dn _ hi_size)
  have gneg : ∃ n : ℤ, -lo.val = (n : ℝ) * (2 : ℝ) ^ (-92 : ℤ) := by
    obtain ⟨n, h⟩ := gl
    refine ⟨-n, ?_⟩
    rw [h]
    push_cast
    ring
  have sum := centre_half_one M fl fh gl gh
    ((abs_add_le _ _).trans ((add_le_add (up _ lo_size) (up _ hi_size)).trans two12))
  have dif := centre_half_one M fh fneg gh gneg
    ((abs_add_le _ _).trans ((add_le_add (up _ hi_size) (by rw [abs_neg]; exact up _ lo_size)).trans two12))
  rw [← sub_eq_add_neg] at dif
  have es : M.add_rn lo hi = lit M (lo.val + hi.val) := add_rn_finite M lo_fin hi_fin
  have ed : M.sub_rn hi lo = lit M (hi.val - lo.val) := sub_rn_finite M hi_fin lo_fin
  have d0 : 0 < hi.val - lo.val := sub_pos.2 lt
  unfold centre_half
  rw [es, ed]
  refine ⟨sum.1, dif.1, sum.2.1, ?_, ?_⟩
  · have h := dif.2.1
    rwa [abs_of_pos d0] at h
  · have h := dif.2.1
    rw [abs_of_pos d0] at h
    have low := (abs_le.1 h).1
    have um : u * (hi.val - lo.val) ≤ 1 / 2 * (hi.val - lo.val) :=
      mul_le_mul_of_nonneg_right (le_trans u_le (by norm_num)) d0.le
    change 0 < (M.div_rn (lit M (hi.val - lo.val)) float64Two).val
    linarith only [low, um, d0]

/-- The assumptions can be met: `lo = 0`, `hi = 1`. -/
example (M : ArithModel) : 0 < (centre_half M float64Zero float64One).2.val := by
  have one : (1 : ℝ) / 10 ^ 12 ≤ |float64One.val| ∧ |float64One.val| ≤ 10 ^ 12 := by
    rw [val_float64One, abs_one]
    norm_num
  exact (centre_half.contract M isFin_float64Zero isFin_float64One
    (by rw [val_float64Zero, val_float64One]; norm_num) (Or.inl val_float64Zero) (Or.inr one)).2.2.2.2

/-! ### `rounding_per_bound` -/

/-- A function of the card (`hypot`, `tan`, `**2`, `log1p`) with the exact value `y`: a relative error of at most
`8 u`, and `2 η` near 0 (`Assumptions.md`, section 3 and N11). -/
def card8 (y : ℝ) : Prog Float64Val := Lib.approx True (8 * u) (2 * etaMin) y

theorem exists_card8 (y : ℝ) : ∃ r, r ∈ card8 y :=
  Lib.exists_approx (by linarith [u_nonneg]) (by linarith [etaMin_nonneg])

/-- `rounding_per_bound`, lines 376-405, for one piece. `kind_low`, `kind_high` are the columns 5 and 7 of `P`,
`theta_0`, `theta_1` the columns 3 and 4; `t_half`, ..., `z_half` come from `geo`; `Rb` is `Rb[i]`. The degrees,
`q`, `wK = W` and the counts are whole numbers. The three outputs are `kappa`, `r_far`, `tilt`.

`maximum`, `minimum`, `clamp` choose one of two numbers (`Rel.fmax`, `Rel.fmin`); a division of an array by a number
of Python is `torch_div_number`. -/
noncomputable def rounding_per_bound (M : ArithModel) (kind_low kind_high : ℕ)
    (theta_0 theta_1 t_half x_half rho_mid rho_half z_mid z_half Rb : Float64Val) (D_t D_x : ℕ)
    (L0 rc beta : Float64Val) (q W Nu Nv : ℕ) : Prog (Float64Val × Float64Val × Float64Val) := do
  let r_far ← card8 (Real.sqrt ((M.add_rn rho_mid rho_half).val ^ 2 + (M.add_rn z_mid z_half).val ^ 2))
  let tn1 ← card8 (Real.tan theta_1.val)
  let tn0 ← card8 (Real.tan theta_0.val)
  let a ← torch_div_number M (if kind_low = 2 ∨ kind_high = 2 then tn1.abs else float64Zero) (lit M 4)
  let cot_0 := M.div_rn float64One (Rel.fmax tn0.abs (lit M (1 / 10 ^ 300)))
  let b ← torch_div_number M (if kind_low = 1 ∨ kind_high = 1 then cot_0 else float64Zero) (lit M 4)
  let tilt := M.add_rn (M.add_rn float64One a) b
  let r_inner ← card8 (Real.sqrt ((M.sub_rn rho_mid rho_half).val ^ 2 + (M.sub_rn z_mid z_half).val ^ 2))
  let r_near := M.mul_rn (Rel.fmax Rb r_inner) (M.sub_rn float64One (lit M (1 / 10 ^ 9)))
  let square ← card8 ((M.add_rn r_near L0).val ^ 2)
  let mu_t := M.div_rn (M.mul_rn r_far L0) square
  let v2 ← torch_div_number M r_far (M.mul_rn float64Two rc)
  let nu := Rel.fmin (M.div_rn r_far (Rel.fmax r_near (lit M (1 / 10 ^ 30)))) v2
  Prog.require (q ≤ 10)
  let ratio ← torch_div_number M r_far rc
  let lg ← card8 (Real.log (1 + ratio.val))
  let U := lit M u
  let radial_map := M.div_rn (M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn tilt (lit M D_t))
    (M.add_rn (lit M D_t) float64One)) (lit M 64)) U) (M.add_rn mu_t (lit M (1 / 10)))) t_half
  let angular_map := M.div_rn (M.mul_rn (M.mul_rn (M.mul_rn (lit M D_x) (lit M D_x)) (lit M 16)) U) x_half
  let box_map := M.div_rn (M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn tilt (lit M q))
    (M.add_rn (lit M q) float64One)) (lit M 66)) U) r_far) (Rel.fmin rho_half z_half)
  let phases := M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn tilt (lit M W)) beta.abs) (lit M 64)) U)
    (M.add_rn (M.add_rn nu float64One) lg)
  let sums := M.mul_rn (M.mul_rn (M.add_rn (M.add_rn (M.mul_rn (lit M Nu) (lit M Nv))
    (M.mul_rn (lit M 4) (M.add_rn (M.mul_rn (lit M D_t) (lit M D_t)) (M.mul_rn (lit M D_x) (lit M D_x)))))
    (lit M 400)) (lit M 4)) U
  let kappa := M.add_rn (M.add_rn (M.add_rn (M.add_rn radial_map angular_map) box_map) phases) sums
  pure (kappa, r_far, tilt)

/-- For `q ≤ 10` there is a result. -/
theorem rounding_per_bound.exists_result (M : ArithModel) (kind_low kind_high : ℕ)
    (theta_0 theta_1 t_half x_half rho_mid rho_half z_mid z_half Rb : Float64Val) (D_t D_x : ℕ)
    (L0 rc beta : Float64Val) {q : ℕ} (W Nu Nv : ℕ) (hq : q ≤ 10) :
    ∃ out, out ∈ rounding_per_bound M kind_low kind_high theta_0 theta_1 t_half x_half rho_mid rho_half z_mid
      z_half Rb D_t D_x L0 rc beta q W Nu Nv := by
  unfold rounding_per_bound
  refine Prog.exists_bind (exists_card8 _) fun _ _ => Prog.exists_bind (exists_card8 _) fun _ _ =>
    Prog.exists_bind (exists_card8 _) fun _ _ => Prog.exists_bind (exists_torch_div_number M _ _) fun _ _ =>
    Prog.exists_bind (exists_torch_div_number M _ _) fun _ _ => Prog.exists_bind (exists_card8 _) fun _ _ =>
    Prog.exists_bind (exists_card8 _) fun _ _ => Prog.exists_bind (exists_torch_div_number M _ _) fun _ _ =>
    Prog.exists_bind (Prog.exists_require hq) fun _ _ => Prog.exists_bind (exists_torch_div_number M _ _)
    fun _ _ => Prog.exists_bind (exists_card8 _) fun _ _ => Prog.exists_pure _

/-- `rounding_per_bound`, conclusions 1 and 2 of the page. The data are those of `RpbBase`; the held centres and half
sides are those of `centre_half`, within `u`. Of `beta` only `0 < beta ≤ 10^10` is used.

For every result: `q ≤ 10`; `r_far` is `far` up to a relative `10^-11`; unless `theta_0 = 0` beside a side of kind 1,
`tilt` is `T1` and `kappa` is `κ` up to a relative `10^-11`; in that case both are at least `10^280` or `+inf`. -/
theorem rounding_per_bound.contract (M : ArithModel) {kind_low kind_high : ℕ}
    {theta_0 theta_1 t_half x_half rho_mid rho_half z_mid z_half Rb L0 rc beta : Float64Val}
    {D_t D_x q W Nu Nv : ℕ} {ρ0 ρ1 z0 z1 Th Xh : ℝ}
    (d : RpbBase theta_0 theta_1 t_half x_half rho_mid rho_half z_mid z_half Rb L0 rc D_t D_x q W Nu Nv
      ρ0 ρ1 z0 z1 Th Xh)
    (beta_fin : beta.IsFin) (beta_pos : 0 < beta.val) (beta_le : beta.val ≤ 10 ^ 10)
    {kappa r_far tilt : Float64Val}
    (out : (kappa, r_far, tilt) ∈ rounding_per_bound M kind_low kind_high theta_0 theta_1 t_half x_half rho_mid
      rho_half z_mid z_half Rb D_t D_x L0 rc beta q W Nu Nv) :
    q ≤ 10 ∧
    (r_far.IsFin ∧ |r_far.val - rpbFar ρ1 z1| ≤ 1 / 10 ^ 11 * rpbFar ρ1 z1) ∧
    (theta_0.val ≠ 0 ∨ ¬(kind_low = 1 ∨ kind_high = 1) →
      (tilt.IsFin ∧ |tilt.val - rpbTilt kind_low kind_high theta_0.val theta_1.val|
        ≤ 1 / 10 ^ 11 * rpbTilt kind_low kind_high theta_0.val theta_1.val) ∧
      (kappa.IsFin ∧ |kappa.val - rpbKappa (rpbTilt kind_low kind_high theta_0.val theta_1.val) ρ0 ρ1 z0 z1 Th Xh
          Rb.val L0.val rc.val beta.val D_t D_x q W Nu Nv|
        ≤ 1 / 10 ^ 11 * rpbKappa (rpbTilt kind_low kind_high theta_0.val theta_1.val) ρ0 ρ1 z0 z1 Th Xh
          Rb.val L0.val rc.val beta.val D_t D_x q W Nu Nv)) ∧
    (theta_0.val = 0 → (kind_low = 1 ∨ kind_high = 1) → Rel.Huge (10 ^ 280) tilt ∧ Rel.Huge (10 ^ 280) kappa) := by
  unfold rounding_per_bound at out
  simp only [Prog.mem_bind, Prog.mem_pure, Prog.mem_require] at out
  obtain ⟨rf, hfar, tn1, htn1, tn0, htn0, a, ha, b, hb, ri, hri, sq, hsq, v2, hv2, _, q_le, t, ht, lg, hlg,
    last⟩ := out
  obtain ⟨e1, e2, e3⟩ : kappa = _ ∧ r_far = rf ∧ tilt = _ := by
    simpa only [Prod.mk.injEq] using last
  subst e1 e2 e3
  have core := kappa_pos M kind_low kind_high d beta_fin beta_pos beta_le q_le hfar htn1 htn0 ha hb hri hsq hv2
    ht hlg
  exact ⟨q_le, core⟩

/-- The assumptions can be met. -/
example : ∃ (theta_0 theta_1 t_half x_half rho_mid rho_half z_mid z_half Rb L0 rc beta : Float64Val)
    (D_t D_x q W Nu Nv : ℕ) (ρ0 ρ1 z0 z1 Th Xh : ℝ),
    RpbBase theta_0 theta_1 t_half x_half rho_mid rho_half z_mid z_half Rb L0 rc D_t D_x q W Nu Nv
      ρ0 ρ1 z0 z1 Th Xh ∧ beta.IsFin ∧ 0 < beta.val ∧ beta.val ≤ 10 ^ 10 ∧ q ≤ 10 := by
  have num : ∀ n : ℕ, n ≤ 2 ^ 53 - 1 → IsFloat64 (n : ℝ) := fun n h => isFloat64_natCast h
  have h10 : IsFloat64 (10 : ℝ) := by simpa using num 10 (by norm_num)
  have h1 : IsFloat64 (1 : ℝ) := by simpa using num 1 (by norm_num)
  have h2 : IsFloat64 (2 : ℝ) := by simpa using num 2 (by norm_num)
  have h0 : IsFloat64 (0 : ℝ) := by simpa using num 0 (by norm_num)
  have u1 : (0 : ℝ) ≤ u := u_nonneg
  refine ⟨float64Zero, float64One, float64One, float64One, .finite 2 h2, float64One, .finite 2 h2, float64One,
    float64Zero, .finite 10 h10, .finite 10 h10, float64One, 1, 1, 2, 0, 1, 1, 1, 3, 1, 3, 1, 1, ?_,
    isFin_float64One, by rw [val_float64One]; exact one_pos, by rw [val_float64One]; norm_num, by norm_num⟩
  have held : ∀ (x : Float64Val) (y : ℝ), x.IsFin → x.val = y → 0 ≤ y → x.IsFin ∧ |x.val - y| ≤ u * y := by
    intro x y f e y0
    refine ⟨f, ?_⟩
    rw [e, sub_self, abs_zero]
    exact mul_nonneg u1 y0
  have v2 : ∀ h : IsFloat64 (2 : ℝ), (Float64Val.finite 2 h).val = 2 := fun _ => rfl
  have v10 : ∀ h : IsFloat64 (10 : ℝ), (Float64Val.finite 10 h).val = 10 := fun _ => rfl
  exact
    { ρ0_nonneg := by norm_num
      ρ_half := by norm_num
      ρ1_le := by norm_num
      z0_nonneg := by norm_num
      z_half := by norm_num
      z1_le := by norm_num
      ρm_held := held _ _ trivial (by rw [v2]; norm_num) (by norm_num)
      ρh_held := held _ _ isFin_float64One (by rw [val_float64One]; norm_num) (by norm_num)
      zm_held := held _ _ trivial (by rw [v2]; norm_num) (by norm_num)
      zh_held := held _ _ isFin_float64One (by rw [val_float64One]; norm_num) (by norm_num)
      th_held := held _ _ isFin_float64One val_float64One (by norm_num)
      Th_size := by norm_num
      xh_held := held _ _ isFin_float64One val_float64One (by norm_num)
      Xh_size := by norm_num
      θ0_fin := isFin_float64Zero
      θ1_fin := isFin_float64One
      θ0_size := Or.inl val_float64Zero
      θ_order := by rw [val_float64Zero, val_float64One]; norm_num
      θ1_le := by rw [val_float64One]; norm_num
      Rb_fin := isFin_float64Zero
      Rb_size := by rw [val_float64Zero]; norm_num
      L0_fin := trivial
      L0_size := by rw [v10]; norm_num
      rc_fin := trivial
      rc_size := by rw [v10]; norm_num
      D_t_size := by norm_num
      D_x_size := by norm_num
      q_pos := by norm_num
      W_le := by norm_num
      Nu_le := by norm_num
      Nv_le := by norm_num }

/-! ### `gram_factors` -/

/-- The order (first number of `shapes`) of each of the three factors: `q+1`, `q+1`, `q`. -/
def gramOrder (q : ℕ) : Fin 3 → ℕ := ![q + 1, q + 1, q]

/-- The entry `k / sqrt(4 k^2 - 1)` of `jacobi`, lines 834-836, as the caller builds it. -/
noncomputable def jacobiOff (M : ArithModel) (k : ℕ) : Float64Val :=
  M.div_rn (lit M (k : ℝ)) (M.sqrt_rn (lit M (4 * (k : ℝ) * k - 1)))

/-- Line 802: `(r0 + r1) / 2 * eye + (r1 - r0) / 2 * jacobi`, entry by entry. -/
noncomputable def gramEntry {n : ℕ} (M : ArithModel) (r0 r1 : Float64Val) (jacobi : Fin n → Fin n → Float64Val)
    (i j : Fin n) : Float64Val :=
  M.add_rn (M.mul_rn (M.div_rn (M.add_rn r0 r1) float64Two) (if i = j then float64One else float64Zero))
    (M.mul_rn (M.div_rn (M.sub_rn r1 r0) float64Two) (jacobi i j))

/-- Line 808: `defect = norm + 1e-12 * size * size * r1`. -/
noncomputable def gramDefect (M : ArithModel) (norm size r1 : Float64Val) : Float64Val :=
  M.add_rn norm (M.mul_rn (M.mul_rn (M.mul_rn (lit M (1 / 10 ^ 12)) size) size) r1)

/-- `gram_factors`, lines 799-814. The factors `L` (by NumPy), the largest of their norms `n2` and the largest norm
`ndef` of `I - L gram L^T` are proposals: any doubles. The two tests are exact: `norm_bound_holds` is the elimination
`NormPass` in fractions, and `defect_bound_holds` passes only if a ball that contains the sum of the squares lies
below `defect^2`. The outputs are `gram`, `size`, `defect` (the factors are the inputs `L`). -/
noncomputable def gram_factors (M : ArithModel) (r0 r1 : Float64Val) (q : ℕ)
    (jacobi : Fin (q + 2) → Fin (q + 2) → Float64Val)
    (L : (k : Fin 3) → Fin (gramOrder q k) → Fin (gramOrder q k) → Float64Val) (n2 ndef : Float64Val) :
    Prog ((Fin (q + 2) → Fin (q + 2) → Float64Val) × Float64Val × Float64Val) := do
  let gram := gramEntry M r0 r1 jacobi
  Prog.require (∀ k i j, (L k i j).IsFin)
  let size := M.mul_rn n2 (M.add_rn float64One (lit M (1 / 10 ^ 9)))
  Prog.require size.IsFin
  Prog.require (∀ k, NormPass (gramOrder q k) (normMatrix (fun i j => (L k i j).val) size.val))
  let defect := gramDefect M ndef size r1
  Prog.require (Float64Val.lt defect (lit M (1 / 10 ^ 6)))
  Prog.require (∀ k, ∃ F : Arb,
    F.Contains (∑ i, ∑ j, defectEntry (fun i j => (L k i j).val)
      (gammaExact r0.val r1.val (gramOrder q k)) i j ^ 2) ∧ F.mid + F.rad ≤ defect.val ^ 2)
  pure (gram, size, defect)

/-- The matrix that the caller passes as `jacobi`: `k / sqrt(4 k^2 - 1)` beside the diagonal, computed with three
digits to spare, and exact zeros elsewhere. -/
def JacobiGiven {n : ℕ} (jacobi : Fin n → Fin n → Float64Val) : Prop :=
  ∀ i j : Fin n, (jacobi i j).IsFin ∧
    ((j : ℕ) = i + 1 → |(jacobi i j).val - ((i : ℕ) + 1) / Real.sqrt (4 * (((i : ℕ) : ℝ) + 1) ^ 2 - 1)|
      ≤ 3 * u * (((i : ℕ) + 1) / Real.sqrt (4 * (((i : ℕ) : ℝ) + 1) ^ 2 - 1))) ∧
    ((i : ℕ) = j + 1 → |(jacobi i j).val - ((j : ℕ) + 1) / Real.sqrt (4 * (((j : ℕ) : ℝ) + 1) ^ 2 - 1)|
      ≤ 3 * u * (((j : ℕ) + 1) / Real.sqrt (4 * (((j : ℕ) : ℝ) + 1) ^ 2 - 1))) ∧
    ((j : ℕ) ≠ i + 1 → (i : ℕ) ≠ j + 1 → (jacobi i j).val = 0)

/-- The entry that the caller builds (`sqrt` and one division, `4 k^2 - 1` exact) is within `3 u`. -/
theorem jacobiOff_close (M : ArithModel) {k : ℕ} (k1 : 1 ≤ k) (k11 : k ≤ 11) :
    (jacobiOff M k).IsFin ∧ |(jacobiOff M k).val - (k : ℝ) / Real.sqrt (4 * (k : ℝ) ^ 2 - 1)|
      ≤ 3 * u * ((k : ℝ) / Real.sqrt (4 * (k : ℝ) ^ 2 - 1)) := by
  have hu := u_nonneg
  have um : u ≤ 1 / 1000 := le_trans u_le (by norm_num)
  have kr : (1 : ℝ) ≤ k := by exact_mod_cast k1
  have kr' : (k : ℝ) ≤ 11 := by exact_mod_cast k11
  have n1 : 1 ≤ 4 * k * k - 1 := by
    have : 1 ≤ k * k := Nat.mul_le_mul k1 k1
    rw [Nat.mul_assoc]
    omega
  have nb : 4 * k * k - 1 ≤ 10 ^ 15 := by
    have : k * k ≤ 11 * 11 := Nat.mul_le_mul k11 k11
    rw [Nat.mul_assoc]
    omega
  have ncast : ((4 * k * k - 1 : ℕ) : ℝ) = 4 * (k : ℝ) * k - 1 := by
    have : 1 ≤ 4 * k * k := le_trans n1 (Nat.sub_le _ _)
    rw [Nat.cast_sub this]
    push_cast
    ring
  have N := Rel.natLit M nb
  rw [ncast] at N
  have K := Rel.natLit M (n := k) (le_trans k11 (by norm_num))
  have e2 : 4 * (k : ℝ) ^ 2 - 1 = 4 * (k : ℝ) * k - 1 := by ring
  rw [e2]
  set m : ℝ := 4 * (k : ℝ) * k - 1 with hm
  have m3 : 3 ≤ m := by
    have := mul_le_mul kr kr zero_le_one (le_trans zero_le_one kr)
    rw [hm]
    linarith only [this]
  have m500 : m ≤ 500 := by
    have := mul_le_mul kr' kr' (le_trans zero_le_one kr) (by norm_num)
    rw [hm]
    linarith only [this]
  set r := Real.sqrt m with hr
  have r1 : 1 ≤ r := Real.le_sqrt_of_sq_le (by linarith only [m3])
  have r23 : r ≤ 23 := (Real.sqrt_le_left (by norm_num)).2 (by linarith only [m500])
  have two : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 100 := by
    refine le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1022 : ℤ) ≤ -10)) ?_
    norm_num
  have h100 : (1 : ℝ) / 100 ≤ 1 := by norm_num
  have rn2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ r := two.trans (h100.trans r1)
  set s := M.rn r with hs
  have sl : (1 - u) * r ≤ s := rn_ge_of_normal M rn2
  have su : s ≤ (1 + u) * r := rn_le_of_normal M rn2
  have s0 : 0 < s := by
    refine lt_of_lt_of_le (mul_pos (by linarith only [um]) (lt_of_lt_of_le one_pos r1)) sl
  have s24 : s ≤ 24 := by
    refine su.trans ?_
    refine (mul_le_mul (show 1 + u ≤ 1 + 1 / 1000 by linarith only [um]) r23 (le_trans zero_le_one r1)
      (by norm_num)).trans ?_
    norm_num
  have oms : |r| ≤ omegaMax := by
    rw [abs_of_nonneg (le_trans zero_le_one r1)]
    exact r23.trans (le_trans (by norm_num) ten_pow_100_le_omegaMax)
  have sq : M.sqrt_rn (lit M m) = lit M r := by
    obtain ⟨x, hx, e⟩ := exists_finite_of_isFin N.1
    have xv : x = m := by
      have := N.2
      rw [e] at this
      exact this
    rw [e, M.sqrt_rn_eq]
    simp only [xv]
    rw [if_pos (le_trans (by norm_num) m3)]
    rfl
  obtain ⟨sf, sv⟩ := lit_val M oms
  have q0 : 0 < (k : ℝ) / r := div_pos (lt_of_lt_of_le one_pos kr) (lt_of_lt_of_le one_pos r1)
  have qlow : (1 : ℝ) / 100 ≤ (k : ℝ) / s := by
    rw [le_div_iff₀ s0]
    linarith only [s24, kr]
  have qn : (2 : ℝ) ^ (-1022 : ℤ) ≤ (k : ℝ) / s := two.trans qlow
  have q0' : 0 ≤ (k : ℝ) / s := le_trans (by norm_num) qlow
  have omq : |(k : ℝ) / s| ≤ omegaMax := by
    rw [abs_of_nonneg q0']
    have h : (k : ℝ) / s ≤ 1000 := by
      rw [div_le_iff₀ s0]
      have low : (1 : ℝ) / 2 ≤ s := by
        refine le_trans ?_ sl
        have := mul_le_mul (show (1 : ℝ) / 2 ≤ 1 - u by linarith only [um]) r1 zero_le_one
          (by linarith only [um])
        linarith only [this]
      linarith only [low, kr']
    exact h.trans (le_trans (by norm_num) ten_pow_100_le_omegaMax)
  obtain ⟨qf, qv⟩ := lit_val M omq
  have val : jacobiOff M k = lit M ((k : ℝ) / s) := by
    unfold jacobiOff
    rw [← hm, sq, div_rn_finite M K.1 sf (by rw [sv]; exact s0.ne'), K.2, sv]
    rfl
  rw [val, qv]
  refine ⟨qf, ?_⟩
  have a1 : (1 - u) * ((k : ℝ) / s) ≤ M.rn ((k : ℝ) / s) := rn_ge_of_normal M qn
  have a2 : M.rn ((k : ℝ) / s) ≤ (1 + u) * ((k : ℝ) / s) := rn_le_of_normal M qn
  have r0 : 0 < r := lt_of_lt_of_le one_pos r1
  have k0 : (0 : ℝ) ≤ k := le_trans zero_le_one kr
  have b1 : (k : ℝ) / r / (1 + u) ≤ (k : ℝ) / s := by
    rw [div_div, mul_comm]
    exact div_le_div_of_nonneg_left k0 s0 su
  have b2 : (k : ℝ) / s ≤ (k : ℝ) / r / (1 - u) := by
    rw [div_div, mul_comm]
    exact div_le_div_of_nonneg_left k0 (mul_pos (by linarith only [um]) r0) sl
  set e := (k : ℝ) / r with he
  have n1' : 1 - 3 * u ≤ (1 - u) / (1 + u) := by
    rw [le_div_iff₀ (by linarith only [hu])]
    have : 0 ≤ u * u := mul_nonneg hu hu
    linear_combination 3 * this + 1 * hu
  have n2' : (1 + u) / (1 - u) ≤ 1 + 3 * u := by
    rw [div_le_iff₀ (by linarith only [um])]
    have h : u * u ≤ u * (1 / 1000) := mul_le_mul_of_nonneg_left um hu
    linear_combination 3 * h + (997 / 1000 : ℝ) * hu
  have low : (1 - 3 * u) * e ≤ M.rn ((k : ℝ) / s) := by
    refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left b1 (by linarith only [um])) a1)
    refine (mul_le_mul_of_nonneg_right n1' q0.le).trans (le_of_eq ?_)
    ring
  have high : M.rn ((k : ℝ) / s) ≤ (1 + 3 * u) * e := by
    refine le_trans (le_trans a2 (mul_le_mul_of_nonneg_left b2 (by linarith only [hu]))) ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right n2' q0.le)
    ring
  rw [abs_le]
  have x1 : (1 - 3 * u) * e = e - 3 * u * e := by ring
  have x2 : (1 + 3 * u) * e = e + 3 * u * e := by ring
  exact ⟨by linarith only [low, x1], by linarith only [high, x2]⟩

/-- `gram_factors`. Hypotheses: `0 ≤ r0 < r1` (finite), `5/4 ≤ r1` (test :423), `r1 ≤ 10^100`, `jacobi` within `3 u`
(its entries as the caller builds them: `jacobiOff_close`, for orders up to 12, that is `q ≤ 10`), and the proposals of
NumPy that are norms are not negative. The theorem itself needs no bound on `q`; the page has `2 ≤ q ≤ 10`.

For every result: 1. `gram` has entries `≥ 0`, each within `6 u` of the exact `Γ`. 2. For each of the three factors
`‖L y‖ ≤ size ‖y‖`, `‖I - L Γ L^T‖_F ≤ defect`, `L` is invertible; `defect < 10^-6`. 3. `size < 900`. -/
theorem gram_factors.contract (M : ArithModel) {r0 r1 : Float64Val} {q : ℕ}
    {jacobi : Fin (q + 2) → Fin (q + 2) → Float64Val}
    {L : (k : Fin 3) → Fin (gramOrder q k) → Fin (gramOrder q k) → Float64Val} {n2 ndef : Float64Val}
    (r0_fin : r0.IsFin) (r1_fin : r1.IsFin) (r0_nonneg : 0 ≤ r0.val) (lt : r0.val < r1.val)
    (r1_low : 5 / 4 ≤ r1.val) (r1_high : r1.val ≤ 10 ^ 100) (jac : JacobiGiven jacobi)
    (n2_norm : n2.IsFin → 0 ≤ n2.val) (ndef_norm : NonNegOrInf ndef)
    {gram : Fin (q + 2) → Fin (q + 2) → Float64Val} {size defect : Float64Val}
    (out : (gram, size, defect) ∈ gram_factors M r0 r1 q jacobi L n2 ndef) :
    (∀ i j, (gram i j).IsFin ∧ 0 ≤ (gram i j).val ∧
      |(gram i j).val - gammaExact r0.val r1.val (q + 2) i j| ≤ 6 * u * gammaExact r0.val r1.val (q + 2) i j) ∧
    size.IsFin ∧ defect.IsFin ∧ defect.val < 1 / 10 ^ 6 ∧
    (∀ k,
      (∀ y : Fin (gramOrder q k) → ℝ,
        ∑ i, (∑ j, (L k i j).val * y j) ^ 2 ≤ size.val ^ 2 * ∑ j, y j ^ 2) ∧
      ∑ i, ∑ j, defectEntry (fun i j => (L k i j).val) (gammaExact r0.val r1.val (gramOrder q k)) i j ^ 2
        ≤ defect.val ^ 2 ∧
      (Matrix.of fun i j => (L k i j).val).det ≠ 0) ∧
    |size.val| < 900 ∧ 0 ≤ size.val ∧ 0 ≤ defect.val := by
  have hu := u_nonneg
  have um : u ≤ 1 / 1000 := le_trans u_le (by norm_num)
  unfold gram_factors at out
  simp only [Prog.mem_bind, Prog.mem_pure, Prog.mem_require] at out
  obtain ⟨_, _, _, size_fin, _, pass, _, less, _, balls, last⟩ := out
  obtain ⟨e1, e2, e3⟩ : gram = gramEntry M r0 r1 jacobi ∧
      size = M.mul_rn n2 (M.add_rn float64One (lit M (1 / 10 ^ 9))) ∧
      defect = gramDefect M ndef (M.mul_rn n2 (M.add_rn float64One (lit M (1 / 10 ^ 9)))) r1 := by
    simpa only [Prod.mk.injEq] using last
  rw [← e2] at size_fin pass less balls e3
  rw [← e3] at less balls
  -- ### the matrix
  have fa : IsFloat64Unbounded r0.val := isFloat64Unbounded_val r0_fin
  have fb : IsFloat64Unbounded r1.val := isFloat64Unbounded_val r1_fin
  have fneg : IsFloat64Unbounded (-r0.val) := by
    obtain ⟨n, e, hn, he, h⟩ := fa
    refine ⟨-n, e, by rwa [abs_neg], he, ?_⟩
    rw [h]
    push_cast
    ring
  have d53 := Gram.diff_low fa fb r0_nonneg lt r1_low
  have small53 : (2 : ℝ) ^ (-53 : ℤ) ≤ 1 := by
    refine le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-53 : ℤ) ≤ 0)) (le_of_eq (zpow_zero _))
  have n101 : (10 : ℝ) ^ 100 + 10 ^ 100 ≤ 10 ^ 101 := by
    rw [show (10 : ℝ) ^ 101 = 10 ^ 100 * 10 from pow_succ 10 100]
    have h : (0 : ℝ) ≤ 10 ^ 100 := by positivity
    linarith only [h]
  have r0le : r0.val ≤ 10 ^ 100 := le_trans lt.le r1_high
  have S := Gram.half_sum M fa fb (by linarith only [small53, r0_nonneg, r1_low])
    ((add_le_add r0le r1_high).trans n101)
  have D := Gram.half_sum M fb fneg (by rwa [← sub_eq_add_neg])
    (by
      have h : r1.val + -r0.val ≤ r1.val := by linarith only [r0_nonneg]
      exact h.trans (r1_high.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))))
  rw [← sub_eq_add_neg] at D
  have es : M.add_rn r0 r1 = lit M (r0.val + r1.val) := add_rn_finite M r0_fin r1_fin
  have ed : M.sub_rn r1 r0 = lit M (r1.val - r0.val) := sub_rn_finite M r1_fin r0_fin
  set d := M.div_rn (lit M (r0.val + r1.val)) float64Two with hd
  set h := M.div_rn (lit M (r1.val - r0.val)) float64Two with hh
  obtain ⟨df, derr, dlow, dhigh⟩ := S
  obtain ⟨hf, herr, hlow, hhigh⟩ := D
  have mz : ∀ {x : Float64Val}, x.IsFin → M.mul_rn x float64Zero = lit M 0 := by
    intro x hx
    rw [mul_rn_finite M hx isFin_float64Zero, val_float64Zero, mul_zero]
    rfl
  have z0 := Rel.lit_zero M
  -- an exact double plus 0
  have plus0 : ∀ {x : ℝ}, IsFloat64Unbounded x → |x| ≤ omegaMax → (lit M x).IsFin ∧ (lit M x).val = x := by
    intro x fx ox
    obtain ⟨a, b⟩ := lit_val M ox
    exact ⟨a, by rw [b, rn_of_unbounded M fx]⟩
  have big101 : (10 : ℝ) ^ 101 ≤ omegaMax := by
    have h : ((10 : ℝ) ^ 3) ^ 34 ≤ (2 ^ 10) ^ 34 := pow_le_pow_left₀ (by positivity) (by norm_num) 34
    rw [← pow_mul, ← pow_mul] at h
    have o := two_zpow_le_omegaMax (e := 340) (by norm_num)
    rw [show (340 : ℤ) = ((10 * 34 : ℕ) : ℤ) from rfl, zpow_natCast] at o
    exact ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 101 ≤ 3 * 34)).trans h).trans o
  have d0 : 0 ≤ d.val := le_trans (zpow_nonneg zero_le_two _) dlow
  have h0 : 0 ≤ h.val := le_trans (zpow_nonneg zero_le_two _) hlow
  have G : ∀ i j, (gramEntry M r0 r1 jacobi i j).IsFin ∧ 0 ≤ (gramEntry M r0 r1 jacobi i j).val ∧
      |(gramEntry M r0 r1 jacobi i j).val - gammaExact r0.val r1.val (q + 2) i j|
        ≤ 6 * u * gammaExact r0.val r1.val (q + 2) i j := by
    intro i j
    obtain ⟨jf, jup, jdown, jzero⟩ := jac i j
    have entry : gramEntry M r0 r1 jacobi i j
        = M.add_rn (M.mul_rn d (if i = j then float64One else float64Zero)) (M.mul_rn h (jacobi i j)) := by
      unfold gramEntry
      rw [es, ed]
    by_cases ij : i = j
    · have jz : (jacobi i j).val = 0 := by
        refine jzero ?_ ?_
        · rw [ij]
          omega
        · rw [ij]
          omega
      have p1 : M.mul_rn d float64One = lit M d.val := by
        rw [mul_rn_finite M df isFin_float64One, val_float64One, mul_one]
        rfl
      have p2 : M.mul_rn h (jacobi i j) = lit M 0 := by
        rw [mul_rn_finite M hf jf, jz, mul_zero]
        rfl
      have du : IsFloat64Unbounded d.val := isFloat64Unbounded_val df
      have dom : |d.val| ≤ omegaMax := by
        rw [abs_of_nonneg d0]
        exact dhigh.trans big101
      have P := plus0 du dom
      have e : gramEntry M r0 r1 jacobi i j = lit M d.val := by
        rw [entry, if_pos ij, p1, p2, add_rn_finite M P.1 z0.1, P.2, z0.2, add_zero]
        rfl
      have g : gammaExact r0.val r1.val (q + 2) i j = (r0.val + r1.val) / 2 := by
        unfold gammaExact
        rw [if_pos ij]
      rw [e, g, P.2]
      refine ⟨P.1, d0, derr.trans ?_⟩
      have p : 0 ≤ u * ((r0.val + r1.val) / 2) := mul_nonneg hu (by linarith only [r0_nonneg, r1_low])
      linarith only [p]
    · have p1 : M.mul_rn d float64Zero = lit M 0 := mz df
      by_cases adj : (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1
      · obtain ⟨k, kq, jk, gk⟩ : ∃ k : ℕ, k < q + 1 ∧
            |(jacobi i j).val - ((k : ℝ) + 1) / Real.sqrt (4 * ((k : ℝ) + 1) ^ 2 - 1)|
              ≤ 3 * u * (((k : ℝ) + 1) / Real.sqrt (4 * ((k : ℝ) + 1) ^ 2 - 1)) ∧
            gammaExact r0.val r1.val (q + 2) i j
              = (r1.val - r0.val) / 2 * ((k : ℝ) + 1) / Real.sqrt (4 * ((k : ℝ) + 1) ^ 2 - 1) := by
          rcases adj with a | a
          · refine ⟨i, ?_, jup a, ?_⟩
            · have := j.isLt
              omega
            · unfold gammaExact
              rw [if_neg ij, if_pos a]
          · have na : (j : ℕ) ≠ i + 1 := by omega
            refine ⟨j, ?_, jdown a, ?_⟩
            · have := i.isLt
              omega
            · unfold gammaExact
              rw [if_neg ij, if_neg na, if_pos a]
        set w := ((k : ℝ) + 1) / Real.sqrt (4 * ((k : ℝ) + 1) ^ 2 - 1) with hw
        set H := (r1.val - r0.val) / 2 with hH
        have H0 : 0 < H := by
          rw [hH]
          linarith only [lt]
        have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
        have kq' : (k : ℝ) ≤ 10 + q := by
          have : (k : ℝ) ≤ q := by exact_mod_cast Nat.lt_succ_iff.1 kq
          linarith only [this]
        have rad : 0 < 4 * ((k : ℝ) + 1) ^ 2 - 1 := by
          have h := pow_le_pow_left₀ zero_le_one (show (1 : ℝ) ≤ (k : ℝ) + 1 by linarith only [k0]) 2
          linarith only [h]
        have w0 : 0 < w := div_pos (by linarith only [k0]) (Real.sqrt_pos.2 rad)
        have whalf : 1 / 2 ≤ w := by
          rw [hw, le_div_iff₀ (Real.sqrt_pos.2 rad)]
          have h : Real.sqrt (4 * ((k : ℝ) + 1) ^ 2 - 1) ≤ 2 * ((k : ℝ) + 1) := by
            refine (Real.sqrt_le_left (by linarith only [k0])).2 ?_
            have e : (2 * ((k : ℝ) + 1)) ^ 2 = 4 * ((k : ℝ) + 1) ^ 2 := by ring
            linarith only [e]
          linarith only [h]
        have wone : w ≤ 1 := by
          rw [hw, div_le_one (Real.sqrt_pos.2 rad)]
          refine Real.le_sqrt_of_sq_le ?_
          have h := pow_le_pow_left₀ zero_le_one (show (1 : ℝ) ≤ (k : ℝ) + 1 by linarith only [k0]) 2
          linarith only [h]
        set jv := (jacobi i j).val with hjv
        have j1 := (abs_le.1 jk).1
        have j2 := (abs_le.1 jk).2
        have jlow : (1 - 3 * u) * w ≤ jv := by
          have e : (1 - 3 * u) * w = w - 3 * u * w := by ring
          linarith only [j1, e]
        have jhigh : jv ≤ (1 + 3 * u) * w := by
          have e : (1 + 3 * u) * w = w + 3 * u * w := by ring
          linarith only [j2, e]
        have u3 : (0 : ℝ) ≤ 1 - 3 * u := by linarith only [um]
        have jv4 : 1 / 4 ≤ jv := by
          refine le_trans ?_ jlow
          have h := mul_le_mul (show (1 : ℝ) / 2 ≤ 1 - 3 * u by linarith only [um]) whalf (by norm_num) u3
          linarith only [h]
        have jv2 : jv ≤ 2 := by
          refine jhigh.trans ?_
          have h := mul_le_mul (show 1 + 3 * u ≤ (2 : ℝ) by linarith only [um]) wone w0.le (by norm_num)
          linarith only [h]
        have hv1 := (abs_le.1 herr).1
        have hv2 := (abs_le.1 herr).2
        have hl : (1 - u) * H ≤ h.val := by
          have e : (1 - u) * H = H - u * H := by ring
          linarith only [hv1, e]
        have hu' : h.val ≤ (1 + u) * H := by
          have e : (1 + u) * H = H + u * H := by ring
          linarith only [hv2, e]
        have prod : (2 : ℝ) ^ (-57 : ℤ) ≤ h.val * jv := by
          have e : (2 : ℝ) ^ (-57 : ℤ) = (2 : ℝ) ^ (-55 : ℤ) * (1 / 4) := by
            rw [show (-57 : ℤ) = -55 - 2 by norm_num, zpow_sub₀ two_ne_zero]
            norm_num
          rw [e]
          exact mul_le_mul hlow jv4 (by norm_num) h0
        have pn : (2 : ℝ) ^ (-1022 : ℤ) ≤ h.val * jv :=
          le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1022 : ℤ) ≤ -57)) prod
        have p0 : 0 ≤ h.val * jv := le_trans (zpow_nonneg zero_le_two _) pn
        have pom : |h.val * jv| ≤ omegaMax := by
          rw [abs_of_nonneg p0]
          have h1 := mul_le_mul hhigh jv2 (le_trans (by norm_num) jv4) (by positivity)
          have n : (10 : ℝ) ^ 101 * 2 ≤ 10 ^ 102 := by
            rw [show (10 : ℝ) ^ 102 = 10 ^ 101 * 10 from pow_succ 10 101]
            exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
          have big102 : (10 : ℝ) ^ 102 ≤ omegaMax := by
            have h : ((10 : ℝ) ^ 3) ^ 34 ≤ (2 ^ 10) ^ 34 :=
              pow_le_pow_left₀ (by positivity) (by norm_num) 34
            rw [← pow_mul, ← pow_mul] at h
            have o := two_zpow_le_omegaMax (e := 340) (by norm_num)
            rw [show (340 : ℤ) = ((10 * 34 : ℕ) : ℤ) from rfl, zpow_natCast] at o
            exact ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 102 ≤ 3 * 34)).trans h).trans o
          exact h1.trans (n.trans big102)
        obtain ⟨pf, pv⟩ := lit_val M pom
        have p2 : M.mul_rn h (jacobi i j) = lit M (h.val * jv) := mul_rn_finite M hf jf
        set g := M.rn (h.val * jv) with hg
        have gu : IsFloat64Unbounded g := M.rn_mem _
        have g0 : 0 ≤ g := rn_nonneg M p0
        have gom : |g| ≤ omegaMax := by
          rw [← pv]
          obtain ⟨x, hx, ex⟩ := exists_finite_of_isFin pf
          rw [ex]
          exact hx.2
        have P := plus0 gu gom
        have e : gramEntry M r0 r1 jacobi i j = lit M g := by
          rw [entry, if_neg ij, p1, p2, add_rn_finite M z0.1 pf, z0.2, pv, zero_add]
          rfl
        have gam : gammaExact r0.val r1.val (q + 2) i j = H * w := by
          rw [gk, hw, mul_div_assoc]
        rw [e, gam, P.2]
        refine ⟨P.1, g0, ?_⟩
        have g1 : (1 - u) * (h.val * jv) ≤ g := rn_ge_of_normal M pn
        have g2 : g ≤ (1 + u) * (h.val * jv) := rn_le_of_normal M pn
        have low : (1 - u) * ((1 - u) * (1 - 3 * u)) * (H * w) ≤ g := by
          refine le_trans (le_of_eq (by ring)) (le_trans (mul_le_mul_of_nonneg_left
            (mul_le_mul hl jlow (mul_nonneg u3 w0.le) h0) (show 0 ≤ 1 - u by linarith only [um])) g1)
        have high : g ≤ (1 + u) * ((1 + u) * (1 + 3 * u)) * (H * w) := by
          refine le_trans (le_trans g2 (mul_le_mul_of_nonneg_left
            (mul_le_mul hu' jhigh (le_trans (by norm_num) jv4) (mul_nonneg (by linarith only [hu]) H0.le))
            (show 0 ≤ 1 + u by linarith only [hu]))) (le_of_eq (by ring))
        have n1 : 1 - 6 * u ≤ (1 - u) * ((1 - u) * (1 - 3 * u)) := by
          rw [u_eq]
          norm_num
        have n2' : (1 + u) * ((1 + u) * (1 + 3 * u)) ≤ 1 + 6 * u := by
          rw [u_eq]
          norm_num
        have Hw : 0 ≤ H * w := (mul_pos H0 w0).le
        have l' := (mul_le_mul_of_nonneg_right n1 Hw).trans low
        have h' := high.trans (mul_le_mul_of_nonneg_right n2' Hw)
        have e1' : (1 - 6 * u) * (H * w) = H * w - 6 * u * (H * w) := by ring
        have e2' : (1 + 6 * u) * (H * w) = H * w + 6 * u * (H * w) := by ring
        rw [abs_le]
        exact ⟨by linarith only [l', e1'], by linarith only [h', e2']⟩
      · have a1 : (j : ℕ) ≠ i + 1 := fun a => adj (Or.inl a)
        have a2 : (i : ℕ) ≠ j + 1 := fun a => adj (Or.inr a)
        have jz := jzero a1 a2
        have p2 : M.mul_rn h (jacobi i j) = lit M 0 := by
          rw [mul_rn_finite M hf jf, jz, mul_zero]
          rfl
        have e : gramEntry M r0 r1 jacobi i j = lit M 0 := by
          rw [entry, if_neg ij, p1, p2, add_rn_finite M z0.1 z0.1, z0.2, add_zero]
          rfl
        have g : gammaExact r0.val r1.val (q + 2) i j = 0 := by
          unfold gammaExact
          rw [if_neg ij, if_neg a1, if_neg a2]
        rw [e, g, z0.2]
        exact ⟨z0.1, le_rfl, by rw [sub_zero, abs_zero, mul_zero]⟩
  -- ### `size` and `defect`
  have small9 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 10 ^ 12 := by
    refine le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1022 : ℤ) ≤ -60)) ?_
    norm_num
  have om_small : ∀ n : ℕ, |(1 : ℝ) / 10 ^ n| ≤ omegaMax := by
    intro n
    rw [abs_of_nonneg (by positivity)]
    refine le_trans ?_ (le_trans (by norm_num : (1 : ℝ) ≤ 2) two_le_omegaMax)
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num)
  have factor : NonNegOrInf (M.add_rn float64One (lit M (1 / 10 ^ 9))) := by
    obtain ⟨a, b⟩ := lit_val M (om_small 9)
    refine nonNegOrInf_add_rn M nonNegOrInf_one (nonNegOrInf_of_fin a ?_)
    rw [b]
    exact rn_nonneg M (by positivity)
  have size_args : n2.IsFin ∧ (M.add_rn float64One (lit M (1 / 10 ^ 9))).IsFin := by
    rw [e2] at size_fin
    exact mul_rn_isFin_args M size_fin
  have size0 : 0 ≤ size.val := by
    have h : NonNegOrInf size := by
      rw [e2]
      exact nonNegOrInf_mul_rn M (nonNegOrInf_of_fin size_args.1 (n2_norm size_args.1)) factor
    exact h.2 size_fin
  obtain ⟨cf, cv⟩ := lit_val M (om_small 12)
  set c := M.rn (1 / 10 ^ 12) with hc
  have c0 : 0 ≤ c := rn_nonneg M (by positivity)
  have clow : (1 - u) * (1 / 10 ^ 12) ≤ c := rn_ge_of_normal M small9
  set m1 := M.mul_rn (lit M (1 / 10 ^ 12)) size with hm1
  set m2 := M.mul_rn m1 size with hm2
  set m3 := M.mul_rn m2 r1 with hm3
  have r10 : 0 ≤ r1.val := le_trans (by norm_num) r1_low
  have n1' : NonNegOrInf m1 := nonNegOrInf_mul_rn M (nonNegOrInf_of_fin cf (by rw [cv]; exact c0))
    (nonNegOrInf_of_fin size_fin size0)
  have n2' : NonNegOrInf m2 := nonNegOrInf_mul_rn M n1' (nonNegOrInf_of_fin size_fin size0)
  have n3' : NonNegOrInf m3 := nonNegOrInf_mul_rn M n2' (nonNegOrInf_of_fin r1_fin r10)
  have defn : defect = M.add_rn ndef m3 := e3
  have dn : NonNegOrInf defect := by
    rw [defn]
    exact nonNegOrInf_add_rn M ndef_norm n3'
  have om6 := om_small 6
  obtain ⟨sixf, sixv⟩ := lit_val M om6
  have dfin : defect.IsFin := by
    obtain ⟨y, hy, ey⟩ := exists_finite_of_isFin sixf
    rw [ey] at less
    rcases hdef : defect with _ | _ | _ | _
    · trivial
    · rw [hdef] at less
      exact less.elim
    · exact (dn.1 hdef).elim
    · rw [hdef] at less
      exact less.elim
  have args : ndef.IsFin ∧ m3.IsFin := by
    rw [defn] at dfin
    exact add_rn_isFin_args M dfin
  have a3 := mul_rn_isFin_args M args.2
  have a2 := mul_rn_isFin_args M a3.1
  have v1 : m1.val = M.rn (c * size.val) := by
    rw [hm1, mul_rn_val M a2.1, cv]
  have v2 : m2.val = M.rn (m1.val * size.val) := mul_rn_val M a3.1
  have v3 : m3.val = M.rn (m2.val * r1.val) := mul_rn_val M args.2
  have m30 : 0 ≤ m3.val := n3'.2 args.2
  have defv : defect.val = M.rn (ndef.val + m3.val) := by
    rw [defn]
    exact add_rn_val M (by rw [← defn]; exact dfin)
  have m3d : m3.val ≤ defect.val := by
    rw [defv]
    exact le_rn_of_le M (isFloat64Unbounded_val args.2)
      (le_add_of_nonneg_left (ndef_norm.2 args.1))
  have def0 : 0 ≤ defect.val := dn.2 dfin
  have d6 : defect.val < 1 / 10 ^ 6 := by
    have lt6 : defect.val < M.rn (1 / 10 ^ 6) := by
      rw [← sixv]
      obtain ⟨y, hy, ey⟩ := exists_finite_of_isFin sixf
      obtain ⟨z, hz, ez⟩ := exists_finite_of_isFin dfin
      rw [ey, ez] at less
      rw [ey, ez]
      exact less
    refine lt6.trans_le ?_
    -- `1e-6` rounds down
    set f : ℝ := ((4722366482869645 : ℤ) : ℝ) * (2 : ℝ) ^ (-72 : ℤ) with hf6
    have ff : IsFloat64Unbounded f := ⟨4722366482869645, -72, by norm_num, by norm_num, rfl⟩
    have near := M.rn_nearest (1 / 10 ^ 6) f ff
    have fx : f ≤ 1 / 10 ^ 6 := by
      rw [hf6]
      norm_num
    have gap : (1 : ℝ) / 10 ^ 6 - f < f + (2 : ℝ) ^ (-72 : ℤ) - 1 / 10 ^ 6 := by
      rw [hf6]
      norm_num
    by_contra con
    have con' := not_le.1 con
    have low : (2 : ℝ) ^ (-20 : ℤ) ≤ |M.rn (1 / 10 ^ 6)| := by
      refine le_trans ?_ (le_abs_self _)
      refine le_trans ?_ con'.le
      norm_num
    obtain ⟨n, hn⟩ := Rel.grid (M.rn_mem (1 / 10 ^ 6)) low
    rw [show (-20 - 52 : ℤ) = -72 by norm_num] at hn
    have p72 : (0 : ℝ) < (2 : ℝ) ^ (-72 : ℤ) := zpow_pos two_pos _
    have gt : (4722366482869645 : ℤ) < n := by
      have h : f < (n : ℝ) * (2 : ℝ) ^ (-72 : ℤ) := by
        rw [← hn]
        exact fx.trans_lt con'
      rw [hf6] at h
      exact_mod_cast lt_of_mul_lt_mul_right h p72.le
    have next : f + (2 : ℝ) ^ (-72 : ℤ) ≤ M.rn (1 / 10 ^ 6) := by
      have h : ((4722366482869645 : ℤ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 gt
      have := mul_le_mul_of_nonneg_right h p72.le
      rw [add_mul, one_mul, ← hf6, ← hn] at this
      exact this
    have gx : (1 : ℝ) / 10 ^ 6 ≤ M.rn (1 / 10 ^ 6) := by
      have h : (1 : ℝ) / 10 ^ 6 ≤ f + (2 : ℝ) ^ (-72 : ℤ) := by
        rw [hf6]
        norm_num
      exact h.trans next
    rw [abs_of_nonneg (by linarith only [gx]), abs_of_nonpos (by linarith only [fx])] at near
    linarith only [near, gap, next]
  have s900 : size.val < 900 := by
    by_contra con
    have s9 : 900 ≤ size.val := not_lt.1 con
    have u1 : (0 : ℝ) ≤ 1 - u := by linarith only [um]
    have normal : ∀ x : ℝ, 1 / 10 ^ 12 / 2 ≤ x → (2 : ℝ) ^ (-1022 : ℤ) ≤ x := by
      intro x hx
      refine le_trans (le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1022 : ℤ) ≤ -60)) ?_) hx
      norm_num
    have half : (1 : ℝ) / 2 ≤ 1 - u := by linarith only [um]
    have k1 : (1 - u) * (1 / 10 ^ 12) * 900 ≤ c * size.val := mul_le_mul clow s9 (by norm_num) c0
    have k1n : (1 : ℝ) / 10 ^ 12 ≤ c * size.val := by
      refine le_trans ?_ k1
      rw [u_eq]
      norm_num
    have l1 : (1 - u) * ((1 - u) * (1 / 10 ^ 12) * 900) ≤ m1.val := by
      rw [v1]
      refine le_trans (mul_le_mul_of_nonneg_left k1 u1) (rn_ge_of_normal M (normal _ ?_))
      exact le_trans (by norm_num) k1n
    have l1p : (0 : ℝ) ≤ (1 - u) * ((1 - u) * (1 / 10 ^ 12) * 900) :=
      mul_nonneg u1 (mul_nonneg (mul_nonneg u1 (by positivity)) (by norm_num))
    have k2 := mul_le_mul l1 s9 (by norm_num : (0 : ℝ) ≤ 900) (l1p.trans l1)
    have k2n : (1 : ℝ) / 10 ^ 12 ≤ m1.val * size.val := by
      refine le_trans ?_ k2
      rw [u_eq]
      norm_num
    have l2 : (1 - u) * ((1 - u) * ((1 - u) * (1 / 10 ^ 12) * 900) * 900) ≤ m2.val := by
      rw [v2]
      refine le_trans (mul_le_mul_of_nonneg_left k2 u1) (rn_ge_of_normal M (normal _ ?_))
      exact le_trans (by norm_num) k2n
    have l2p : (0 : ℝ) ≤ (1 - u) * ((1 - u) * ((1 - u) * (1 / 10 ^ 12) * 900) * 900) :=
      mul_nonneg u1 (mul_nonneg l1p (by norm_num))
    have k3 := mul_le_mul l2 r1_low (by norm_num : (0 : ℝ) ≤ 5 / 4) (l2p.trans l2)
    have k3n : (1 : ℝ) / 10 ^ 12 ≤ m2.val * r1.val := by
      refine le_trans ?_ k3
      rw [u_eq]
      norm_num
    have l3 : (1 - u) * ((1 - u) * ((1 - u) * ((1 - u) * (1 / 10 ^ 12) * 900) * 900) * (5 / 4)) ≤ m3.val := by
      rw [v3]
      refine le_trans (mul_le_mul_of_nonneg_left k3 u1) (rn_ge_of_normal M (normal _ ?_))
      exact le_trans (by norm_num) k3n
    have num : (1 : ℝ) / 10 ^ 6
        ≤ (1 - u) * ((1 - u) * ((1 - u) * ((1 - u) * (1 / 10 ^ 12) * 900) * 900) * (5 / 4)) := by
      rw [u_eq]
      norm_num
    exact absurd ((num.trans l3).trans_lt (m3d.trans_lt d6)) (lt_irrefl _)
  have F : ∀ k : Fin 3,
      (∀ y : Fin (gramOrder q k) → ℝ,
        ∑ i, (∑ j, (L k i j).val * y j) ^ 2 ≤ size.val ^ 2 * ∑ j, y j ^ 2) ∧
      ∑ i, ∑ j, defectEntry (fun i j => (L k i j).val) (gammaExact r0.val r1.val (gramOrder q k)) i j ^ 2
        ≤ defect.val ^ 2 ∧
      (Matrix.of fun i j => (L k i j).val).det ≠ 0 := by
    intro k
    have nb := Gram.norm_bound (fun i j => (L k i j).val) size.val (pass k)
    obtain ⟨B, hB, up⟩ := balls k
    have fr : ∑ i, ∑ j, defectEntry (fun i j => (L k i j).val)
        (gammaExact r0.val r1.val (gramOrder q k)) i j ^ 2 ≤ defect.val ^ 2 := le_trans hB.le_upper up
    have one : defect.val < 1 := d6.trans (by norm_num)
    exact ⟨nb, fr, Gram.invertible _ _ defect.val def0 one fr⟩
  refine ⟨?_, size_fin, dfin, d6, F, by rwa [abs_of_nonneg size0], size0, def0⟩
  rw [e1]
  exact G

/-- The hypotheses can be met together with a result: `q = 0`, `r0 = 0`, `r1 = 2` (then `Γ` of order 1 is `1`), the
factors `1`, `n2 = 1`, `ndef = 0`. -/
example (M : ArithModel) : ∃ (r0 r1 : Float64Val) (jacobi : Fin (0 + 2) → Fin (0 + 2) → Float64Val)
    (L : (k : Fin 3) → Fin (gramOrder 0 k) → Fin (gramOrder 0 k) → Float64Val) (n2 ndef : Float64Val),
    r0.IsFin ∧ r1.IsFin ∧ 0 ≤ r0.val ∧ r0.val < r1.val ∧ 5 / 4 ≤ r1.val ∧ r1.val ≤ 10 ^ 100 ∧
    JacobiGiven jacobi ∧ (n2.IsFin → 0 ≤ n2.val) ∧ NonNegOrInf ndef ∧
    ∃ out, out ∈ gram_factors M r0 r1 0 jacobi L n2 ndef := by
  have h2 : IsFloat64 (2 : ℝ) := by simpa using isFloat64_natCast (n := 2) (by norm_num)
  set two : Float64Val := .finite 2 h2 with htwo
  have tv : two.val = 2 := rfl
  set jac : Fin (0 + 2) → Fin (0 + 2) → Float64Val :=
    fun i j => if i = j then float64Zero else jacobiOff M 1 with hjac
  have J := jacobiOff_close M (k := 1) le_rfl (by norm_num)
  have given : JacobiGiven jac := by
    intro i j
    have c := J.2
    simp only [Nat.cast_one] at c
    by_cases ij : i = j
    · have e : jac i j = float64Zero := by simp [hjac, ij]
      rw [e]
      subst ij
      exact ⟨isFin_float64Zero, fun a => by omega, fun a => by omega, fun _ _ => val_float64Zero⟩
    · have e : jac i j = jacobiOff M 1 := by simp [hjac, ij]
      rw [e]
      have v : (i : ℕ) ≠ (j : ℕ) := fun h => ij (Fin.ext h)
      have li := i.isLt
      have lj := j.isLt
      refine ⟨J.1, fun a => ?_, fun a => ?_, fun a b => by omega⟩
      · have i0 : (i : ℕ) = 0 := by omega
        rw [i0]
        simpa using c
      · have j0 : (j : ℕ) = 0 := by omega
        rw [j0]
        simpa using c
  set L : (k : Fin 3) → Fin (gramOrder 0 k) → Fin (gramOrder 0 k) → Float64Val :=
    fun _ _ _ => float64One with hL
  refine ⟨float64Zero, two, jac, L, float64One, float64Zero, isFin_float64Zero, trivial,
    val_float64Zero.ge, by rw [val_float64Zero, tv]; norm_num, by rw [tv]; norm_num, by rw [tv]; norm_num, given,
    fun _ => by rw [val_float64One]; norm_num, nonNegOrInf_zero, ?_⟩
  have hu := u_nonneg
  have um : u ≤ 1 / 1000 := le_trans u_le (by norm_num)
  have om_small : ∀ n : ℕ, |(1 : ℝ) / 10 ^ n| ≤ omegaMax := by
    intro n
    rw [abs_of_nonneg (by positivity)]
    refine le_trans ?_ (le_trans (by norm_num : (1 : ℝ) ≤ 2) two_le_omegaMax)
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num)
  have fl : ∀ j : ℕ, j ≤ 100 → IsFloat64Unbounded (j : ℝ) := by
    intro j hj
    exact (isFloat64_natCast (le_trans hj (by norm_num))).1
  -- the factor `1 + 1e-9` and `size`
  obtain ⟨ef, ev⟩ := lit_val M (om_small 9)
  set e := M.rn (1 / 10 ^ 9) with he
  have e0 : 0 ≤ e := rn_nonneg M (by positivity)
  have e1 : e ≤ 1 := rn_le_of_le M (f := 1) (by simpa using fl 1 (by norm_num)) (by norm_num)
  have om1 : |1 + e| ≤ omegaMax := by
    rw [abs_of_nonneg (by linarith only [e0])]
    exact (show 1 + e ≤ 2 by linarith only [e1]).trans two_le_omegaMax
  obtain ⟨sf, sv⟩ := lit_val M om1
  set t := M.rn (1 + e) with ht
  have t1 : 1 ≤ t := le_rn_of_le M (f := 1) (by simpa using fl 1 (by norm_num)) (by linarith only [e0])
  have t2 : t ≤ 2 := rn_le_of_le M (f := 2) (by simpa using fl 2 (by norm_num)) (by linarith only [e1])
  have tu : IsFloat64Unbounded t := M.rn_mem _
  have omt : |t| ≤ omegaMax := by
    rw [abs_of_nonneg (le_trans zero_le_one t1)]
    exact t2.trans two_le_omegaMax
  have sum : M.add_rn float64One (lit M (1 / 10 ^ 9)) = lit M (1 + e) := by
    rw [add_rn_finite M isFin_float64One ef, val_float64One, ev]
    rfl
  set size := M.mul_rn float64One (M.add_rn float64One (lit M (1 / 10 ^ 9))) with hsize
  have size_e : size = lit M t := by
    rw [hsize, sum, mul_rn_finite M isFin_float64One sf, val_float64One, one_mul, sv]
    rfl
  obtain ⟨zf, zv⟩ := lit_val M omt
  rw [rn_of_unbounded M tu] at zv
  have size_fin : size.IsFin := by rw [size_e]; exact zf
  have size_v : size.val = t := by rw [size_e]; exact zv
  -- the defect
  obtain ⟨cf, cv⟩ := lit_val M (om_small 12)
  set c := M.rn (1 / 10 ^ 12) with hc
  have c0 : 0 ≤ c := rn_nonneg M (by positivity)
  have n10 : IsFloat64Unbounded ((2 : ℝ) ^ (-30 : ℤ)) := ⟨1, -30, by norm_num, by norm_num, by simp⟩
  have c1 : c ≤ (2 : ℝ) ^ (-30 : ℤ) := rn_le_of_le M n10 (by norm_num)
  have bound : ∀ (x y : Float64Val) (a b : ℝ), x.IsFin → y.IsFin → 0 ≤ x.val → x.val ≤ a → 0 ≤ y.val → y.val ≤ b →
      IsFloat64Unbounded (a * b) → a * b ≤ 2 → (M.mul_rn x y).IsFin ∧ 0 ≤ (M.mul_rn x y).val ∧
        (M.mul_rn x y).val ≤ a * b := by
    intro x y a b hx hy x0 xa y0 yb fab ab
    have p0 : 0 ≤ x.val * y.val := mul_nonneg x0 y0
    have pab : x.val * y.val ≤ a * b := mul_le_mul xa yb y0 (le_trans x0 xa)
    have om : |x.val * y.val| ≤ omegaMax := by
      rw [abs_of_nonneg p0]
      exact (pab.trans ab).trans two_le_omegaMax
    obtain ⟨f, v⟩ := lit_val M om
    have e : M.mul_rn x y = lit M (x.val * y.val) := mul_rn_finite M hx hy
    rw [e, v]
    exact ⟨f, rn_nonneg M p0, rn_le_of_le M fab pab⟩
  have p2 : ∀ n : ℤ, -1074 ≤ n → IsFloat64Unbounded ((2 : ℝ) ^ n) := fun n hn => ⟨1, n, by norm_num, hn, by simp⟩
  have b1 : (2 : ℝ) ^ (-30 : ℤ) * 2 = (2 : ℝ) ^ (-29 : ℤ) := by norm_num
  have b2 : (2 : ℝ) ^ (-29 : ℤ) * 2 = (2 : ℝ) ^ (-28 : ℤ) := by norm_num
  have b3 : (2 : ℝ) ^ (-28 : ℤ) * 2 = (2 : ℝ) ^ (-27 : ℤ) := by norm_num
  have M1 := bound (lit M (1 / 10 ^ 12)) size ((2 : ℝ) ^ (-30 : ℤ)) 2 cf size_fin (by rw [cv]; exact c0)
    (by rw [cv]; exact c1) (by rw [size_v]; linarith only [t1]) (by rw [size_v]; exact t2)
    (by rw [b1]; exact p2 _ (by norm_num)) (by norm_num)
  rw [b1] at M1
  have M2 := bound _ size ((2 : ℝ) ^ (-29 : ℤ)) 2 M1.1 size_fin M1.2.1 M1.2.2 (by rw [size_v]; linarith only [t1])
    (by rw [size_v]; exact t2) (by rw [b2]; exact p2 _ (by norm_num)) (by norm_num)
  rw [b2] at M2
  have M3 := bound _ two ((2 : ℝ) ^ (-28 : ℤ)) 2 M2.1 trivial M2.2.1 M2.2.2 (by rw [tv]; norm_num) (by rw [tv])
    (by rw [b3]; exact p2 _ (by norm_num)) (by norm_num)
  rw [b3] at M3
  set m3 := M.mul_rn (M.mul_rn (M.mul_rn (lit M (1 / 10 ^ 12)) size) size) two with hm3
  set defect := gramDefect M float64Zero size two with hdefect
  have om3 : |m3.val| ≤ omegaMax := by
    rw [abs_of_nonneg M3.2.1]
    exact (M3.2.2.trans (by norm_num)).trans two_le_omegaMax
  have de : defect = lit M m3.val := by
    rw [hdefect]
    unfold gramDefect
    rw [← hm3, add_rn_finite M isFin_float64Zero M3.1, val_float64Zero, zero_add]
    rfl
  obtain ⟨df, dv⟩ := lit_val M om3
  rw [rn_of_unbounded M (isFloat64Unbounded_val M3.1)] at dv
  have dfin : defect.IsFin := by rw [de]; exact df
  have dval : defect.val = m3.val := by rw [de]; exact dv
  have d27 : defect.val ≤ (2 : ℝ) ^ (-27 : ℤ) := by rw [dval]; exact M3.2.2
  have d0 : 0 ≤ defect.val := by rw [dval]; exact M3.2.1
  have less : Float64Val.lt defect (lit M (1 / 10 ^ 6)) := by
    obtain ⟨sixf, sixv⟩ := lit_val M (om_small 6)
    have low : (2 : ℝ) ^ (-20 : ℤ) ≤ M.rn (1 / 10 ^ 6) :=
      le_rn_of_le M (p2 _ (by norm_num)) (by norm_num)
    have h : defect.val < (lit M (1 / 10 ^ 6)).val := by
      rw [sixv]
      refine lt_of_le_of_lt d27 (lt_of_lt_of_le ?_ low)
      norm_num
    obtain ⟨y, hy, ey⟩ := exists_finite_of_isFin sixf
    obtain ⟨z, hz, ez⟩ := exists_finite_of_isFin dfin
    rw [ey, ez] at h ⊢
    exact h
  -- the two exact tests
  have gam1 : ∀ (n : ℕ), n ≤ 1 → ∀ i j : Fin n, gammaExact float64Zero.val two.val n i j = 1 := by
    intro n hn i j
    have ij : i = j := Fin.ext (by omega)
    unfold gammaExact
    rw [if_pos ij, val_float64Zero, tv]
    norm_num
  have order : ∀ k : Fin 3, gramOrder 0 k ≤ 1 := by
    intro k
    fin_cases k <;> simp [gramOrder]
  have entry0 : ∀ k : Fin 3, ∀ i j : Fin (gramOrder 0 k),
      defectEntry (fun i j => (L k i j).val) (gammaExact float64Zero.val two.val (gramOrder 0 k)) i j = 0 := by
    intro k i j
    have o := order k
    have ij : i = j := Fin.ext (by omega)
    have : Subsingleton (Fin (gramOrder 0 k)) := Fin.subsingleton_iff_le_one.2 o
    unfold defectEntry
    rw [if_pos ij, Fintype.sum_subsingleton _ i, Fintype.sum_subsingleton _ i, gam1 _ o]
    simp [hL, val_float64One]
  have pass : ∀ k : Fin 3, NormPass (gramOrder 0 k) (normMatrix (fun i j => (L k i j).val) size.val) := by
    intro k
    have one : ∀ n : ℕ, n ≤ 1 → NormPass n (normMatrix (fun _ _ : Fin n => float64One.val) size.val) := by
      intro n hn
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hn with h | h
      · subst h
        trivial
      · subst h
        refine ⟨?_, fun _ j => Fin.elim0 j, trivial⟩
        unfold normMatrix
        rw [if_pos rfl, Fin.sum_univ_one, val_float64One, size_v]
        have := pow_le_pow_left₀ zero_le_one t1 2
        linarith only [this]
    exact one _ (order k)
  have balls : ∀ k : Fin 3, ∃ F : Arb,
      F.Contains (∑ i, ∑ j, defectEntry (fun i j => (L k i j).val)
        (gammaExact float64Zero.val two.val (gramOrder 0 k)) i j ^ 2) ∧ F.mid + F.rad ≤ defect.val ^ 2 := by
    intro k
    refine ⟨⟨0, 0, le_rfl⟩, ?_, ?_⟩
    · have z : ∑ i, ∑ j, defectEntry (fun i j => (L k i j).val)
          (gammaExact float64Zero.val two.val (gramOrder 0 k)) i j ^ 2 = 0 :=
        Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [entry0 k i j]; ring
      rw [z]
      change |(0 : ℝ) - 0| ≤ 0
      rw [sub_self, abs_zero]
    · change (0 : ℝ) + 0 ≤ defect.val ^ 2
      rw [add_zero]
      exact sq_nonneg _
  refine ⟨(gramEntry M float64Zero two jac, size, defect), ?_⟩
  unfold gram_factors
  simp only [Prog.mem_bind, Prog.mem_pure, Prog.mem_require]
  exact ⟨(), fun _ _ _ => isFin_float64One, (), size_fin, (), pass, (), less, (), balls, rfl⟩

end defect.projected

#print axioms defect.projected.centre_half.contract
#print axioms defect.projected.rounding_per_bound.contract
#print axioms defect.projected.gram_factors.contract
#print axioms defect.projected.legendre.contract
#print axioms defect.projected.gauss_on_card.contract
#print axioms defect.projected.fit_residual.contract
