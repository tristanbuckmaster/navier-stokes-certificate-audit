import NSOrbit.Statements.Rnd5aA
import NSOrbit.Proofs.Rnd400V2Main

open NSOrbit.Rnd3a NSOrbit.Rnd5a NSOrbit.Rnd5aA

namespace NSOrbit

namespace Rnd402Main

private lemma u_pos : (0 : ℝ) < u := by
  have : u = (2 : ℝ) ^ (-53 : ℤ) := rfl
  rw [this]; positivity

private lemma u_lt_one : u < 1 := by
  have : u = (2 : ℝ) ^ (-53 : ℤ) := rfl
  rw [this]; norm_num

private lemma one_sub_u_pos : 0 < 1 - u := by linarith [u_lt_one]

private lemma inv_one_sub_u_ge_one_add_u : 1 + u ≤ (1 - u)⁻¹ := by
  have hpos := one_sub_u_pos
  have hmul : (1 + u) * (1 - u) ≤ 1 := by nlinarith [u_pos]
  have h := (le_div_iff₀ hpos).mpr hmul
  simpa [one_div] using h

private lemma inv_one_sub_u_ge_one : 1 ≤ (1 - u)⁻¹ := by
  linarith [u_pos, inv_one_sub_u_ge_one_add_u]

private lemma u_le_inv_sub_one : u ≤ (1 - u)⁻¹ - 1 := by
  linarith [inv_one_sub_u_ge_one_add_u]

private lemma roundRNVal_isFin_val (M : ArithModel) {x v : ℝ} {hv : IsFloat64 v}
    (h : roundRNVal M.rn M.rn_mem x = .finite v hv) : v = M.rn x := by
  unfold roundRNVal at h
  split_ifs at h
  cases h; rfl

private lemma add_rn_rel_err (M : ArithModel) {a b : Float64Val}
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
  | posInf => exact absurd (hr ▸ hres) (by simp [Float64Val.IsFin])
  | negInf => exact absurd (hr ▸ hres) (by simp [Float64Val.IsFin])
  | nan => exact absurd (hr ▸ hres) (by simp [Float64Val.IsFin])
  | finite rv hrv =>
    have hrv_eq : rv = M.rn (av + bv) := roundRNVal_isFin_val M hr
    simp only [Float64Val.val]
    rw [hrv_eq, abs_sub_comm]
    exact ((rnd_01 M).2.2.2.2 av bv hav.1 hbv.1).2.2.1

private lemma neg_isFin {b : Float64Val} (hb : b.IsFin) : b.neg.IsFin := by
  cases b with
  | finite bv hbv => trivial
  | posInf => exact absurd hb (by simp [Float64Val.IsFin])
  | negInf => exact absurd hb (by simp [Float64Val.IsFin])
  | nan => exact absurd hb (by simp [Float64Val.IsFin])

private lemma neg_val {b : Float64Val} (hb : b.IsFin) : b.neg.val = -b.val := by
  cases b with
  | finite bv hbv => rfl
  | posInf => exact absurd hb (by simp [Float64Val.IsFin])
  | negInf => exact absurd hb (by simp [Float64Val.IsFin])
  | nan => exact absurd hb (by simp [Float64Val.IsFin])

private lemma sub_rn_rel_err (M : ArithModel) {a b : Float64Val}
    (ha : a.IsFin) (hb : b.IsFin) (hres : (M.sub_rn a b).IsFin) :
    |(M.sub_rn a b).val - (a.val - b.val)| ≤ u * |a.val - b.val| := by
  have heq : M.sub_rn a b = M.add_rn a b.neg := by
    rw [M.sub_rn_eq, M.add_rn_eq]
  rw [heq] at hres ⊢
  have h := add_rn_rel_err M ha (neg_isFin hb) hres
  rwa [neg_val hb, ← sub_eq_add_neg] at h

private lemma eval_isFin (M : ArithModel) (t : SignedTree) (hf : t.AllFin M) :
    (t.eval M).IsFin := by
  cases t with
  | leaf s x x' k =>
    simp only [SignedTree.eval]
    split_ifs
    · exact hf
    · exact neg_isFin hf
  | add t₁ t₂ => exact hf.2.2
  | sub t₁ t₂ => exact hf.2.2

private lemma absSum_nonneg (t : SignedTree) (hv : t.LeavesValid) :
    0 ≤ t.absSum := by
  induction t with
  | leaf s x x' k => exact hv.2.1
  | add t₁ t₂ ih₁ ih₂ => exact add_nonneg (ih₁ hv.1) (ih₂ hv.2)
  | sub t₁ t₂ ih₁ ih₂ => exact add_nonneg (ih₁ hv.1) (ih₂ hv.2)

private lemma abs_exactSum_le_absSum (t : SignedTree) (hv : t.LeavesValid) :
    |t.exactSum| ≤ t.absSum := by
  induction t with
  | leaf s x x' k =>
    simp only [SignedTree.exactSum, SignedTree.absSum, abs_mul]
    rcases hv.1 with rfl | rfl <;> simp [abs_of_nonneg hv.2.1]
  | add t₁ t₂ ih₁ ih₂ =>
    simp only [SignedTree.exactSum, SignedTree.absSum]
    exact le_trans (abs_add_le _ _) (add_le_add (ih₁ hv.1) (ih₂ hv.2))
  | sub t₁ t₂ ih₁ ih₂ =>
    simp only [SignedTree.exactSum, SignedTree.absSum]
    exact le_trans (abs_sub _ _) (add_le_add (ih₁ hv.1) (ih₂ hv.2))

private lemma one_sub_pow_le_inv_pow_sub_one (k : ℕ) :
    1 - (1 - u) ^ k ≤ ((1 - u) ^ k)⁻¹ - 1 := by
  set a : ℝ := (1 - u) ^ k
  have ha : 0 < a := pow_pos one_sub_u_pos k
  have hsq : 0 ≤ (a - 1) ^ 2 := sq_nonneg (a - 1)
  have hmul : 2 * a ≤ a ^ 2 + 1 := by linarith
  have hdiv : 2 ≤ a + a⁻¹ := by
    have h1 : (2 * a) / a ≤ (a ^ 2 + 1) / a := div_le_div_of_nonneg_right hmul ha.le
    have hne : a ≠ 0 := ha.ne'
    have hL : (2 * a) / a = 2 := by field_simp [hne]
    have hR : (a ^ 2 + 1) / a = a + a⁻¹ := by field_simp [hne]
    linarith
  linarith

private lemma step_combine {r : ℝ} {k₁ k₂ : ℕ} {e₁ e₂ s₁ s₂ T₁ T₂ : ℝ}
    (hr1 : 1 ≤ r)
    (he₁ : e₁ ≤ (r ^ k₁ - 1) * T₁)
    (he₂ : e₂ ≤ (r ^ k₂ - 1) * T₂)
    (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    (hs₁ : |s₁| ≤ T₁) (hs₂ : |s₂| ≤ T₂) :
    r * (e₁ + e₂) + (r - 1) * (|s₁| + |s₂|) ≤ (r ^ (max k₁ k₂ + 1) - 1) * (T₁ + T₂) := by
  have hr0 : 0 ≤ r := by linarith
  have h1 : r * (e₁ + e₂) + (r - 1) * (|s₁| + |s₂|) ≤
      r * ((r ^ k₁ - 1) * T₁ + (r ^ k₂ - 1) * T₂) + (r - 1) * (T₁ + T₂) := by
    have ha := mul_le_mul_of_nonneg_left (add_le_add he₁ he₂) hr0
    have hb := mul_le_mul_of_nonneg_left (add_le_add hs₁ hs₂) (sub_nonneg.mpr hr1)
    linarith
  have hk₁ : r ^ k₁ ≤ r ^ max k₁ k₂ := pow_le_pow_right₀ hr1 (le_max_left k₁ k₂)
  have hk₂ : r ^ k₂ ≤ r ^ max k₁ k₂ := pow_le_pow_right₀ hr1 (le_max_right k₁ k₂)
  have h2 : r * ((r ^ k₁ - 1) * T₁ + (r ^ k₂ - 1) * T₂) + (r - 1) * (T₁ + T₂) =
      (r ^ (k₁ + 1) - 1) * T₁ + (r ^ (k₂ + 1) - 1) * T₂ := by ring
  have h3 : r ^ (k₁ + 1) ≤ r ^ (max k₁ k₂ + 1) := by
    rw [pow_succ, pow_succ]
    exact mul_le_mul_of_nonneg_right hk₁ hr0
  have h4 : r ^ (k₂ + 1) ≤ r ^ (max k₁ k₂ + 1) := by
    rw [pow_succ, pow_succ]
    exact mul_le_mul_of_nonneg_right hk₂ hr0
  have h5 : (r ^ (k₁ + 1) - 1) * T₁ + (r ^ (k₂ + 1) - 1) * T₂ ≤
      (r ^ (max k₁ k₂ + 1) - 1) * (T₁ + T₂) := by
    have hT1 := mul_le_mul_of_nonneg_right (sub_le_sub_right h3 1) hT₁
    have hT2 := mul_le_mul_of_nonneg_right (sub_le_sub_right h4 1) hT₂
    linarith
  linarith

private lemma eval_err_bound (M : ArithModel) (t : SignedTree)
    (hv : t.LeavesValid) (hf : t.AllFin M) :
    |(t.eval M).val - t.exactSum| ≤ (((1 - u) ^ t.maxDepthCount)⁻¹ - 1) * t.absSum := by
  set r : ℝ := (1 - u)⁻¹
  have hr_eq : ∀ k : ℕ, ((1 - u) ^ k)⁻¹ = r ^ k := by
    intro k; simp [r, inv_pow]
  have hr_ge : 1 + u ≤ r := inv_one_sub_u_ge_one_add_u
  have hr1 : 1 ≤ r := inv_one_sub_u_ge_one
  have hu_le : u ≤ r - 1 := u_le_inv_sub_one
  induction t with
  | leaf s x x' k =>
    rcases hv with ⟨hs, hx, hxfin, ⟨rho, hlo, hhi, hval⟩⟩
    rw [hr_eq]
    have hrho_abs : |rho - 1| ≤ r ^ k - 1 := by
      rw [hr_eq] at hhi
      refine abs_le.mpr ⟨?_, by linarith⟩
      have hsym := one_sub_pow_le_inv_pow_sub_one k
      rw [hr_eq] at hsym
      linarith
    simp only [SignedTree.eval, SignedTree.exactSum, SignedTree.absSum, SignedTree.maxDepthCount]
    rcases hs with rfl | rfl
    · simp only [↓reduceIte, one_mul]
      rw [hval, show x * rho - x = (rho - 1) * x by ring, abs_mul, abs_of_nonneg hx]
      exact mul_le_mul_of_nonneg_right hrho_abs hx
    · have hne : (-1 : ℝ) ≠ 1 := by norm_num
      simp only [hne, ↓reduceIte, neg_one_mul]
      rw [neg_val hxfin, hval, show -(x * rho) - -x = -(rho - 1) * x by ring,
          abs_mul, abs_neg, abs_of_nonneg hx]
      exact mul_le_mul_of_nonneg_right hrho_abs hx
  | add t₁ t₂ ih₁ ih₂ =>
    have hf₁ : (t₁.eval M).IsFin := eval_isFin M t₁ hf.1
    have hf₂ : (t₂.eval M).IsFin := eval_isFin M t₂ hf.2.1
    have hrel := add_rn_rel_err M hf₁ hf₂ hf.2.2
    set a := (t₁.eval M).val
    set b := (t₂.eval M).val
    set s₁ := t₁.exactSum
    set s₂ := t₂.exactSum
    set c := (M.add_rn (t₁.eval M) (t₂.eval M)).val
    have htri : |c - (s₁ + s₂)| ≤
        (1 + u) * (|a - s₁| + |b - s₂|) + u * (|s₁| + |s₂|) := by
      have h1 : |c - (s₁ + s₂)| ≤ |c - (a + b)| + |(a + b) - (s₁ + s₂)| := by
        simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
          abs_add_le (c - (a + b)) ((a + b) - (s₁ + s₂))
      have h2 : |(a + b) - (s₁ + s₂)| ≤ |a - s₁| + |b - s₂| := by
        rw [show (a + b) - (s₁ + s₂) = (a - s₁) + (b - s₂) by ring]
        exact abs_add_le _ _
      have h3 : |a + b| ≤ |a - s₁| + |b - s₂| + (|s₁| + |s₂|) := by
        have h3a : |a + b| ≤ |(a + b) - (s₁ + s₂)| + |s₁ + s₂| := by
          simpa using abs_add_le ((a + b) - (s₁ + s₂)) (s₁ + s₂)
        have h3b : |s₁ + s₂| ≤ |s₁| + |s₂| := abs_add_le s₁ s₂
        linarith
      have hu0 : 0 ≤ u := u_pos.le
      nlinarith
    have hmono : (1 + u) * (|a - s₁| + |b - s₂|) + u * (|s₁| + |s₂|) ≤
        r * (|a - s₁| + |b - s₂|) + (r - 1) * (|s₁| + |s₂|) := by
      have ha : 0 ≤ |a - s₁| + |b - s₂| := add_nonneg (abs_nonneg _) (abs_nonneg _)
      have hb : 0 ≤ |s₁| + |s₂| := add_nonneg (abs_nonneg _) (abs_nonneg _)
      nlinarith
    have he₁ := ih₁ hv.1 hf.1
    have he₂ := ih₂ hv.2 hf.2.1
    rw [hr_eq] at he₁ he₂
    simp only [SignedTree.eval, SignedTree.exactSum, SignedTree.absSum, SignedTree.maxDepthCount]
    rw [hr_eq]
    exact le_trans (le_trans htri hmono)
      (step_combine hr1 he₁ he₂ (absSum_nonneg t₁ hv.1) (absSum_nonneg t₂ hv.2)
        (abs_exactSum_le_absSum t₁ hv.1) (abs_exactSum_le_absSum t₂ hv.2))
  | sub t₁ t₂ ih₁ ih₂ =>
    have hf₁ : (t₁.eval M).IsFin := eval_isFin M t₁ hf.1
    have hf₂ : (t₂.eval M).IsFin := eval_isFin M t₂ hf.2.1
    have hrel := sub_rn_rel_err M hf₁ hf₂ hf.2.2
    set a := (t₁.eval M).val
    set b := (t₂.eval M).val
    set s₁ := t₁.exactSum
    set s₂ := t₂.exactSum
    set c := (M.sub_rn (t₁.eval M) (t₂.eval M)).val
    have htri : |c - (s₁ - s₂)| ≤
        (1 + u) * (|a - s₁| + |b - s₂|) + u * (|s₁| + |s₂|) := by
      have h1 : |c - (s₁ - s₂)| ≤ |c - (a - b)| + |(a - b) - (s₁ - s₂)| := by
        simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
          abs_add_le (c - (a - b)) ((a - b) - (s₁ - s₂))
      have h2 : |(a - b) - (s₁ - s₂)| ≤ |a - s₁| + |b - s₂| := by
        rw [show (a - b) - (s₁ - s₂) = (a - s₁) - (b - s₂) by ring]
        exact abs_sub _ _
      have h3 : |a - b| ≤ |a - s₁| + |b - s₂| + (|s₁| + |s₂|) := by
        have h3a : |a - b| ≤ |(a - b) - (s₁ - s₂)| + |s₁ - s₂| := by
          simpa using abs_add_le ((a - b) - (s₁ - s₂)) (s₁ - s₂)
        have h3b : |s₁ - s₂| ≤ |s₁| + |s₂| := abs_sub s₁ s₂
        linarith
      have hu0 : 0 ≤ u := u_pos.le
      nlinarith
    have hmono : (1 + u) * (|a - s₁| + |b - s₂|) + u * (|s₁| + |s₂|) ≤
        r * (|a - s₁| + |b - s₂|) + (r - 1) * (|s₁| + |s₂|) := by
      have ha : 0 ≤ |a - s₁| + |b - s₂| := add_nonneg (abs_nonneg _) (abs_nonneg _)
      have hb : 0 ≤ |s₁| + |s₂| := add_nonneg (abs_nonneg _) (abs_nonneg _)
      nlinarith
    have he₁ := ih₁ hv.1 hf.1
    have he₂ := ih₂ hv.2 hf.2.1
    rw [hr_eq] at he₁ he₂
    simp only [SignedTree.eval, SignedTree.exactSum, SignedTree.absSum, SignedTree.maxDepthCount]
    rw [hr_eq]
    exact le_trans (le_trans htri hmono)
      (step_combine hr1 he₁ he₂ (absSum_nonneg t₁ hv.1) (absSum_nonneg t₂ hv.2)
        (abs_exactSum_le_absSum t₁ hv.1) (abs_exactSum_le_absSum t₂ hv.2))

end Rnd402Main

theorem rnd_402 : RND_402 := by
  intro M K t hv hf hK hKu
  have h1 := Rnd402Main.eval_err_bound M t hv hf
  have hmono : ((1 - u) ^ t.maxDepthCount)⁻¹ ≤ ((1 - u) ^ K)⁻¹ := by
    have hpow : (1 - u) ^ K ≤ (1 - u) ^ t.maxDepthCount :=
      pow_le_pow_of_le_one Rnd402Main.one_sub_u_pos.le
        (by linarith [Rnd402Main.u_pos]) hK
    exact inv_anti₀ (pow_pos Rnd402Main.one_sub_u_pos K) hpow
  have h400 := (rnd_400_v2.2.2.2.2.2 K hKu).2
  have hcoeff : ((1 - u) ^ t.maxDepthCount)⁻¹ - 1 ≤
      (K : ℝ) * (1 + 3 * (K : ℝ) * u) * u := by
    have hsq : 0 ≤ ((K : ℝ) * u) ^ 2 := sq_nonneg ((K : ℝ) * u)
    nlinarith
  exact le_trans h1 (mul_le_mul_of_nonneg_right hcoeff (Rnd402Main.absSum_nonneg t hv))

end NSOrbit
