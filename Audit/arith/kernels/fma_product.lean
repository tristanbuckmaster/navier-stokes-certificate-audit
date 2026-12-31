import Audit.arith.kernels.balls

/-!
# `arith/kernels/fma_product.cu`: products of matrices as chains of fused multiply-adds

Page: `fma_product.md`. `M` is the rounded arithmetic of the card. For `piece_chain`, `sum_of_pieces` and `fma_product`:
a definition that follows the steps of the kernel, and one theorem `name.contract` that says all that the page
concludes.

The memory of the card, the writes of a thread and the start of a kernel whose threads only read and write (`run`) are
those of `balls.lean`. New here: `run_blocks`, a start of blocks whose threads also work with shared memory. It uses the
standing assumptions `write_shared`, `read_shared` (`Assume.cuda`).

Addresses count doubles. Sizes are natural numbers, steps in memory whole numbers; `index_t` (64 bits) is taken as
exact. The stream of `fma_product` is not modelled.
-/

open NSOrbit NSOrbit.KitFloat Common
open Assume.cuda (write_shared read_shared exists_write_shared exists_read_shared)
open arith.kernels.balls (Memory Writes run exists_run ApartRange)

/-! ## Facts on chains of rounded operations, without the program -/

namespace FmaLemmas

/-- `w` is the sum of the terms `t i`, `i ∈ s`, each multiplied by its own factor between `(1-u)^J` and `(1+u)^J`, up to
an error of at most `e`. -/
def SumUpTo {ι : Type} (s : Finset ι) (t : ι → ℝ) (J : ℕ) (e w : ℝ) : Prop :=
  ∃ θ : ι → ℝ, (∀ i ∈ s, (1 - u) ^ J ≤ θ i ∧ θ i ≤ (1 + u) ^ J) ∧ |w - ∑ i ∈ s, t i * θ i| ≤ e

lemma SumUpTo.mono {ι : Type} {s : Finset ι} {t : ι → ℝ} {J J' : ℕ} {e e' w : ℝ} (h : SumUpTo s t J e w)
    (hJ : J ≤ J') (he : e ≤ e') : SumUpTo s t J' e' w := by
  obtain ⟨θ, h1, h2⟩ := h
  refine ⟨θ, fun i hi => ⟨?_, ?_⟩, h2.trans he⟩
  · exact (one_sub_u_pow_anti hJ).trans (h1 i hi).1
  · exact (h1 i hi).2.trans (pow_le_pow_right₀ one_le_one_add_u hJ)

/-- A sum of sums: `w p` is such a sum over the set `s p`, and `z` is such a sum of the `w p` without error. -/
lemma SumUpTo.comp {ι : Type} [DecidableEq ι] {P J₁ J₂ : ℕ} {s : ℕ → Finset ι} {t : ι → ℝ} {w e : ℕ → ℝ} {z : ℝ}
    (disjoint : ∀ p < P, ∀ q < P, ∀ i, i ∈ s p → i ∈ s q → p = q)
    (inner : ∀ p < P, SumUpTo (s p) t J₁ (e p) (w p)) (outer : SumUpTo (Finset.range P) w J₂ 0 z) :
    SumUpTo ((Finset.range P).biUnion s) t (J₁ + J₂) ((1 + u) ^ J₂ * ∑ p ∈ Finset.range P, e p) z := by
  classical
  obtain ⟨φ, φ1, φ2⟩ := outer
  have key : ∀ p, ∃ θ : ι → ℝ, p < P → (∀ i ∈ s p, (1 - u) ^ J₁ ≤ θ i ∧ θ i ≤ (1 + u) ^ J₁) ∧
      |w p - ∑ i ∈ s p, t i * θ i| ≤ e p := by
    intro p
    by_cases hp : p < P
    · obtain ⟨θ, h⟩ := inner p hp
      exact ⟨θ, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose θ hθ using key
  let ψ : ι → ℝ := fun i => ∑ p ∈ Finset.range P, if i ∈ s p then θ p i * φ p else 0
  have ψ_eq : ∀ p < P, ∀ i ∈ s p, ψ i = θ p i * φ p := by
    intro p hp i hi
    simp only [ψ]
    rw [Finset.sum_eq_single p]
    · rw [if_pos hi]
    · intro q hq hqp
      rw [if_neg]
      exact fun h => hqp (disjoint q (Finset.mem_range.1 hq) p hp i h hi)
    · exact fun h => absurd (Finset.mem_range.2 hp) h
  have φ0 : ∀ p < P, 0 ≤ φ p := fun p hp => (one_sub_u_pow_nonneg _).trans (φ1 p (Finset.mem_range.2 hp)).1
  refine ⟨ψ, fun i hi => ?_, ?_⟩
  · obtain ⟨p, hp, hip⟩ := Finset.mem_biUnion.1 hi
    have hp' := Finset.mem_range.1 hp
    rw [ψ_eq p hp' i hip, pow_add, pow_add]
    have a := (hθ p hp').1 i hip
    have b := φ1 p hp
    exact ⟨mul_le_mul a.1 b.1 (one_sub_u_pow_nonneg _) ((one_sub_u_pow_nonneg _).trans a.1),
      mul_le_mul a.2 b.2 (φ0 p hp') (pow_nonneg (le_trans zero_le_one one_le_one_add_u) _)⟩
  · have split : ∑ i ∈ (Finset.range P).biUnion s, t i * ψ i =
        ∑ p ∈ Finset.range P, (∑ i ∈ s p, t i * θ p i) * φ p := by
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [ψ_eq p (Finset.mem_range.1 hp) i hi, mul_assoc]
      · intro p hp q hq hpq
        rw [Function.onFun, Finset.disjoint_left]
        intro i h1 h2
        exact hpq (disjoint p (Finset.mem_range.1 (Finset.mem_coe.1 hp)) q (Finset.mem_range.1 (Finset.mem_coe.1 hq))
          i h1 h2)
    have first : z = ∑ p ∈ Finset.range P, w p * φ p := by
      have := abs_nonpos_iff.1 φ2
      linarith
    rw [split, first, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
    have hp' := Finset.mem_range.1 hp
    rw [← sub_mul, abs_mul, abs_of_nonneg (φ0 p hp'), mul_comm]
    exact mul_le_mul (φ1 p hp).2 ((hθ p hp').2) (abs_nonneg _) (pow_nonneg (le_trans zero_le_one one_le_one_add_u) _)

lemma sum_range_blocks (g : ℕ → ℝ) (n d : ℕ) :
    ∑ i ∈ Finset.range (n * d), g i = ∑ q ∈ Finset.range n, ∑ s ∈ Finset.range d, g (q * d + s) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]

/-- A sum over `n` blocks of `d` terms, of which only the first `l` blocks are not 0, as a sum over the pairs
`(value, number in the block)`. -/
lemma SumUpTo.by_blocks {f : ℕ → ℝ} {g : ℕ × ℕ → ℝ} {n l d k0 J : ℕ} {e w : ℝ}
    (h : SumUpTo (Finset.range (n * d)) f J e w) (ln : l ≤ n)
    (inside : ∀ q < l, ∀ s < d, f (q * d + s) = g (k0 + q, s))
    (outside : ∀ q, l ≤ q → ∀ s < d, f (q * d + s) = 0) :
    SumUpTo (Finset.Ico k0 (k0 + l) ×ˢ Finset.range d) g J e w := by
  obtain ⟨θ, h1, h2⟩ := h
  have idx : ∀ q < n, ∀ s < d, q * d + s < n * d := fun q hq s hs => by
    calc q * d + s < q * d + d := by omega
      _ = (q + 1) * d := by ring
      _ ≤ n * d := Nat.mul_le_mul_right _ hq
  refine ⟨fun ks => θ ((ks.1 - k0) * d + ks.2), fun ks hks => ?_, ?_⟩
  · obtain ⟨hk, hs⟩ := Finset.mem_product.1 hks
    obtain ⟨a, b⟩ := Finset.mem_Ico.1 hk
    exact h1 _ (Finset.mem_range.2 (idx _ (by omega) _ (Finset.mem_range.1 hs)))
  · have : ∑ i ∈ Finset.range (n * d), f i * θ i =
        ∑ ks ∈ Finset.Ico k0 (k0 + l) ×ˢ Finset.range d, g ks * θ ((ks.1 - k0) * d + ks.2) := by
      rw [sum_range_blocks, Finset.sum_product, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      rw [← Finset.sum_subset (Finset.range_mono ln)]
      · refine Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun s hs => ?_
        rw [inside q (Finset.mem_range.1 hq) s (Finset.mem_range.1 hs), Nat.add_sub_cancel_left]
      · intro q _ hq
        exact Finset.sum_eq_zero fun s hs => by
          rw [outside q (by simpa using hq) s (Finset.mem_range.1 hs), zero_mul]
    rw [← this]; exact h2

/-- The exact product `a b` of two stored numbers is not below 0: it is `≥ 0`, or `+∞`, or not a number. -/
def ProductNonNeg : Float64Val → Float64Val → Prop
  | .finite x _, .finite y _ => 0 ≤ x * y
  | a, b => NonNegOrInf (ieeeMul (fun _ => Float64Val.nan) a b)

private lemma nonNegOrInf_round (M : ArithModel) {x : ℝ} (hx : 0 ≤ x) :
    NonNegOrInf (roundRNVal M.rn M.rn_mem x) := by
  unfold roundRNVal
  split_ifs with h1 h2
  · exact ⟨by simp, fun _ => rn_nonneg M hx⟩
  · exact ⟨by simp, fun h => h.elim⟩
  · have h0 : x = 0 := le_antisymm (le_of_not_gt h2) hx
    rw [h0, rn_zero, abs_zero] at h1
    exact absurd omegaMax_nonneg h1

/-- One fused step `a b + c` with a product and a sum that are not below 0. -/
lemma nonNegOrInf_fma_of_product (M : ArithModel) {a b c : Float64Val} (h : ProductNonNeg a b) (hc : NonNegOrInf c) :
    NonNegOrInf (M.fma_rn a b c) := by
  have inf : NonNegOrInf Float64Val.posInf := ⟨by simp, fun h => h.elim⟩
  have nan : NonNegOrInf Float64Val.nan := ⟨by simp, fun h => h.elim⟩
  rw [M.fma_rn_eq]
  rcases a with ⟨x, hx⟩ | _ | _ | _ <;> rcases b with ⟨y, hy⟩ | _ | _ | _ <;>
    rcases c with ⟨z, hz⟩ | _ | _ | _ <;>
    first
    | exact absurd rfl hc.1
    | exact nonNegOrInf_round M (add_nonneg h (hc.2 trivial))
    | exact inf
    | exact nan
    | (simp only [ProductNonNeg, ieeeMul] at h
       simp only [ieeeFma, ieeeMul]
       split_ifs at h ⊢ <;> first
        | exact absurd rfl h.1
        | exact inf
        | exact nan)
    | (simp only [ieeeFma, ieeeMul, ieeeAdd]; first | exact inf | exact nan)
    | exact absurd rfl h.1

/-- Rounding to nearest: a relative part of at most `u` and an absolute part of at most `etaMin / 2`. -/
lemma rn_split (M : ArithModel) (s : ℝ) : ∃ δ e : ℝ, |δ| ≤ u ∧ |e| ≤ etaMin / 2 ∧ M.rn s = s * (1 + δ) + e := by
  have h := abs_rn_sub_le M s
  set d := M.rn s - s with hd
  have η0 : (0 : ℝ) ≤ etaMin / 2 := by linarith [etaMin_nonneg]
  set e := max (-(etaMin / 2)) (min d (etaMin / 2)) with he
  have e1 : |e| ≤ etaMin / 2 := by
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have rest : |d - e| ≤ u * |s| := by
    have us : 0 ≤ u * |s| := mul_nonneg u_nonneg (abs_nonneg _)
    obtain ⟨l, r⟩ := abs_le.1 h
    rw [abs_le, he]
    rcases le_total d (etaMin / 2) with c1 | c1
    · rw [min_eq_left c1]
      rcases le_total (-(etaMin / 2)) d with c2 | c2
      · rw [max_eq_right c2, sub_self]; exact ⟨by linarith, us⟩
      · rw [max_eq_left c2]; exact ⟨by linarith, by linarith⟩
    · rw [min_eq_right c1, max_eq_right (by linarith)]
      exact ⟨by linarith, by linarith⟩
  by_cases hs : s = 0
  · refine ⟨0, e, by simpa using u_nonneg, e1, ?_⟩
    rw [hs, abs_zero, mul_zero] at rest
    have := abs_nonpos_iff.1 rest
    rw [hs]
    rw [hd, hs] at this
    linarith
  · refine ⟨(d - e) / s, e, ?_, e1, ?_⟩
    · rw [abs_div, div_le_iff₀ (abs_pos.2 hs)]; exact rest
    · field_simp
      rw [hd]; ring

/-- The chain `w = RN(a_i b_i + w)` for `i = 0, …, n-1`, from `w = 0`; `f i` is the pair `(a_i, b_i)`. -/
noncomputable def fma_chain (M : ArithModel) (f : ℕ → Float64Val × Float64Val) (n : ℕ) : Float64Val :=
  (List.range n).foldl (fun w i => M.fma_rn (f i).1 (f i).2 w) float64Zero

lemma fma_chain_succ (M : ArithModel) (f : ℕ → Float64Val × Float64Val) (n : ℕ) :
    fma_chain M f (n + 1) = M.fma_rn (f n).1 (f n).2 (fma_chain M f n) := by
  simp [fma_chain, List.range_succ]

/-- The number of steps of the chain that can round: those whose exact product is not 0. -/
noncomputable def roundingSteps (f : ℕ → Float64Val × Float64Val) (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun i => (f i).1.val * (f i).2.val ≠ 0).card

private lemma fma_chain_error (M : ArithModel) (f : ℕ → Float64Val × Float64Val) :
    ∀ n, (fma_chain M f n).IsFin → (∀ i < n, (f i).1.IsFin ∧ (f i).2.IsFin) ∧
      ∃ θ : ℕ → ℝ, (∀ i < n, (1 - u) ^ roundingSteps f n ≤ θ i ∧ θ i ≤ (1 + u) ^ roundingSteps f n) ∧
        |(fma_chain M f n).val - ∑ i ∈ Finset.range n, (f i).1.val * (f i).2.val * θ i| ≤
          roundingSteps f n * (1 + u) ^ roundingSteps f n * (etaMin / 2) := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨fun i hi => absurd hi (Nat.not_lt_zero i), 0, fun i hi => absurd hi (Nat.not_lt_zero i), ?_⟩
    simp [fma_chain, roundingSteps, float64Zero, Float64Val.val]
  | succ n ih =>
    intro fin
    rw [fma_chain_succ] at fin ⊢
    obtain ⟨fa, fb, fw⟩ := fma_rn_isFin_args M fin
    obtain ⟨prev, θ, θ1, θ2⟩ := ih fw
    have val := fma_rn_val M fin
    refine ⟨fun i hi => ?_, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · exact prev i h
      · exact ⟨fa, fb⟩
    have upos : (1 : ℝ) ≤ 1 + u := one_le_one_add_u
    by_cases t0 : (f n).1.val * (f n).2.val = 0
    · have steps : roundingSteps f (n + 1) = roundingSteps f n := by
        unfold roundingSteps
        rw [Finset.range_add_one, Finset.filter_insert, if_neg (not_not.2 t0)]
      have same : (M.fma_rn (f n).1 (f n).2 (fma_chain M f n)).val = (fma_chain M f n).val := by
        rw [val, t0, zero_add, rn_of_isFloat64 M (isFloat64_val fw)]
      refine ⟨Function.update θ n 1, fun i hi => ?_, ?_⟩
      · rw [steps]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
        · rw [Function.update_of_ne h.ne]; exact θ1 i h
        · rw [Function.update_self]
          exact ⟨pow_le_one₀ one_sub_u_nonneg one_sub_u_le_one, one_le_pow₀ upos⟩
      · rw [steps, same, Finset.sum_range_succ, t0, zero_mul, add_zero]
        have : ∑ i ∈ Finset.range n, (f i).1.val * (f i).2.val * Function.update θ n 1 i =
            ∑ i ∈ Finset.range n, (f i).1.val * (f i).2.val * θ i :=
          Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.mem_range.1 hi).ne]
        rw [this]; exact θ2
    · have steps : roundingSteps f (n + 1) = roundingSteps f n + 1 := by
        unfold roundingSteps
        rw [Finset.range_add_one, Finset.filter_insert, if_pos t0, Finset.card_insert_of_notMem (by simp)]
      set c := roundingSteps f n
      obtain ⟨δ, e, hδ, he, split⟩ := rn_split M ((f n).1.val * (f n).2.val + (fma_chain M f n).val)
      obtain ⟨δl, δr⟩ := abs_le.1 hδ
      have d0 : 0 ≤ 1 + δ := by linarith [u_lt_one]
      refine ⟨fun i => if i = n then 1 + δ else θ i * (1 + δ), fun i hi => ?_, ?_⟩
      · dsimp only
        rw [steps]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
        · rw [if_neg h.ne, pow_succ, pow_succ]
          obtain ⟨a, b⟩ := θ1 i h
          exact ⟨mul_le_mul a (by linarith) one_sub_u_nonneg ((one_sub_u_pow_nonneg _).trans a),
            mul_le_mul b (by linarith) d0 (pow_nonneg (le_trans zero_le_one upos) _)⟩
        · rw [if_pos rfl]
          constructor
          · calc (1 - u) ^ (c + 1) ≤ (1 - u) ^ 1 := one_sub_u_pow_anti (by omega)
              _ ≤ 1 + δ := by rw [pow_one]; linarith
          · calc 1 + δ ≤ (1 + u) ^ 1 := by rw [pow_one]; linarith
              _ ≤ (1 + u) ^ (c + 1) := pow_le_pow_right₀ upos (by omega)
      · have sum : ∑ i ∈ Finset.range (n + 1), (f i).1.val * (f i).2.val * (if i = n then 1 + δ else θ i * (1 + δ)) =
            (∑ i ∈ Finset.range n, (f i).1.val * (f i).2.val * θ i) * (1 + δ) +
              (f n).1.val * (f n).2.val * (1 + δ) := by
          rw [Finset.sum_range_succ, if_pos rfl, Finset.sum_mul]
          congr 1
          exact Finset.sum_congr rfl fun i hi => by rw [if_neg (Finset.mem_range.1 hi).ne]; ring
        rw [sum, val, split, steps]
        have expand : ((f n).1.val * (f n).2.val + (fma_chain M f n).val) * (1 + δ) + e -
              ((∑ i ∈ Finset.range n, (f i).1.val * (f i).2.val * θ i) * (1 + δ) +
                (f n).1.val * (f n).2.val * (1 + δ)) =
            ((fma_chain M f n).val - ∑ i ∈ Finset.range n, (f i).1.val * (f i).2.val * θ i) * (1 + δ) + e := by
          ring
        rw [expand]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg d0]
        have h1 : |(fma_chain M f n).val - ∑ i ∈ Finset.range n, (f i).1.val * (f i).2.val * θ i| * (1 + δ) ≤
            (c * (1 + u) ^ c * (etaMin / 2)) * (1 + u) :=
          mul_le_mul θ2 (by linarith) d0 (by
            have := etaMin_nonneg
            have : (0 : ℝ) ≤ (1 + u) ^ c := pow_nonneg (le_trans zero_le_one upos) _
            positivity)
        have h2 : etaMin / 2 ≤ (1 + u) ^ (c + 1) * (etaMin / 2) :=
          le_mul_of_one_le_left (by linarith [etaMin_nonneg]) (one_le_pow₀ upos)
        have h3 : ((c + 1 : ℕ) : ℝ) * (1 + u) ^ (c + 1) * (etaMin / 2) =
            (c * (1 + u) ^ c * (etaMin / 2)) * (1 + u) + (1 + u) ^ (c + 1) * (etaMin / 2) := by
          push_cast; ring
        rw [h3]
        exact add_le_add h1 (he.trans h2)

/-- The chain. Let at most `J` of its steps have an exact product other than 0, and `(1+u)^J ≤ 2`. If the result is
finite, then so are all factors, and it is the sum of the products up to `J` roundings each and `J · etaMin`. If no exact
product is below 0, the result is not below 0 (or `+∞`, or not a number). -/
theorem fma_chain_spec (M : ArithModel) (f : ℕ → Float64Val × Float64Val) (n J : ℕ)
    (rounding : roundingSteps f n ≤ J) (small : (1 + u) ^ J ≤ 2) :
    ((fma_chain M f n).IsFin → ∀ i < n, (f i).1.IsFin ∧ (f i).2.IsFin) ∧
    ((fma_chain M f n).IsFin → SumUpTo (Finset.range n) (fun i => (f i).1.val * (f i).2.val) J (J * etaMin)
      (fma_chain M f n).val) ∧
    ((∀ i < n, ProductNonNeg (f i).1 (f i).2) → NonNegOrInf (fma_chain M f n)) := by
  refine ⟨fun h => (fma_chain_error M f n h).1, fun h => ?_, fun h => ?_⟩
  · obtain ⟨-, θ, θ1, θ2⟩ := fma_chain_error M f n h
    have : SumUpTo (Finset.range n) (fun i => (f i).1.val * (f i).2.val) (roundingSteps f n)
        (roundingSteps f n * (1 + u) ^ roundingSteps f n * (etaMin / 2)) (fma_chain M f n).val :=
      ⟨θ, fun i hi => θ1 i (Finset.mem_range.1 hi), θ2⟩
    refine this.mono rounding ?_
    have h1 : (1 + u) ^ roundingSteps f n ≤ 2 := (pow_le_pow_right₀ one_le_one_add_u rounding).trans small
    have h2 : (roundingSteps f n : ℝ) * (1 + u) ^ roundingSteps f n ≤ J * 2 :=
      mul_le_mul (by exact_mod_cast rounding) h1 (pow_nonneg (le_trans zero_le_one one_le_one_add_u) _)
        (Nat.cast_nonneg _)
    have h3 := mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ etaMin / 2 by linarith [etaMin_nonneg])
    linarith
  · have : ∀ k ≤ n, NonNegOrInf (fma_chain M f k) := by
      intro k
      induction k with
      | zero => exact fun _ => nonNegOrInf_zero
      | succ k ih =>
        intro hk
        rw [fma_chain_succ]
        exact nonNegOrInf_fma_of_product M (h k (by omega)) (ih (by omega))
    exact this n le_rfl

/-- `s = w 0`, then `s ← RN(s + w p)` for `p = 1, …, n-1`. -/
noncomputable def add_chain (M : ArithModel) (w : ℕ → Float64Val) (n : ℕ) : Float64Val :=
  (List.range (n - 1)).foldl (fun s p => M.add_rn s (w (p + 1))) (w 0)

lemma add_chain_succ (M : ArithModel) (w : ℕ → Float64Val) {n : ℕ} (hn : 1 ≤ n) :
    add_chain M w (n + 1) = M.add_rn (add_chain M w n) (w n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [add_chain, List.range_succ]

/-- A chain of additions loses no absolute amount. -/
theorem add_chain_spec (M : ArithModel) (w : ℕ → Float64Val) {n : ℕ} (hn : 1 ≤ n) :
    ((add_chain M w n).IsFin → ∀ p < n, (w p).IsFin) ∧
    ((add_chain M w n).IsFin → SumUpTo (Finset.range n) (fun p => (w p).val) (n - 1) 0 (add_chain M w n).val) ∧
    ((∀ p < n, NonNegOrInf (w p)) → NonNegOrInf (add_chain M w n)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨fun h p hp => ?_, fun _ => ?_, fun h => ?_⟩
    · have : p = 0 := by omega
      subst this; simpa [add_chain] using h
    · refine ⟨fun _ => 1, fun i _ => by simp, ?_⟩
      simp [add_chain]
    · simpa [add_chain] using h 0 (by omega)
  | succ n hn ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    refine ⟨fun h p hp => ?_, fun h => ?_, fun h => ?_⟩
    · rw [add_chain_succ M w hn] at h
      obtain ⟨h1, h2⟩ := add_rn_isFin_args M h
      rcases Nat.lt_succ_iff_lt_or_eq.1 hp with hp | rfl
      · exact ih1 h1 p hp
      · exact h2
    · rw [add_chain_succ M w hn] at h ⊢
      obtain ⟨h1, h2⟩ := add_rn_isFin_args M h
      obtain ⟨θ, θ1, θ2⟩ := ih2 h1
      have exact_ : (add_chain M w n).val = ∑ p ∈ Finset.range n, (w p).val * θ p := by
        have := abs_nonpos_iff.1 θ2
        linarith
      set s := add_chain M w n
      obtain ⟨δ, hδ, split⟩ : ∃ δ : ℝ, |δ| ≤ u ∧ (M.add_rn s (w n)).val = (s.val + (w n).val) * (1 + δ) := by
        have err := add_rn_rel_err M h
        by_cases z : s.val + (w n).val = 0
        · refine ⟨0, by simpa using u_nonneg, ?_⟩
          rw [z, abs_zero, mul_zero, sub_zero] at err
          rw [z, zero_mul]; exact abs_nonpos_iff.1 err
        · refine ⟨((M.add_rn s (w n)).val - (s.val + (w n).val)) / (s.val + (w n).val), ?_, ?_⟩
          · rw [abs_div, div_le_iff₀ (abs_pos.2 z)]; exact err
          · field_simp; ring
      obtain ⟨δl, δr⟩ := abs_le.1 hδ
      have d0 : 0 ≤ 1 + δ := by linarith [u_lt_one]
      have upos : (1 : ℝ) ≤ 1 + u := one_le_one_add_u
      have e : n + 1 - 1 = (n - 1) + 1 := by omega
      refine ⟨fun p => if p = n then 1 + δ else θ p * (1 + δ), fun p hp => ?_, ?_⟩
      · dsimp only
        rw [e]
        rcases Nat.lt_succ_iff_lt_or_eq.1 (Finset.mem_range.1 hp) with hp | rfl
        · rw [if_neg hp.ne, pow_succ, pow_succ]
          obtain ⟨a, b⟩ := θ1 p (Finset.mem_range.2 hp)
          exact ⟨mul_le_mul a (by linarith) one_sub_u_nonneg ((one_sub_u_pow_nonneg _).trans a),
            mul_le_mul b (by linarith) d0 (pow_nonneg (le_trans zero_le_one upos) _)⟩
        · rw [if_pos rfl]
          constructor
          · calc (1 - u) ^ (p - 1 + 1) ≤ (1 - u) ^ 1 := one_sub_u_pow_anti (by omega)
              _ ≤ 1 + δ := by rw [pow_one]; linarith
          · calc 1 + δ ≤ (1 + u) ^ 1 := by rw [pow_one]; linarith
              _ ≤ (1 + u) ^ (p - 1 + 1) := pow_le_pow_right₀ upos (by omega)
      · have sum : ∑ p ∈ Finset.range (n + 1), (w p).val * (if p = n then 1 + δ else θ p * (1 + δ)) =
            (s.val + (w n).val) * (1 + δ) := by
          rw [Finset.sum_range_succ, if_pos rfl, exact_, add_mul, Finset.sum_mul]
          congr 1
          exact Finset.sum_congr rfl fun p hp => by rw [if_neg (Finset.mem_range.1 hp).ne]; ring
        rw [sum, split, sub_self, abs_zero]
    · rw [add_chain_succ M w hn]
      exact nonNegOrInf_add_rn M (ih3 fun p hp => h p (by omega)) (h n (by omega))

/-- A loop whose every step has a result has a result. -/
theorem exists_foldlM {σ α : Type} {f : σ → α → Prog σ} (h : ∀ s x, ∃ s', s' ∈ f s x) :
    ∀ (l : List α) (s : σ), ∃ r, r ∈ l.foldlM f s
  | [], s => ⟨s, rfl⟩
  | x :: l, s => by
    obtain ⟨t, ht⟩ := h s x
    obtain ⟨r, hr⟩ := exists_foldlM h l t
    exact ⟨r, by rw [List.foldlM_cons]; exact Prog.mem_bind.2 ⟨t, ht, hr⟩⟩

/-- A kernel of `run` whose threads write only into `R`, read the same outside `R`, and agree where they write the same
address: every written address holds its number, and all others are unchanged. -/
lemma run_determined {ι : Type} {thread : ι → Memory → Writes} {before after : Memory} (h : after ∈ run thread before)
    (R : Set ℤ) (into : ∀ t m, ∀ y ∈ thread t m, y.1 ∈ R)
    (same : ∀ t m, (∀ a ∉ R, m a = before a) → thread t m = thread t before)
    (once : ∀ s t, ∀ y ∈ thread s before, ∀ z ∈ thread t before, y.1 = z.1 → y.2 = z.2) :
    (∀ t, ∀ y ∈ thread t before, after y.1 = y.2) ∧ ∀ a, (∀ t v, (a, v) ∉ thread t before) → after a = before a := by
  obtain ⟨found, h1, h2⟩ := h
  have eq : ∀ t, thread t (found t) = thread t before := fun t => same t _ fun a ha => by
    rcases h1 t a with h | ⟨s, -, h⟩
    · exact h
    · exact absurd (into s _ _ h) ha
  refine ⟨fun t y hy => ?_, fun a ha => ?_⟩
  · rcases h2 y.1 with ⟨t', ht'⟩ | ⟨-, none⟩
    · rw [eq] at ht'
      exact once t' t _ ht' y hy rfl
    · exact absurd (show (y.1, y.2) ∈ thread t (found t) by rw [eq]; exact hy) (none t y.2)
  · rcases h2 a with ⟨t, ht⟩ | ⟨h, -⟩
    · rw [eq] at ht; exact absurd ht (ha t _)
    · exact h

end FmaLemmas

namespace arith.kernels.fma_product

open FmaLemmas

/-! ## Numbers and arrays -/

/-- The number of doubles of one entry: 1 for a real number, 2 for a complex one (real part first). -/
def width (cplx : Bool) : ℕ := if cplx then 2 else 1

/-- Entry number `i` of the array at the address `p`, as a pair (real part, imaginary part). For a real array the
imaginary part is the number 0. -/
def entry (cplx : Bool) (m : Memory) (p i : ℤ) : ComplexF :=
  if cplx then (m (p + 2 * i), m (p + (2 * i + 1))) else (m (p + i), float64Zero)

/-- The address `a` is one of the `len` doubles from `p` on. -/
def InRange (p len a : ℤ) : Prop := p ≤ a ∧ a < p + len

/-- The two kinds of numbers, lines 22-51: the template argument `E` of `piece_chain`. `load` reads and `store` writes the
entry number `i` of an array of doubles at `p`; `accumulate M z x y` is the new `z`. -/
structure Entry where
  value : Type
  D : ℕ
  zero : value
  load : Memory → ℤ → ℤ → value
  store : ℤ → ℤ → value → Writes
  accumulate : ArithModel → value → value → value → value

/-- `RealEntry`, lines 22-31. -/
noncomputable def RealEntry : Entry where
  value := Float64Val
  D := 16
  zero := float64Zero
  load m p i := m (p + i)
  store p i v := [(p + i, v)]
  accumulate M z x y := M.fma_rn x y z

/-- `ComplexEntry`, lines 34-51: four fused steps, two for each part, in the order of the code. -/
noncomputable def ComplexEntry : Entry where
  value := ComplexF
  D := 8
  zero := (float64Zero, float64Zero)
  load m p i := (m (p + 2 * i), m (p + (2 * i + 1)))
  store p i v := [(p + 2 * i, v.1), (p + (2 * i + 1), v.2)]
  accumulate M z x y :=
    let re := M.fma_rn x.1 y.1 z.1
    let re := M.fma_rn x.2.neg y.2 re
    let im := M.fma_rn x.1 y.2 z.2
    let im := M.fma_rn x.2 y.1 im
    (re, im)

/-- `ComplexEntry` for complex numbers, `RealEntry` for real ones. -/
noncomputable def entryType (cplx : Bool) : Entry := if cplx then ComplexEntry else RealEntry

/-! ## `piece_chain` -/

/-- The arguments of `piece_chain`, lines 61-65: the addresses of the three arrays, the sizes, and the steps of `A` and `B`
in memory (they count entries). -/
structure ChainCall where
  A : ℤ
  B : ℤ
  Z : ℤ
  batch : ℕ
  rows : ℕ
  cols : ℕ
  inner : ℕ
  a_batch : ℤ
  a_row : ℤ
  a_inner : ℤ
  b_batch : ℤ
  b_inner : ℤ
  b_col : ℤ
  pieces : ℕ
  piece_len : ℕ

namespace ChainCall

variable (C : ChainCall)

/-- Line 78: the number of squares of side `16 S` in the direction of the columns. -/
def col_squares (S : ℕ) : ℕ := (C.cols + 16 * S - 1) / (16 * S)
/-- Lines 172-173: the number of all squares, the first size of the grid before it is cut to 32 bits. -/
def squares (S : ℕ) : ℕ := (C.rows + 16 * S - 1) / (16 * S) * C.col_squares S
/-- Line 79: the first row of the square of a block with `blockIdx.x = bx`. -/
def r0 (S bx : ℕ) : ℕ := bx / C.col_squares S * (16 * S)
/-- Line 80: its first column. -/
def c0 (S bx : ℕ) : ℕ := bx % C.col_squares S * (16 * S)
/-- Line 81: the number of the pair of matrices, from `blockIdx.y = by_`. -/
def b (by_ : ℕ) : ℕ := by_ / C.pieces
/-- Line 82: the number of the piece. -/
def p (by_ : ℕ) : ℕ := by_ % C.pieces
/-- Line 84: the first term of the piece. -/
def k0 (by_ : ℕ) : ℕ := C.p by_ * C.piece_len
/-- Line 85: the first term after the piece. -/
def k1 (by_ : ℕ) : ℕ := min (C.k0 by_ + C.piece_len) C.inner
/-- Line 86: the number of rounds. (If `k1 < k0` there is none, here and in the program.) -/
def steps (D by_ : ℕ) : ℕ := (C.k1 by_ - C.k0 by_ + D - 1) / D

/-- Lines 97-99: the number of `A` that a thread takes from the memory `m` for row `row` and term `k`; 0 outside the
matrix or the piece. -/
def x_term (E : Entry) (m : Memory) (by_ row k : ℕ) : E.value :=
  if row < C.rows ∧ k < C.k1 by_ then E.load m C.A (C.b by_ * C.a_batch + row * C.a_row + k * C.a_inner) else E.zero

/-- Lines 100-102: the number of `B` for term `k` and column `col`. -/
def y_term (E : Entry) (m : Memory) (by_ k col : ℕ) : E.value :=
  if col < C.cols ∧ k < C.k1 by_ then E.load m C.B (C.b by_ * C.b_batch + k * C.b_inner + col * C.b_col) else E.zero

/-- The entry `(b, m, k)` of `A`. -/
def xs (cplx : Bool) (before : Memory) (b m k : ℕ) : ComplexF :=
  entry cplx before C.A (b * C.a_batch + m * C.a_row + k * C.a_inner)

/-- The entry `(b, k, j)` of `B`. -/
def ys (cplx : Bool) (before : Memory) (b j k : ℕ) : ComplexF :=
  entry cplx before C.B (b * C.b_batch + k * C.b_inner + j * C.b_col)

/-- The terms of the piece `p`: `p L ≤ k < min((p+1) L, K)`. -/
def terms (p : ℕ) : Finset ℕ := Finset.Ico (p * C.piece_len) (min ((p + 1) * C.piece_len) C.inner)

/-- The address of the part `part` of the entry `(p, b, m, j)` of `Z`. -/
def place (cplx : Bool) (p b m j part : ℕ) : ℤ :=
  C.Z + width cplx * ((((p * C.batch + b) * C.rows + m) * C.cols + j : ℕ) : ℤ) + part

/-- No double of an entry of `A` or `B` lies among the `len` doubles from `Z` on. -/
def Avoid (cplx : Bool) (Z len : ℤ) : Prop :=
  (∀ b < C.batch, ∀ m < C.rows, ∀ k < C.inner, ∀ w < width cplx,
    ¬ InRange Z len (C.A + width cplx * (b * C.a_batch + m * C.a_row + k * C.a_inner) + w)) ∧
  (∀ b < C.batch, ∀ k < C.inner, ∀ j < C.cols, ∀ w < width cplx,
    ¬ InRange Z len (C.B + width cplx * (b * C.b_batch + k * C.b_inner + j * C.b_col) + w))

end ChainCall

/-- Line 70: the number of reads of one thread in one round. -/
def loads_each (D S : ℕ) : ℕ := D * (16 * S) / 256

/-- The shared arrays `sa`, `sb` of a block (lines 72-73: `D` rows of `16 S + 1` places; place `(q, i)` is number
`q (16 S + 1) + i`) and the sums `z` of its threads. -/
structure BlockState (E : Entry) (S : ℕ) where
  sa : Fin (E.D * (16 * S + 1)) → E.value
  sb : Fin (E.D * (16 * S + 1)) → E.value
  z : Fin 256 → Fin S → Fin S → E.value

/-- One round of the loop, lines 113-136. Thread `t` writes into the shared arrays at the places `e = t + 256 l` what it
has read before (its memory `found t`); the two barriers enclose these writes. Then each thread takes `D` steps, with
`x i` from place `u + 16 i` of `sa` and `y j` from place `v + 16 j` of `sb`, where `u = t / 16`, `v = t % 16`. -/
noncomputable def chain_round (M : ArithModel) (E : Entry) (S : ℕ) (C : ChainCall) (bx by_ : ℕ)
    (found : Fin 256 → Memory) (st : BlockState E S) (s : ℕ) : Prog (BlockState E S) := do
  let side := 16 * S
  let kb := C.k0 by_ + s * E.D
  let sa ← write_shared st.sa fun e : Fin (256 * loads_each E.D S) =>
    some (e.val % E.D * (side + 1) + e.val / E.D,
      C.x_term E (found ⟨e.val % 256, Nat.mod_lt _ (by norm_num)⟩) by_ (C.r0 S bx + e.val / E.D) (kb + e.val % E.D))
  let sb ← write_shared st.sb fun e : Fin (256 * loads_each E.D S) =>
    some (e.val / side * (side + 1) + e.val % side,
      C.y_term E (found ⟨e.val % 256, Nat.mod_lt _ (by norm_num)⟩) by_ (kb + e.val / side) (C.c0 S bx + e.val % side))
  let z ← Prog.each fun t : Fin 256 => (List.range E.D).foldlM (fun z q => do
      let x ← Prog.each fun i : Fin S => read_shared sa (q * (side + 1) + (t.val / 16 + 16 * i.val))
      let y ← Prog.each fun j : Fin S => read_shared sb (q * (side + 1) + (t.val % 16 + 16 * j.val))
      pure fun i j => E.accumulate M (z i j) (x i) (y j)) (st.z t)
  pure ⟨sa, sb, z⟩

/-- Lines 139-149: what thread `t` writes into `Z`. -/
def chain_store (E : Entry) (S : ℕ) (C : ChainCall) (bx by_ t : ℕ) (z : Fin S → Fin S → E.value) : Writes :=
  let first := (C.p by_ * C.batch + C.b by_) * C.rows
  (List.finRange S).flatMap fun i =>
    let m := C.r0 S bx + t / 16 + 16 * i.val
    if C.rows ≤ m then [] else (List.finRange S).flatMap fun j =>
      let n := C.c0 S bx + t % 16 + 16 * j.val
      if n < C.cols then E.store C.Z (((first + m) * C.cols + n : ℕ) : ℤ) (z i j) else []

/-- One block of `piece_chain` with 256 threads; thread `t` finds the numbers `found t` in memory. The shared memory has
no defined content at the start. Returns what each thread writes. -/
noncomputable def chain_block (M : ArithModel) (E : Entry) (S : ℕ) (C : ChainCall) (bx by_ : ℕ)
    (found : Fin 256 → Memory) : Prog (Fin 256 → Writes) := do
  let sa ← Prog.any fun _ : Fin (E.D * (16 * S + 1)) → E.value => True
  let sb ← Prog.any fun _ : Fin (E.D * (16 * S + 1)) → E.value => True
  let st ← (List.range (C.steps E.D by_)).foldlM (chain_round M E S C bx by_ found) ⟨sa, sb, fun _ _ _ => E.zero⟩
  pure fun t => chain_store E S C bx by_ t.val (st.z t)

/-- The start of a kernel with blocks `β` of threads `θ`, whose blocks may work with shared memory. `block b found` are the
writes of the threads of block `b` if thread `t` finds the numbers `found t`. As in `run`: at each address a thread finds
the old number or one that another thread wrote, and at the end an address holds one of the numbers written there, or the
old number if there is none. -/
def run_blocks {β θ : Type} (block : β → (θ → Memory) → Prog (θ → Writes)) (before : Memory) : Prog Memory :=
  Prog.any fun after => ∃ (found : β → θ → Memory) (writes : β → θ → Writes),
    (∀ b, writes b ∈ block b (found b)) ∧
    (∀ b t a, found b t a = before a ∨ ∃ b' t', (b', t') ≠ (b, t) ∧ (a, found b t a) ∈ writes b' t') ∧
    ∀ a, (∃ b t, (a, after a) ∈ writes b t) ∨ (after a = before a ∧ ∀ b t v, (a, v) ∉ writes b t)

/-- `piece_chain`, lines 60-150, started with a grid of `grid_x × grid_y` blocks of 256 threads. -/
noncomputable irreducible_def piece_chain (M : ArithModel) (E : Entry) (S : ℕ) (C : ChainCall) (grid_x grid_y : ℕ)
    (before : Memory) : Prog Memory :=
  run_blocks (fun g : Fin grid_x × Fin grid_y => chain_block M E S C g.1.val g.2.val) before

/-! ### A result exists -/

theorem exists_chain_round (M : ArithModel) (E : Entry) (S : ℕ) (C : ChainCall) (bx by_ : ℕ) (found : Fin 256 → Memory)
    (st : BlockState E S) (s : ℕ) : ∃ r, r ∈ chain_round M E S C bx by_ found st s := by
  have : Nonempty E.value := ⟨E.zero⟩
  unfold chain_round
  refine Prog.exists_bind (exists_write_shared _ _) fun _ _ => Prog.exists_bind (exists_write_shared _ _) fun _ _ =>
    Prog.exists_bind (Prog.exists_each fun t => exists_foldlM (fun z q => ?_) _ _) fun _ _ => Prog.exists_pure _
  exact Prog.exists_bind (Prog.exists_each fun _ => exists_read_shared _ _) fun _ _ =>
    Prog.exists_bind (Prog.exists_each fun _ => exists_read_shared _ _) fun _ _ => Prog.exists_pure _

theorem exists_chain_block (M : ArithModel) (E : Entry) (S : ℕ) (C : ChainCall) (bx by_ : ℕ)
    (found : Fin 256 → Memory) : ∃ w, w ∈ chain_block M E S C bx by_ found := by
  unfold chain_block
  exact Prog.exists_bind ⟨fun _ => E.zero, trivial⟩ fun _ _ => Prog.exists_bind ⟨fun _ => E.zero, trivial⟩ fun _ _ =>
    Prog.exists_bind (exists_foldlM (fun _ _ => exists_chain_round ..) _ _) fun _ _ => Prog.exists_pure _

theorem exists_run_blocks {β θ : Type} (block : β → (θ → Memory) → Prog (θ → Writes)) (before : Memory)
    (h : ∀ b, ∃ w, w ∈ block b fun _ => before) : ∃ after, after ∈ run_blocks block before := by
  classical
  choose w hw using h
  refine ⟨fun a => if h : ∃ v, ∃ b t, (a, v) ∈ w b t then h.choose else before a, fun _ _ => before, w, hw,
    fun _ _ _ => Or.inl rfl, fun a => ?_⟩
  dsimp only
  split_ifs with h
  · exact Or.inl h.choose_spec
  · exact Or.inr ⟨rfl, fun b t v hv => h ⟨v, b, t, hv⟩⟩

theorem exists_piece_chain (M : ArithModel) (E : Entry) (S : ℕ) (C : ChainCall) (grid_x grid_y : ℕ) (before : Memory) :
    ∃ after, after ∈ piece_chain M E S C grid_x grid_y before := by
  rw [piece_chain_def]
  exact exists_run_blocks _ _ fun _ => exists_chain_block ..

/-! ### What the chain of one entry is -/

/-- The factors `(a, b)` of the fused step number `j` (0 or 1) of the part `part` (0 real, 1 imaginary) for one term with
the numbers `x`, `y`, lines 29 and 46-49. A real number has one part with one step. -/
def factors (cplx : Bool) (part j : ℕ) (x y : ComplexF) : Float64Val × Float64Val :=
  if cplx then
    if part = 0 then (if j = 0 then (x.1, y.1) else (x.2.neg, y.2))
    else (if j = 0 then (x.1, y.2) else (x.2, y.1))
  else (x.1, y.1)

/-- The exact product of that step. The real part of `x y` is `term 0 0 + term 0 1`, the imaginary part
`term 1 0 + term 1 1`; for real numbers `x y` is `term 0 0`. -/
noncomputable def term (cplx : Bool) (part j : ℕ) (x y : ComplexF) : ℝ :=
  (factors cplx part j x y).1.val * (factors cplx part j x y).2.val

/-- What is true of a number `w` that stands for the part `part` of `∑_{k ∈ I} x k · y k`.
`finite`: if `w` is finite, so are all numbers of these terms, in both of their parts.
`sum`: if `w` is finite, it is the sum of the exact products of this part, each times a factor between `(1-u)^J` and
`(1+u)^J`, up to `e`.
`sign`: if none of these exact products is below 0, then `w` is `≥ 0`, or `+∞`, or not a number.
`one_real`: complex numbers of which each term has a real factor (an imaginary part that is 0): then `sum` holds with
`J'` and `e'`. -/
structure PartOf (cplx : Bool) (part : ℕ) (x y : ℕ → ComplexF) (I : Finset ℕ) (J J' : ℕ) (e e' : ℝ)
    (w : Float64Val) : Prop where
  finite : w.IsFin → ∀ k ∈ I, (x k).IsFin ∧ (y k).IsFin
  sum : w.IsFin →
    SumUpTo (I ×ˢ Finset.range (width cplx)) (fun kj => term cplx part kj.2 (x kj.1) (y kj.1)) J e w.val
  sign : (∀ k ∈ I, ∀ j < width cplx,
      ProductNonNeg (factors cplx part j (x k) (y k)).1 (factors cplx part j (x k) (y k)).2) → NonNegOrInf w
  one_real : cplx = true → (∀ k ∈ I, (x k).2.val = 0 ∨ (y k).2.val = 0) → w.IsFin →
    SumUpTo (I ×ˢ Finset.range (width cplx)) (fun kj => term cplx part kj.2 (x kj.1) (y kj.1)) J' e' w.val

lemma PartOf.mono {cplx : Bool} {part : ℕ} {x y : ℕ → ComplexF} {I : Finset ℕ} {J J' K K' : ℕ} {e e' f f' : ℝ}
    {w : Float64Val} (h : PartOf cplx part x y I J J' e e' w) (hJ : J ≤ K) (hJ' : J' ≤ K') (he : e ≤ f)
    (he' : e' ≤ f') : PartOf cplx part x y I K K' f f' w :=
  ⟨h.finite, fun hw => (h.sum hw).mono hJ he, h.sign, fun c one hw => (h.one_real c one hw).mono hJ' he'⟩

namespace ChainCall

variable (C : ChainCall)

/-- The factors that the chain of one part of the entry `(b, m, j)` of the piece `p` meets, in their order. Step number
`i = q · width + s` is step `s` of the term `k = p L + q`; after the end of the piece the two numbers are 0. -/
def piece_factors (cplx : Bool) (before : Memory) (p b m j part i : ℕ) : Float64Val × Float64Val :=
  let k := p * C.piece_len + i / width cplx
  if k < min (p * C.piece_len + C.piece_len) C.inner then
    factors cplx part (i % width cplx) (C.xs cplx before b m k) (C.ys cplx before b j k)
  else factors cplx part (i % width cplx) (float64Zero, float64Zero) (float64Zero, float64Zero)

/-- The number that the piece `p` gives for the part `part` of the entry `(b, m, j)`: the chain over the terms of the
piece, filled with zeros up to a whole number of rounds. -/
noncomputable def piece_value (M : ArithModel) (cplx : Bool) (before : Memory) (p b m j part : ℕ) : Float64Val :=
  let D := (entryType cplx).D
  let l := min (p * C.piece_len + C.piece_len) C.inner - p * C.piece_len
  fma_chain M (C.piece_factors cplx before p b m j part) ((l + D - 1) / D * D * width cplx)

/-- The thread `t` of the block `(bx, by_)` stores into the address `a`. (Where it stores does not depend on the
numbers.) -/
def Stores (E : Entry) (S : ℕ) (bx by_ t : ℕ) (a : ℤ) : Prop :=
  a ∈ (chain_store E S C bx by_ t fun _ _ => E.zero).map Prod.fst

/-- The number `z[i][j]` of a thread for row `m` and column `n` if it has taken all rounds with the numbers of `before`. -/
noncomputable def thread_value (M : ArithModel) (E : Entry) (before : Memory) (by_ m n : ℕ) : E.value :=
  (List.range (C.steps E.D by_ * E.D)).foldl
    (fun z q => E.accumulate M z (C.x_term E before by_ m (C.k0 by_ + q)) (C.y_term E before by_ (C.k0 by_ + q) n))
    E.zero

end ChainCall

/-! ### Contract of `piece_chain` -/

/-- A shared array after a step in which the threads `e` write `val e` to the place `place e`: a place that some of them
write, and all of those write the same number, holds that number. -/
lemma written_place {α : Type} {B P : ℕ} {old new : Fin P → α} {place : Fin B → ℕ} {val : Fin B → α}
    (h : new ∈ write_shared old fun e => some (place e, val e)) (inside : ∀ e, place e < P)
    (j : Fin P) (e0 : Fin B) (he0 : place e0 = j.val) (v : α) (same : ∀ e, place e = j.val → val e = v) :
    new j = v := by
  have inside' : ∀ τ j v, (fun e => some (place e, val e)) τ = some (j, v) → j < P := by
    intro τ j v e
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    exact e.1 ▸ inside τ
  rcases h inside' j with ⟨τ, hτ⟩ | ⟨none, -⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at hτ
    rw [← hτ.2]; exact same τ hτ.1
  · exact absurd (by dsimp only; rw [he0]) (none e0 (val e0))

/-- Numbers with two digits: `a n + b` with `b < n`. -/
lemma two_digits {a a' b b' n : ℕ} (h : a * n + b = a' * n + b') (hb : b < n) (hb' : b' < n) : a = a' ∧ b = b' := by
  have n0 : 0 < n := by omega
  have e : ∀ x y, y < n → (x * n + y) / n = x := fun x y hy => by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ n0, Nat.div_eq_of_lt hy, Nat.zero_add]
  have ha : a = a' := by rw [← e a b hb, h, e a' b' hb']
  subst ha
  exact ⟨rfl, by omega⟩

/-- One round: if every thread finds the old numbers of `A` and `B`, and the `256 · loads_each` reads are exactly the
`D · 16 S` places of the shared arrays, then each thread takes its `D` steps with the right numbers. -/
lemma chain_round_result (M : ArithModel) (E : Entry) (S : ℕ) (C : ChainCall) (bx by_ : ℕ)
    (found : Fin 256 → Memory) (before : Memory) (loads : 256 * loads_each E.D S = E.D * (16 * S))
    (same_x : ∀ t m k, C.x_term E (found t) by_ m k = C.x_term E before by_ m k)
    (same_y : ∀ t k n, C.y_term E (found t) by_ k n = C.y_term E before by_ k n)
    (st st' : BlockState E S) (s : ℕ) (result : st' ∈ chain_round M E S C bx by_ found st s) (t : Fin 256)
    (i j : Fin S) :
    st'.z t i j = (List.range E.D).foldl (fun z q => E.accumulate M z
      (C.x_term E before by_ (C.r0 S bx + t.val / 16 + 16 * i.val) (C.k0 by_ + s * E.D + q))
      (C.y_term E before by_ (C.k0 by_ + s * E.D + q) (C.c0 S bx + t.val % 16 + 16 * j.val))) (st.z t i j) := by
  unfold chain_round at result
  obtain ⟨sa, hsa, result⟩ := Prog.mem_bind.1 result
  obtain ⟨sb, hsb, result⟩ := Prog.mem_bind.1 result
  obtain ⟨z, hz, result⟩ := Prog.mem_bind.1 result
  rw [Prog.mem_pure] at result
  subst result
  -- the places of the shared arrays are in range
  have place_lt : ∀ q < E.D, ∀ a < 16 * S + 1, q * (16 * S + 1) + a < E.D * (16 * S + 1) := fun q hq a ha => by
    calc q * (16 * S + 1) + a < q * (16 * S + 1) + (16 * S + 1) := by omega
      _ = (q + 1) * (16 * S + 1) := by ring
      _ ≤ E.D * (16 * S + 1) := Nat.mul_le_mul_right _ hq
  have read_a : ∀ q < E.D, ∀ a < 16 * S, ∀ v, v ∈ read_shared sa (q * (16 * S + 1) + a) →
      v = C.x_term E before by_ (C.r0 S bx + a) (C.k0 by_ + s * E.D + q) := by
    intro q hq a ha v hv
    have lt := place_lt q hq a (by omega)
    rw [hv lt]
    have e0_lt : q + E.D * a < 256 * loads_each E.D S := by
      rw [loads]
      calc q + E.D * a < E.D + E.D * a := by omega
        _ = E.D * (a + 1) := by ring
        _ ≤ E.D * (16 * S) := Nat.mul_le_mul_left _ ha
    refine written_place hsa (fun e => ?_) ⟨_, lt⟩ ⟨q + E.D * a, e0_lt⟩ ?_ _ fun e he => ?_
    · have h : e.val < E.D * (16 * S) := loads ▸ e.isLt
      have D0 : 0 < E.D := by omega
      exact place_lt _ (Nat.mod_lt _ D0) _ (by have := Nat.div_lt_of_lt_mul h; omega)
    · have D0 : 0 < E.D := by omega
      have m1 : (q + E.D * a) % E.D = q := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq]
      have m2 : (q + E.D * a) / E.D = a := by rw [Nat.add_mul_div_left _ _ D0, Nat.div_eq_of_lt hq, Nat.zero_add]
      simp only [m1, m2]
    · have h : e.val < E.D * (16 * S) := loads ▸ e.isLt
      have h2 := Nat.div_lt_of_lt_mul h
      obtain ⟨m1, m2⟩ := two_digits he (by omega) (by omega)
      rw [same_x, m1, m2]
  have read_b : ∀ q < E.D, ∀ a < 16 * S, ∀ v, v ∈ read_shared sb (q * (16 * S + 1) + a) →
      v = C.y_term E before by_ (C.k0 by_ + s * E.D + q) (C.c0 S bx + a) := by
    intro q hq a ha v hv
    have lt := place_lt q hq a (by omega)
    rw [hv lt]
    have side0 : 0 < 16 * S := by omega
    have e0_lt : a + 16 * S * q < 256 * loads_each E.D S := by
      rw [loads, Nat.mul_comm E.D]
      calc a + 16 * S * q < 16 * S + 16 * S * q := by omega
        _ = 16 * S * (q + 1) := by ring
        _ ≤ 16 * S * E.D := Nat.mul_le_mul_left _ hq
    refine written_place hsb (fun e => ?_) ⟨_, lt⟩ ⟨a + 16 * S * q, e0_lt⟩ ?_ _ fun e he => ?_
    · have h : e.val < 16 * S * E.D := lt_of_lt_of_eq e.isLt (by rw [loads, Nat.mul_comm])
      exact place_lt _ (Nat.div_lt_of_lt_mul h) _ (by have := Nat.mod_lt e.val side0; omega)
    · have m1 : (a + 16 * S * q) % (16 * S) = a := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
      have m2 : (a + 16 * S * q) / (16 * S) = q := by
        rw [Nat.add_mul_div_left _ _ side0, Nat.div_eq_of_lt ha, Nat.zero_add]
      simp only [m1, m2]
    · have h2 := Nat.mod_lt e.val side0
      obtain ⟨m1, m2⟩ := two_digits he (by omega) (by omega)
      rw [same_y, m1, m2]
  have thread := Prog.foldlM_inv (fun l (zz : Fin S → Fin S → E.value) => zz = fun i j =>
      l.foldl (fun z q => E.accumulate M z
        (C.x_term E before by_ (C.r0 S bx + t.val / 16 + 16 * i.val) (C.k0 by_ + s * E.D + q))
        (C.y_term E before by_ (C.k0 by_ + s * E.D + q) (C.c0 S bx + t.val % 16 + 16 * j.val))) (st.z t i j))
    (List.range E.D) (st.z t) (z t) ?_ rfl (hz t)
  · exact congrFun (congrFun thread i) j
  intro l₁ q l₂ a b hl ha hb
  have hq : q < E.D := List.mem_range.1 (by rw [hl]; simp)
  obtain ⟨x, hx, hb⟩ := Prog.mem_bind.1 hb
  obtain ⟨y, hy, hb⟩ := Prog.mem_bind.1 hb
  rw [Prog.mem_pure] at hb
  subst hb
  have t16 : t.val / 16 < 16 := Nat.div_lt_of_lt_mul t.isLt
  have t16' : t.val % 16 < 16 := Nat.mod_lt _ (by norm_num)
  funext i' j'
  have hi := i'.isLt
  have hj := j'.isLt
  rw [read_a q hq (t.val / 16 + 16 * i'.val) (by omega) _ (hx i'),
    read_b q hq (t.val % 16 + 16 * j'.val) (by omega) _ (hy j'), ha]
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.add_assoc]

/-- What a block writes has the form of `chain_store`, whatever it found: the places do not depend on the numbers. -/
lemma chain_block_form (M : ArithModel) (E : Entry) (S : ℕ) (C : ChainCall) (bx by_ : ℕ)
    (found : Fin 256 → Memory) {w : Fin 256 → Writes} (result : w ∈ chain_block M E S C bx by_ found) :
    ∃ z : Fin 256 → Fin S → Fin S → E.value, w = fun t : Fin 256 => chain_store E S C bx by_ t.val (z t) := by
  unfold chain_block at result
  obtain ⟨sa, -, result⟩ := Prog.mem_bind.1 result
  obtain ⟨sb, -, result⟩ := Prog.mem_bind.1 result
  obtain ⟨st, -, result⟩ := Prog.mem_bind.1 result
  exact ⟨st.z, Prog.mem_pure.1 result⟩

/-- Page, `piece_chain`, "Why: which numbers meet". If every thread of a block finds the old numbers of `A` and `B`, then,
whatever the shared memory held before, each thread stores for its entries the chain over all rounds: `z[i][j]` belongs to
row `r0 + u + 16 i` and column `c0 + v + 16 j`. -/
theorem chain_block_result (M : ArithModel) {cplx : Bool} {S : ℕ} (form : S = 4 ∨ S = 8 ∧ cplx = false) (C : ChainCall)
    (bx by_ : ℕ) (found : Fin 256 → Memory) (before : Memory)
    (same_x : ∀ t m k, C.x_term (entryType cplx) (found t) by_ m k = C.x_term (entryType cplx) before by_ m k)
    (same_y : ∀ t k n, C.y_term (entryType cplx) (found t) by_ k n = C.y_term (entryType cplx) before by_ k n)
    {w : Fin 256 → Writes} (result : w ∈ chain_block M (entryType cplx) S C bx by_ found) :
    w = fun t : Fin 256 => chain_store (entryType cplx) S C bx by_ t.val fun i j =>
      C.thread_value M (entryType cplx) before by_ (C.r0 S bx + t.val / 16 + 16 * i.val)
        (C.c0 S bx + t.val % 16 + 16 * j.val) := by
  have loads : 256 * loads_each (entryType cplx).D S = (entryType cplx).D * (16 * S) := by
    rcases form with rfl | ⟨rfl, rfl⟩
    · cases cplx <;> rfl
    · rfl
  unfold chain_block at result
  obtain ⟨sa, -, result⟩ := Prog.mem_bind.1 result
  obtain ⟨sb, -, result⟩ := Prog.mem_bind.1 result
  obtain ⟨st, hst, result⟩ := Prog.mem_bind.1 result
  rw [Prog.mem_pure] at result
  subst result
  have inv := Prog.foldlM_inv (fun l (st : BlockState (entryType cplx) S) => ∀ (t : Fin 256) (i j : Fin S),
      st.z t i j = (List.range (l.length * (entryType cplx).D)).foldl (fun z q => (entryType cplx).accumulate M z
        (C.x_term (entryType cplx) before by_ (C.r0 S bx + t.val / 16 + 16 * i.val) (C.k0 by_ + q))
        (C.y_term (entryType cplx) before by_ (C.k0 by_ + q) (C.c0 S bx + t.val % 16 + 16 * j.val)))
        (entryType cplx).zero)
    (List.range (C.steps (entryType cplx).D by_)) _ st ?_ (fun _ _ _ => by simp) hst
  · funext t
    have : st.z t = fun i j => C.thread_value M (entryType cplx) before by_ (C.r0 S bx + t.val / 16 + 16 * i.val)
        (C.c0 S bx + t.val % 16 + 16 * j.val) := by
      funext i j
      rw [inv t i j, List.length_range]
      rfl
    rw [this]
  intro l₁ x l₂ a b hl ha hb t i j
  have hx : x = l₁.length := by
    have len := congrArg List.length hl
    simp only [List.length_range, List.length_append, List.length_cons] at len
    have h := congrArg (fun l => l[l₁.length]?) hl
    simp only [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero] at h
    rw [List.getElem?_range (by omega)] at h
    exact (Option.some.inj h).symm
  rw [chain_round_result M _ S C bx by_ found before loads same_x same_y a b x hb t i j, ha t i j]
  have len : (l₁ ++ [x]).length * (entryType cplx).D = l₁.length * (entryType cplx).D + (entryType cplx).D := by
    rw [List.length_append, List.length_singleton, Nat.succ_mul]
  rw [len, List.range_add, List.foldl_append, List.foldl_map, hx]
  simp only [Nat.add_assoc]

/-- The part `part` of the number of an entry: the number itself for a real entry. -/
noncomputable def partval : (cplx : Bool) → (entryType cplx).value → ℕ → Float64Val
  | false, v, _ => v
  | true, v, part => if part = 0 then (show ComplexF from v).1 else (show ComplexF from v).2

lemma mem_store (cplx : Bool) (Z idx : ℤ) (v : (entryType cplx).value) (y : ℤ × Float64Val) :
    y ∈ (entryType cplx).store Z idx v ↔ ∃ part < width cplx, y = (Z + width cplx * idx + part, partval cplx v part) := by
  cases cplx
  · change y ∈ [(Z + idx, (show Float64Val from v))] ↔ _
    rw [List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨0, by simp [width], by simp [width, partval]⟩
    · rintro ⟨part, h, rfl⟩
      have : part = 0 := by simpa [width] using h
      subst this
      simp [width, partval]
  · change y ∈ [(Z + 2 * idx, (show ComplexF from v).1), (Z + (2 * idx + 1), (show ComplexF from v).2)] ↔ _
    rw [List.mem_cons, List.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, by simp [width], by simp [width, partval]⟩
      · exact ⟨1, by simp [width], by simp [width, partval, add_assoc]⟩
    · rintro ⟨part, h, rfl⟩
      have : part = 0 ∨ part = 1 := by simp [width] at h; omega
      rcases this with rfl | rfl
      · exact Or.inl (by simp [width, partval])
      · exact Or.inr (by simp [width, partval, add_assoc])

lemma mem_chain_store (E : Entry) (S : ℕ) (C : ChainCall) (bx by_ t : ℕ) (z : Fin S → Fin S → E.value)
    (y : ℤ × Float64Val) :
    y ∈ chain_store E S C bx by_ t z ↔ ∃ i j : Fin S, C.r0 S bx + t / 16 + 16 * i.val < C.rows ∧
      C.c0 S bx + t % 16 + 16 * j.val < C.cols ∧
      y ∈ E.store C.Z ((((C.p by_ * C.batch + C.b by_) * C.rows + (C.r0 S bx + t / 16 + 16 * i.val)) * C.cols +
        (C.c0 S bx + t % 16 + 16 * j.val) : ℕ) : ℤ) (z i j) := by
  unfold chain_store
  simp only [List.mem_flatMap, List.mem_finRange, true_and]
  refine exists_congr fun i => ?_
  split_ifs with h
  · simp only [List.not_mem_nil, false_iff, not_exists]
    exact fun _ c => absurd c.1 (by omega)
  · simp only [List.mem_flatMap, List.mem_finRange, true_and]
    refine exists_congr fun j => ?_
    split_ifs with h'
    · exact ⟨fun hy => ⟨by omega, h', hy⟩, fun c => c.2.2⟩
    · simp only [List.not_mem_nil, false_iff]
      exact fun c => h' c.2.1

/-- A thread that has taken all rounds holds, in each part, the chain of its piece. -/
lemma thread_piece (M : ArithModel) (C : ChainCall) (cplx : Bool) (before : Memory) (by_ m n part : ℕ)
    (hm : m < C.rows) (hn : n < C.cols) (hpart : part < width cplx) :
    partval cplx (C.thread_value M (entryType cplx) before by_ m n) part =
      C.piece_value M cplx before (C.p by_) (C.b by_) m n part := by
  have steps : ∀ D, C.steps D by_ =
      (min (C.p by_ * C.piece_len + C.piece_len) C.inner - C.p by_ * C.piece_len + D - 1) / D := fun _ => rfl
  cases cplx
  · have : part = 0 := by simpa [width] using hpart
    subst this
    change (List.range (C.steps 16 by_ * 16)).foldl (fun z q => M.fma_rn
        (C.x_term RealEntry before by_ m (C.k0 by_ + q)) (C.y_term RealEntry before by_ (C.k0 by_ + q) n) z)
          float64Zero =
      (List.range ((min (C.p by_ * C.piece_len + C.piece_len) C.inner - C.p by_ * C.piece_len + 16 - 1) / 16 * 16 * 1)).foldl
        (fun w i => M.fma_rn (C.piece_factors false before (C.p by_) (C.b by_) m n 0 i).1
          (C.piece_factors false before (C.p by_) (C.b by_) m n 0 i).2 w) float64Zero
    rw [Nat.mul_one, ← steps]
    refine List.foldl_ext _ _ _ fun w q _ => ?_
    have w1 : width false = 1 := rfl
    unfold ChainCall.x_term ChainCall.y_term ChainCall.piece_factors ChainCall.k1 ChainCall.k0
    simp only [w1, Nat.div_one, Nat.mod_one]
    by_cases h : C.p by_ * C.piece_len + q < min (C.p by_ * C.piece_len + C.piece_len) C.inner
    · rw [if_pos ⟨hm, h⟩, if_pos ⟨hn, h⟩, if_pos h]; rfl
    · rw [if_neg (fun c => h c.2), if_neg (fun c => h c.2), if_neg h]; rfl
  · -- the two parts, step by step
    let X : ℕ → ComplexF := fun q => C.x_term ComplexEntry before by_ m (C.k0 by_ + q)
    let Y : ℕ → ComplexF := fun q => C.y_term ComplexEntry before by_ (C.k0 by_ + q) n
    let pair : Float64Val → ℕ → Float64Val := fun w q =>
      M.fma_rn (C.piece_factors true before (C.p by_) (C.b by_) m n part (q * 2 + 1)).1
        (C.piece_factors true before (C.p by_) (C.b by_) m n part (q * 2 + 1)).2
        (M.fma_rn (C.piece_factors true before (C.p by_) (C.b by_) m n part (q * 2)).1
          (C.piece_factors true before (C.p by_) (C.b by_) m n part (q * 2)).2 w)
    have pairs : ∀ N, fma_chain M (C.piece_factors true before (C.p by_) (C.b by_) m n part) (N * 2) =
        (List.range N).foldl pair float64Zero := by
      intro N
      induction N with
      | zero => rfl
      | succ N ih =>
        rw [Nat.succ_mul, fma_chain_succ, fma_chain_succ, ih, List.range_succ, List.foldl_append]
        rfl
    let acc : ComplexF → ℕ → ComplexF := fun z q => ComplexEntry.accumulate M z (X q) (Y q)
    have step : ∀ (w : ComplexF) (q : ℕ),
        (if part = 0 then (acc w q).1 else (acc w q).2) = pair (if part = 0 then w.1 else w.2) q := by
      intro w q
      have h1 : (q * 2 + 1) / 2 = q := by omega
      have h2 : (q * 2 + 1) % 2 = 1 := by omega
      have h3 : q * 2 / 2 = q := by omega
      have h4 : q * 2 % 2 = 0 := by omega
      have w2 : width true = 2 := rfl
      have p01 : part = 0 ∨ part = 1 := by simp [width] at hpart; omega
      simp only [pair, acc, ChainCall.piece_factors, w2, h1, h2, h3, h4, X, Y]
      unfold ChainCall.x_term ChainCall.y_term ChainCall.k1 ChainCall.k0
      by_cases h : C.p by_ * C.piece_len + q < min (C.p by_ * C.piece_len + C.piece_len) C.inner
      · simp only [if_pos (And.intro hm h), if_pos (And.intro hn h), if_pos h]
        rcases p01 with rfl | rfl <;> rfl
      · have c1 : ¬ (m < C.rows ∧ C.p by_ * C.piece_len + q <
            min (C.p by_ * C.piece_len + C.piece_len) C.inner) := fun c => h c.2
        have c2 : ¬ (n < C.cols ∧ C.p by_ * C.piece_len + q <
            min (C.p by_ * C.piece_len + C.piece_len) C.inner) := fun c => h c.2
        simp only [if_neg c1, if_neg c2, if_neg h]
        rcases p01 with rfl | rfl <;> rfl
    have all : ∀ (l : List ℕ) (w : ComplexF),
        (if part = 0 then (l.foldl acc w).1 else (l.foldl acc w).2) = l.foldl pair (if part = 0 then w.1 else w.2) := by
      intro l
      induction l with
      | nil => intro w; rfl
      | cons q l ih =>
        intro w
        rw [List.foldl_cons, List.foldl_cons, ih, step]
    change (if part = 0 then ((List.range (C.steps 8 by_ * 8)).foldl acc (float64Zero, float64Zero)).1
        else ((List.range (C.steps 8 by_ * 8)).foldl acc (float64Zero, float64Zero)).2) =
      fma_chain M (C.piece_factors true before (C.p by_) (C.b by_) m n part)
        ((min (C.p by_ * C.piece_len + C.piece_len) C.inner - C.p by_ * C.piece_len + 8 - 1) / 8 * 8 * 2)
    rw [pairs, ← steps, all]
    simp

/-- Page, `piece_chain`, "Concludes", first paragraph, with "Why": since `Z` shares no memory with `A` and `B`, every
thread reads the old numbers; each place `(p, b, m, j)` is stored by exactly one thread and receives the chain of its
piece; no other address changes, and no thread stores anywhere else. -/
theorem piece_chain_memory (M : ArithModel) {cplx : Bool} {S : ℕ} (C : ChainCall) {before after : Memory}
    (result : after ∈ piece_chain M (entryType cplx) S C (C.squares S) (C.batch * C.pieces) before)
    (form : S = 4 ∨ S = 8 ∧ cplx = false) (pieces_pos : 1 ≤ C.pieces)
    (room : C.Avoid cplx C.Z (width cplx * (C.pieces * C.batch * C.rows * C.cols))) :
    (∀ p < C.pieces, ∀ b < C.batch, ∀ m < C.rows, ∀ j < C.cols, ∀ part < width cplx,
      after (C.place cplx p b m j part) = C.piece_value M cplx before p b m j part) ∧
    (∀ p < C.pieces, ∀ b < C.batch, ∀ m < C.rows, ∀ j < C.cols, ∀ part < width cplx,
      ∃! τ : (Fin (C.squares S) × Fin (C.batch * C.pieces)) × Fin 256,
        C.Stores (entryType cplx) S τ.1.1.val τ.1.2.val τ.2.val (C.place cplx p b m j part)) ∧
    (∀ a, ¬ InRange C.Z (width cplx * (C.pieces * C.batch * C.rows * C.cols)) a → after a = before a) ∧
    ∀ (τ : (Fin (C.squares S) × Fin (C.batch * C.pieces)) × Fin 256) a,
      C.Stores (entryType cplx) S τ.1.1.val τ.1.2.val τ.2.val a →
        InRange C.Z (width cplx * (C.pieces * C.batch * C.rows * C.cols)) a := by
  rw [piece_chain_def] at result
  obtain ⟨found, writes, hw, hfound, hafter⟩ := result
  have S4 : 4 ≤ S := by rcases form with h | ⟨h, -⟩ <;> omega
  have side0 : 0 < 16 * S := by omega
  have width_pos : 0 < width cplx := by unfold width; split_ifs <;> omega
  -- the index of an entry of `Z`
  have idx_lt : ∀ p < C.pieces, ∀ b < C.batch, ∀ m < C.rows, ∀ j < C.cols,
      ((p * C.batch + b) * C.rows + m) * C.cols + j < C.pieces * C.batch * C.rows * C.cols := by
    intro p hp b hb m hm j hj
    have h1 : p * C.batch + b < C.pieces * C.batch := by
      calc p * C.batch + b < p * C.batch + C.batch := by omega
        _ = (p + 1) * C.batch := by ring
        _ ≤ C.pieces * C.batch := Nat.mul_le_mul_right _ hp
    have h2 : (p * C.batch + b) * C.rows + m < C.pieces * C.batch * C.rows := by
      calc (p * C.batch + b) * C.rows + m < (p * C.batch + b) * C.rows + C.rows := by omega
        _ = (p * C.batch + b + 1) * C.rows := by ring
        _ ≤ C.pieces * C.batch * C.rows := Nat.mul_le_mul_right _ h1
    calc ((p * C.batch + b) * C.rows + m) * C.cols + j < ((p * C.batch + b) * C.rows + m) * C.cols + C.cols := by omega
      _ = ((p * C.batch + b) * C.rows + m + 1) * C.cols := by ring
      _ ≤ C.pieces * C.batch * C.rows * C.cols := Nat.mul_le_mul_right _ h2
  have place_in : ∀ p < C.pieces, ∀ b < C.batch, ∀ m < C.rows, ∀ j < C.cols, ∀ part < width cplx,
      InRange C.Z (width cplx * (C.pieces * C.batch * C.rows * C.cols)) (C.place cplx p b m j part) := by
    intro p hp b hb m hm j hj part hpart
    have h := idx_lt p hp b hb m hm j hj
    have : width cplx * (((p * C.batch + b) * C.rows + m) * C.cols + j) + part <
        width cplx * (C.pieces * C.batch * C.rows * C.cols) := by
      calc width cplx * (((p * C.batch + b) * C.rows + m) * C.cols + j) + part
          < width cplx * ((((p * C.batch + b) * C.rows + m) * C.cols + j) + 1) := by rw [Nat.mul_add_one]; omega
        _ ≤ width cplx * (C.pieces * C.batch * C.rows * C.cols) := Nat.mul_le_mul_left _ h
    have cast : ((width cplx : ℕ) : ℤ) * ((((p * C.batch + b) * C.rows + m) * C.cols + j : ℕ) : ℤ) + part <
        ((width cplx : ℕ) : ℤ) * ((C.pieces : ℤ) * C.batch * C.rows * C.cols) := by exact_mod_cast this
    have pos : (0 : ℤ) ≤ ((width cplx : ℕ) : ℤ) * ((((p * C.batch + b) * C.rows + m) * C.cols + j : ℕ) : ℤ) + part := by
      positivity
    unfold InRange ChainCall.place
    constructor <;> omega
  -- what one thread writes, for any numbers
  have pb : ∀ by_ < C.batch * C.pieces, C.p by_ < C.pieces ∧ C.b by_ < C.batch := fun by_ h =>
    ⟨Nat.mod_lt _ pieces_pos, (Nat.div_lt_iff_lt_mul pieces_pos).2 h⟩
  have written : ∀ bx by_ (t : ℕ) (z : Fin S → Fin S → (entryType cplx).value) (y : ℤ × Float64Val),
      y ∈ chain_store (entryType cplx) S C bx by_ t z →
      ∃ i j : Fin S, ∃ part < width cplx, C.r0 S bx + t / 16 + 16 * i.val < C.rows ∧
        C.c0 S bx + t % 16 + 16 * j.val < C.cols ∧
        y = (C.place cplx (C.p by_) (C.b by_) (C.r0 S bx + t / 16 + 16 * i.val) (C.c0 S bx + t % 16 + 16 * j.val) part,
          partval cplx (z i j) part) := by
    intro bx by_ t z y hy
    obtain ⟨i, j, hm, hn, hy⟩ := (mem_chain_store ..).1 hy
    obtain ⟨part, hpart, e⟩ := (mem_store ..).1 hy
    exact ⟨i, j, part, hpart, hm, hn, e⟩
  -- every thread finds the old numbers of `A` and `B`
  have outside : ∀ (g : Fin (C.squares S) × Fin (C.batch * C.pieces)) (t : Fin 256) (a : ℤ),
      ¬ InRange C.Z (width cplx * (C.pieces * C.batch * C.rows * C.cols)) a → found g t a = before a := by
    intro g t a ha
    rcases hfound g t a with h | ⟨g', t', -, h⟩
    · exact h
    obtain ⟨z, e⟩ := chain_block_form _ _ _ _ _ _ _ (hw g')
    rw [e] at h
    obtain ⟨i, j, part, hpart, hm, hn, ey⟩ := written _ _ _ _ _ h
    refine absurd ?_ ha
    rw [(Prod.mk.inj ey).1]
    exact place_in _ (pb _ g'.2.isLt).1 _ (pb _ g'.2.isLt).2 _ hm _ hn _ hpart
  have blocks : ∀ g : Fin (C.squares S) × Fin (C.batch * C.pieces), writes g = fun t : Fin 256 =>
      chain_store (entryType cplx) S C g.1.val g.2.val t.val fun i j =>
        C.thread_value M (entryType cplx) before g.2.val (C.r0 S g.1.val + t.val / 16 + 16 * i.val)
          (C.c0 S g.1.val + t.val % 16 + 16 * j.val) := by
    intro g
    have bb := (pb _ g.2.isLt).2
    refine chain_block_result M form C _ _ (found g) before (fun t m k => ?_) (fun t k n => ?_) (hw g)
    · unfold ChainCall.x_term
      split_ifs with h
      swap; · rfl
      have kK : k < C.inner := lt_of_lt_of_le h.2 (min_le_right _ _)
      have avoid := fun w hw => outside g t _ (room.1 _ bb m h.1 k kK w hw)
      cases cplx
      · change found g t (C.A + _) = before (C.A + _)
        simpa [width] using avoid 0 (by simp [width])
      · have a0 := avoid 0 (by simp [width])
        have a1 := avoid 1 (by simp [width])
        simp only [width, if_true, Nat.cast_ofNat, Nat.cast_zero, add_zero, Nat.cast_one, add_assoc] at a0 a1
        change ((found g t (C.A + 2 * _), found g t (C.A + (2 * _ + 1))) : ComplexF) =
          (before (C.A + 2 * _), before (C.A + (2 * _ + 1)))
        simp only [add_assoc]
        exact Prod.ext a0 a1
    · unfold ChainCall.y_term
      split_ifs with h
      swap; · rfl
      have kK : k < C.inner := lt_of_lt_of_le h.2 (min_le_right _ _)
      have avoid := fun w hw => outside g t _ (room.2 _ bb k kK n h.1 w hw)
      cases cplx
      · change found g t (C.B + _) = before (C.B + _)
        simpa [width] using avoid 0 (by simp [width])
      · have a0 := avoid 0 (by simp [width])
        have a1 := avoid 1 (by simp [width])
        simp only [width, if_true, Nat.cast_ofNat, Nat.cast_zero, add_zero, Nat.cast_one, add_assoc] at a0 a1
        change ((found g t (C.B + 2 * _), found g t (C.B + (2 * _ + 1))) : ComplexF) =
          (before (C.B + 2 * _), before (C.B + (2 * _ + 1)))
        simp only [add_assoc]
        exact Prod.ext a0 a1
  -- the places are different for different entries
  have place_inj : ∀ p b m j part p' b' m' j' part', b < C.batch → m < C.rows → j < C.cols → part < width cplx →
      b' < C.batch → m' < C.rows → j' < C.cols → part' < width cplx →
      C.place cplx p b m j part = C.place cplx p' b' m' j' part' →
      p = p' ∧ b = b' ∧ m = m' ∧ j = j' ∧ part = part' := by
    intro p b m j part p' b' m' j' part' hb hm hj hpart hb' hm' hj' hpart' e
    have e' : (((p * C.batch + b) * C.rows + m) * C.cols + j) * width cplx + part =
        (((p' * C.batch + b') * C.rows + m') * C.cols + j') * width cplx + part' := by
      have : ((width cplx : ℕ) : ℤ) * ((((p * C.batch + b) * C.rows + m) * C.cols + j : ℕ) : ℤ) + part =
          ((width cplx : ℕ) : ℤ) * ((((p' * C.batch + b') * C.rows + m') * C.cols + j' : ℕ) : ℤ) + part' := by
        unfold ChainCall.place at e; omega
      rw [Nat.mul_comm, Nat.mul_comm _ (width cplx)]
      exact_mod_cast this
    obtain ⟨e1, rfl⟩ := two_digits e' hpart hpart'
    obtain ⟨e2, rfl⟩ := two_digits e1 hj hj'
    obtain ⟨e3, rfl⟩ := two_digits e2 hm hm'
    obtain ⟨rfl, rfl⟩ := two_digits e3 hb hb'
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  -- the thread that stores the entry `(p, b, m, j)`
  have owner : ∀ p < C.pieces, ∀ b < C.batch, ∀ m < C.rows, ∀ j < C.cols,
      ∃ (g : Fin (C.squares S) × Fin (C.batch * C.pieces)) (t : Fin 256) (i k : Fin S),
        C.p g.2.val = p ∧ C.b g.2.val = b ∧ C.r0 S g.1.val + t.val / 16 + 16 * i.val = m ∧
        C.c0 S g.1.val + t.val % 16 + 16 * k.val = j := by
    intro p hp b hb m hm j hj
    have cs : j / (16 * S) < C.col_squares S := by
      unfold ChainCall.col_squares
      refine lt_of_lt_of_le (Nat.lt_succ_self _) ?_
      rw [Nat.succ_eq_add_one, ← Nat.add_div_right _ side0]
      exact Nat.div_le_div_right (by omega)
    have cs0 : 0 < C.col_squares S := lt_of_le_of_lt (Nat.zero_le _) cs
    have rs : m / (16 * S) < (C.rows + 16 * S - 1) / (16 * S) := by
      refine lt_of_lt_of_le (Nat.lt_succ_self _) ?_
      rw [Nat.succ_eq_add_one, ← Nat.add_div_right _ side0]
      exact Nat.div_le_div_right (by omega)
    obtain ⟨bx, hbx⟩ : ∃ x, x = C.col_squares S * (m / (16 * S)) + j / (16 * S) := ⟨_, rfl⟩
    have bx_lt : bx < C.squares S := by
      rw [hbx]; unfold ChainCall.squares
      calc C.col_squares S * (m / (16 * S)) + j / (16 * S) < C.col_squares S * (m / (16 * S)) + C.col_squares S := by
            omega
        _ = (m / (16 * S) + 1) * C.col_squares S := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ rs
    have by_lt : b * C.pieces + p < C.batch * C.pieces := by
      calc b * C.pieces + p < b * C.pieces + C.pieces := by omega
        _ = (b + 1) * C.pieces := by ring
        _ ≤ C.batch * C.pieces := Nat.mul_le_mul_right _ hb
    have t_lt : 16 * (m % 16) + j % 16 < 256 := by omega
    have i_lt : m % (16 * S) / 16 < S := Nat.div_lt_of_lt_mul (Nat.mod_lt _ side0)
    have k_lt : j % (16 * S) / 16 < S := Nat.div_lt_of_lt_mul (Nat.mod_lt _ side0)
    refine ⟨(⟨bx, bx_lt⟩, ⟨b * C.pieces + p, by_lt⟩), ⟨_, t_lt⟩, ⟨_, i_lt⟩, ⟨_, k_lt⟩, ?_, ?_, ?_, ?_⟩
    · show (b * C.pieces + p) % C.pieces = p
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hp]
    · show (b * C.pieces + p) / C.pieces = b
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ pieces_pos, Nat.div_eq_of_lt hp, Nat.zero_add]
    · show bx / C.col_squares S * (16 * S) + (16 * (m % 16) + j % 16) / 16 + 16 * (m % (16 * S) / 16) = m
      have e1 : bx / C.col_squares S = m / (16 * S) := by
        rw [hbx, Nat.mul_add_div cs0, Nat.div_eq_of_lt cs, Nat.add_zero]
      have e2 : (16 * (m % 16) + j % 16) / 16 = m % (16 * S) % 16 := by
        rw [Nat.mod_mod_of_dvd _ (Dvd.intro S rfl)]; omega
      rw [e1, e2, Nat.add_assoc, Nat.mod_add_div, Nat.div_add_mod']
    · show bx % C.col_squares S * (16 * S) + (16 * (m % 16) + j % 16) % 16 + 16 * (j % (16 * S) / 16) = j
      have e1 : bx % C.col_squares S = j / (16 * S) := by rw [hbx, Nat.mul_add_mod, Nat.mod_eq_of_lt cs]
      have e2 : (16 * (m % 16) + j % 16) % 16 = j % (16 * S) % 16 := by
        rw [Nat.mod_mod_of_dvd _ (Dvd.intro S rfl)]; omega
      rw [e1, e2, Nat.add_assoc, Nat.mod_add_div, Nat.div_add_mod']
  -- the thread stores it
  have stores : ∀ (bx by_ t : ℕ) (i k : Fin S) (z : Fin S → Fin S → (entryType cplx).value) (part : ℕ),
      part < width cplx → C.r0 S bx + t / 16 + 16 * i.val < C.rows → C.c0 S bx + t % 16 + 16 * k.val < C.cols →
      (C.place cplx (C.p by_) (C.b by_) (C.r0 S bx + t / 16 + 16 * i.val) (C.c0 S bx + t % 16 + 16 * k.val) part,
        partval cplx (z i k) part) ∈ chain_store (entryType cplx) S C bx by_ t z := by
    intro bx by_ t i k z part hpart hm hn
    exact (mem_chain_store ..).2 ⟨i, k, hm, hn, (mem_store ..).2 ⟨part, hpart, rfl⟩⟩
  refine ⟨fun p hp b hb m hm j hj part hpart => ?_, fun p hp b hb m hm j hj part hpart => ?_, fun a ha => ?_,
    fun τ a h => ?_⟩
  · obtain ⟨g, t, i, k, gp, gb, gm, gj⟩ := owner p hp b hb m hm j hj
    have mine : (C.place cplx p b m j part, partval cplx (C.thread_value M (entryType cplx) before g.2.val m j) part) ∈
        writes g t := by
      rw [blocks g]
      have h := stores g.1.val g.2.val t.val i k (fun i k => C.thread_value M (entryType cplx) before g.2.val
        (C.r0 S g.1.val + t.val / 16 + 16 * i.val) (C.c0 S g.1.val + t.val % 16 + 16 * k.val)) part hpart
        (gm ▸ hm) (gj ▸ hj)
      rwa [gp, gb, gm, gj] at h
    rcases hafter (C.place cplx p b m j part) with ⟨g', t', h⟩ | ⟨-, h⟩
    swap
    · exact absurd mine (h g t _)
    rw [blocks g'] at h
    obtain ⟨i', k', part', hpart', hm', hn', ey⟩ := written _ _ _ _ _ h
    obtain ⟨e1, e2⟩ := Prod.mk.inj ey
    obtain ⟨hp', hb'⟩ := pb _ g'.2.isLt
    obtain ⟨ep, eb, em, ej, ept⟩ := place_inj _ _ _ _ _ _ _ _ _ _ hb hm hj hpart hb' hm' hn' hpart' e1
    rw [e2, thread_piece M C cplx before _ _ _ _ hm' hn' hpart', ← ep, ← eb, ← em, ← ej, ← ept]
  · obtain ⟨g, t, i, k, gp, gb, gm, gj⟩ := owner p hp b hb m hm j hj
    have it : C.Stores (entryType cplx) S g.1.val g.2.val t.val (C.place cplx p b m j part) := by
      have h := stores g.1.val g.2.val t.val i k (fun _ _ => (entryType cplx).zero) part hpart (gm ▸ hm) (gj ▸ hj)
      rw [gp, gb, gm, gj] at h
      exact List.mem_map.2 ⟨_, h, rfl⟩
    have only : ∀ τ : (Fin (C.squares S) × Fin (C.batch * C.pieces)) × Fin 256,
        C.Stores (entryType cplx) S τ.1.1.val τ.1.2.val τ.2.val (C.place cplx p b m j part) →
        τ.1.2.val = b * C.pieces + p ∧ τ.1.1.val / C.col_squares S = m / (16 * S) ∧
          τ.1.1.val % C.col_squares S = j / (16 * S) ∧ τ.2.val / 16 = m % 16 ∧ τ.2.val % 16 = j % 16 := by
      intro τ h
      obtain ⟨y, hy, e⟩ := List.mem_map.1 h
      obtain ⟨i', k', part', hpart', hm', hn', ey⟩ := written _ _ _ _ _ hy
      rw [ey] at e
      obtain ⟨hp', hb'⟩ := pb _ τ.1.2.isLt
      obtain ⟨ep, eb, em, ej, -⟩ := place_inj _ _ _ _ _ _ _ _ _ _ hb' hm' hn' hpart' hb hm hj hpart e
      have t16 : τ.2.val / 16 < 16 := Nat.div_lt_of_lt_mul τ.2.isLt
      have t16' : τ.2.val % 16 < 16 := Nat.mod_lt _ (by norm_num)
      have hi := i'.isLt
      have hk := k'.isLt
      have digit : ∀ q low a, a = q * (16 * S) + low → low < 16 * S → q = a / (16 * S) ∧ low = a % (16 * S) := by
        intro q low a h hl
        have h' : q * (16 * S) + low = a / (16 * S) * (16 * S) + a % (16 * S) := by rw [Nat.div_add_mod', h]
        exact two_digits h' hl (Nat.mod_lt _ side0)
      obtain ⟨m1, m2⟩ := digit (τ.1.1.val / C.col_squares S) (τ.2.val / 16 + 16 * i'.val) m
        (by rw [← em]; unfold ChainCall.r0; omega) (by omega)
      obtain ⟨j1, j2⟩ := digit (τ.1.1.val % C.col_squares S) (τ.2.val % 16 + 16 * k'.val) j
        (by rw [← ej]; unfold ChainCall.c0; omega) (by omega)
      refine ⟨?_, m1, j1, ?_, ?_⟩
      · have := Nat.div_add_mod' τ.1.2.val C.pieces
        unfold ChainCall.p at ep
        unfold ChainCall.b at eb
        rw [ep, eb] at this
        exact this.symm
      · have h := congrArg (· % 16) m2
        simp only [Nat.mod_mod_of_dvd _ (Dvd.intro S rfl)] at h
        omega
      · have h := congrArg (· % 16) j2
        simp only [Nat.mod_mod_of_dvd _ (Dvd.intro S rfl)] at h
        omega
    refine ⟨(g, t), it, fun τ h => ?_⟩
    obtain ⟨a1, a2, a3, a4, a5⟩ := only τ h
    obtain ⟨c1, c2, c3, c4, c5⟩ := only (g, t) it
    refine Prod.ext (Prod.ext (Fin.ext ?_) (Fin.ext (a1.trans c1.symm))) (Fin.ext ?_)
    · have h1 := Nat.div_add_mod τ.1.1.val (C.col_squares S)
      have h2 := Nat.div_add_mod g.1.val (C.col_squares S)
      dsimp only at c2 c3
      rw [a2, a3] at h1
      rw [c2, c3] at h2
      dsimp only
      omega
    · dsimp only at c4 c5 ⊢
      omega
  · rcases hafter a with ⟨g, t, h⟩ | ⟨h, -⟩
    swap
    · exact h
    rw [blocks g] at h
    obtain ⟨i, k, part, hpart, hm, hn, ey⟩ := written _ _ _ _ _ h
    refine absurd ?_ ha
    rw [(Prod.mk.inj ey).1]
    exact place_in _ (pb _ g.2.isLt).1 _ (pb _ g.2.isLt).2 _ hm _ hn _ hpart
  · obtain ⟨y, hy, e⟩ := List.mem_map.1 h
    obtain ⟨i, k, part, hpart, hm, hn, ey⟩ := written _ _ _ _ _ hy
    rw [ey] at e
    exact e ▸ place_in _ (pb _ τ.1.2.isLt).1 _ (pb _ τ.1.2.isLt).2 _ hm _ hn _ hpart

/-- Page, `piece_chain`, "Why: rounding". The chain of one piece, with its padding of zeros, has the properties 1 to 4 of
the page. `l` is the number of terms of the piece, `d = width` the number of products of one part for one term. -/
theorem piece_value_partOf (M : ArithModel) (C : ChainCall) (cplx : Bool) (before : Memory) (p b m j part : ℕ)
    (part_lt : part < width cplx) (short : 2 * (C.piece_len : ℝ) * u ≤ 1 / 4) :
    PartOf cplx part (C.xs cplx before b m) (C.ys cplx before b j) (C.terms p)
      (width cplx * (C.terms p).card) (C.terms p).card
      (width cplx * (C.terms p).card * etaMin) ((C.terms p).card * etaMin)
      (C.piece_value M cplx before p b m j part) := by
  have L50 : C.piece_len ≤ 2 ^ 50 := by
    have h := short
    unfold u at h
    norm_num at h
    have : (C.piece_len : ℝ) ≤ 1125899906842624 := by linarith
    have : C.piece_len ≤ 1125899906842624 := by exact_mod_cast this
    exact this.trans (by norm_num)
  obtain ⟨k0, hk0⟩ : ∃ k, k = p * C.piece_len := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = min (p * C.piece_len + C.piece_len) C.inner - p * C.piece_len := ⟨_, rfl⟩
  have lL : l ≤ C.piece_len := by omega
  have terms_eq : C.terms p = Finset.Ico k0 (k0 + l) := by
    unfold ChainCall.terms
    have e : (p + 1) * C.piece_len = p * C.piece_len + C.piece_len := by ring
    rw [e]; ext k; simp only [Finset.mem_Ico]; omega
  have card : (C.terms p).card = l := by rw [terms_eq, Nat.card_Ico]; omega
  have dpos : 0 < width cplx := by unfold width; split_ifs <;> omega
  have d2 : width cplx ≤ 2 := by unfold width; split_ifs <;> omega
  have Dpos : 0 < (entryType cplx).D := by unfold entryType; cases cplx <;> simp [ComplexEntry, RealEntry]
  obtain ⟨n, hn⟩ : ∃ n, n = (l + (entryType cplx).D - 1) / (entryType cplx).D * (entryType cplx).D := ⟨_, rfl⟩
  have ln : l ≤ n := by
    have h1 := Nat.div_add_mod (l + (entryType cplx).D - 1) (entryType cplx).D
    have h2 := Nat.mod_lt (l + (entryType cplx).D - 1) Dpos
    rw [Nat.mul_comm] at h1
    omega
  obtain ⟨f, hf⟩ : ∃ f, f = C.piece_factors cplx before p b m j part := ⟨_, rfl⟩
  have value : C.piece_value M cplx before p b m j part = fma_chain M f (n * width cplx) := by
    rw [hn, hl, hf]; rfl
  rw [value, card]
  have f_eq : ∀ q s, s < width cplx → f (q * width cplx + s) =
      if q < l then factors cplx part s (C.xs cplx before b m (k0 + q)) (C.ys cplx before b j (k0 + q))
      else factors cplx part s (float64Zero, float64Zero) (float64Zero, float64Zero) := by
    intro q s hs
    have h1 : (q * width cplx + s) / width cplx = q := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ dpos, Nat.div_eq_of_lt hs, Nat.zero_add]
    have h2 : (q * width cplx + s) % width cplx = s := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
    have h3 : p * C.piece_len + q < min (p * C.piece_len + C.piece_len) C.inner ↔ q < l := by omega
    rw [hf]
    unfold ChainCall.piece_factors
    simp only [h1, h2, h3, hk0]
  have zero_term : ∀ s, (factors cplx part s (float64Zero, float64Zero) (float64Zero, float64Zero)).1.val *
      (factors cplx part s (float64Zero, float64Zero) (float64Zero, float64Zero)).2.val = 0 := by
    intro s
    unfold factors
    split_ifs <;> simp [val_neg, val_float64Zero]
  have idx : ∀ q < n, ∀ s < width cplx, q * width cplx + s < n * width cplx := fun q hq s hs => by
    calc q * width cplx + s < q * width cplx + width cplx := by omega
      _ = (q + 1) * width cplx := by ring
      _ ≤ n * width cplx := Nat.mul_le_mul_right _ hq
  have split_i : ∀ i, i = i / width cplx * width cplx + i % width cplx := fun i => (Nat.div_add_mod' i _).symm
  have rounds : roundingSteps f (n * width cplx) ≤ width cplx * l := by
    refine (Finset.card_le_card (t := Finset.range (l * width cplx)) fun i hi => ?_).trans
      (by rw [Finset.card_range, Nat.mul_comm])
    obtain ⟨-, ne⟩ := Finset.mem_filter.1 hi
    refine Finset.mem_range.2 ((Nat.div_lt_iff_lt_mul dpos).1 ?_)
    by_contra ge
    refine ne ?_
    rw [split_i i, f_eq _ _ (Nat.mod_lt _ dpos), if_neg ge]
    exact zero_term _
  have pow2 : ∀ J, J ≤ width cplx * l → (1 + u) ^ J ≤ 2 := by
    intro J hJ
    refine one_add_u_pow_le_two (hJ.trans ?_)
    calc width cplx * l ≤ 2 * 2 ^ 50 := Nat.mul_le_mul d2 (lL.trans L50)
      _ ≤ 2 ^ 52 := by norm_num
  have spec := fma_chain_spec M f (n * width cplx) (width cplx * l) rounds (pow2 _ le_rfl)
  have sum_of : ∀ J e w, SumUpTo (Finset.range (n * width cplx)) (fun i => (f i).1.val * (f i).2.val) J e w →
      SumUpTo (C.terms p ×ˢ Finset.range (width cplx))
        (fun kj => term cplx part kj.2 (C.xs cplx before b m kj.1) (C.ys cplx before b j kj.1)) J e w := by
    intro J e w h
    rw [terms_eq]
    refine SumUpTo.by_blocks h ln (fun q hq s hs => ?_) (fun q hq s hs => ?_)
    · simp only [f_eq q s hs, if_pos hq, term]
    · simp only [f_eq q s hs, if_neg (not_lt.2 hq)]; exact zero_term s
  refine ⟨fun h k hk => ?_, fun h => ?_, fun nonneg => ?_, fun hc one h => ?_⟩
  · rw [terms_eq, Finset.mem_Ico] at hk
    obtain ⟨q, rfl⟩ : ∃ q, k = k0 + q := ⟨k - k0, by omega⟩
    have ql : q < l := by omega
    have fin : ∀ s < width cplx,
        (factors cplx part s (C.xs cplx before b m (k0 + q)) (C.ys cplx before b j (k0 + q))).1.IsFin ∧
        (factors cplx part s (C.xs cplx before b m (k0 + q)) (C.ys cplx before b j (k0 + q))).2.IsFin := by
      intro s hs
      have := spec.1 h (q * width cplx + s) (idx q (lt_of_lt_of_le ql ln) s hs)
      rwa [f_eq q s hs, if_pos ql] at this
    cases cplx with
    | false =>
      have h0 := fin 0 dpos
      simp only [factors, Bool.false_eq_true, if_false] at h0
      exact ⟨⟨h0.1, isFin_float64Zero⟩, ⟨h0.2, isFin_float64Zero⟩⟩
    | true =>
      have h0 := fin 0 (by simp [width])
      have h1 := fin 1 (by simp [width])
      have : part = 0 ∨ part = 1 := by simp [width] at part_lt; omega
      rcases this with rfl | rfl
      · simp only [factors, if_true, one_ne_zero, if_false, isFin_neg_iff] at h0 h1
        exact ⟨⟨h0.1, h1.1⟩, ⟨h0.2, h1.2⟩⟩
      · simp only [factors, if_true, one_ne_zero, if_false] at h0 h1
        exact ⟨⟨h0.1, h1.1⟩, ⟨h1.2, h0.2⟩⟩
  · have := sum_of _ _ _ (spec.2.1 h)
    rwa [Nat.cast_mul] at this
  · refine spec.2.2 fun i _ => ?_
    rw [split_i i, f_eq _ _ (Nat.mod_lt _ dpos)]
    split_ifs with hq
    · refine nonneg _ ?_ _ (Nat.mod_lt _ dpos)
      rw [terms_eq, Finset.mem_Ico]
      exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hq _⟩
    · have z : ProductNonNeg float64Zero float64Zero := by
        show (0 : ℝ) ≤ 0 * 0
        simp
      have z' : ProductNonNeg float64Zero.neg float64Zero := by
        show (0 : ℝ) ≤ -0 * 0
        simp
      unfold factors
      split_ifs <;> first | exact z | exact z'
  · have w2 : width cplx = 2 := by rw [hc]; rfl
    have one_zero : ∀ q < l, (f (q * 2 + 0)).1.val * (f (q * 2 + 0)).2.val = 0 ∨
        (f (q * 2 + 1)).1.val * (f (q * 2 + 1)).2.val = 0 := by
      intro q hq
      have mem : k0 + q ∈ C.terms p := by rw [terms_eq, Finset.mem_Ico]; omega
      have e0 := f_eq q 0 (by omega)
      have e1 := f_eq q 1 (by omega)
      rw [w2, if_pos hq] at e0 e1
      rw [e0, e1]
      have : part = 0 ∨ part = 1 := by omega
      rcases this with rfl | rfl <;> rcases one _ mem with h0 | h0 <;> rw [hc] at h0 ⊢ <;>
        simp [factors, val_neg, h0]
    have rounds' : roundingSteps f (n * width cplx) ≤ l := by
      let s1 : ℕ → ℕ := fun q => if (f (q * 2 + 0)).1.val * (f (q * 2 + 0)).2.val ≠ 0 then 0 else 1
      refine (Finset.card_le_card (t := (Finset.range l).image fun q => q * 2 + s1 q) fun i hi => ?_).trans
        (Finset.card_image_le.trans (by rw [Finset.card_range]))
      obtain ⟨-, ne⟩ := Finset.mem_filter.1 hi
      have hq : i / 2 < l := by
        by_contra ge
        refine ne ?_
        have e := f_eq (i / 2) (i % 2) (by omega)
        rw [w2, Nat.div_add_mod', if_neg ge] at e
        rw [e]; exact zero_term _
      refine Finset.mem_image.2 ⟨i / 2, Finset.mem_range.2 hq, ?_⟩
      have split2 := Nat.div_add_mod' i 2
      rcases Nat.mod_two_eq_zero_or_one i with h2 | h2
      · have e : i / 2 * 2 + 0 = i := by omega
        have : s1 (i / 2) = 0 := by simp only [s1, e]; exact if_pos ne
        omega
      · have e : i / 2 * 2 + 1 = i := by omega
        have : s1 (i / 2) = 1 := by
          refine if_neg fun h0 => ?_
          rcases one_zero _ hq with z | z
          · exact h0 z
          · rw [e] at z; exact ne z
        omega
    have small : (1 + u) ^ l ≤ 2 := pow2 _ (Nat.le_mul_of_pos_left l dpos)
    exact sum_of _ _ _ ((fma_chain_spec M f (n * width cplx) l rounds' small).2.1 h)

/-- **`piece_chain`.** `S` is 4, or 8 for real numbers, and the grid is that of `launch_pieces`. `P, L ≥ 1`. `Z` has room
for `P · n · M · N` entries and shares no memory with `A` and `B`. `2 L u ≤ 1/4`. Nothing is assumed about the numbers in
`A` and `B`. Then, whatever the order of the threads:
1. for all `p < P`, `b < n`, `m < M`, `j < N` and each part, the place `((p n + b) M + m) N + j` of `Z` holds a number with
the properties of `PartOf` for the terms `I = {k : p L ≤ k < min((p+1) L, K)}`: with `l = |I|` and `d` = 1 (real) or
2 (complex), the exponents are `d l` and the loss `d l etaMin`; if each term has a real factor, `l` and `l etaMin`;
2. exactly one thread stores each of these places;
3. no other address is changed, and no thread stores outside the `P · n · M · N` entries of `Z`;
4. if the piece has no term (`l = 0`), the number at each of its places is 0. -/
theorem piece_chain.contract (M : ArithModel) {cplx : Bool} {S : ℕ} (C : ChainCall) {before after : Memory}
    (result : after ∈ piece_chain M (entryType cplx) S C (C.squares S) (C.batch * C.pieces) before)
    (form : S = 4 ∨ S = 8 ∧ cplx = false) (sizes : 1 ≤ C.pieces ∧ 1 ≤ C.piece_len)
    (room : C.Avoid cplx C.Z (width cplx * (C.pieces * C.batch * C.rows * C.cols)))
    (short : 2 * (C.piece_len : ℝ) * u ≤ 1 / 4) :
    (∀ p < C.pieces, ∀ b < C.batch, ∀ m < C.rows, ∀ j < C.cols, ∀ part < width cplx,
      PartOf cplx part (C.xs cplx before b m) (C.ys cplx before b j) (C.terms p)
        (width cplx * (C.terms p).card) (C.terms p).card
        (width cplx * (C.terms p).card * etaMin) ((C.terms p).card * etaMin)
        (after (C.place cplx p b m j part))) ∧
    (∀ p < C.pieces, ∀ b < C.batch, ∀ m < C.rows, ∀ j < C.cols, ∀ part < width cplx,
      ∃! τ : (Fin (C.squares S) × Fin (C.batch * C.pieces)) × Fin 256,
        C.Stores (entryType cplx) S τ.1.1.val τ.1.2.val τ.2.val (C.place cplx p b m j part)) ∧
    (∀ a, ¬ InRange C.Z (width cplx * (C.pieces * C.batch * C.rows * C.cols)) a → after a = before a) ∧
    (∀ (τ : (Fin (C.squares S) × Fin (C.batch * C.pieces)) × Fin 256) a,
      C.Stores (entryType cplx) S τ.1.1.val τ.1.2.val τ.2.val a →
        InRange C.Z (width cplx * (C.pieces * C.batch * C.rows * C.cols)) a) ∧
    ∀ p < C.pieces, ∀ b < C.batch, ∀ m < C.rows, ∀ j < C.cols, ∀ part < width cplx,
      C.terms p = ∅ → after (C.place cplx p b m j part) = float64Zero := by
  obtain ⟨values, writer, rest, inside⟩ := piece_chain_memory M C result form sizes.1 room
  refine ⟨fun p hp b hb m hm j hj part hpart => ?_, writer, rest, inside,
    fun p hp b hb m hm j hj part hpart empty => ?_⟩
  · rw [values p hp b hb m hm j hj part hpart]
    exact piece_value_partOf M C cplx before p b m j part hpart short
  · rw [values p hp b hb m hm j hj part hpart]
    have none : min (p * C.piece_len + C.piece_len) C.inner - p * C.piece_len = 0 := by
      have e : (p + 1) * C.piece_len = p * C.piece_len + C.piece_len := by ring
      unfold ChainCall.terms at empty
      rw [Finset.Ico_eq_empty_iff, e] at empty
      omega
    have D_pos : 0 < (entryType cplx).D := by cases cplx <;> simp [entryType, ComplexEntry, RealEntry]
    have steps : (0 + (entryType cplx).D - 1) / (entryType cplx).D = 0 := Nat.div_eq_of_lt (by omega)
    unfold ChainCall.piece_value
    dsimp only
    rw [none, steps, Nat.zero_mul, Nat.zero_mul]
    rfl

/-! ## `sum_of_pieces` -/

/-- The number that `sum_of_pieces` forms for place `i` from the memory `found`, lines 158-159: `s = w_0`, then
`s ← RN(s + w_p)` for `p = 1, …, pieces - 1`, with `w_p` the double at `p · len + i` of the array at `P`. -/
noncomputable def sum_value (M : ArithModel) (found : Memory) (P : ℤ) (len pieces i : ℕ) : Float64Val :=
  add_chain M (fun p => found (P + ((p * len + i : ℕ) : ℤ))) pieces

/-- One thread of `sum_of_pieces`, lines 156-161: thread number `t = 256 blockIdx.x + threadIdx.x` takes the places
`t, t + g, t + 2 g, …` below `len`, where `g = 256 · gridDim.x`. -/
noncomputable def sum_thread (M : ArithModel) (P out : ℤ) (len pieces blocks t : ℕ) (found : Memory) : Writes :=
  let g := blocks * 256
  (List.range ((len - t + g - 1) / g)).map fun n =>
    (out + ((t + n * g : ℕ) : ℤ), sum_value M found P len pieces (t + n * g))

/-- `sum_of_pieces`, lines 153-162, started with `blocks` blocks of 256 threads. -/
noncomputable irreducible_def sum_of_pieces (M : ArithModel) (P out : ℤ) (len pieces blocks : ℕ) (before : Memory) :
    Prog Memory :=
  run (fun t : Fin blocks × Fin 256 => sum_thread M P out len pieces blocks (t.1.val * 256 + t.2.val)) before

theorem exists_sum_of_pieces (M : ArithModel) (P out : ℤ) (len pieces blocks : ℕ) (before : Memory) :
    ∃ after, after ∈ sum_of_pieces M P out len pieces blocks before := by
  rw [sum_of_pieces_def]; exact exists_run _ _

private lemma mem_sum_thread {M : ArithModel} {P out : ℤ} {len pieces blocks t : ℕ} {found : Memory}
    (hb : 1 ≤ blocks) (ht : t < blocks * 256) {y : ℤ × Float64Val} :
    y ∈ sum_thread M P out len pieces blocks t found ↔
      ∃ i < len, i % (blocks * 256) = t ∧ y = (out + (i : ℤ), sum_value M found P len pieces i) := by
  have g0 : 0 < blocks * 256 := by omega
  have count : ∀ n, n < (len - t + blocks * 256 - 1) / (blocks * 256) ↔ t + n * (blocks * 256) < len := by
    intro n
    rw [← Nat.succ_le_iff, Nat.le_div_iff_mul_le g0, Nat.succ_mul]
    omega
  unfold sum_thread
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact ⟨_, (count n).1 hn, by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht], rfl⟩
  · rintro ⟨i, hi, hm, rfl⟩
    have e : t + i / (blocks * 256) * (blocks * 256) = i := by
      rw [← hm]; exact Nat.mod_add_div' i _
    exact ⟨i / (blocks * 256), (count _).2 (by omega), by rw [e]⟩

/-- **`sum_of_pieces`.** The first array holds `pieces · len` doubles, the second has room for `len`, and they share no
memory; `pieces ≥ 1` and there is at least one block. For each `i < len`, with `w p` the number at `p · len + i` of the
first array and `s` the number at `i` of the second:
1. if `s` is finite, so are all `w p`;
2. if `s` is finite, `s = ∑ p, w p · θ p` with `(1-u)^(pieces-1) ≤ θ p ≤ (1+u)^(pieces-1)`, without an absolute loss;
3. if no `w p` is below 0 (each is `≥ 0`, `+∞` or not a number), the same holds for `s`;
4. exactly one thread stores place `i`.
No other address is changed. -/
theorem sum_of_pieces.contract (M : ArithModel) {P out : ℤ} {len pieces blocks : ℕ} {before after : Memory}
    (result : after ∈ sum_of_pieces M P out len pieces blocks before) (pieces_pos : 1 ≤ pieces)
    (blocks_pos : 1 ≤ blocks) (apart : ApartRange P ((pieces * len : ℕ) : ℤ) out len) :
    (∀ i < len,
      let w := fun p => before (P + ((p * len + i : ℕ) : ℤ))
      let s := after (out + (i : ℤ))
      (s.IsFin → ∀ p < pieces, (w p).IsFin) ∧
      (s.IsFin → SumUpTo (Finset.range pieces) (fun p => (w p).val) (pieces - 1) 0 s.val) ∧
      ((∀ p < pieces, NonNegOrInf (w p)) → NonNegOrInf s) ∧
      ∃! t : Fin blocks × Fin 256,
        out + (i : ℤ) ∈ (sum_thread M P out len pieces blocks (t.1.val * 256 + t.2.val) before).map Prod.fst) ∧
    ∀ a, ¬ InRange out len a → after a = before a := by
  rw [sum_of_pieces_def] at result
  have g0 : 0 < blocks * 256 := by omega
  have thread_lt : ∀ t : Fin blocks × Fin 256, t.1.val * 256 + t.2.val < blocks * 256 := by
    intro t; have := t.1.isLt; have := t.2.isLt; omega
  have mem := fun (t : Fin blocks × Fin 256) (m : Memory) (y : ℤ × Float64Val) =>
    mem_sum_thread (M := M) (P := P) (out := out) (len := len) (pieces := pieces) (found := m) blocks_pos
      (thread_lt t) (y := y)
  set R : Set ℤ := {a | InRange out len a}
  have into : ∀ (t : Fin blocks × Fin 256) m, ∀ y ∈ sum_thread M P out len pieces blocks (t.1.val * 256 + t.2.val) m,
      y.1 ∈ R := by
    intro t m y hy
    obtain ⟨i, hi, -, rfl⟩ := (mem t m y).1 hy
    exact ⟨by dsimp only; omega, by dsimp only; omega⟩
  have reads : ∀ m : Memory, (∀ a ∉ R, m a = before a) → ∀ i < len,
      sum_value M m P len pieces i = sum_value M before P len pieces i := by
    intro m hm i hi
    have e : ∀ p < pieces, m (P + ((p * len + i : ℕ) : ℤ)) = before (P + ((p * len + i : ℕ) : ℤ)) := by
      intro p hp
      refine hm _ fun h => ?_
      have h1 : p * len + i < pieces * len := by
        calc p * len + i < p * len + len := by omega
          _ = (p + 1) * len := by ring
          _ ≤ pieces * len := Nat.mul_le_mul_right _ hp
      obtain ⟨l, r⟩ := h
      unfold ApartRange at apart
      omega
    unfold sum_value add_chain
    dsimp only
    rw [e 0 (by omega)]
    refine List.foldl_ext _ _ _ fun s p hp => ?_
    rw [e (p + 1) (by have := List.mem_range.1 hp; omega)]
  have same : ∀ (t : Fin blocks × Fin 256) m, (∀ a ∉ R, m a = before a) →
      sum_thread M P out len pieces blocks (t.1.val * 256 + t.2.val) m =
        sum_thread M P out len pieces blocks (t.1.val * 256 + t.2.val) before := by
    intro t m hm
    unfold sum_thread
    refine List.map_congr_left fun n hn => ?_
    have : t.1.val * 256 + t.2.val + n * (blocks * 256) < len := by
      have h := List.mem_range.1 hn
      rw [← Nat.succ_le_iff, Nat.le_div_iff_mul_le g0, Nat.succ_mul] at h
      omega
    rw [reads m hm _ this]
  have once : ∀ s t : Fin blocks × Fin 256,
      ∀ y ∈ sum_thread M P out len pieces blocks (s.1.val * 256 + s.2.val) before,
      ∀ z ∈ sum_thread M P out len pieces blocks (t.1.val * 256 + t.2.val) before, y.1 = z.1 → y.2 = z.2 := by
    intro s t y hy z hz h
    obtain ⟨i, -, -, rfl⟩ := (mem s before y).1 hy
    obtain ⟨j, -, -, rfl⟩ := (mem t before z).1 hz
    have : i = j := by dsimp only at h; omega
    subst this; rfl
  obtain ⟨written, rest⟩ := run_determined result R into same once
  refine ⟨fun i hi => ?_, fun a ha => rest a fun t v h => ha (into t _ _ h)⟩
  intro w s
  -- the thread of place `i`
  obtain ⟨τ, τ_num⟩ : ∃ τ : Fin blocks × Fin 256, τ.1.val * 256 + τ.2.val = i % (blocks * 256) := by
    have r_lt := Nat.mod_lt i g0
    generalize i % (blocks * 256) = r at r_lt ⊢
    exact ⟨(⟨r / 256, by omega⟩, ⟨r % 256, by omega⟩), by dsimp only; omega⟩
  have hτ : (out + (i : ℤ), sum_value M before P len pieces i) ∈
      sum_thread M P out len pieces blocks (τ.1.val * 256 + τ.2.val) before :=
    (mem τ before _).2 ⟨i, hi, τ_num.symm, rfl⟩
  have value : s = add_chain M w pieces := written τ _ hτ
  obtain ⟨h1, h2, h3⟩ := add_chain_spec M w pieces_pos
  refine ⟨value ▸ h1, value ▸ h2, value ▸ h3, τ, List.mem_map.2 ⟨_, hτ, rfl⟩, fun t ht => ?_⟩
  obtain ⟨y, hy, e⟩ := List.mem_map.1 ht
  obtain ⟨j, -, hj, rfl⟩ := (mem t before y).1 hy
  have : j = i := by dsimp only at e; omega
  subst this
  have h : t.1.val * 256 + t.2.val = τ.1.val * 256 + τ.2.val := hj.symm.trans τ_num.symm
  have := t.2.isLt; have := τ.2.isLt
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-! ## `fma_product` -/

/-- The arguments of `fma_product`, lines 182-187, without the stream. `Z` is the argument `partial`. -/
structure FmaCall extends ChainCall where
  is_complex : Bool
  sub : ℤ
  out : ℤ

/-- Lines 194-202: the second template argument of the kernel that is started. -/
def FmaCall.S (F : FmaCall) : ℕ := if F.is_complex then 4 else if F.sub = 8 then 8 else 4

/-- Line 205: the number of doubles of `n · M · N` entries. -/
def FmaCall.len (F : FmaCall) : ℕ := F.batch * F.rows * F.cols * width F.is_complex

/-- `launch_pieces`, lines 165-177: the grid; both of its sizes are cut to 32 bits. -/
noncomputable def launch_pieces (M : ArithModel) (E : Entry) (S : ℕ) (C : ChainCall) (before : Memory) : Prog Memory :=
  piece_chain M E S C (C.squares S % 2 ^ 32) (C.batch * C.pieces % 2 ^ 32) before

/-- `fma_product`, lines 182-212. Returns the integer of line 211 and the memory after the kernels. A start of a kernel may
be refused (`false`); then the kernel does not run. `lastError starts` is what `cudaGetLastError` may return after starts
with these outcomes; what is known about it stands in the assumptions of the contract. The kernels of one stream run in
order: `sum_of_pieces` finds the memory that `piece_chain` leaves. -/
noncomputable irreducible_def fma_product (M : ArithModel) (lastError : List Bool → Prog ℤ) (F : FmaCall)
    (before : Memory) : Prog (ℤ × Memory) := do
  let C := F.toChainCall
  let started₁ ← Prog.any fun _ : Bool => True
  let m₁ ← (if started₁ then
      (if F.is_complex then launch_pieces M ComplexEntry 4 C before
      else if F.sub = 8 then launch_pieces M RealEntry 8 C before
      else launch_pieces M RealEntry 4 C before)
    else pure before)
  if 1 < F.pieces then do
    let blocks := min ((F.len + 255) / 256) (2 ^ 20)
    let started₂ ← Prog.any fun _ : Bool => True
    let m₂ ← (if started₂ then sum_of_pieces M F.Z F.out F.len F.pieces (blocks % 2 ^ 32) m₁ else pure m₁)
    let status ← lastError [started₁, started₂]
    pure (status, m₂)
  else do
    let status ← lastError [started₁]
    pure (status, m₁)

private lemma exists_launch (M : ArithModel) (F : FmaCall) (before : Memory) : ∃ m,
    m ∈ (if F.is_complex then launch_pieces M ComplexEntry 4 F.toChainCall before
      else if F.sub = 8 then launch_pieces M RealEntry 8 F.toChainCall before
      else launch_pieces M RealEntry 4 F.toChainCall before) := by
  unfold launch_pieces
  split_ifs <;> exact exists_piece_chain ..

/-- There is always a result, if `cudaGetLastError` returns something. -/
theorem exists_fma_product (M : ArithModel) {lastError : List Bool → Prog ℤ} (answers : ∀ l, ∃ r, r ∈ lastError l)
    (F : FmaCall) (before : Memory) : ∃ r, r ∈ fma_product M lastError F before := by
  rw [fma_product_def]
  refine Prog.exists_bind ⟨true, trivial⟩ fun s1 _ => Prog.exists_bind ?_ fun m1 _ => ?_
  · cases s1
    · exact Prog.exists_pure _
    · exact exists_launch M F before
  split_ifs
  · refine Prog.exists_bind ⟨true, trivial⟩ fun s2 _ => Prog.exists_bind ?_ fun _ _ =>
      Prog.exists_bind (answers _) fun _ _ => Prog.exists_pure _
    cases s2
    · exact Prog.exists_pure _
    · exact exists_sum_of_pieces ..
  · exact Prog.exists_bind (answers _) fun _ _ => Prog.exists_pure _

/-- There is a result with the integer 0, if `cudaGetLastError` may return 0 after accepted starts. So the conclusion of
the contract is not empty. -/
theorem exists_fma_product_accepted (M : ArithModel) {lastError : List Bool → Prog ℤ}
    (one : (0 : ℤ) ∈ lastError [true]) (two : (0 : ℤ) ∈ lastError [true, true]) (F : FmaCall) (before : Memory) :
    ∃ after, ((0 : ℤ), after) ∈ fma_product M lastError F before := by
  obtain ⟨m1, h1⟩ := exists_launch M F before
  by_cases hp : 1 < F.pieces
  · obtain ⟨m2, h2⟩ := exists_sum_of_pieces M F.Z F.out F.len F.pieces (min ((F.len + 255) / 256) (2 ^ 20) % 2 ^ 32) m1
    refine ⟨m2, ?_⟩
    rw [fma_product_def]
    refine Prog.mem_bind.2 ⟨true, trivial, Prog.mem_bind.2 ⟨m1, h1, ?_⟩⟩
    rw [if_pos hp]
    exact Prog.mem_bind.2 ⟨true, trivial, Prog.mem_bind.2 ⟨m2, h2, Prog.mem_bind.2 ⟨0, two, rfl⟩⟩⟩
  · refine ⟨m1, ?_⟩
    rw [fma_product_def]
    refine Prog.mem_bind.2 ⟨true, trivial, Prog.mem_bind.2 ⟨m1, h1, ?_⟩⟩
    rw [if_neg hp]
    exact Prog.mem_bind.2 ⟨0, one, rfl⟩

/-- Page, `fma_product`, "Why". The terms `k < K` are divided into the pieces `I p`; `w p` has the properties of one piece
with at most `L` terms, and `z` those of the sum of the pieces (`sum_of_pieces`). -/
lemma PartOf.of_pieces {cplx : Bool} {part : ℕ} {x y : ℕ → ComplexF} {I : ℕ → Finset ℕ} {P L K : ℕ}
    {w : ℕ → Float64Val} {z : Float64Val} (P_pos : 1 ≤ P) (union : (Finset.range P).biUnion I = Finset.range K)
    (disjoint : ∀ p < P, ∀ q < P, ∀ k, k ∈ I p → k ∈ I q → p = q) (size : ∀ p < P, (I p).card ≤ L)
    (growth : (1 + u) ^ (P - 1) ≤ 2)
    (parts : ∀ p < P, PartOf cplx part x y (I p) (width cplx * (I p).card) (I p).card
      (width cplx * (I p).card * etaMin) ((I p).card * etaMin) (w p))
    (finite : z.IsFin → ∀ p < P, (w p).IsFin)
    (sum : z.IsFin → SumUpTo (Finset.range P) (fun p => (w p).val) (P - 1) 0 z.val)
    (sign : (∀ p < P, NonNegOrInf (w p)) → NonNegOrInf z) :
    PartOf cplx part x y (Finset.range K) (width cplx * L + P - 1) (L + P - 1)
      (2 * width cplx * K * etaMin) (2 * K * etaMin) z := by
  have sub : ∀ p < P, ∀ k ∈ I p, k ∈ Finset.range K := fun p hp k hk => by
    rw [← union]; exact Finset.mem_biUnion.2 ⟨p, Finset.mem_range.2 hp, hk⟩
  have total : ∑ p ∈ Finset.range P, ((I p).card : ℝ) = K := by
    have h : ((Finset.range P).biUnion I).card = ∑ p ∈ Finset.range P, (I p).card := by
      refine Finset.card_biUnion fun p hp q hq hpq => Finset.disjoint_left.2 fun k h1 h2 => ?_
      exact hpq (disjoint p (Finset.mem_range.1 (Finset.mem_coe.1 hp)) q (Finset.mem_range.1 (Finset.mem_coe.1 hq))
        k h1 h2)
    rw [union, Finset.card_range] at h
    exact_mod_cast h.symm
  have prod : (Finset.range P).biUnion (fun p => I p ×ˢ Finset.range (width cplx)) =
      Finset.range K ×ˢ Finset.range (width cplx) := by
    rw [← union]; ext ks
    simp only [Finset.mem_biUnion, Finset.mem_product]
    exact ⟨fun ⟨p, hp, h1, h2⟩ => ⟨⟨p, hp, h1⟩, h2⟩, fun ⟨⟨p, hp, h1⟩, h2⟩ => ⟨p, hp, h1, h2⟩⟩
  -- the two forms of the sum
  have compose : ∀ (J₁ : ℕ) (e : ℕ → ℝ) (t : ℕ × ℕ → ℝ) (bound : ℝ), z.IsFin →
      (∀ p < P, SumUpTo (I p ×ˢ Finset.range (width cplx)) t J₁ (e p) (w p).val) →
      2 * ∑ p ∈ Finset.range P, e p ≤ bound → (∀ p < P, 0 ≤ e p) →
      SumUpTo (Finset.range K ×ˢ Finset.range (width cplx)) t (J₁ + (P - 1)) bound z.val := by
    intro J₁ e t bound hz inner le nonneg
    have := SumUpTo.comp (s := fun p => I p ×ˢ Finset.range (width cplx)) (e := e)
      (fun p hp q hq i h1 h2 => disjoint p hp q hq i.1 (Finset.mem_product.1 h1).1 (Finset.mem_product.1 h2).1)
      inner (sum hz)
    rw [prod] at this
    exact this.mono le_rfl ((mul_le_mul_of_nonneg_right growth
      (Finset.sum_nonneg fun p hp => nonneg p (Finset.mem_range.1 hp))).trans le)
  have η0 := etaMin_nonneg
  refine ⟨fun hz k hk => ?_, fun hz => ?_, fun nonneg => ?_, fun hc one hz => ?_⟩
  · rw [← union] at hk
    obtain ⟨p, hp, hkp⟩ := Finset.mem_biUnion.1 hk
    have hp' := Finset.mem_range.1 hp
    exact (parts p hp').finite (finite hz p hp') k hkp
  · have e : width cplx * L + P - 1 = width cplx * L + (P - 1) := by omega
    rw [e]
    refine compose _ (fun p => width cplx * (I p).card * etaMin) _ _ hz (fun p hp => ?_) (le_of_eq ?_)
      (fun p _ => by positivity)
    · exact ((parts p hp).sum (finite hz p hp)).mono (Nat.mul_le_mul_left _ (size p hp)) le_rfl
    · rw [← Finset.sum_mul, ← Finset.mul_sum, total]; ring
  · refine sign fun p hp => (parts p hp).sign fun k hk j hj => nonneg k (sub p hp k hk) j hj
  · have e : L + P - 1 = L + (P - 1) := by omega
    rw [e]
    refine compose _ (fun p => (I p).card * etaMin) _ _ hz (fun p hp => ?_) (le_of_eq ?_)
      (fun p _ => by positivity)
    · exact ((parts p hp).one_real hc (fun k hk => one k (sub p hp k hk)) (finite hz p hp)).mono (size p hp) le_rfl
    · rw [← Finset.sum_mul, total]; ring

/-- **`fma_product`.** `n, M, N, K ≥ 1`; `P, L ≥ 1` and `(P-1) L < K ≤ P L`; fewer than `2^31` squares and `n P ≤ 65535`.
`partial` has room for `P · n · M · N` entries and `out` for `n · M · N`; for `P = 1` both are the same array, for `P > 1`
they share no memory; neither meets `A` or `B`. `(L + P) 2 u ≤ 1/4`.
About `cudaGetLastError` (`Assumptions.md`, section 8, N2): it does not return 0 if the last start was refused
(documented), and also not if the first of two starts was refused and the second accepted (`kept`: documents, the row N2).

If the returned integer is 0, then for all `b < n`, `m < M`, `j < N` and each part, the place `(b M + m) N + j` of `out`
holds a number with the properties of `PartOf` for all terms `k < K`: with `d` = 1 (real) or 2 (complex) and
`J = d L + P - 1`, the exponent is `J` and the loss `2 d K etaMin`; if each term has a real factor, `J = L + P - 1` and
`2 K etaMin`. And no address outside `partial` and `out` is changed.
Also: for each `p < P` the place `((p n + b) M + m) N + j` of `partial` holds the number of the piece `p`, with the
properties of `PartOf` as in `piece_chain.contract` (for `P = 1` this is `out`); and all kernels were started:
`piece_chain` from the memory `before`, and for `P > 1` `sum_of_pieces` from the memory that it left.
If the integer is not 0, nothing is claimed. -/
theorem fma_product.contract (M : ArithModel) (lastError : List Bool → Prog ℤ) (F : FmaCall) {before after : Memory}
    {status : ℤ} (result : (status, after) ∈ fma_product M lastError F before)
    (sizes : 1 ≤ F.batch ∧ 1 ≤ F.rows ∧ 1 ≤ F.cols ∧ 1 ≤ F.inner)
    (split : 1 ≤ F.pieces ∧ 1 ≤ F.piece_len ∧ (F.pieces - 1) * F.piece_len < F.inner ∧
      F.inner ≤ F.pieces * F.piece_len)
    (grid : F.squares F.S < 2 ^ 31 ∧ F.batch * F.pieces ≤ 65535)
    (one_piece : F.pieces = 1 → F.Z = F.out)
    (two_arrays : 1 < F.pieces → ApartRange F.Z ((F.pieces * F.len : ℕ) : ℤ) F.out F.len)
    (inputs : F.Avoid F.is_complex F.Z ((F.pieces * F.len : ℕ) : ℤ) ∧ F.Avoid F.is_complex F.out F.len)
    (short : ((F.piece_len : ℝ) + F.pieces) * (2 * u) ≤ 1 / 4)
    (last_reported : ∀ l r, r ∈ lastError (l ++ [false]) → r ≠ 0)
    (kept : ∀ r, r ∈ lastError [false, true] → r ≠ 0)
    (accepted : status = 0) :
    (∀ b < F.batch, ∀ m < F.rows, ∀ j < F.cols, ∀ part < width F.is_complex,
      PartOf F.is_complex part (F.xs F.is_complex before b m) (F.ys F.is_complex before b j) (Finset.range F.inner)
        (width F.is_complex * F.piece_len + F.pieces - 1) (F.piece_len + F.pieces - 1)
        (2 * width F.is_complex * F.inner * etaMin) (2 * F.inner * etaMin)
        (after (F.out + width F.is_complex * (((b * F.rows + m) * F.cols + j : ℕ) : ℤ) + part))) ∧
    (∀ a, ¬ InRange F.Z ((F.pieces * F.len : ℕ) : ℤ) a → ¬ InRange F.out F.len a → after a = before a) ∧
    (∀ p < F.pieces, ∀ b < F.batch, ∀ m < F.rows, ∀ j < F.cols, ∀ part < width F.is_complex,
      PartOf F.is_complex part (F.xs F.is_complex before b m) (F.ys F.is_complex before b j) (F.terms p)
        (width F.is_complex * (F.terms p).card) (F.terms p).card
        (width F.is_complex * (F.terms p).card * etaMin) ((F.terms p).card * etaMin)
        (after (F.place F.is_complex p b m j part))) ∧
    ∃ first, first ∈ piece_chain M (entryType F.is_complex) F.S F.toChainCall (F.squares F.S) (F.batch * F.pieces)
        before ∧
      (1 < F.pieces → after ∈ sum_of_pieces M F.Z F.out F.len F.pieces (min ((F.len + 255) / 256) (2 ^ 20)) first) ∧
      (F.pieces = 1 → after = first) := by
  subst accepted
  obtain ⟨batch1, rows1, cols1, inner1⟩ := sizes
  obtain ⟨P1, L1, last, cover⟩ := split
  rw [fma_product_def] at result
  obtain ⟨s1, -, result⟩ := Prog.mem_bind.1 result
  obtain ⟨m1, hm1, result⟩ := Prog.mem_bind.1 result
  have width_pos : 0 < width F.is_complex := by unfold width; split_ifs <;> omega
  have len_pos : 0 < F.len := by unfold FmaCall.len; positivity
  have form : F.S = 4 ∨ F.S = 8 ∧ F.is_complex = false := by
    unfold FmaCall.S
    cases F.is_complex
    · simp only [Bool.false_eq_true, if_false, and_true]
      split_ifs <;> simp
    · exact Or.inl rfl
  have room : F.Avoid F.is_complex F.Z (width F.is_complex * (F.pieces * F.batch * F.rows * F.cols)) := by
    have e : ((width F.is_complex : ℕ) : ℤ) * (F.pieces * F.batch * F.rows * F.cols) =
        ((F.pieces * F.len : ℕ) : ℤ) := by
      unfold FmaCall.len; push_cast; ring
    rw [e]; exact inputs.1
  have u0 := u_nonneg
  have short1 : 2 * (F.piece_len : ℝ) * u ≤ 1 / 4 := by
    refine le_trans ?_ short
    have : 0 ≤ (F.pieces : ℝ) * (2 * u) := by positivity
    linarith
  -- the first kernel, if it was accepted
  have chain : s1 = true → m1 ∈ piece_chain M (entryType F.is_complex) F.S F.toChainCall (F.squares F.S)
      (F.batch * F.pieces) before := by
    intro h
    rw [if_pos h] at hm1
    have : m1 ∈ launch_pieces M (entryType F.is_complex) F.S F.toChainCall before := by
      unfold entryType FmaCall.S
      cases hc : F.is_complex
      · rw [hc] at hm1
        simp only [Bool.false_eq_true, if_false] at hm1 ⊢
        split_ifs at hm1 ⊢ <;> exact hm1
      · rw [hc] at hm1
        simpa using hm1
    have e1 : F.squares F.S % 2 ^ 32 = F.squares F.S := Nat.mod_eq_of_lt (by have := grid.1; omega)
    have e2 : F.batch * F.pieces % 2 ^ 32 = F.batch * F.pieces := Nat.mod_eq_of_lt (by have := grid.2; omega)
    unfold launch_pieces at this
    rwa [e1, e2] at this
  have kernel := fun h => piece_chain.contract M F.toChainCall (chain h) form ⟨P1, L1⟩ room short1
  by_cases hp : 1 < F.pieces
  · rw [if_pos hp] at result
    obtain ⟨s2, -, result⟩ := Prog.mem_bind.1 result
    obtain ⟨m2, hm2, result⟩ := Prog.mem_bind.1 result
    obtain ⟨st, hst, result⟩ := Prog.mem_bind.1 result
    simp only [Prog.mem_pure, Prod.mk.injEq] at result
    obtain ⟨rfl, rfl⟩ := result
    have s2t : s2 = true := by
      cases s2 with
      | false => exact absurd rfl (last_reported [s1] 0 hst)
      | true => rfl
    have s1t : s1 = true := by
      subst s2t
      cases s1 with
      | false => exact absurd rfl (kept 0 hst)
      | true => rfl
    rw [if_pos s2t] at hm2
    have blocks1 : 1 ≤ min ((F.len + 255) / 256) (2 ^ 20) % 2 ^ 32 := by omega
    obtain ⟨sums, sum_rest⟩ := sum_of_pieces.contract M hm2 P1 blocks1 (two_arrays hp)
    obtain ⟨parts, -, chain_rest, -⟩ := kernel s1t
    have growth : (1 + u) ^ (F.pieces - 1) ≤ 2 := by
      refine one_add_u_pow_le_two ?_
      have h : (F.pieces : ℝ) ≤ 1125899906842624 := by
        have h := short
        have : 0 ≤ (F.piece_len : ℝ) * (2 * u) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
        have h' : (F.pieces : ℝ) * (2 * u) ≤ 1 / 4 := by linarith
        have e : (2 : ℝ) * u = 1 / 4503599627370496 := by unfold u; norm_num
        rw [e] at h'
        linarith
      have : F.pieces ≤ 1125899906842624 := by exact_mod_cast h
      exact (Nat.sub_le _ _).trans (this.trans (by norm_num))
    have index_lt : ∀ b < F.batch, ∀ m < F.rows, ∀ j < F.cols, ∀ part < width F.is_complex,
        width F.is_complex * ((b * F.rows + m) * F.cols + j) + part < F.len := by
      intro b hb m hm j hj part hpart
      have h1 : (b * F.rows + m) * F.cols + j < F.batch * F.rows * F.cols := by
        have h2 : b * F.rows + m < F.batch * F.rows := by
          calc b * F.rows + m < b * F.rows + F.rows := by omega
            _ = (b + 1) * F.rows := by ring
            _ ≤ F.batch * F.rows := Nat.mul_le_mul_right _ hb
        calc (b * F.rows + m) * F.cols + j < (b * F.rows + m) * F.cols + F.cols := by omega
          _ = (b * F.rows + m + 1) * F.cols := by ring
          _ ≤ F.batch * F.rows * F.cols := Nat.mul_le_mul_right _ h2
      calc _ < width F.is_complex * ((b * F.rows + m) * F.cols + j + 1) := by rw [Nat.mul_succ]; omega
        _ ≤ width F.is_complex * (F.batch * F.rows * F.cols) := Nat.mul_le_mul_left _ h1
        _ = F.len := by unfold FmaCall.len; ring
    have at_piece : ∀ p b m j part, F.place F.is_complex p b m j part =
        F.Z + ((p * F.len + (width F.is_complex * ((b * F.rows + m) * F.cols + j) + part) : ℕ) : ℤ) := by
      intro p b m j part; unfold ChainCall.place FmaCall.len; push_cast; ring
    refine ⟨fun b hb m hm j hj part hpart => ?_, fun a ha hb => ?_,
      fun p p_lt b hb m hm j hj part hpart => ?_, m1, chain s1t, fun _ => ?_, fun h => absurd h (by omega)⟩
    rotate_left
    · rw [sum_rest a hb]
      refine chain_rest a fun h => ha ?_
      have e : ((width F.is_complex : ℕ) : ℤ) * (F.pieces * F.batch * F.rows * F.cols) =
          ((F.pieces * F.len : ℕ) : ℤ) := by
        unfold FmaCall.len; push_cast; ring
      rwa [e] at h
    · have outside : ¬ InRange F.out F.len (F.place F.is_complex p b m j part) := by
        intro h
        have i_lt := index_lt b hb m hm j hj part hpart
        have h1 : p * F.len + (width F.is_complex * ((b * F.rows + m) * F.cols + j) + part) < F.pieces * F.len := by
          calc _ < p * F.len + F.len := Nat.add_lt_add_left i_lt _
            _ = (p + 1) * F.len := by ring
            _ ≤ F.pieces * F.len := Nat.mul_le_mul_right _ p_lt
        have apart := two_arrays hp
        rw [at_piece] at h
        unfold InRange at h
        unfold ApartRange at apart
        omega
      rw [sum_rest _ outside]
      exact parts p p_lt b hb m hm j hj part hpart
    · have e : min ((F.len + 255) / 256) (2 ^ 20) % 2 ^ 32 = min ((F.len + 255) / 256) (2 ^ 20) :=
        Nat.mod_eq_of_lt (by omega)
      rwa [e] at hm2
    obtain ⟨i, hi⟩ : ∃ i, i = width F.is_complex * ((b * F.rows + m) * F.cols + j) + part := ⟨_, rfl⟩
    have i_lt : i < F.len := by rw [hi]; exact index_lt b hb m hm j hj part hpart
    have at_out : F.out + width F.is_complex * (((b * F.rows + m) * F.cols + j : ℕ) : ℤ) + part =
        F.out + (i : ℤ) := by rw [hi]; push_cast; ring
    rw [at_out]
    obtain ⟨sfin, ssum, ssign, -⟩ := sums i i_lt
    refine PartOf.of_pieces (I := F.terms) (w := fun p => m1 (F.Z + ((p * F.len + i : ℕ) : ℤ))) P1 ?_ ?_ ?_ growth
      (fun p hp => ?_) sfin ssum ssign
    · ext k
      simp only [Finset.mem_biUnion, Finset.mem_range, ChainCall.terms, Finset.mem_Ico, lt_min_iff]
      constructor
      · exact fun ⟨_, _, _, _, h⟩ => h
      · intro hk
        have h1 := Nat.div_add_mod' k F.piece_len
        have h2 := Nat.mod_lt k (show 0 < F.piece_len by omega)
        have h3 : (k / F.piece_len + 1) * F.piece_len = k / F.piece_len * F.piece_len + F.piece_len := by ring
        exact ⟨k / F.piece_len, (Nat.div_lt_iff_lt_mul (by omega)).2 (lt_of_lt_of_le hk cover),
          by omega, by omega, hk⟩
    · intro p _ q _ k h1 h2
      simp only [ChainCall.terms, Finset.mem_Ico, lt_min_iff] at h1 h2
      have e : ∀ r, r * F.piece_len ≤ k → k < (r + 1) * F.piece_len → k / F.piece_len = r :=
        fun r a b => Nat.div_eq_of_lt_le a b
      rw [← e p h1.1 h1.2.1, ← e q h2.1 h2.2.1]
    · intro p _
      have h3 : (p + 1) * F.piece_len = p * F.piece_len + F.piece_len := by ring
      simp only [ChainCall.terms, Nat.card_Ico]; omega
    · have := parts p hp b hb m hm j hj part hpart
      rwa [at_piece, ← hi] at this
  · rw [if_neg hp] at result
    obtain ⟨st, hst, result⟩ := Prog.mem_bind.1 result
    simp only [Prog.mem_pure, Prod.mk.injEq] at result
    obtain ⟨rfl, rfl⟩ := result
    have s1t : s1 = true := by
      cases s1 with
      | false => exact absurd rfl (last_reported [] 0 hst)
      | true => rfl
    have P_one : F.pieces = 1 := by omega
    obtain ⟨parts, -, chain_rest, -⟩ := kernel s1t
    have same : F.Z = F.out := one_piece P_one
    have KL : F.inner ≤ F.piece_len := by rw [P_one] at cover; omega
    have terms0 : F.terms 0 = Finset.range F.inner := by
      ext k
      simp only [ChainCall.terms, Finset.mem_Ico, Finset.mem_range]; omega
    refine ⟨fun b hb m hm j hj part hpart => ?_, fun a ha _ => chain_rest a fun h => ha ?_, parts, _, chain s1t,
      fun h => absurd h hp, fun _ => rfl⟩
    swap
    · have e : ((width F.is_complex : ℕ) : ℤ) * (F.pieces * F.batch * F.rows * F.cols) =
          ((F.pieces * F.len : ℕ) : ℤ) := by
        unfold FmaCall.len; push_cast; ring
      rwa [e] at h
    have := parts 0 (by omega) b hb m hm j hj part hpart
    have at_out : F.place F.is_complex 0 b m j part =
        F.out + width F.is_complex * (((b * F.rows + m) * F.cols + j : ℕ) : ℤ) + part := by
      unfold ChainCall.place; rw [same, Nat.zero_mul, Nat.zero_add]
    rw [at_out, terms0, Finset.card_range] at this
    have η0 := etaMin_nonneg
    have nn : (0 : ℝ) ≤ width F.is_complex * F.inner * etaMin := by positivity
    have nn' : (0 : ℝ) ≤ F.inner * etaMin := by positivity
    refine this.mono ?_ (by omega) (by nlinarith) (by nlinarith)
    have := Nat.mul_le_mul_left (width F.is_complex) KL
    omega

/-! ## The assumptions can be met -/

/-- `piece_chain.contract`: one real entry, one term, one piece; `A`, `B`, `Z` at the addresses 0, 1, 2. -/
example (M : ArithModel) (before : Memory) :
    let C : ChainCall := ⟨0, 1, 2, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1⟩
    (∃ after, after ∈ piece_chain M (entryType false) 4 C (C.squares 4) (C.batch * C.pieces) before) ∧
    (4 = 4 ∨ 4 = 8 ∧ false = false) ∧ (1 ≤ C.pieces ∧ 1 ≤ C.piece_len) ∧
    C.Avoid false C.Z (width false * (C.pieces * C.batch * C.rows * C.cols)) ∧
    2 * (C.piece_len : ℝ) * u ≤ 1 / 4 := by
  intro C
  refine ⟨exists_piece_chain .., Or.inl rfl, ⟨le_rfl, le_rfl⟩, ?_, by unfold u; norm_num [C]⟩
  constructor <;> intros <;> (simp [C, InRange, width] at *; try omega)

/-- `sum_of_pieces.contract`: two pieces of one double, one block. -/
example (M : ArithModel) (before : Memory) :
    (∃ after, after ∈ sum_of_pieces M 0 2 1 2 1 before) ∧ 1 ≤ 2 ∧ 1 ≤ 1 ∧ ApartRange 0 ((2 * 1 : ℕ) : ℤ) 2 (1 : ℕ) :=
  ⟨exists_sum_of_pieces .., by omega, le_rfl, Or.inl (by simp)⟩

/-- An answer of `cudaGetLastError` with the properties that `fma_product.contract` asks for: 0 exactly if every start
was accepted. -/
def lastError_exact (starts : List Bool) : Prog ℤ := Prog.any fun r => r = 0 ↔ ∀ ok ∈ starts, ok = true

/-- `fma_product.contract`: one real entry, two terms in two pieces; `A`, `B` at 0, 1, `partial` at 2, `out` at 4; and
there is a result with the integer 0. -/
example (M : ArithModel) (before : Memory) :
    let F : FmaCall :=
      { A := 0, B := 1, Z := 2, batch := 1, rows := 1, cols := 1, inner := 2, a_batch := 0, a_row := 0, a_inner := 0,
        b_batch := 0, b_inner := 0, b_col := 0, pieces := 2, piece_len := 1, is_complex := false, sub := 4, out := 4 }
    (∃ after, ((0 : ℤ), after) ∈ fma_product M lastError_exact F before) ∧
    (1 ≤ F.batch ∧ 1 ≤ F.rows ∧ 1 ≤ F.cols ∧ 1 ≤ F.inner) ∧
    (1 ≤ F.pieces ∧ 1 ≤ F.piece_len ∧ (F.pieces - 1) * F.piece_len < F.inner ∧ F.inner ≤ F.pieces * F.piece_len) ∧
    (F.squares F.S < 2 ^ 31 ∧ F.batch * F.pieces ≤ 65535) ∧ (F.pieces = 1 → F.Z = F.out) ∧
    (1 < F.pieces → ApartRange F.Z ((F.pieces * F.len : ℕ) : ℤ) F.out F.len) ∧
    (F.Avoid F.is_complex F.Z ((F.pieces * F.len : ℕ) : ℤ) ∧ F.Avoid F.is_complex F.out F.len) ∧
    ((F.piece_len : ℝ) + F.pieces) * (2 * u) ≤ 1 / 4 ∧
    (∀ l r, r ∈ lastError_exact (l ++ [false]) → r ≠ 0) ∧ (∀ r, r ∈ lastError_exact [false, true] → r ≠ 0) := by
  intro F
  refine ⟨exists_fma_product_accepted M (show _ ↔ _ by simp) (show _ ↔ _ by simp) F before, by simp [F], by simp [F],
    by simp [F, FmaCall.S, ChainCall.squares, ChainCall.col_squares], by simp [F], ?_, ?_, by unfold u; norm_num [F],
    fun l r h e => ?_, fun r h e => ?_⟩
  · intro _; simp [F, ApartRange, FmaCall.len, width]
  · constructor <;> constructor <;> intros <;> (simp [F, InRange, width, FmaCall.len] at *; try omega)
  · exact Bool.false_ne_true ((show _ ↔ _ from h).1 e false (by simp))
  · exact Bool.false_ne_true ((show _ ↔ _ from h).1 e false (by simp))

end arith.kernels.fma_product

#print axioms FmaLemmas.fma_chain_spec
#print axioms FmaLemmas.add_chain_spec
#print axioms arith.kernels.fma_product.piece_value_partOf
#print axioms arith.kernels.fma_product.chain_block_result
#print axioms arith.kernels.fma_product.piece_chain_memory
#print axioms arith.kernels.fma_product.piece_chain.contract
#print axioms arith.kernels.fma_product.sum_of_pieces.contract
#print axioms arith.kernels.fma_product.fma_product.contract
#print axioms arith.kernels.fma_product.exists_piece_chain
#print axioms arith.kernels.fma_product.exists_fma_product_accepted
