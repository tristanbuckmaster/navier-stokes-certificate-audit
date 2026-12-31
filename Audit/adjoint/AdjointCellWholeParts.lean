import Audit.adjoint.AdjointCellChunksRem
import Audit.adjoint.AdjointCellValueProof
import Audit.adjoint.AdjointSharpProof
import Audit.adjoint.AdjointBoundsCell

/-!
# `adjoint/adjoint_defect.py`, `cell_bounds`: what `AdjointCellWhole.lean` is put together from

The forms of the conclusion (`Bounded`, `BoundedWith`, `loss`), that the exact quantities are not negative, and
REMAINDER with ROUNDING over the pieces of nodes.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace adjoint.adjoint_defect

open adjoint.adjoint_defect.parts adjoint.field_algebra

/-- The hypothesis of `dual_norm_bounds.Contract` on one row of one cell. -/
def cell_bounds.Bounded (E : Fin 10 → ℝ) (S : Fin 10 → Float64Val) : Prop :=
  ∀ col, 0 ≤ E col ∧ NonNegOrInf (S col) ∧
    ((S col).IsFin → Real.sqrt (E col) ≤ Real.sqrt ((1 + 1 / 10 ^ 9) * (S col).val) + 1 / 10 ^ 38)

/-- The losses of the ten columns, as the column contracts give them. -/
noncomputable def cell_bounds.loss : Fin 10 → ℝ :=
  ![1 / 10 ^ 110, 1 / 10 ^ 110, 1 / 10 ^ 110, 1 / 10 ^ 110, 2 / 10 ^ 110, 1 / 10 ^ 110, 1 / 10 ^ 38,
    1 / 10 ^ 38, 1 / 10 ^ 100, 1 / 10 ^ 100]

/-- As `cell_bounds.Bounded`, with a loss for each column. -/
def cell_bounds.BoundedWith (δ E : Fin 10 → ℝ) (S : Fin 10 → Float64Val) : Prop :=
  ∀ col, 0 ≤ E col ∧ NonNegOrInf (S col) ∧
    ((S col).IsFin → Real.sqrt (E col) ≤ Real.sqrt ((1 + 1 / 10 ^ 9) * (S col).val) + δ col)

/-- The losses of the column contracts are all at most `10^-38`. -/
lemma cell_bounds.bounded_of {E : Fin 10 → ℝ} {S : Fin 10 → Float64Val}
    (h : cell_bounds.BoundedWith cell_bounds.loss E S) : cell_bounds.Bounded E S := by
  intro col
  refine ⟨(h col).1, (h col).2.1, fun f => ((h col).2.2 f).trans (add_le_add le_rfl ?_)⟩
  have small : ∀ k : ℕ, 39 ≤ k → (2 : ℝ) / 10 ^ k ≤ 1 / 10 ^ 38 := fun k hk => by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have p : (10 : ℝ) ^ 39 ≤ 10 ^ k := pow_le_pow_right₀ (by norm_num) hk
    have e : (10 : ℝ) ^ 39 = 10 * 10 ^ 38 := pow_succ' 10 38
    have := pow_pos (show (0 : ℝ) < 10 by norm_num) 38
    linarith
  have one : ∀ k : ℕ, 39 ≤ k → (1 : ℝ) / 10 ^ k ≤ 1 / 10 ^ 38 := fun k hk =>
    le_trans (div_le_div_of_nonneg_right one_le_two (by positivity)) (small k hk)
  fin_cases col
  · exact one 110 (by norm_num)
  · exact one 110 (by norm_num)
  · exact one 110 (by norm_num)
  · exact one 110 (by norm_num)
  · exact small 110 (by norm_num)
  · exact one 110 (by norm_num)
  · exact le_rfl
  · exact le_rfl
  · exact one 100 (by norm_num)
  · exact one 100 (by norm_num)

/-- `S += t` over the pieces of nodes, from 0. -/
noncomputable def cell_bounds.overPieces (M : ArithModel) {C : ℕ} (s : Fin C → Float64Val) : Float64Val :=
  (List.ofFn s).foldl (fun S y => M.add_rn S y) float64Zero

namespace cell_bounds

/-- A pair of columns whose contract speaks only when both are finite: numbers that serve in every case. -/
lemma pair_split {I : ℝ} (I0 : 0 ≤ I) (a b : Float64Val) {fa fb : ℝ} (fa0 : 0 ≤ fa) (fb0 : 0 ≤ fb)
    (h : a.IsFin → b.IsFin → ∃ E' E'' : ℝ, 0 ≤ E' ∧ 0 ≤ E'' ∧ Real.sqrt I ≤ Real.sqrt E' + Real.sqrt E'' ∧
      Real.sqrt E' ≤ fa ∧ Real.sqrt E'' ≤ fb) :
    ∃ E' E'' : ℝ, 0 ≤ E' ∧ 0 ≤ E'' ∧ Real.sqrt I ≤ Real.sqrt E' + Real.sqrt E'' ∧
      (a.IsFin → Real.sqrt E' ≤ fa) ∧ (b.IsFin → Real.sqrt E'' ≤ fb) := by
  by_cases af : a.IsFin
  · by_cases bf : b.IsFin
    · obtain ⟨E', E'', h1, h2, h3, h4, h5⟩ := h af bf
      exact ⟨E', E'', h1, h2, h3, fun _ => h4, fun _ => h5⟩
    · refine ⟨0, I, le_rfl, I0, ?_, fun _ => ?_, fun f => absurd f bf⟩
      · rw [Real.sqrt_zero, zero_add]
      · rw [Real.sqrt_zero]; exact fa0
  · refine ⟨I, 0, I0, le_rfl, ?_, fun f => absurd f af, fun _ => ?_⟩
    · rw [Real.sqrt_zero, add_zero]
    · rw [Real.sqrt_zero]; exact fb0

lemma form_nonneg {q : ℝ} (q0 : 0 ≤ q) {h : Fin 3 → ℝ} (h0 : ∀ c, 0 ≤ h c) (v : Fin 3 → ℂ) :
    0 ≤ cell_bounds.form q h v := by
  unfold cell_bounds.form
  have h0' := h0 0
  have h1' := h0 1
  have h2' := h0 2
  positivity

lemma sum_form_nonneg {N K : ℕ} {W qe : Fin N → ℝ} (W0 : ∀ a, 0 ≤ W a) (q0 : ∀ a, 0 ≤ qe a)
    {h : Fin K → Fin 3 → ℝ} (h0 : ∀ k c, 0 ≤ h k c) (v : Fin N → Fin K → Fin 3 → ℂ) :
    0 ≤ ∑ a, W a * ∑ k, cell_bounds.form (qe a) (h k) (v a k) :=
  Finset.sum_nonneg fun a _ => mul_nonneg (W0 a)
    (Finset.sum_nonneg fun k _ => form_nonneg (q0 a) (h0 k) _)

lemma theta_nonneg {N : ℕ} {W q : Fin N → ℝ} {B : Fin N → Fin 21 → ℝ} (W0 : ∀ a, 0 ≤ W a) (q0 : ∀ a, 0 ≤ q a)
    (B0 : ∀ a s, 0 ≤ B a s) : 0 ≤ ∑ a, W a * (q a * (B a 3 + B a 4) / 2 + B a 5) :=
  Finset.sum_nonneg fun a _ => mul_nonneg (W0 a) (by
    have := q0 a
    have := B0 a 3
    have := B0 a 4
    have := B0 a 5
    positivity)

lemma phi_nonneg {N : ℕ} {W q R : Fin N → ℝ} {B : Fin N → Fin 21 → ℝ} (W0 : ∀ a, 0 ≤ W a) (q0 : ∀ a, 0 ≤ q a)
    (B0 : ∀ a s, 0 ≤ B a s) : 0 ≤ ∑ a, W a * (((q a * (B a 6 + B a 7) + B a 9 + B a 10 + B a 12 + B a 13) / 2 +
      B a 8 + q a * (B a 11 + B a 14)) / R a ^ 2) :=
  Finset.sum_nonneg fun a _ => mul_nonneg (W0 a) (by
    have := q0 a
    have := B0 a 6
    have := B0 a 7
    have := B0 a 8
    have := B0 a 9
    have := B0 a 10
    have := B0 a 11
    have := B0 a 12
    have := B0 a 13
    have := B0 a 14
    positivity)

lemma flux_nonneg {N : ℕ} {W q : Fin N → ℝ} {B : Fin N → Fin 21 → ℝ} (W0 : ∀ a, 0 ≤ W a) (q0 : ∀ a, 0 ≤ q a)
    (B0 : ∀ a s, 0 ≤ B a s) : 0 ≤ ∑ a, W a * ((q a * (B a 15 + B a 16) + q a * q a * (B a 18 + B a 19)) / 2 +
      B a 17 + q a * B a 20) :=
  Finset.sum_nonneg fun a _ => mul_nonneg (W0 a) (by
    have := q0 a
    have := B0 a 15
    have := B0 a 16
    have := B0 a 17
    have := B0 a 18
    have := B0 a 19
    have := B0 a 20
    positivity)

lemma square_norm_nonneg {q : ℝ} (q0 : 0 ≤ q) (v : Fin 16 → ℝ) : 0 ≤ square_norm_exact v q := by
  unfold square_norm_exact
  exact add_nonneg (mul_self_nonneg _) (mul_nonneg q0 (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)))

lemma value_nonneg {N N1 N2 T : ℕ} {W x q : Fin N → ℝ} (W0 : ∀ a, 0 ≤ W a) (q0 : ∀ a, 0 ≤ q a) {ρ : Fin T → ℝ}
    (ρ0 : ∀ i, 0 ≤ ρ i) (j : Fin 2) (wT : Fin T → Fin 16 → Fin N1 → Fin N → Fin N2 → ℝ)
    (zv : Fin 16 → Fin N1 → Fin N → Fin N2 → ℝ) :
    0 ≤ ∑ a, W a * ((∑ n1, ∑ n2, (∑ i, ρ i * cell_bounds.exactOf j (fun k => wT i k n1 a n2) (x a) (q a)) *
      square_norm_exact (fun k => zv k n1 a n2) (q a)) / ((N1 * N2 : ℕ) : ℝ)) :=
  Finset.sum_nonneg fun a _ => mul_nonneg (W0 a) (div_nonneg (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => mul_nonneg (Finset.sum_nonneg fun i _ =>
      mul_nonneg (ρ0 i) (cell_bounds.exactOf_nonneg j _ _ (q0 a))) (square_norm_nonneg (q0 a) _)) (Nat.cast_nonneg _))

end cell_bounds

/-- **The columns REMAINDER and ROUNDING over the pieces of nodes**: `remainderFrom_rounding.Contract` for the sums
over the pieces, with the modes of the remainder calls taken from the runs of each piece. -/
theorem cell_bounds.remainder_rounding_pieces :
  ∀ (M : ArithModel) (lastError : List Bool → Prog ℤ) {C : ℕ} {n : Fin C → ℕ} (hn : ∀ c, 0 < n c)
    (N1 N2 J1 J2 K m : ℕ)
    (fw smp : Fin 16 → Fin N1 → Fin (∑ c, n c) → Fin N2 → Float64Val) (x q r : Fin (∑ c, n c) → Float64Val)
    (back2 : Fin N2 → Fin (J2 + 1) → Fin 2 → Float64Val) (back1 : Fin (2 * J1 + 1) → Fin N1 → ComplexF)
    (src : Fin K → Fin (2 * J1 + 1) × Fin (J2 + 1)) (neg : Fin K → Bool) (keys : Fin K → ℤ × ℤ)
    (a1 a2 a3 : Fin 3 → Fin (∑ c, n c) → Fin K → Option (ComplexF × Float64Val)) (e1 e2 e3 : Fin 3 → Fin (∑ c, n c) → Fin K → ℂ)
    (pot : Fin K → Bool) (P : Fin 3 → Fin (∑ c, n c) → Fin K → ComplexF) (Pr : Fin 3 → Fin (∑ c, n c) → Fin K → Float64Val)
    (p : Fin 3 → Fin (∑ c, n c) → Fin K → ℂ) (hw : Fin 3 → Fin K → Float64Val) (weight wt : Fin (∑ c, n c) → Float64Val)
    (w z : Fin 16 → Fin N1 → Fin (∑ c, n c) → Fin N2 → ℝ) (A eA : Fin 12 → Fin (∑ c, n c) → Float64Val)
    (Aw ew : Fin 15 → Fin (∑ c, n c) → Float64Val) (g : Float64Val) (xe qe Re W : Fin (∑ c, n c) → ℝ),
    -- sizes, `defect/ranges.py`; `N_i >= 2 J_i + 1`, `plan_cell`
    (∑ c, n c) ≤ 10 ^ 4 → K ≤ 80401 → N1 ≤ 403 → N2 ≤ 403 → 2 * J1 + 1 ≤ N1 → 2 * J2 + 1 ≤ N2 → 3 ≤ m →
    -- the keys of the half torus and lines 383-385
    Function.Injective keys →
    (∀ k, 0 < (keys k).1 + (keys k).2 ∨ ((keys k).1 + (keys k).2 = 0 ∧ 0 ≤ (keys k).1)) →
    (∀ k, neg k = decide ((keys k).2 < 0)) →
    (∀ k, (((src k).1 : ℕ) : ℤ) - (J1 : ℤ) = (if (keys k).2 < 0 then -(keys k).1 else (keys k).1) ∧
      (((src k).2 : ℕ) : ℤ) = |(keys k).2|) →
    -- the tables
    (∀ n k, (back2 n k 0).IsFin ∧ (back2 n k 1).IsFin ∧
      ‖(⟨(back2 n k 0).val, (back2 n k 1).val⟩ : ℂ) -
          TwoStep.rt N2 (-(((k : ℕ) : ℤ) * ((n : ℕ) : ℤ))) / (N2 : ℂ)‖ ≤ 40001 / 10000 * u / N2) →
    (∀ i n, (back1 i n).IsFin ∧
      ‖(back1 i n).val - TwoStep.rt N1 (-((((i : ℕ) : ℤ) - (J1 : ℤ)) * ((n : ℕ) : ℤ))) / (N1 : ℂ)‖ ≤
        40001 / 10000 * u / N1) →
    (∀ l s, s ∈ lastError (l ++ [false]) → s ≠ 0) → (∀ s, s ∈ lastError [false, true] → s ≠ 0) →
    -- the node coordinates
    (∀ n, (x n).IsFin ∧ |xe n| ≤ 1 ∧ |(x n).val - xe n| ≤ 2 * u * |xe n|) →
    (∀ n, (q n).IsFin ∧ 0 < qe n ∧ qe n = 1 - xe n ^ 2 ∧ |(q n).val - qe n| ≤ 2 * u * qe n) →
    (∀ n, (r n).IsFin ∧ 1 / 10 ^ 4 ≤ Re n ∧ Re n ≤ 10 ^ 14 ∧ |(r n).val - Re n| ≤ 2 * u * Re n) →
    -- the samples of `W_0` (15 slots) and of `zeta_j` (12 slots)
    (∀ s : Fin 16, 15 ≤ s.val → ∀ n1 nd n2, fw s n1 nd n2 = float64Zero ∧ w s n1 nd n2 = 0) →
    (∀ s : Fin 16, 12 ≤ s.val → ∀ n1 nd n2, smp s n1 nd n2 = float64Zero ∧ z s n1 nd n2 = 0) →
    cell_bounds.Sampled (fun s : Fin 15 => fw (Fin.castLE (by norm_num) s))
      (fun s : Fin 15 => w (Fin.castLE (by norm_num) s)) Aw ew →
    cell_bounds.Sampled (fun s : Fin 12 => smp (Fin.castLE (by norm_num) s))
      (fun s : Fin 12 => z (Fin.castLE (by norm_num) s)) A eA →
    -- the identities (F1) of the slots 12, 13, 14 of `W_0` (`field_algebra.md`)
    (∀ n1 nd n2, w 12 n1 nd n2 = 2 * xe nd * w 6 n1 nd n2 - qe nd * w 8 n1 nd n2 - w 10 n1 nd n2 ∧
      w 13 n1 nd n2 = w 9 n1 nd n2 / qe nd - w 6 n1 nd n2 - w 7 n1 nd n2 ∧
      w 14 n1 nd n2 = w 4 n1 nd n2 + w 2 n1 nd n2 + w 3 n1 nd n2) →
    -- what `add` gets, and the potentials
    (∀ c nd k, cell_bounds.Encl (e1 c nd k) (a1 c nd k) ∧ cell_bounds.Encl (e2 c nd k) (a2 c nd k) ∧
      cell_bounds.Encl (e3 c nd k) (a3 c nd k)) →
    (∀ c n k, pot k = true → NonNegOrInf (Pr c n k) ∧ ((P c n k).IsFin → (Pr c n k).IsFin →
      ‖p c n k - (P c n k).val‖ ≤ (Pr c n k).val)) →
    -- the weights of the modes and of the nodes; the held `g_A + 40 u`
    (∀ c k, NonNegOrInf (hw c k) ∧ ((hw c k).IsFin → (1 - u) * cell_bounds.hExact m (keys k) c ≤ (hw c k).val)) →
    (∀ n, 0 ≤ W n ∧ W n ≤ 10 ^ 88 ∧ W n * Re n ^ 2 ≤ 102 / 100 * 10 ^ 88 ∧ NonNegOrInf (weight n) ∧
      ((weight n).IsFin → (1 - u) ^ 5 * (W n * Re n ^ 2) ≤ (weight n).val) ∧ NonNegOrInf (wt n) ∧
      ((wt n).IsFin → W n ≤ (wt n).val)) →
    NonNegOrInf g → (g.IsFin → cell_bounds.gA N1 N2 ≤ g.val ∧ g.val ≤ 1) →

    ∀ rem : Fin C → Float64Val, (∀ c, rem c ∈ cell_bounds.remainder M lastError
      (fun s n1 a n2 => fw s n1 (finSigmaFinEquiv ⟨c, a⟩) n2)
      (fun s n1 a n2 => smp s n1 (finSigmaFinEquiv ⟨c, a⟩) n2) (fun a => x (finSigmaFinEquiv ⟨c, a⟩))
      (fun a => q (finSigmaFinEquiv ⟨c, a⟩)) (fun a => r (finSigmaFinEquiv ⟨c, a⟩)) back2 back1 src neg
      (fun i a k => a1 i (finSigmaFinEquiv ⟨c, a⟩) k) (fun i a k => a2 i (finSigmaFinEquiv ⟨c, a⟩) k)
      (fun i a k => a3 i (finSigmaFinEquiv ⟨c, a⟩) k) pot (fun i a k => P i (finSigmaFinEquiv ⟨c, a⟩) k)
      (fun i a k => Pr i (finSigmaFinEquiv ⟨c, a⟩) k) hw (fun a => weight (finSigmaFinEquiv ⟨c, a⟩))) →
    ∀ rnd : Fin C → Float64Val, (∀ c, rnd c ∈ cell_bounds.rounding M
      (fun s a => A s (finSigmaFinEquiv ⟨c, a⟩)) (fun s a => eA s (finSigmaFinEquiv ⟨c, a⟩))
      (fun s a => Aw s (finSigmaFinEquiv ⟨c, a⟩)) (fun s a => ew s (finSigmaFinEquiv ⟨c, a⟩)) g
      (fun a => wt (finSigmaFinEquiv ⟨c, a⟩))) →
      NonNegOrInf (cell_bounds.overPieces M rem) ∧ NonNegOrInf (cell_bounds.overPieces M rnd) ∧ ((cell_bounds.overPieces M rem).IsFin → (cell_bounds.overPieces M rnd).IsFin → ∃ E' E'' : ℝ, 0 ≤ E' ∧ 0 ≤ E'' ∧
        Real.sqrt (∑ n, W n * Re n ^ 2 * ∑ k, cell_bounds.form (qe n) (cell_bounds.hExact m (keys k))
            (cell_bounds.Cart (xe n) (qe n) (fun c => cell_bounds.gexact w z qe Re keys e1 e2 e3 c n k)
              (fun c => if pot k then p c n k else 0))) ≤ Real.sqrt E' + Real.sqrt E'' ∧
        Real.sqrt E' ≤ Real.sqrt ((1 + 1 / 10 ^ 9) * (cell_bounds.overPieces M rem).val) + 1 / 10 ^ 110 ∧
        Real.sqrt E'' ≤ Real.sqrt ((1 + 1 / 10 ^ 9) * (cell_bounds.overPieces M rnd).val) + 2 / 10 ^ 110 ∧
        -- the second vector `ε`, and that it is also bounded with the larger weights
        ∃ ε : Fin 3 → Fin (∑ c, n c) → Fin K → ℂ,
          E' = (∑ n, W n * Re n ^ 2 * ∑ k, cell_bounds.form (qe n) (cell_bounds.hExact m (keys k))
            (cell_bounds.Cart (xe n) (qe n) (fun c => cell_bounds.gexact w z qe Re keys e1 e2 e3 c n k - ε c n k)
              (fun c => if pot k then p c n k else 0))) ∧
          E'' = (∑ n, W n * Re n ^ 2 * ∑ k, cell_bounds.form (qe n) (cell_bounds.hExact m (keys k))
            (cell_bounds.Cart (xe n) (qe n) (fun c => ε c n k) 0)) ∧
          Real.sqrt (∑ n, W n * Re n ^ 2 * ∑ k, cell_bounds.form (qe n) (cell_bounds.hLarge m (keys k))
            (cell_bounds.Cart (xe n) (qe n) (fun c => ε c n k) 0)) ≤
            Real.sqrt ((1 + 1 / 10 ^ 9) * (cell_bounds.overPieces M rnd).val) + 2 / 10 ^ 110) := by
  intro M lastError C n hn N1 N2 J1 J2 K m fw smp x q r back2 back1 src neg keys a1 a2 a3 e1 e2 e3 pot P Pr p hw
    weight wt w z A eA Aw ew g xe qe Re W hnn hK N14 N24 hJ1 hJ2 hm hinj half hneg hsrc hb2 hb1 rep kept hx' hq' hr
    pad15 pad12 sW sZ ids hadd hP hhw hW gn hg rem hrem rnd hrnd
  -- REMAINDER, ROUNDING
  have parts : ∀ c, ∃ Gc : Fin 3 → Fin (n c) → Fin K → ComplexF,
      (∀ i, cell_bounds.Analysed (fun n1 a n2 => cell_bounds.remSample M fw smp q r i n1 (finSigmaFinEquiv ⟨c, a⟩) n2)
        keys (Gc i)) ∧
      rem c ∈ cell_bounds.remainderFrom M Gc (fun a => x (finSigmaFinEquiv ⟨c, a⟩))
        (fun a => q (finSigmaFinEquiv ⟨c, a⟩)) (fun i a k => a1 i (finSigmaFinEquiv ⟨c, a⟩) k)
        (fun i a k => a2 i (finSigmaFinEquiv ⟨c, a⟩) k) (fun i a k => a3 i (finSigmaFinEquiv ⟨c, a⟩) k) pot
        (fun i a k => P i (finSigmaFinEquiv ⟨c, a⟩) k) (fun i a k => Pr i (finSigmaFinEquiv ⟨c, a⟩) k) hw
        (fun a => weight (finSigmaFinEquiv ⟨c, a⟩)) := by
    intro c
    have h := hrem c
    rw [cell_bounds.remainder_eq] at h
    obtain ⟨Gc, hG, h⟩ := Prog.mem_bind.1 h
    exact ⟨Gc, fun i => cell_bounds.analysis.contract M lastError N1 (n c) N2 J1 J2 K _ back2 back1 src neg keys
      N14 N24 hJ1 hJ2 hinj half hneg hsrc hb2 hb1 rep kept (Gc i) (Prog.mem_each.1 hG i), h⟩
  choose Gc hGa hGm using parts
  set Gall : Fin 3 → Fin (∑ c, n c) → Fin K → ComplexF := fun i a k =>
    Gc (finSigmaFinEquiv.symm a).1 i (finSigmaFinEquiv.symm a).2 k with hGall
  have glue : ∀ (c : Fin C) (a : Fin (n c)) i k, Gall i (finSigmaFinEquiv ⟨c, a⟩) k = Gc c i a k := fun c a i k =>
    congrArg (fun p : Σ c, Fin (n c) => Gc p.1 i p.2 k) (finSigmaFinEquiv.symm_apply_apply _)
  have an : ∀ i, cell_bounds.Analysed (cell_bounds.remSample M fw smp q r i) keys (Gall i) := fun i =>
    cell_bounds.analysed_pieces _ keys (fun c => Gc c i) (fun c => hGa c i)
  have rem_mem := cell_bounds.remainderFrom_pieces M hn x q Gall a1 a2 a3 pot P Pr hw weight rem (fun c => by
    simp only [glue]
    exact hGm c)
  have rnd_mem := cell_bounds.rounding_pieces M hn A eA Aw ew g wt rnd hrnd
  have R := cell_bounds.remainderFrom_rounding.contract M lastError N1 (∑ c, n c) N2 J1 J2 K m fw smp x q r back2 back1
    src neg keys a1 a2 a3 e1 e2 e3 pot P Pr p hw weight wt w z A eA Aw ew g xe qe Re W hnn hK N14 N24 hJ1 hJ2 hm hinj
    half hneg hsrc hb2 hb1 rep kept hx' hq' hr pad15 pad12 sW sZ ids hadd hP hhw hW gn hg Gall an _ rem_mem _ rnd_mem
  exact R

end adjoint.adjoint_defect
