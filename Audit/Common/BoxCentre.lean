import Audit.orbit.box

/-!
# `orbit/box.py`, `cell_centre`: conclusion 2, the pairing with the test fields

Page: `box.md`, section `cell_centre`. Program: `orbit/box.py`, lines 1020-1079, with `test_field_analysis` (493-516),
`analyse_samples` (519-527), `pair_with_tests` (530-537) and `add_pairing` (540-557).

The theorem is `cell_centre.pairing`. It joins the contracts of these four functions.

Conclusion 3 of the page has no Lean. Line 537 takes the larger of the old `"weight_error"` and `z_error`, two doubles
of Python; `z_error` is tested to be finite (`orbit/cell_grid.py:298-299`). Nothing is rounded there.

Not in Lean, because it moves numbers and rounds nothing: the loop over the blocks and over the components, the order of
the entries in a row (stated here by `cell_centre.row`), the places of the chunks of keys (`place`), the buffers that
start as zeros, and which expression the plan hands to the kernel.

The theorem takes as the hypothesis `y_encl` that the balls of the kernel enclose `F_()` at the samples (the page,
Why 1), as `cell_centre.contract` does with `F_encl`. `BoxCentreSamples.lean` has both theorems without it.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd1b Common

namespace orbit.box

/-! ## How the program forms and lays out the arrays -/

/-- A node of the slab: a block and a node of this block. -/
abbrev cell_centre.Node {Bk : ℕ} (sz : Fin Bk → ℕ) : Type := Σ b : Fin Bk, Fin (sz b)

/-- Lines 508-510 for one test field, component `c`, node and key `h`: the ball `(x · mult) · w`, where `w` is the
weight `W°` for `c = 0` and the ball of `W° · q̂` else. -/
noncomputable def cell_centre.z_ball (M : ArithModel) (x : ComplexBall) (h : Label) (w q : RealBall) (c : Fin 3) :
    ComplexBall :=
  if c = 0 then
    BallOf.mul M (k₁ := .complex) (k₂ := .real)
      (BallOf.mul M (k₁ := .complex) (k₂ := .real) x (BallOf.point (k := .real) (lit M (Label.mult h)))) w
  else
    BallOf.mul M (k₁ := .complex) (k₂ := .real)
      (BallOf.mul M (k₁ := .complex) (k₂ := .real) x (BallOf.point (k := .real) (lit M (Label.mult h))))
      (BallOf.mul M (k₁ := .real) (k₂ := .real) w q)

/-- Real part (`p = 0`) or imaginary part of a stored complex number (`view_as_real`). -/
def cell_centre.word (p : Fin 2) (z : ComplexF) : Float64Val := if p = 0 then z.1 else z.2

/-- The matrix `zt[2]` of line 516: column `(key, part)`. -/
def cell_centre.matrix {nS nk : ℕ} (D : Fin nS → Fin nk → ComplexF) : Fin nS → Fin (nk * 2) → Float64Val :=
  fun s col => cell_centre.word (finProdFinEquiv.symm col).2 (D s (finProdFinEquiv.symm col).1)

/-- `flatten(1)` of an array (component, node, key, real or imaginary part), lines 533 and 536. -/
def cell_centre.row {s nk : ℕ} (v : Fin 3 → Fin s → Fin nk → Fin 2 → Float64Val) :
    Fin (3 * s * (nk * 2)) → Float64Val := fun l =>
  v (finProdFinEquiv.symm (finProdFinEquiv.symm l).1).1 (finProdFinEquiv.symm (finProdFinEquiv.symm l).1).2
    (finProdFinEquiv.symm (finProdFinEquiv.symm l).2).1 (finProdFinEquiv.symm (finProdFinEquiv.symm l).2).2

/-- `flatten(1)` of an array (component, node), lines 534 and 535. -/
def cell_centre.pieces {s : ℕ} (e : Fin 3 → Fin s → Float64Val) : Fin (3 * s) → Float64Val :=
  fun i => e (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

/-- The row of the samples of one block. -/
def cell_centre.ampRow {s nk : ℕ} (amp : Fin 3 → Fin s → Fin (nk * 2) → Float64Val) :
    Fin (3 * s * (nk * 2)) → Float64Val :=
  cell_centre.row fun c ν k p => amp c ν (finProdFinEquiv (k, p))

/-- Lines 500-512 for one test field, component and node: the array over the `nk` keys starts as zeros, and the chunks
are written to their places. `place` sends an entry of a chunk to its key; a key without a piece keeps 0. -/
noncomputable def cell_centre.keyArray {Kc nk : ℕ} {size : Fin Kc → ℕ} (place : (Σ k, Fin (size k)) → Fin nk)
    (Z : (k : Fin Kc) → Fin (size k) → ComplexF) : Fin nk → ComplexF :=
  Function.extend place (fun x => Z x.1 x.2) fun _ => (float64Zero, float64Zero)

/-- The row of one test field on one block. -/
def cell_centre.testRow {s nk : ℕ} (Z : Fin 3 → Fin s → Fin nk → ComplexF) : Fin (3 * s * (nk * 2)) → Float64Val :=
  cell_centre.row fun c ν m p => cell_centre.word p (Z c ν m)

/-- The sample `s` of the `N1 × N2` angles. -/
noncomputable def cell_centre.angle (N1 N2 : ℕ) (s : Fin (N1 * N2)) : ℝ × ℝ :=
  (2 * Real.pi * ((finProdFinEquiv.symm s).1 : ℕ) / N1, 2 * Real.pi * ((finProdFinEquiv.symm s).2 : ℕ) / N2)

/-- `W°_ν · mean(F · ζ)` at one node: `F · ζ = F₀ζ₀ + q̂ (F₁ζ₁ + F₂ζ₂)`, the mean over the two angles. `KF`, `Af`:
the keys and amplitudes of the components of `F_()`; `Kz`, `ζ`: those of one test field. -/
noncomputable def cell_centre.value (KF Kz : List Label) (W q : ℝ) (Af ζ : Fin 3 → Label → ℂ) : ℝ :=
  W * torus_mean fun a1 a2 => ∑ c : Fin 3, (if c = 0 then 1 else q) *
    (modeSum KF (Af c) (a1, a2) * modeSum Kz (ζ c) (a1, a2))

/-! ## Small facts about the results of the calls, read from their steps -/

private lemma sqrt_nni (M : ArithModel) (v : Float64Val) : NonNegOrInf (M.sqrt_rn v) := by
  refine ⟨fun h => ?_, fun h => by rw [sqrt_rn_val M h]; exact rn_nonneg M (Real.sqrt_nonneg _)⟩
  rw [M.sqrt_rn_eq] at h
  rcases v with ⟨x, hx⟩ | _ | _ | _
  · dsimp only at h
    split at h
    · unfold roundRNVal at h
      split at h
      · cases h
      rename_i h3
      split at h
      · cases h
      rename_i h4
      have h5 : Real.sqrt x = 0 := le_antisymm (not_lt.1 h4) (Real.sqrt_nonneg _)
      exact h3 (by rw [h5, rn_zero, abs_zero]; exact omegaMax_nonneg)
    · cases h
  all_goals cases h

/-- The error lengths of `pair_with_tests` are `+∞`, not a number, or `≥ 0`. -/
theorem cell_centre.lengths_nonneg (M : ArithModel) {R J P : ℕ} {err2 : Fin R → Fin P → Float64Val}
    {z2 : Fin J → Fin P → Float64Val} {ea : Fin R → Float64Val} {ec : Fin J → Float64Val}
    (result : (ea, ec) ∈ pair_with_tests M err2 z2) : (∀ i, NonNegOrInf (ea i)) ∧ ∀ j, NonNegOrInf (ec j) := by
  rw [pair_with_tests_def] at result
  obtain ⟨z', hz, result⟩ := Prog.mem_bind.1 result
  obtain ⟨a', ha, result⟩ := Prog.mem_bind.1 result
  rw [Prog.mem_pure] at result
  simp only [Prod.mk.injEq] at result
  obtain ⟨rfl, rfl⟩ := result
  refine ⟨fun i => ?_, fun j => ?_⟩
  · obtain ⟨s, -, h⟩ := Prog.mem_bind.1 (ha i)
    rw [Prog.mem_pure] at h
    rw [h]
    exact sqrt_nni M s
  · obtain ⟨s, -, h⟩ := Prog.mem_bind.1 (hz j)
    rw [Prog.mem_pure] at h
    rw [h]
    exact sqrt_nni M s

/-- `err2` of `analyse_samples` is a rounded square, also if the matrix is wrong. -/
theorem cell_centre.err2_nonneg (M M0 : ArithModel) (lastError : List Bool → Prog ℤ) {R nS K : ℕ}
    {y : Fin R → Fin nS → RealBall} {D : Fin nS → Fin (K * 2) → Float64Val}
    {amp : Fin R → Fin (K * 2) → Float64Val} {err2 : Fin R → Float64Val}
    (result : (amp, err2) ∈ analyse_samples M M0 lastError y D) (ν : Fin R) : NonNegOrInf (err2 ν) := by
  rw [analyse_samples_def] at result
  simp only [Prog.mem_bind, Prog.mem_pure] at result
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := result
  simp only [Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  exact nonNegOrInf_sq M _

/-- The matrix that `test_field_analysis` returns: the high words. -/
theorem cell_centre.matrix_eq (M : ArithModel) {Kc P nk : ℕ} {size : Fin Kc → ℕ}
    {b : (k : Fin Kc) → Fin (size k) → ComplexBall} {T : Fin P → Fin nk → ComplexBall}
    {Z : (k : Fin Kc) → Fin (size k) → ComplexF} {D : Fin P → Fin nk → ComplexF} {e2 : Float64Val}
    (result : (Z, D, e2) ∈ test_field_analysis M b T) : D = fun s j => ((T s j).hi, (T s j).ihi) := by
  rw [test_field_analysis_def] at result
  obtain ⟨_, _, result⟩ := Prog.mem_bind.1 result
  obtain ⟨_, _, result⟩ := Prog.mem_bind.1 result
  obtain ⟨_, _, result⟩ := Prog.mem_bind.1 result
  obtain ⟨_, _, result⟩ := Prog.mem_bind.1 result
  rw [Prog.mem_pure] at result
  simp only [Prod.mk.injEq] at result
  exact result.2.1

/-- The test of line 546: a result of `add_pairing` has rows of fewer than `2·10⁸` entries. -/
theorem cell_centre.row_short (M M0 : ArithModel) (lastError : List Bool → Prog ℤ) {R J n Nout : ℕ}
    {a : Fin R → Fin n → Float64Val} {err_a : Fin R → Float64Val} {c : Fin J → Fin n → Float64Val}
    {err_c : Fin J → Float64Val} {rows : Fin R → Fin Nout} {acc out : Fin Nout → Fin J → Float64Val × Float64Val}
    (result : out ∈ add_pairing M M0 lastError a err_a c err_c rows acc) : n < 2 * 10 ^ 8 := by
  rw [add_pairing_def] at result
  simp only [Prog.mem_bind, Prog.mem_require] at result
  obtain ⟨_, short, _⟩ := result
  exact short

/-! ## The mean over the samples of a product -/

private lemma wave_add' (k l : ℤ × ℤ) (a1 a2 : ℝ) : wave (k + l) a1 a2 = wave k a1 a2 * wave l a1 a2 := by
  simp only [wave, Prod.fst_add, Prod.snd_add, Int.cast_add, mul_add, add_mul, Complex.exp_add]
  ring

private lemma wave_sub' (k l : ℤ × ℤ) (a1 a2 : ℝ) :
    wave (k - l) a1 a2 = wave k a1 a2 * (starRingEnd ℂ) (wave l a1 a2) := by
  have e : (starRingEnd ℂ) (wave l a1 a2) = wave (-l) a1 a2 := by
    simp only [wave, map_mul, ← Complex.exp_conj, Complex.conj_I, Complex.conj_ofReal, map_intCast, Prod.fst_neg,
      Prod.snd_neg, Int.cast_neg, neg_mul, mul_neg]
  rw [e, sub_eq_add_neg, wave_add']

/-- The product of the real functions of two key lists is sampled exactly if `|k_i| + |l_i| < N_i`. -/
theorem cell_centre.sampleExact_mul {N1 N2 : ℕ} (N1pos : 0 < N1) (N2pos : 0 < N2) (K L : List Label)
    (nodupK : K.Nodup) (nodupL : L.Nodup)
    (resolved : ∀ k ∈ K, ∀ l ∈ L, |k.1| + |l.1| < N1 ∧ |k.2| + |l.2| < N2) (A B : Label → ℂ) :
    SampleExact N1 N2 (fun a1 a2 => modeSum K A (a1, a2) * modeSum L B (a1, a2)) := by
  have e : (fun a1 a2 => modeSum K A (a1, a2) * modeSum L B (a1, a2)) = fun a1 a2 =>
      ∑ k ∈ K.toFinset, ∑ l ∈ L.toFinset,
      (((k.mult : ℝ) * (l.mult : ℝ) / 2) * ((A k * B l) * wave (k + l) a1 a2).re +
        ((k.mult : ℝ) * (l.mult : ℝ) / 2) * ((A k * (starRingEnd ℂ) (B l)) * wave (k - l) a1 a2).re) := by
    funext a1 a2
    rw [modeSum_waves K nodupK, modeSum_waves L nodupL, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    have pr : ∀ X Y : ℂ, X.re * Y.re = ((X * Y).re + (X * (starRingEnd ℂ) Y).re) / 2 := by
      intro X Y
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    have e1 : A k * B l * wave (k + l) a1 a2 = (A k * wave k a1 a2) * (B l * wave l a1 a2) := by
      rw [wave_add']; ring
    have e2 : A k * (starRingEnd ℂ) (B l) * wave (k - l) a1 a2
        = (A k * wave k a1 a2) * (starRingEnd ℂ) (B l * wave l a1 a2) := by simp only [wave_sub', map_mul]; ring
    rw [e1, e2, mul_mul_mul_comm, pr]
    ring
  rw [e]
  refine SampleExact.sum _ _ fun k hk => SampleExact.sum _ _ fun l hl => ?_
  have r := resolved k (List.mem_toFinset.1 hk) l (List.mem_toFinset.1 hl)
  have a1 := abs_add_le k.1 l.1
  have a2 := abs_add_le k.2 l.2
  have s1 := abs_sub k.1 l.1
  have s2 := abs_sub k.2 l.2
  refine SampleExact.add (SampleExact.const_mul _ ?_) (SampleExact.const_mul _ ?_)
  · refine sampleExact_wave N1pos N2pos _ _ ?_ ?_
    · simp only [Prod.fst_add]; omega
    · simp only [Prod.snd_add]; omega
  · refine sampleExact_wave N1pos N2pos _ _ ?_ ?_
    · simp only [Prod.fst_sub]; omega
    · simp only [Prod.snd_sub]; omega

/-- The mean over the samples, numbered as in the arrays of the program, is the mean over the torus. -/
theorem cell_centre.mean_samples {N1 N2 : ℕ} {H : ℝ → ℝ → ℝ} (h : SampleExact N1 N2 H) :
    (∑ s : Fin (N1 * N2), H (cell_centre.angle N1 N2 s).1 (cell_centre.angle N1 N2 s).2) / ((N1 * N2 : ℕ) : ℝ)
      = torus_mean H := by
  rw [← h.2]
  exact congrArg (· / _) (finProdFinEquiv.symm.sum_comp fun s : Fin N1 × Fin N2 =>
    H (2 * Real.pi * (s.1 : ℕ) / N1) (2 * Real.pi * (s.2 : ℕ) / N2))

private lemma conj_entry (N1 N2 : ℕ) (j : ℤ × ℤ) (s : Fin (N1 * N2)) :
    (starRingEnd ℂ) (orbit.torus.entry N1 N2 j (finProdFinEquiv.symm s).1.val (finProdFinEquiv.symm s).2.val)
      = wave j (cell_centre.angle N1 N2 s).1 (cell_centre.angle N1 N2 s).2 := by
  unfold orbit.torus.entry wave cell_centre.angle
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  rw [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private lemma modeSum_ofFn {n : ℕ} (key : Fin n → Label) (Z : Label → ℂ) (a1 a2 : ℝ) :
    modeSum (List.ofFn key) Z (a1, a2) = ∑ m, ((key m).mult : ℝ) * (Z (key m) * wave (key m) a1 a2).re := by
  unfold modeSum
  rw [List.map_ofFn, List.sum_ofFn]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Function.comp, wave]
  rw [← Complex.exp_add]
  congr 4
  ring

/-- Conclusion 4 of `test_field_analysis` for one component and node: the scalar product of the coefficients of the
real function `F` with the weighted amplitudes is `w` times the mean of `F · ζ` over the samples. -/
private lemma coeff_pairing {ns nk : ℕ} (key : Fin nk → Label) (F a1 a2 : Fin ns → ℝ) (Z : Label → ℂ) (w : ℝ)
    (E : Fin nk → Fin ns → ℂ) (hE : ∀ m s, (starRingEnd ℂ) (E m s) = wave (key m) (a1 s) (a2 s)) :
    ∑ m, ∑ p : Fin 2, part p (((ns : ℕ) : ℂ)⁻¹ * ∑ s, (F s : ℂ) * E m s)
        * part p (Z (key m) * ((key m).mult : ℂ) * (w : ℂ))
      = w * ((∑ s, F s * modeSum (List.ofFn key) Z (a1 s, a2 s)) / (ns : ℝ)) := by
  have dot : ∀ x z : ℂ, ∑ p : Fin 2, part p x * part p z = (z * (starRingEnd ℂ) x).re := by
    intro x z
    rw [Fin.sum_univ_two]
    simp [part, Complex.mul_re]
    ring
  have one : ∀ m, ∑ p : Fin 2, part p (((ns : ℕ) : ℂ)⁻¹ * ∑ s, (F s : ℂ) * E m s)
        * part p (Z (key m) * ((key m).mult : ℂ) * (w : ℂ))
      = ∑ s, w / (ns : ℝ) * F s * (((key m).mult : ℝ) * (Z (key m) * wave (key m) (a1 s) (a2 s)).re) := by
    intro m
    have e : Z (key m) * ((key m).mult : ℂ) * (w : ℂ) * (starRingEnd ℂ) (((ns : ℕ) : ℂ)⁻¹ * ∑ s, (F s : ℂ) * E m s)
        = ∑ s, ((w / (ns : ℝ) * F s * ((key m).mult : ℝ) : ℝ) : ℂ) * (Z (key m) * wave (key m) (a1 s) (a2 s)) := by
      rw [map_mul, map_inv₀, map_natCast, map_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_mul, Complex.conj_ofReal, hE]
      push_cast
      ring
    rw [dot, e, Complex.re_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Complex.re_ofReal_mul]
    ring
  rw [Finset.sum_congr rfl fun m _ => one m, Finset.sum_comm, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [modeSum_ofFn, ← Finset.mul_sum]
  ring

/-! ## The rows -/

private lemma sum_blocks {s t : ℕ} (g : Fin (s * t) →
    ℝ) : ∑ l, g l = ∑ i : Fin s, ∑ c : Fin t, g (finProdFinEquiv (i, c)) := by
  rw [← finProdFinEquiv.sum_comp g, Fintype.sum_prod_type]

private lemma l2_blocks {s t : ℕ} (g : Fin (s * t) → ℝ) :
    l2 g = l2 (fun i : Fin s => l2 (fun c : Fin t => g (finProdFinEquiv (i, c)))) := by
  unfold l2
  rw [sum_blocks]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm)

private lemma row_apply {s nk : ℕ} (v : Fin 3 → Fin s → Fin nk → Fin 2 → Float64Val) (i : Fin (3 * s))
    (m : Fin nk) (p : Fin 2) :
    cell_centre.row v (finProdFinEquiv (i, finProdFinEquiv (m, p)))
      = v (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 m p := by
  simp only [cell_centre.row, Equiv.symm_apply_apply]

private lemma part_val (p : Fin 2) (z : ComplexF) : part p (ComplexF.val z) = (cell_centre.word p z).val := by
  fin_cases p <;> simp [part, cell_centre.word, ComplexF.val]

private lemma sum_part_sq (z : ℂ) : ∑ p : Fin 2, part p z ^ 2 = ‖z‖ ^ 2 := by
  rw [Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply]
  simp [part, sq]

/-- The small numbers of the two constants: `√(3s) · B ≤ 9·10⁻¹⁵⁸`. -/
private lemma small_b {x B : ℝ} (x1 : x ≤ 10 ^ 4) (B0 : 0 ≤ B) (B1 : B ≤ 9 / 10 ^ 162) : x * B ≤ 9 / 10 ^ 158 := by
  refine (mul_le_mul x1 B1 B0 (by positivity)).trans_eq ?_
  have e : (10 : ℝ) ^ 162 = 10 ^ 4 * 10 ^ 158 := by rw [← pow_add]
  rw [e]
  field_simp

private lemma two535 : (2 : ℝ) ^ (-535 : ℤ) ≤ 9 / 10 ^ 162 := by
  have h : (10 : ℝ) ^ 81 * 10 ^ 81 ≤ 9 * (2 ^ 250 * 2 ^ 250 * 2 ^ 35) := by norm_num
  have e1 : (10 : ℝ) ^ 162 = 10 ^ 81 * 10 ^ 81 := by rw [← pow_add]
  have e2 : (2 : ℝ) ^ (-535 : ℤ) = 1 / (2 ^ 250 * 2 ^ 250 * 2 ^ 35) := by
    rw [← pow_add, ← pow_add, zpow_neg, one_div]
    rfl
  rw [e2, e1, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact h

/-! ## Conclusion 2 for one block -/

/-- `cell_centre`, conclusion 2 for one block of `s` nodes. The names are those of `cell_centre.pairing`; `acc` is the
table before the block and `out` after it. -/
theorem cell_centre.block (M M0 : ArithModel) (lastError : List Bool → Prog ℤ) {J nk N1 N2 s : ℕ}
    {Kc : Fin J → Fin 3 → ℕ} {size : (j : Fin J) → (c : Fin 3) → Fin (Kc j c) → ℕ}
    (key : Fin nk → Label) (KF : List Label) (e_slots : Finset (Fin 3))
    (Af : Fin 3 → Fin s → Label → ℂ) (ζ : Fin J → Fin 3 → Fin s → Label → ℂ) (W q : Fin s → ℝ)
    (nonempty : 0 < N1 * N2) (samples : N1 * N2 ≤ 10 ^ 6) (some_key : 0 < nk) (keys_le : nk ≤ 40401)
    (chunks : ∀ j c k, 0 < size j c k)
    (place : (j : Fin J) → (c : Fin 3) → (Σ k : Fin (Kc j c), Fin (size j c k)) → Fin nk)
    (place_inj : ∀ j c, Function.Injective (place j c))
    (keys : Function.Injective key) (resolved : ∀ m, 2 * |(key m).1| < N1 ∧ 2 * |(key m).2| < N2)
    (rowKeys : KF.Nodup) (degree : ∀ h ∈ KF, ∀ m, |h.1| + |(key m).1| < N1 ∧ |h.2| + |(key m).2| < N2)
    (formally_zero : ∀ c, c ∉ e_slots → ∀ ν, ∀ h ∈ KF, Af c ν h = 0)
    (no_piece : ∀ j c ν m, m ∉ Set.range (place j c) → ζ j c ν (key m) = 0)
    {y : Fin 3 → Fin s → Fin (N1 * N2) → RealBall}
    (y_encl : ∀ c ∈ e_slots, ∀ ν t, Encloses (y c ν t) (modeSum KF (Af c ν) (cell_centre.angle N1 N2 t)))
    {zb : (j : Fin J) → (c : Fin 3) → Fin s → (k : Fin (Kc j c)) → Fin (size j c k) → ComplexBall}
    (zb_encl : ∀ j c ν k m, EnclosesC (zb j c ν k m) (ζ j c ν (key (place j c ⟨k, m⟩))))
    {wb qb : Fin s → RealBall} (wb_encl : ∀ ν, Encloses (wb ν) (W ν)) (qb_encl : ∀ ν, Encloses (qb ν) (q ν))
    {T : Fin (N1 * N2) → Fin nk → ComplexBall}
    (T_encl : ∀ t m, EnclosesC (T t m)
      (orbit.torus.entry N1 N2 (key m) (finProdFinEquiv.symm t).1.val (finProdFinEquiv.symm t).2.val))
    (last : ∀ l r, r ∈ lastError (l ++ [false]) → r ≠ 0) (kept : ∀ r, r ∈ lastError [false, true] → r ≠ 0)
    {D : Fin (N1 * N2) → Fin nk → ComplexF}
    {Zh : (j : Fin J) → (c : Fin 3) → Fin s → (k : Fin (Kc j c)) → Fin (size j c k) → ComplexF}
    {z2 : Fin J → Fin 3 → Fin s → Float64Val}
    (tests : ∀ j c ν, (Zh j c ν, D, z2 j c ν) ∈ test_field_analysis M
      (fun k m => cell_centre.z_ball M (zb j c ν k m) (key (place j c ⟨k, m⟩)) (wb ν) (qb ν) c) T)
    {amp : Fin 3 → Fin s → Fin (nk * 2) → Float64Val} {err2 : Fin 3 → Fin s → Float64Val}
    (analyses : ∀ c ∈ e_slots, (amp c, err2 c) ∈ analyse_samples M M0 lastError (y c) (cell_centre.matrix D))
    (zeros : ∀ c, c ∉ e_slots → amp c = (fun _ _ => float64Zero) ∧ err2 c = fun _ => float64Zero)
    {ea : Fin 1 → Float64Val} {ec : Fin J → Float64Val}
    (pairs : (ea, ec) ∈ pair_with_tests M (fun _ : Fin 1 => cell_centre.pieces err2)
      (fun j => cell_centre.pieces (z2 j)))
    {acc out : Fin 1 → Fin J → Float64Val × Float64Val}
    (add : out ∈ add_pairing M M0 lastError (fun _ : Fin 1 => cell_centre.ampRow amp) ea
      (fun j => cell_centre.testRow (fun c ν => cell_centre.keyArray (place j c) (Zh j c ν))) ec id acc)
    (start : ∀ j, NonNegOrInf (acc 0 j).2)
    (j : Fin J) :
    NonNegOrInf (out 0 j).2 ∧
    ((out 0 j).2.IsFin → (acc 0 j).2.IsFin ∧ (out 0 j).1.IsFin ∧ (acc 0 j).2.val ≤ (out 0 j).2.val ∧
      ∀ L : ℝ, 1 ≤ L →
        ((ea 0).val < 2 / 10 ^ 149 → l2 (fun l => (cell_centre.ampRow amp l).val) < 1 / 10 ^ 132 →
          l2 (fun l => (cell_centre.testRow (fun c ν => cell_centre.keyArray (place j c) (Zh j c ν)) l).val) ≤ L ∧
              (ec j).val ≤ L) →
        ((ec j).val < 2 / 10 ^ 149 →
            l2 (fun l => (cell_centre.testRow (fun c ν => cell_centre.keyArray (place j c) (Zh j c ν)) l).val)
              < 1 / 10 ^ 132 →
          l2 (fun l => (cell_centre.ampRow amp l).val) ≤ L ∧ (ea 0).val ≤ L) →
        ∃ loss : ℝ, 0 ≤ loss ∧ loss ≤ 7 * L / 10 ^ 157 ∧
          (¬ ((ea 0).val < 2 / 10 ^ 149 ∧ l2 (fun l => (cell_centre.ampRow amp l).val) < 1 / 10 ^ 132) →
            ¬ ((ec j).val < 2 / 10 ^ 149 ∧
                l2 (fun l => (cell_centre.testRow (fun c ν => cell_centre.keyArray (place j c) (Zh j c ν)) l).val)
                  < 1 / 10 ^ 132) →
            loss = 0) ∧
          ∀ S lam : ℝ, |S - (acc 0 j).1.val| ≤ (1 - 3 / 10 ^ 7) * (acc 0 j).2.val + lam →
            |S + (∑ ν, cell_centre.value KF (List.ofFn key) (W ν) (q ν) (fun c => Af c ν) (fun c => ζ j c ν))
              - (out 0 j).1.val| ≤ (1 - 3 / 10 ^ 7) * (out 0 j).2.val + lam + loss) := by
  have u0 := u_nonneg
  have N1pos : 0 < N1 := Nat.pos_of_mul_pos_right nonempty
  have N2pos : 0 < N2 := Nat.pos_of_mul_pos_left nonempty
  have nonneg := cell_centre.lengths_nonneg M pairs
  have h := (add_pairing.contract M M0 lastError add Function.injective_id last kept nonneg.1 nonneg.2
    (fun i j => by rw [Subsingleton.elim i 0]; exact start j)).2 0 j
  simp only [id_eq] at h
  refine ⟨h.1, fun fin => ?_⟩
  obtain ⟨-, f2, f3, fea, fec, fa, fc, le, rest⟩ := h.2 fin
  refine ⟨f2, f3, le, fun L L1 ta tc => ?_⟩
  have short : 3 * s * (nk * 2) < 2 * 10 ^ 8 := cell_centre.row_short M M0 lastError add
  have three : 3 * s * 2 ≤ 3 * s * (nk * 2) := Nat.mul_le_mul_left _ (by omega)
  have s3 : 3 * s ≤ 10 ^ 8 := by omega
  have s3k : 3 * s * nk ≤ 10 ^ 8 := by
    have e : 3 * s * (nk * 2) = 3 * s * nk * 2 := by ring
    omega
  have root4 : ∀ n : ℕ, n ≤ 10 ^ 8 → Real.sqrt n ≤ 10 ^ 4 := fun n hn => by
    rw [Real.sqrt_le_left (by positivity), ← pow_mul]
    exact_mod_cast hn
  -- the exact weighted amplitudes and the balls of line 510
  let g : Fin 3 → Fin s → ℝ := fun c ν => if c = 0 then 1 else q ν
  let Z : Fin J → Fin 3 → Fin s → Label → ℂ := fun j c ν h => ζ j c ν h * (h.mult : ℂ) * ((W ν * g c ν : ℝ) : ℂ)
  have ballZ : ∀ j c ν k m, EnclosesC
      (cell_centre.z_ball M (zb j c ν k m) (key (place j c ⟨k, m⟩)) (wb ν) (qb ν) c)
      (Z j c ν (key (place j c ⟨k, m⟩))) := by
    intro j c ν k m
    set h := key (place j c ⟨k, m⟩) with hh
    have x : BallOf.Encloses (k := .complex) (zb j c ν k m) (ζ j c ν h) := zb_encl j c ν k m
    have mm : BallOf.Encloses (k := .real) (BallOf.point (k := .real) (lit M (Label.mult h))) (h.mult : ℂ) := by
      have e := BallOf.point_encloses (k := .real) (lit M (Label.mult h))
      have v : (lit M (Label.mult h)).val = (h.mult : ℝ) :=
        (lit_exact M (isFloat64_natCast (n := h.mult) (by unfold Label.mult; split <;> norm_num))).2
      have v' : NumOf.val (k := .real) (lit M (Label.mult h)) = (h.mult : ℂ) := by
        simp only [NumOf.val]
        rw [v, Complex.ofReal_natCast]
      rwa [v'] at e
    have w : BallOf.Encloses (k := .real) (wb ν) (W ν : ℂ) := ⟨by simpa using wb_encl ν, by simp⟩
    have qq : BallOf.Encloses (k := .real) (qb ν) (q ν : ℂ) := ⟨by simpa using qb_encl ν, by simp⟩
    have xm := BallOf.mul_encloses M x mm
    have first : c = 0 → BallOf.Encloses (k := .complex) (cell_centre.z_ball M (zb j c ν k m) h (wb ν) (qb ν) c)
        (ζ j c ν h * (h.mult : ℂ) * (W ν : ℂ)) := fun hc => by
      subst hc
      exact BallOf.mul_encloses M xm w
    have other : c ≠ 0 → BallOf.Encloses (k := .complex) (cell_centre.z_ball M (zb j c ν k m) h (wb ν) (qb ν) c)
        (ζ j c ν h * (h.mult : ℂ) * ((W ν : ℂ) * (q ν : ℂ))) := fun hc => by
      obtain rfl | rfl : c = 1 ∨ c = 2 := by omega
      · exact BallOf.mul_encloses M xm (BallOf.mul_encloses M w qq)
      · exact BallOf.mul_encloses M xm (BallOf.mul_encloses M w qq)
    change BallOf.Encloses (k := .complex) _ (ζ j c ν h * (h.mult : ℂ) * ((W ν * g c ν : ℝ) : ℂ))
    by_cases hc : c = 0
    · have e : (W ν * g c ν : ℝ) = W ν := by simp only [g, if_pos hc, mul_one]
      rw [e]
      exact first hc
    · have e : (W ν * g c ν : ℝ) = W ν * q ν := by simp only [g, if_neg hc]
      rw [e, Complex.ofReal_mul]
      exact other hc
  -- the number of entries of the chunks of one component
  have count : ∀ j c, (∑ k, size j c k) ≤ nk := by
    intro j c
    have h := Fintype.card_le_of_injective _ (place_inj j c)
    simpa [Fintype.card_sigma] using h
  have tf := fun j c ν => test_field_analysis.contract M _ T
    (fun k m => Z j c ν (key (place j c ⟨k, m⟩)))
    (fun t m => orbit.torus.entry N1 N2 (key m) (finProdFinEquiv.symm t).1.val (finProdFinEquiv.symm t).2.val)
    (chunks j c) ((count j c).trans (keys_le.trans (by norm_num))) (ballZ j c ν) T_encl (tests j c ν)
  have errnn : ∀ c ν, NonNegOrInf (err2 c ν) := by
    intro c ν
    by_cases hc : c ∈ e_slots
    · exact cell_centre.err2_nonneg M M0 lastError (analyses c hc) ν
    · rw [(zeros c hc).2]; exact nonNegOrInf_zero
  have pw := pair_with_tests.contract M (fun _ : Fin 1 => cell_centre.pieces err2)
    (fun j => cell_centre.pieces (z2 j)) s3 (fun _ _ => errnn _ _) (fun _ _ => (tf _ _ _).1) pairs
  -- the rows of the test field
  set γ : Fin (3 * s * (nk * 2)) → ℝ := fun l =>
    part (finProdFinEquiv.symm (finProdFinEquiv.symm l).2).2
      (Z j (finProdFinEquiv.symm (finProdFinEquiv.symm l).1).1 (finProdFinEquiv.symm (finProdFinEquiv.symm l).1).2
        (key (finProdFinEquiv.symm (finProdFinEquiv.symm l).2).1)) with hγ
  have γ_apply : ∀ (i : Fin (3 * s)) (m : Fin nk) (p : Fin 2),
      γ (finProdFinEquiv (i, finProdFinEquiv (m, p)))
        = part p (Z j (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 (key m)) := by
    intro i m p
    simp only [hγ, Equiv.symm_apply_apply]
  have written : ∀ c ν x, cell_centre.keyArray (place j c) (Zh j c ν) (place j c x) = Zh j c ν x.1 x.2 :=
    fun c ν x => (place_inj j c).extend_apply _ _ x
  have Zfin : ∀ c ν k m, (Zh j c ν k m).IsFin := by
    intro c ν k m
    have one : ∀ p, (cell_centre.word p (Zh j c ν k m)).IsFin := by
      intro p
      have := fc (finProdFinEquiv (finProdFinEquiv (c, ν), finProdFinEquiv (place j c ⟨k, m⟩, p)))
      unfold cell_centre.testRow at this
      rw [row_apply] at this
      have e : finProdFinEquiv.symm (finProdFinEquiv (c, ν)) = (c, ν) := Equiv.symm_apply_apply _ _
      rw [e] at this
      dsimp only at this
      rwa [written] at this
    exact ⟨one 0, one 1⟩
  let δc : Fin (3 * s) → ℝ := fun i => l2 (fun col : Fin (nk * 2) =>
    (cell_centre.testRow (fun c ν => cell_centre.keyArray (place j c) (Zh j c ν)) (finProdFinEquiv
        (i, col))).val - γ (finProdFinEquiv (i, col)))
  have kR : (nk : ℝ) ≤ 40401 := by exact_mod_cast keys_le
  have test := pw.2 j δc (1 + ((nk : ℝ) + 9) * u) (Real.sqrt (nk : ℝ) * 2 ^ (-536 : ℤ))
    (fun _ => l2_nonneg _) (by positivity)
    (by
      have : ((nk : ℝ) + 9) * u ≤ 1 / 10 ^ 9 :=
        le_trans (mul_le_mul_of_nonneg_right (by linarith : (nk : ℝ) + 9 ≤ 40410) u0) (by unfold u; norm_num)
      linarith)
    (by positivity)
    (by
      rw [← mul_assoc, ← Real.sqrt_mul (Nat.cast_nonneg _), ← Nat.cast_mul]
      exact small_b (root4 _ s3k) (by positivity) ((pow2_le (by norm_num)).trans two535))
    (fun e2fin i => by
      set c := (finProdFinEquiv.symm i).1 with hc
      set ν := (finProdFinEquiv.symm i).2 with hν
      have ef : (z2 j c ν).IsFin := e2fin i
      have h := (((tf j c ν).2 ef).1 (fun k m => Zfin c ν k m))
      have eq : δc i = l2 (fun x : Σ k : Fin (Kc j c), Fin (size j c k) =>
          ‖(Zh j c ν x.1 x.2).val - Z j c ν (key (place j c ⟨x.1, x.2⟩))‖) := by
        unfold δc l2
        congr 1
        rw [sum_blocks]
        have one : ∀ m : Fin nk, ∑ p : Fin 2,
            ((cell_centre.testRow (fun c ν => cell_centre.keyArray (place j c) (Zh j c ν))
                (finProdFinEquiv (i, finProdFinEquiv (m, p)))).val
              - γ (finProdFinEquiv (i, finProdFinEquiv (m, p)))) ^ 2
            = ‖(cell_centre.keyArray (place j c) (Zh j c ν) m).val - Z j c ν (key m)‖ ^ 2 := by
          intro m
          rw [← sum_part_sq]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [γ_apply]
          unfold cell_centre.testRow
          have sub : ∀ x z : ℂ, part p (x - z) = part p x - part p z := fun x z => by
            unfold part
            split_ifs <;> simp
          rw [row_apply, sub, part_val]
        rw [Finset.sum_congr rfl fun m _ => one m]
        symm
        refine Fintype.sum_of_injective (place j c) (place_inj j c) _ _ (fun m hm => ?_) fun x => ?_
        · have zero : cell_centre.keyArray (place j c) (Zh j c ν) m = (float64Zero, float64Zero) :=
            Function.extend_apply' _ _ _ (by simpa [Set.mem_range] using hm)
          have val : ComplexF.val (float64Zero, float64Zero) = 0 := by
            apply Complex.ext <;> simp [ComplexF.val, float64Zero, Float64Val.val]
          have Z0 : Z j c ν (key m) = 0 := by simp only [Z, no_piece j c ν m hm, zero_mul]
          rw [zero, val, Z0, sub_zero, norm_zero, zero_pow two_ne_zero]
        · rw [written]
      rw [eq]
      have small : ((∑ k, size j c k : ℕ) : ℝ) ≤ (nk : ℝ) := by exact_mod_cast count j c
      refine h.trans (add_le_add (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt small) (by positivity)))
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (add_le_add small le_rfl) u0)) fec
  have dist_c : l2 (fun l => (cell_centre.testRow (fun c ν => cell_centre.keyArray (place j c) (Zh j c ν)) l).val - γ l)
      ≤ (1 + 2 / 10 ^ 8) * (ec j).val + 1 / 10 ^ 157 := by
    rw [l2_blocks]
    exact test.2
  have z2fin : ∀ c ν, (z2 j c ν).IsFin := by
    intro c ν
    have := test.1 (finProdFinEquiv (c, ν))
    simpa only [cell_centre.pieces, Equiv.symm_apply_apply] using this
  -- the matrix is good, if the block has a node
  have Dgood : ∀ (_ : Fin s) (t : Fin (N1 * N2)) (m : Fin nk),
      (cell_centre.matrix D t (finProdFinEquiv (m, 0))).IsFin →
      (cell_centre.matrix D t (finProdFinEquiv (m, 1))).IsFin →
      ‖ComplexF.val (cell_centre.matrix D t (finProdFinEquiv (m, 0)), cell_centre.matrix D t (finProdFinEquiv (m, 1)))
        - orbit.torus.entry N1 N2 (key m) (finProdFinEquiv.symm t).1.val (finProdFinEquiv.symm t).2.val‖
        ≤ 201 / 100 * u := by
    intro ν t m f0 f1
    have e : ∀ p, cell_centre.matrix D t (finProdFinEquiv (m, p)) = cell_centre.word p (D t m) := by
      intro p
      simp only [cell_centre.matrix, Equiv.symm_apply_apply]
    rw [e] at f0 f1
    rw [e, e]
    have d := ((tf j 0 ν).2 (z2fin 0 ν)).2 t m ⟨f0, f1⟩
    simpa [cell_centre.word] using d
  -- the row of the samples
  let F : Fin 3 → Fin s → Fin (N1 * N2) → ℝ := fun c ν t => modeSum KF (Af c ν) (cell_centre.angle N1 N2 t)
  let E : Fin nk → Fin (N1 * N2) → ℂ := fun m t =>
    orbit.torus.entry N1 N2 (key m) (finProdFinEquiv.symm t).1.val (finProdFinEquiv.symm t).2.val
  let C : Fin 3 → Fin s → Fin nk → ℂ := fun c ν m => (((N1 * N2 : ℕ) : ℂ))⁻¹ * ∑ t, (F c ν t : ℂ) * E m t
  have F0 : ∀ c, c ∉ e_slots → ∀ ν t, F c ν t = 0 := by
    intro c hc ν t
    unfold F modeSum
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hx
    rw [formally_zero c hc ν h hh]
    simp
  set α : Fin (3 * s * (nk * 2)) → ℝ := fun l =>
    part (finProdFinEquiv.symm (finProdFinEquiv.symm l).2).2
      (C (finProdFinEquiv.symm (finProdFinEquiv.symm l).1).1 (finProdFinEquiv.symm (finProdFinEquiv.symm l).1).2
        (finProdFinEquiv.symm (finProdFinEquiv.symm l).2).1) with hα
  have α_apply : ∀ (i : Fin (3 * s)) (m : Fin nk) (p : Fin 2),
      α (finProdFinEquiv (i, finProdFinEquiv (m, p)))
        = part p (C (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 m) := by
    intro i m p
    simp only [hα, Equiv.symm_apply_apply]
  have ampfin : ∀ c ν col, (amp c ν col).IsFin := by
    intro c ν col
    have := fa (finProdFinEquiv (finProdFinEquiv (c, ν), col))
    obtain ⟨⟨m, p⟩, rfl⟩ := finProdFinEquiv.surjective col
    unfold cell_centre.ampRow at this
    rw [row_apply] at this
    simpa only [Equiv.symm_apply_apply] using this
  let δa : Fin (3 * s) → ℝ := fun i => l2 (fun col : Fin (nk * 2) =>
    (cell_centre.ampRow amp (finProdFinEquiv (i, col))).val - α (finProdFinEquiv (i, col)))
  have nsR : ((N1 * N2 : ℕ) : ℝ) ≤ 10 ^ 6 := by exact_mod_cast samples
  have sample := pw.1 0 δa (1 + (((N1 * N2 : ℕ) : ℝ) + 9) * u) (2 ^ (-535 : ℤ))
    (fun _ => l2_nonneg _) (by positivity)
    (by
      have : (((N1 * N2 : ℕ) : ℝ) + 9) * u ≤ 1 / 10 ^ 9 :=
        le_trans (mul_le_mul_of_nonneg_right
          (by linarith : ((N1 * N2 : ℕ) : ℝ) + 9 ≤ 10 ^ 6 + 9) u0) (by unfold u; norm_num)
      linarith)
    (by positivity)
    (small_b (root4 _ s3) (by positivity) two535)
    (fun efin i => by
      set c := (finProdFinEquiv.symm i).1 with hc
      set ν := (finProdFinEquiv.symm i).2 with hν
      have ef : (err2 c ν).IsFin := efin i
      have eq : δa i = l2 (fun x : Fin nk × Fin 2 => (amp c ν (finProdFinEquiv x)).val - part x.2 (C c ν x.1)) := by
        unfold δa l2
        congr 1
        rw [← finProdFinEquiv.sum_comp]
        refine Finset.sum_congr rfl fun x _ => ?_
        obtain ⟨m, p⟩ := x
        dsimp only
        rw [α_apply]
        unfold cell_centre.ampRow
        rw [row_apply]
      rw [eq]
      change _ ≤ _ * Real.sqrt (err2 c ν).val + _
      by_cases hs : c ∈ e_slots
      · have h := analyse_samples.contract M M0 lastError (y c) (cell_centre.matrix D) (F c) key nonempty samples
          keys resolved (Dgood ν) (y_encl c hs) last kept (analyses c hs) ν
        exact (h.2 ef).2 (ampfin c ν)
      · have z : l2 (fun x : Fin nk × Fin 2 => (amp c ν (finProdFinEquiv x)).val - part x.2 (C c ν x.1)) = 0 := by
          have C0 : ∀ m, C c ν m = 0 := by
            intro m
            simp [C, F0 c hs ν]
          unfold l2
          rw [Real.sqrt_eq_zero']
          refine le_of_eq (Finset.sum_eq_zero fun x _ => ?_)
          dsimp only
          rw [(zeros c hs).1, C0]
          simp [float64Zero, Float64Val.val, part]
        rw [z]
        positivity) fea
  have dist_a : l2 (fun l => (cell_centre.ampRow amp l).val - α l)
      ≤ (1 + 2 / 10 ^ 8) * (ea 0).val + 1 / 10 ^ 157 := by
    rw [l2_blocks]
    exact sample.2
  obtain ⟨loss, loss0, loss1, lossz, -, sharp⟩ := rest α γ L dist_a dist_c L1 ta tc
  -- the scalar product of the exact rows
  have dot : ∑ l, α l * γ l
      = ∑ ν, cell_centre.value KF (List.ofFn key) (W ν) (q ν) (fun c => Af c ν) (fun c => ζ j c ν) := by
    have one : ∀ i : Fin (3 * s), ∑ col : Fin (nk * 2), α (finProdFinEquiv (i, col)) * γ (finProdFinEquiv (i, col))
        = (fun x : Fin 3 × Fin s => ∑ m, ∑ p : Fin 2, part p (C x.1 x.2 m) * part p (Z j x.1 x.2 (key m)))
          (finProdFinEquiv.symm i) := by
      intro i
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun p _ => ?_
      rw [α_apply, γ_apply]
    rw [sum_blocks, Finset.sum_congr rfl fun i _ => one i, finProdFinEquiv.symm.sum_comp
      (fun x : Fin 3 × Fin s => ∑ m, ∑ p : Fin 2, part p (C x.1 x.2 m) * part p (Z j x.1 x.2 (key m))),
      Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ => ?_
    set H : Fin 3 → ℝ → ℝ → ℝ := fun c a1 a2 =>
      modeSum KF (Af c ν) (a1, a2) * modeSum (List.ofFn key) (ζ j c ν) (a1, a2) with hH
    have exact : ∀ c, SampleExact N1 N2 (H c) := fun c =>
      cell_centre.sampleExact_mul N1pos N2pos KF (List.ofFn key) rowKeys (List.nodup_ofFn.2 keys)
        (fun k hk l hl => by
          obtain ⟨m, rfl⟩ := List.mem_ofFn.1 hl
          exact degree k hk m) _ _
    have each : ∀ c, ∑ m, ∑ p : Fin 2, part p (C c ν m) * part p (Z j c ν (key m))
        = W ν * (g c ν * torus_mean (H c)) := by
      intro c
      have h := coeff_pairing key (F c ν) (fun t => (cell_centre.angle N1 N2 t).1)
        (fun t => (cell_centre.angle N1 N2 t).2) (ζ j c ν) (W ν * g c ν) E
        (fun m t => conj_entry N1 N2 (key m) t)
      rw [← cell_centre.mean_samples (exact c), ← mul_assoc]
      exact h
    have all : SampleExact N1 N2 (fun a1 a2 => ∑ c, g c ν * H c a1 a2) :=
      SampleExact.sum _ _ fun c _ => (exact c).const_mul _
    have split : torus_mean (fun a1 a2 => ∑ c, g c ν * H c a1 a2) = ∑ c, g c ν * torus_mean (H c) := by
      rw [torus_mean_sum Finset.univ (fun c a1 a2 => g c ν * H c a1 a2) fun c _ => ((exact c).const_mul _).1]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← cell_centre.mean_samples ((exact c).const_mul (g c ν)), ← cell_centre.mean_samples (exact c),
        ← Finset.mul_sum, mul_div_assoc]
    rw [Finset.sum_congr rfl fun c _ => each c, ← Finset.mul_sum, ← split]
    rfl
  refine ⟨loss, loss0, loss1, lossz, fun S lam hS => ?_⟩
  rw [← dot]
  exact sharp S lam hS

/-! ## Conclusion 2 -/

/-- One step after the other. -/
private lemma chain (k : ℝ) : ∀ (n : ℕ) (mid rad : Fin (n + 1) → ℝ) (d loss : Fin n → ℝ),
    (∀ b : Fin n, ∀ S lam : ℝ, |S - mid b.castSucc| ≤ k * rad b.castSucc + lam →
      |S + d b - mid b.succ| ≤ k * rad b.succ + lam + loss b) →
    ∀ S lam : ℝ, |S - mid 0| ≤ k * rad 0 + lam →
      |S + ∑ b, d b - mid (Fin.last n)| ≤ k * rad (Fin.last n) + lam + ∑ b, loss b := by
  intro n
  induction n with
  | zero =>
    intro mid rad d loss _ S lam h
    simpa using h
  | succ n ih =>
    intro mid rad d loss step S lam h
    have first := step 0 S lam (by simpa using h)
    rw [add_assoc] at first
    have next := ih (fun i => mid i.succ) (fun i => rad i.succ) (fun i => d i.succ) (fun i => loss i.succ)
      (fun b S lam hb => by
        exact step b.succ S lam (by rwa [← Fin.succ_castSucc]))
      (S + d 0) (lam + loss 0) first
    simp only [Fin.succ_last] at next
    rw [Fin.sum_univ_succ d, Fin.sum_univ_succ loss, ← add_assoc S]
    refine next.trans_eq ?_
    ring

/-- `cell_centre`, conclusion 2, all blocks. See the page, Why 3.
Data: `Bk` blocks, block `b` with `sz b` nodes. `J` test fields, `nk` test keys `key`. The slot values of the component
`c` of the test field `j` come in `Kc j c` chunks; `place j c` sends each entry of a chunk to its key, and a key without
a piece has the amplitude 0 (`slot_values`, conclusion 3). A component without a slot has no chunk. `KF`: the
keys of the components of `F_()`, `Af` their exact amplitudes, `ζ` those of the test fields, `W` the numbers that the
balls of `W°` enclose, `q` those of `q̂`. `e_slots`: the components that are not formally 0.
Balls: `y` of the components at the samples (targets of the kernel; `y_encl` is the page, Why 1, joined in `BoxCentreSamples.lean`),
`zb`, `wb`, `qb` of the slot values and nodes,
`T` of `torus_matrix`.
Results of the calls: `D, Zh, z2` of `test_field_analysis`, `amp, err2` of `analyse_samples`, `ea, ec` of
`pair_with_tests`, `table` of `add_pairing`: `table 0` before the cell, `table (b+1)` after block `b`.
`degree`: `N ≥ M + z + 1`.
Conclusion: the entry `(0, j)` gets `total = Σ_ν W°_ν · mean(F_() · ζ_j)`, the mean over the two angles, in the sense
of `add_pairing.contract`, summed over the blocks. `L` bounds the lengths in the calls in which one row is tiny, as
there; the page takes this from `Common/Lengths.md`, section 5, an estimate by hand. -/
theorem cell_centre.pairing (M M0 : ArithModel) (lastError : List Bool → Prog ℤ) {Bk J nk N1 N2 : ℕ}
    {sz : Fin Bk → ℕ} {Kc : Fin J → Fin 3 → ℕ} {size : (j : Fin J) → (c : Fin 3) → Fin (Kc j c) → ℕ}
    (key : Fin nk → Label) (KF : List Label) (e_slots : Finset (Fin 3))
    (Af : Fin 3 → cell_centre.Node sz → Label → ℂ) (ζ : Fin J → Fin 3 → cell_centre.Node sz → Label → ℂ)
    (W q : cell_centre.Node sz → ℝ)
    -- the sizes: tests and data checks
    (nonempty : 0 < N1 * N2) (samples : N1 * N2 ≤ 10 ^ 6) (some_key : 0 < nk) (keys_le : nk ≤ 40401)
    (chunks : ∀ j c k, 0 < size j c k)
    (place : (j : Fin J) → (c : Fin 3) → (Σ k : Fin (Kc j c), Fin (size j c k)) → Fin nk)
    (place_inj : ∀ j c, Function.Injective (place j c))
    -- the keys
    (keys : Function.Injective key) (resolved : ∀ m, 2 * |(key m).1| < N1 ∧ 2 * |(key m).2| < N2)
    (rowKeys : KF.Nodup) (degree : ∀ h ∈ KF, ∀ m, |h.1| + |(key m).1| < N1 ∧ |h.2| + |(key m).2| < N2)
    (formally_zero : ∀ c, c ∉ e_slots → ∀ ν, ∀ h ∈ KF, Af c ν h = 0)
    (no_piece : ∀ j c ν m, m ∉ Set.range (place j c) → ζ j c ν (key m) = 0)
    -- the balls
    {y : (b : Fin Bk) → Fin 3 → Fin (sz b) → Fin (N1 * N2) → RealBall}
    (y_encl : ∀ b, ∀ c ∈ e_slots, ∀ ν s, Encloses (y b c ν s) (modeSum KF (Af c ⟨b, ν⟩) (cell_centre.angle N1 N2 s)))
    {zb : (j : Fin J) → (c : Fin 3) → cell_centre.Node sz → (k : Fin (Kc j c)) → Fin (size j c k) → ComplexBall}
    (zb_encl : ∀ j c ν k m, EnclosesC (zb j c ν k m) (ζ j c ν (key (place j c ⟨k, m⟩))))
    {wb qb : cell_centre.Node sz → RealBall} (wb_encl : ∀ ν, Encloses (wb ν) (W ν))
    (qb_encl : ∀ ν, Encloses (qb ν) (q ν))
    {T : Fin (N1 * N2) → Fin nk → ComplexBall}
    (T_encl : ∀ s m, EnclosesC (T s m)
      (orbit.torus.entry N1 N2 (key m) (finProdFinEquiv.symm s).1.val (finProdFinEquiv.symm s).2.val))
    -- what `cudaGetLastError` returns (contract of `product`)
    (last : ∀ l s, s ∈ lastError (l ++ [false]) → s ≠ 0) (kept : ∀ s, s ∈ lastError [false, true] → s ≠ 0)
    -- the calls
    {D : Fin (N1 * N2) → Fin nk → ComplexF}
    {Zh : (j : Fin J) → (c : Fin 3) → cell_centre.Node sz → (k : Fin (Kc j c)) → Fin (size j c k) → ComplexF}
    {z2 : Fin J → Fin 3 → cell_centre.Node sz → Float64Val}
    (tests : ∀ j c ν, (Zh j c ν, D, z2 j c ν) ∈ test_field_analysis M
      (fun k m => cell_centre.z_ball M (zb j c ν k m) (key (place j c ⟨k, m⟩)) (wb ν) (qb ν) c) T)
    {amp : (b : Fin Bk) → Fin 3 → Fin (sz b) → Fin (nk * 2) → Float64Val}
    {err2 : (b : Fin Bk) → Fin 3 → Fin (sz b) → Float64Val}
    (analyses : ∀ b, ∀ c ∈ e_slots,
      (amp b c, err2 b c) ∈ analyse_samples M M0 lastError (y b c) (cell_centre.matrix D))
    (zeros : ∀ b c, c ∉ e_slots → amp b c = (fun _ _ => float64Zero) ∧ err2 b c = fun _ => float64Zero)
    {ea : Fin Bk → Fin 1 → Float64Val} {ec : Fin Bk → Fin J → Float64Val}
    (pairs : ∀ b, (ea b, ec b) ∈ pair_with_tests M (fun _ : Fin 1 => cell_centre.pieces (err2 b))
      (fun j => cell_centre.pieces fun c ν => z2 j c ⟨b, ν⟩))
    {table : Fin (Bk + 1) → Fin 1 → Fin J → Float64Val × Float64Val}
    (adds : ∀ b : Fin Bk, table b.succ ∈ add_pairing M M0 lastError (fun _ : Fin 1 => cell_centre.ampRow (amp b))
      (ea b) (fun j => cell_centre.testRow fun c ν => cell_centre.keyArray (place j c) (Zh j c ⟨b, ν⟩)) (ec b) id
      (table b.castSucc))
    (start : ∀ j, NonNegOrInf (table 0 0 j).2)
    (j : Fin J) :
    let total := ∑ ν : cell_centre.Node sz, cell_centre.value KF (List.ofFn key) (W ν) (q ν) (fun c => Af c ν)
      (fun c => ζ j c ν)
    let old := table 0 0 j
    let new := table (Fin.last Bk) 0 j
    let tiny_a := fun b => (ea b 0).val < 2 / 10 ^ 149 ∧
      l2 (fun l => (cell_centre.ampRow (amp b) l).val) < 1 / 10 ^ 132
    let tiny_c := fun b => (ec b j).val < 2 / 10 ^ 149 ∧
      l2 (fun l => (cell_centre.testRow (fun c ν => cell_centre.keyArray (place j c) (Zh j c ⟨b, ν⟩)) l).val)
        < 1 / 10 ^ 132
    NonNegOrInf new.2 ∧
    (new.2.IsFin → old.2.IsFin ∧ (0 < Bk → new.1.IsFin) ∧ old.2.val ≤ new.2.val ∧
      ∀ L : ℝ, 1 ≤ L →
        (∀ b, tiny_a b →
          l2 (fun l => (cell_centre.testRow (fun c ν => cell_centre.keyArray (place j c) (Zh j c ⟨b, ν⟩)) l).val) ≤ L
            ∧ (ec b j).val ≤ L) →
        (∀ b, tiny_c b → l2 (fun l => (cell_centre.ampRow (amp b) l).val) ≤ L ∧ (ea b 0).val ≤ L) →
        ∃ loss : Fin Bk → ℝ, (∀ b, 0 ≤ loss b ∧ loss b ≤ 7 * L / 10 ^ 157) ∧
          (∀ b, ¬ tiny_a b → ¬ tiny_c b → loss b = 0) ∧
          (∀ S : ℝ, |S - old.1.val| ≤ old.2.val → |S + total - new.1.val| ≤ new.2.val + ∑ b, loss b) ∧
          ∀ S lam : ℝ, |S - old.1.val| ≤ (1 - 3 / 10 ^ 7) * old.2.val + lam →
            |S + total - new.1.val| ≤ (1 - 3 / 10 ^ 7) * new.2.val + lam + ∑ b, loss b) := by
  intro total old new tiny_a tiny_c
  have blk := fun (b : Fin Bk) (st : ∀ j, NonNegOrInf (table b.castSucc 0 j).2) =>
    cell_centre.block M M0 lastError key KF e_slots (fun c ν => Af c ⟨b, ν⟩) (fun j c ν => ζ j c ⟨b, ν⟩)
      (fun ν => W ⟨b, ν⟩) (fun ν => q ⟨b, ν⟩) nonempty samples some_key keys_le chunks place place_inj keys resolved
      rowKeys degree (fun c hc ν => formally_zero c hc ⟨b, ν⟩) (fun j c ν => no_piece j c ⟨b, ν⟩) (y_encl b)
          (fun j c ν => zb_encl j c ⟨b, ν⟩)
      (fun ν => wb_encl ⟨b, ν⟩) (fun ν => qb_encl ⟨b, ν⟩) T_encl last kept (fun j c ν => tests j c ⟨b, ν⟩)
      (analyses b) (zeros b) (pairs b) (adds b) st
  have nn : ∀ n : Fin (Bk + 1), ∀ j, NonNegOrInf (table n 0 j).2 := by
    intro n
    induction n using Fin.induction with
    | zero => exact start
    | succ b ih => exact fun j => (blk b ih j).1
  have one := fun b => blk b (nn b.castSucc) j
  refine ⟨nn _ j, fun fin => ?_⟩
  have allfin : ∀ n : Fin (Bk + 1), (table n 0 j).2.IsFin := by
    intro n
    induction n using Fin.reverseInduction with
    | last => exact fin
    | cast b ih => exact ((one b).2 ih).1
  have facts := fun b => (one b).2 (allfin b.succ)
  have grows : ∀ n : Fin (Bk + 1), old.2.val ≤ (table n 0 j).2.val := by
    intro n
    induction n using Fin.induction with
    | zero => exact le_rfl
    | succ b ih => exact ih.trans (facts b).2.2.1
  refine ⟨allfin 0, fun pos => ?_, grows _, fun L L1 ta tc => ?_⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    exact (facts (Fin.last n)).2.1
  have ex := fun b => (facts b).2.2.2 L L1 (fun h1 h2 => ta b ⟨h1, h2⟩) (fun h1 h2 => tc b ⟨h1, h2⟩)
  choose loss loss0 loss1 lossz step using ex
  have sum : total = ∑ b : Fin Bk, ∑ ν : Fin (sz b), cell_centre.value KF (List.ofFn key) (W ⟨b, ν⟩) (q ⟨b, ν⟩)
      (fun c => Af c ⟨b, ν⟩) (fun c => ζ j c ⟨b, ν⟩) := Fintype.sum_sigma _
  have sharp : ∀ S lam : ℝ, |S - old.1.val| ≤ (1 - 3 / 10 ^ 7) * old.2.val + lam →
      |S + total - new.1.val| ≤ (1 - 3 / 10 ^ 7) * new.2.val + lam + ∑ b, loss b := by
    intro S lam hS
    rw [sum]
    exact chain (1 - 3 / 10 ^ 7) Bk (fun n => (table n 0 j).1.val) (fun n => (table n 0 j).2.val) _ loss step S lam hS
  refine ⟨loss, fun b => ⟨loss0 b, loss1 b⟩, fun b ha hc => lossz b ha hc, fun S hS => ?_, sharp⟩
  have h := sharp S (3 / 10 ^ 7 * old.2.val) (hS.trans_eq (by ring))
  refine h.trans (add_le_add ?_ le_rfl)
  have g := mul_le_mul_of_nonneg_left (grows (Fin.last Bk)) (show (0 : ℝ) ≤ 3 / 10 ^ 7 by norm_num)
  refine (add_le_add le_rfl g).trans_eq ?_
  ring

/-! ## The assumptions can hold, and the calls have results -/

/-- All calls of `cell_centre.pairing` have results, if the sizes are those that the program demands (`short`: test
`:546`; `room`: the sizes of `product`; `one`, `two`: `cudaGetLastError` may report success). -/
theorem cell_centre.exists_result (M M0 : ArithModel) {lastError : List Bool → Prog ℤ}
    (one : (0 : ℤ) ∈ lastError [true]) (two : (0 : ℤ) ∈ lastError [true, true]) {Bk J nk N1 N2 : ℕ}
    {sz : Fin Bk → ℕ} {Kc : Fin J → Fin 3 → ℕ} {size : (j : Fin J) → (c : Fin 3) → Fin (Kc j c) → ℕ}
    (key : Fin nk → Label) (place : (j : Fin J) → (c : Fin 3) → (Σ k : Fin (Kc j c), Fin (size j c k)) → Fin nk)
    (e_slots : Finset (Fin 3))
    (y : (b : Fin Bk) → Fin 3 → Fin (sz b) → Fin (N1 * N2) → RealBall)
    (zb : (j : Fin J) → (c : Fin 3) → cell_centre.Node sz → (k : Fin (Kc j c)) → Fin (size j c k) → ComplexBall)
    (wb qb : cell_centre.Node sz → RealBall) (T : Fin (N1 * N2) → Fin nk → ComplexBall)
    (nonempty : 0 < N1 * N2) (some_key : 0 < nk)
    (short : ∀ b, 3 * sz b * (nk * 2) < 2 * 10 ^ 8)
    (room : ∀ b, arith.fma_products.ceil_div (sz b) 64 * arith.fma_products.ceil_div (nk * 2) 64 < 2 ^ 31)
    (room_pairing : arith.fma_products.ceil_div 1 64 * arith.fma_products.ceil_div J 64 < 2 ^ 31)
    (start : Fin 1 → Fin J → Float64Val × Float64Val) :
    ∃ (D : Fin (N1 * N2) → Fin nk → ComplexF)
      (Zh : (j : Fin J) → (c : Fin 3) → cell_centre.Node sz → (k : Fin (Kc j c)) → Fin (size j c k) → ComplexF)
      (z2 : Fin J → Fin 3 → cell_centre.Node sz → Float64Val)
      (amp : (b : Fin Bk) → Fin 3 → Fin (sz b) → Fin (nk * 2) → Float64Val)
      (err2 : (b : Fin Bk) → Fin 3 → Fin (sz b) → Float64Val)
      (ea : Fin Bk → Fin 1 → Float64Val) (ec : Fin Bk → Fin J → Float64Val)
      (table : Fin (Bk + 1) → Fin 1 → Fin J → Float64Val × Float64Val),
      (∀ j c ν, (Zh j c ν, D, z2 j c ν) ∈ test_field_analysis M
        (fun k m => cell_centre.z_ball M (zb j c ν k m) (key (place j c ⟨k, m⟩)) (wb ν) (qb ν) c) T) ∧
      (∀ b, ∀ c ∈ e_slots,
        (amp b c, err2 b c) ∈ analyse_samples M M0 lastError (y b c) (cell_centre.matrix D)) ∧
      (∀ b c, c ∉ e_slots → amp b c = (fun _ _ => float64Zero) ∧ err2 b c = fun _ => float64Zero) ∧
      (∀ b, (ea b, ec b) ∈ pair_with_tests M (fun _ : Fin 1 => cell_centre.pieces (err2 b))
        (fun j => cell_centre.pieces fun c ν => z2 j c ⟨b, ν⟩)) ∧
      (∀ b : Fin Bk, table b.succ ∈ add_pairing M M0 lastError (fun _ : Fin 1 => cell_centre.ampRow (amp b))
        (ea b) (fun j => cell_centre.testRow fun c ν => cell_centre.keyArray (place j c) (Zh j c ⟨b, ν⟩)) (ec b) id
        (table b.castSucc)) ∧
      table 0 = start := by
  have tf : ∀ j c ν, ∃ r, r ∈ test_field_analysis M
      (fun k m => cell_centre.z_ball M (zb j c ν k m) (key (place j c ⟨k, m⟩)) (wb ν) (qb ν) c) T :=
    fun j c ν => test_field_analysis.exists_result M _ T (Nat.mul_pos nonempty some_key)
  choose r hr using tf
  let D : Fin (N1 * N2) → Fin nk → ComplexF := fun s j => ((T s j).hi, (T s j).ihi)
  have tests : ∀ j c ν, ((r j c ν).1, D, (r j c ν).2.2) ∈ test_field_analysis M
      (fun k m => cell_centre.z_ball M (zb j c ν k m) (key (place j c ⟨k, m⟩)) (wb ν) (qb ν) c) T := by
    intro j c ν
    have e : (r j c ν).2.1 = D := cell_centre.matrix_eq M (Z := (r j c ν).1) (D := (r j c ν).2.1)
      (e2 := (r j c ν).2.2) (hr j c ν)
    rw [← e]
    exact hr j c ν
  have an : ∀ b c, ∃ p : (Fin (sz b) → Fin (nk * 2) → Float64Val) × (Fin (sz b) → Float64Val),
      (c ∈ e_slots → p ∈ analyse_samples M M0 lastError (y b c) (cell_centre.matrix D)) ∧
      (c ∉ e_slots → p.1 = (fun _ _ => float64Zero) ∧ p.2 = fun _ => float64Zero) := by
    intro b c
    by_cases hc : c ∈ e_slots
    · obtain ⟨p, hp⟩ := analyse_samples.exists_result M M0 one two (y b c) (cell_centre.matrix D) (room b)
      exact ⟨p, fun _ => hp, fun h => absurd hc h⟩
    · exact ⟨(fun _ _ => float64Zero, fun _ => float64Zero), fun h => absurd h hc, fun _ => ⟨rfl, rfl⟩⟩
  choose a ha ha0 using an
  have pw := fun b : Fin Bk => pair_with_tests.exists_result M (fun _ : Fin 1 => cell_centre.pieces fun c => (a b c).2)
    (fun j => cell_centre.pieces fun c ν => (r j c ⟨b, ν⟩).2.2)
  choose e he using pw
  have step : ∀ (b : Fin Bk) (acc : Fin 1 → Fin J → Float64Val × Float64Val), ∃ out, out ∈ add_pairing M M0 lastError
      (fun _ : Fin 1 => cell_centre.ampRow fun c => (a b c).1) (e b).1
      (fun j => cell_centre.testRow fun c ν => cell_centre.keyArray (place j c) (r j c ⟨b, ν⟩).1) (e b).2 id acc :=
    fun b acc => add_pairing.exists_result M M0 one two _ _ _ _ _ _ (short b) room_pairing
  choose next hnext using step
  let t : ℕ → Fin 1 → Fin J → Float64Val × Float64Val :=
    fun n => Nat.rec start (fun n acc => if h : n < Bk then next ⟨n, h⟩ acc else acc) n
  refine ⟨D, fun j c ν => (r j c ν).1, fun j c ν => (r j c ν).2.2, fun b c => (a b c).1, fun b c => (a b c).2,
    fun b => (e b).1, fun b => (e b).2, fun n => t n.val, tests, fun b c hc => ha b c hc,
    fun b c hc => ha0 b c hc, fun b => he b, fun b => ?_, rfl⟩
  have eq : t (b.val + 1) = next b (t b.val) := dif_pos b.isLt
  change t (b.val + 1) ∈ _
  rw [eq]
  exact hnext b (t b.val)

private lemma zero_ball : Encloses (⟨float64Zero, float64Zero, float64Zero⟩ : RealBall) (0 : ℝ) :=
  Encloses.of_finite trivial trivial trivial (by simp [float64Zero, Float64Val.val])
    (by simp [float64Zero, Float64Val.val])

private lemma zero_ballC : EnclosesC
    (⟨float64Zero, float64Zero, float64Zero, float64Zero, float64Zero⟩ : ComplexBall) 0 := by
  have h := BallOf.point_encloses (k := .complex) (float64Zero, float64Zero)
  have v : NumOf.val (k := .complex) (float64Zero, float64Zero) = 0 := by
    apply Complex.ext <;> simp [NumOf.val, ComplexF.val, float64Zero, Float64Val.val]
  rwa [v] at h

/-- All assumptions of `cell_centre.pairing` hold together: one block with one node, one test field, one key `(0, 0)`,
one sample, `F_()` with the key list `[0]`, all amplitudes and weights 0, the matrix 1. The example applies the theorem
to these data, so no assumption is left out. -/
example (M M0 : ArithModel) : ∃ table : Fin (1 + 1) → Fin 1 → Fin 1 → Float64Val × Float64Val,
    NonNegOrInf (table (Fin.last 1) 0 0).2 := by
  let lastError : List Bool → Prog ℤ := fun l => if l = [true] ∨ l = [true, true] then pure 0 else pure 1
  have one : (0 : ℤ) ∈ lastError [true] := by simp [lastError, Prog.mem_pure]
  have two : (0 : ℤ) ∈ lastError [true, true] := by simp [lastError, Prog.mem_pure]
  have last : ∀ l s, s ∈ lastError (l ++ [false]) → s ≠ 0 := by
    intro l s h
    have ne : ¬ (l ++ [false] = [true] ∨ l ++ [false] = [true, true]) := by
      rintro (h | h) <;> · have := congrArg List.getLast? h; simp at this
    dsimp only [lastError] at h
    rw [if_neg ne, Prog.mem_pure] at h
    omega
  have kept : ∀ s, s ∈ lastError [false, true] → s ≠ 0 := by
    intro s h
    dsimp only [lastError] at h
    rw [if_neg (by decide), Prog.mem_pure] at h
    omega
  have only : Function.Injective (fun _ : Σ _k : Fin 1, Fin 1 => (0 : Fin 1)) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ -
    rw [Subsingleton.elim a c, Subsingleton.elim b d]
  let T : Fin (1 * 1) → Fin 1 → ComplexBall :=
    fun _ _ => BallOf.point (k := .complex) (float64One, float64Zero)
  have T_encl : ∀ (s : Fin (1 * 1)) (_m : Fin 1), EnclosesC (T s _m)
      (orbit.torus.entry 1 1 (0 : ℤ × ℤ) (finProdFinEquiv.symm s).1.val (finProdFinEquiv.symm s).2.val) := by
    intro s _
    have t : orbit.torus.entry 1 1 (0 : ℤ × ℤ) (finProdFinEquiv.symm s).1.val (finProdFinEquiv.symm s).2.val = 1 := by
      simp [orbit.torus.entry]
    have v : NumOf.val (k := .complex) (float64One, float64Zero) = 1 := by
      apply Complex.ext <;> simp [NumOf.val, ComplexF.val, float64One, float64Zero, Float64Val.val]
    have h := BallOf.point_encloses (k := .complex) (float64One, float64Zero)
    rw [v] at h
    rw [t]
    exact h
  have y_encl : ∀ s : Fin (1 * 1), Encloses (⟨float64Zero, float64Zero, float64Zero⟩ : RealBall)
      (modeSum [0] (fun _ => 0) (cell_centre.angle 1 1 s)) := by
    intro s
    have z : modeSum [0] (fun _ => 0) (cell_centre.angle 1 1 s) = 0 := by rw [modeSum_zero]; simp
    rw [z]
    exact zero_ball
  obtain ⟨D, Zh, z2, amp, err2, ea, ec, table, tests, analyses, zeros, pairs, adds, first⟩ :=
    cell_centre.exists_result M M0 one two (Bk := 1) (J := 1) (nk := 1) (N1 := 1) (N2 := 1) (sz := fun _ => 1)
      (Kc := fun _ _ => 1) (size := fun _ _ _ => 1) (fun _ => 0) (fun _ _ _ => 0) {0}
      (fun _ _ _ _ => ⟨float64Zero, float64Zero, float64Zero⟩)
      (fun _ _ _ _ _ => ⟨float64Zero, float64Zero, float64Zero, float64Zero, float64Zero⟩)
      (fun _ => ⟨float64Zero, float64Zero, float64Zero⟩) (fun _ => ⟨float64Zero, float64Zero, float64Zero⟩) T
      (by norm_num) (by simp) (fun _ => by simp) (fun _ => by simp [arith.fma_products.ceil_div])
      (by simp [arith.fma_products.ceil_div]) (fun _ _ => (float64Zero, float64Zero))
  refine ⟨table, (cell_centre.pairing M M0 lastError (Bk := 1) (J := 1) (nk := 1) (N1 := 1) (N2 := 1)
    (sz := fun _ => 1) (Kc := fun _ _ => 1) (size := fun _ _ _ => 1) (fun _ => 0) [0] {0} (fun _ _ _ => 0)
    (fun _ _ _ _ => 0) (fun _ => 0) (fun _ => 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ _ => Nat.one_pos) (fun _ _ _ => 0) (fun _ _ => only) (fun a b _ => Subsingleton.elim a b)
    (fun _ => by simp) (by simp) (fun h hh _ => by rw [List.mem_singleton.1 hh]; simp)
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ s => y_encl s) (fun _ _ _ _ _ => zero_ballC)
    (fun _ => zero_ball) (fun _ => zero_ball) T_encl last kept tests analyses zeros pairs adds (fun j => ?_) 0).1⟩
  rw [first]
  exact nonNegOrInf_zero

end orbit.box

#print axioms orbit.box.cell_centre.pairing
#print axioms orbit.box.cell_centre.block
#print axioms orbit.box.cell_centre.exists_result
