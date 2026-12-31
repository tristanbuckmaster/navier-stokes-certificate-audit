import Audit.orbit.box

/-!
# `orbit/box.py`, `cell_quadratic` (lines 679-805): the step to the integral and the pairings with the adjoint fields

Page: `box.md`, section `cell_quadratic`. `box.lean` has the inequality for one slab and the error lengths of the rows.
Here:

* Conclusion 2, the step to the integral (`cell_quadratic.integral`). The mean over the samples is the mean over the
  torus for the degrees of the plan (`cell_quadratic.samples_exact`), and the weights `W⁺` bound integrals from above.
* Conclusion 3 (`cell_quadratic.second_order`): the identity `(ω × U) · ζ = ω · (U × ζ)` in the stored components
  (`cell_quadratic.triple`), the two long rows of lines 782-802 and their exact scalar product
  (`cell_quadratic.long_rows`), the step from the mean over the samples to the mean over the torus
  (`cell_quadratic.number_mean`, test of line 727), and the call of `add_pairing` with the error lengths of the rows.

Not in Lean, because nothing numerical can go wrong there:

* Conclusion 1: the list of pairs is empty (the only caller gives an empty list), so lines 710-711 and 760-770 do not
  run.
* Conclusion 4: line 803 is the maximum of two doubles, which is exact. `E` is finite and `≥ 0` by the test
  `orbit/cell_grid.py:298-299`.
* The loops over blocks and slabs, the labels, the views of the arrays, and which slot goes into which row: component
  `c` of row `i` of `curl_mid` is slot `3 + c` of the tangent `i`; row `l * nz + j` of `cross_mid` is made of the slots
  0 to 2 of the tangent `l` and of the adjoint field `j`. The sum of the pairings over the blocks is the chain of calls
  that `add_pairing.loss` takes. If no adjoint field has a slot on the cell, line 772 skips the part and the number
  is 0.

Not here, and counted elsewhere: the rounded additions of the matrices of the slabs (`sweep`; the count is on the page
`defect/defect.md`, `_sweep_part`) and the stop at a sum that is not finite (line 1179).

What the theorems assume about other functions: the weights (`CellGrid.weights`), the slot values at the samples
(`slot_values`, `torus_samples`), the generated kernels (`cell_quadratic.sq_kernel` and `cell_quadratic.cross_kernel`
say what they give), and the ball of `W°/ns` (`arith/balls.py`).
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd1b Common
open arith.kernels.balls

namespace orbit.box

/-! ## The exact numbers

Stored components: `o` are the slots 3 to 5 (`ω = o / R`), `v` the slots 0 to 2 of a velocity, `z` of an adjoint field;
`q` is `q̂` and `R` the radius at the point. -/

/-- `|ω|² = R⁻² (o₀² + q̂ o₁² + q̂ o₂²)`. -/
noncomputable def cell_quadratic.curl_sq (q R : ℝ) (o : Fin 3 → ℝ) : ℝ :=
  R⁻¹ ^ 2 * (o 0 ^ 2 + q * o 1 ^ 2 + q * o 2 ^ 2)

/-- `|U|² = v₀² + q̂ v₁² + q̂ v₂²`. -/
noncomputable def cell_quadratic.vel_sq (q : ℝ) (v : Fin 3 → ℝ) : ℝ := v 0 ^ 2 + q * v 1 ^ 2 + q * v 2 ^ 2

/-- The mean over the two angles of `|ω|² |U|²` at one point. `Ao c`, `Av c`: the amplitudes of the component `c` of
`R ω` and of `U` on the list `K` of keys. -/
noncomputable def cell_quadratic.mean_product (q R : ℝ) (K : List Label) (Ao Av : Fin 3 → Label → ℂ) : ℝ :=
  torus_mean fun a1 a2 => cell_quadratic.curl_sq q R (fun c => modeSum K (Ao c) (a1, a2)) *
    cell_quadratic.vel_sq q (fun c => modeSum K (Av c) (a1, a2))

/-- The dot product of the stored components: `f · g = f₁g₁ + q̂ (f₂g₂ + f₃g₃)`. -/
noncomputable def cell_quadratic.dot (q : ℝ) (f g : Fin 3 → ℝ) : ℝ := f 0 * g 0 + q * (f 1 * g 1 + f 2 * g 2)

/-- The stored components of `ω × v`. -/
noncomputable def cell_quadratic.cross (q R : ℝ) (o v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![R⁻¹ * (q * (o 1 * v 2 - o 2 * v 1)), R⁻¹ * (o 2 * v 0 - o 0 * v 2), R⁻¹ * (o 0 * v 1 - o 1 * v 0)]

/-- The mean over the two angles of `(ω × U) · ζ` at one point. `Ao c`, `Av c`, `Az c`: the amplitudes of the component
`c` of `R ω` and of `U` on the list `K` of keys, and of `ζ` on the list `Kz`. -/
noncomputable def cell_quadratic.triple_mean (q R : ℝ) (K Kz : List Label) (Ao Av Az : Fin 3 → Label → ℂ) : ℝ :=
  torus_mean fun a1 a2 => cell_quadratic.dot q (cell_quadratic.cross q R (fun c => modeSum K (Ao c) (a1, a2))
    (fun c => modeSum K (Av c) (a1, a2))) (fun c => modeSum Kz (Az c) (a1, a2))

/-- The three exact numbers of `cross_program` (lines 617-627): `q̂ R⁻¹ w (v × z)`. -/
noncomputable def cell_quadratic.cross_row (q R w : ℝ) (v z : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![q * R⁻¹ * w * (v 1 * z 2 - v 2 * z 1), q * R⁻¹ * w * (v 2 * z 0 - v 0 * z 2),
    q * R⁻¹ * w * (v 0 * z 1 - v 1 * z 0)]

/-- The order of the entries in one long row (`view(k, -1)`, lines 801-802): component, node, sample. -/
def cell_quadratic.flat (m ns : ℕ) : Fin (3 * (m * ns)) ≃ Fin 3 × Fin m × Fin ns :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm)

/-- The rows of `curl_mid` or of `cross_mid`: the high words of the balls of the three components. -/
def cell_quadratic.long_row {n m ns : ℕ} (b : Fin n → Fin 3 → Fin m → Fin ns → RealBall) :
    Fin n → Fin (3 * (m * ns)) → Float64Val := fun i p =>
  (b i (cell_quadratic.flat m ns p).1 (cell_quadratic.flat m ns p).2.1 (cell_quadratic.flat m ns p).2.2).hi

/-- `Σ_ν W_ν · mean of (ω × U) · ζ` over the nodes `ν` of a block, the mean taken over the `ns` samples. -/
noncomputable def cell_quadratic.number {m ns : ℕ} (q R W : Fin m → ℝ) (o v z : Fin 3 → Fin m → Fin ns → ℝ) : ℝ :=
  ∑ ν, W ν * ((∑ s, cell_quadratic.dot (q ν)
    (cell_quadratic.cross (q ν) (R ν) (fun c => o c ν s) (fun c => v c ν s)) (fun c => z c ν s)) / ns)

/-! ## The kernels -/

/-- `weighted_square` (lines 138-144) as a tree of ball operations: `a₀² + q̂ a₁² + q̂ a₂²`. -/
def cell_quadratic.square_formula {ι : Type} (a : Fin 3 → BallArr .real ι) (q : BallArr .real ι) :
    _root_.BallExpr ι .real :=
  .add (.add (.mul (.leaf (k := .real) (a 0)) (.leaf (k := .real) (a 0)))
      (.mul (.leaf (k := .real) q) (.mul (.leaf (k := .real) (a 1)) (.leaf (k := .real) (a 1)))))
    (.mul (.leaf (k := .real) q) (.mul (.leaf (k := .real) (a 2)) (.leaf (k := .real) (a 2))))

/-- `curl_sq` of `quadratic_program`: `R⁻¹ R⁻¹` times the weighted square of the slots 3 to 5. -/
def cell_quadratic.curl_formula {ι : Type} (o : Fin 3 → BallArr .real ι) (q r : BallArr .real ι) :
    _root_.BallExpr ι .real :=
  .mul (.mul (.inv (.leaf (k := .real) r)) (.inv (.leaf (k := .real) r))) (cell_quadratic.square_formula o q)

/-- The component `c` of `cross_program`: `(q̂ R⁻¹ wt) (v_s z_t − v_t z_s)` with `(s, t) = (c+1, c+2)`. -/
def cell_quadratic.cross_formula {ι : Type} (v z : Fin 3 → BallArr .real ι) (q r wt : BallArr .real ι) (c : Fin 3) :
    _root_.BallExpr ι .real :=
  .mul (.mul (.mul (.leaf (k := .real) q) (.inv (.leaf (k := .real) r))) (.leaf (k := .real) wt))
    (.add (.mul (.leaf (k := .real) (v (c + 1))) (.leaf (k := .real) (z (c + 2))))
      (.neg (.mul (.leaf (k := .real) (v (c + 2))) (.leaf (k := .real) (z (c + 1))))))

/-- The two numbers of `sq_kernel` (lines 752-755): if the balls of the slots, of `q̂` and of `R` enclose their numbers,
the computed balls enclose `|ω|²` and `|U|²`. The trees are those of the program if all six slots are in the plan.
`weighted_square` leaves out the term of a slot that is not; that shorter tree is not stated here. -/
theorem cell_quadratic.sq_kernel (M : ArithModel) (keepLow : Bool) {ι : Type} (o v : Fin 3 → BallArr .real ι)
    (q r : BallArr .real ι) (O V : Fin 3 → ι → ℝ) (Q R : ι → ℝ) (o_encl : ∀ c x, Encloses (o c x) (O c x))
    (v_encl : ∀ c x, Encloses (v c x) (V c x)) (q_encl : ∀ x, Encloses (q x) (Q x))
    (r_encl : ∀ x, Encloses (r x) (R x)) (x : ι) :
    Encloses ((cell_quadratic.curl_formula o q r).eval M keepLow x)
      (cell_quadratic.curl_sq (Q x) (R x) (fun c => O c x)) ∧
    Encloses ((cell_quadratic.square_formula v q).eval M keepLow x) (cell_quadratic.vel_sq (Q x) (fun c => V c x)) := by
  have leaf : ∀ (a : BallArr .real ι) (X : ι → ℝ), (∀ y, Encloses (a y) (X y)) →
      BallArr.Encloses (k := .real) a (fun y => (X y : ℂ)) := fun a X h y => ⟨by simpa using h y, by simp⟩
  have hq := leaf q Q q_encl
  have hr := leaf r R r_encl
  have ws : ∀ (a : Fin 3 → BallArr .real ι) (A : Fin 3 → ι → ℝ), (∀ c y, Encloses (a c y) (A c y)) →
      (cell_quadratic.square_formula a q).Denotes (fun y => (cell_quadratic.vel_sq (Q y) (fun c => A c y) : ℂ)) := by
    intro a A h
    have ha := fun c => leaf (a c) (A c) (h c)
    refine ⟨_, _, ⟨_, _, ⟨_, _, ha 0, ha 0, fun _ => rfl⟩,
      ⟨_, _, hq, ⟨_, _, ha 1, ha 1, fun _ => rfl⟩, fun _ => rfl⟩, fun _ => rfl⟩,
      ⟨_, _, hq, ⟨_, _, ha 2, ha 2, fun _ => rfl⟩, fun _ => rfl⟩, fun y => ?_⟩
    simp only [cell_quadratic.vel_sq]
    push_cast
    ring
  have proper : ∀ a : Fin 3 → BallArr .real ι, (cell_quadratic.square_formula a q).Proper := fun _ =>
    ⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial, trivial⟩⟩, ⟨trivial, trivial, trivial⟩⟩
  have curl : (cell_quadratic.curl_formula o q r).Denotes
      (fun y => (cell_quadratic.curl_sq (Q y) (R y) (fun c => O c y) : ℂ)) := by
    refine ⟨_, _, ⟨_, _, ⟨_, hr, fun _ => rfl⟩, ⟨_, hr, fun _ => rfl⟩, fun _ => rfl⟩, ws o O o_encl, fun y => ?_⟩
    simp only [cell_quadratic.curl_sq, cell_quadratic.vel_sq]
    push_cast
    ring
  have e1 := _root_.BallExpr.eval_encloses M keepLow (cell_quadratic.curl_formula o q r)
    ⟨⟨trivial, trivial⟩, proper o⟩ curl x
  have e2 := _root_.BallExpr.eval_encloses M keepLow (cell_quadratic.square_formula v q) (proper v) (ws v V v_encl) x
  exact ⟨by simpa using e1.1, by simpa using e2.1⟩

/-- `cross_program`: if the balls of `v`, `z`, `q̂`, `R` and of the weight enclose their numbers, the computed balls
enclose the three numbers `q̂ R⁻¹ w (v × z)`. -/
theorem cell_quadratic.cross_kernel (M : ArithModel) (keepLow : Bool) {ι : Type} (v z : Fin 3 → BallArr .real ι)
    (q r wt : BallArr .real ι) (V Z : Fin 3 → ι → ℝ) (Q R W : ι → ℝ) (v_encl : ∀ c x, Encloses (v c x) (V c x))
    (z_encl : ∀ c x, Encloses (z c x) (Z c x)) (q_encl : ∀ x, Encloses (q x) (Q x))
    (r_encl : ∀ x, Encloses (r x) (R x)) (w_encl : ∀ x, Encloses (wt x) (W x)) (c : Fin 3) (x : ι) :
    Encloses ((cell_quadratic.cross_formula v z q r wt c).eval M keepLow x)
      (cell_quadratic.cross_row (Q x) (R x) (W x) (fun d => V d x) (fun d => Z d x) c) := by
  have leaf : ∀ (a : BallArr .real ι) (X : ι → ℝ), (∀ y, Encloses (a y) (X y)) →
      BallArr.Encloses (k := .real) a (fun y => (X y : ℂ)) := fun a X h y => ⟨by simpa using h y, by simp⟩
  have hq := leaf q Q q_encl
  have hr := leaf r R r_encl
  have hw := leaf wt W w_encl
  have hv := fun d => leaf (v d) (V d) (v_encl d)
  have hz := fun d => leaf (z d) (Z d) (z_encl d)
  have row : ∀ y, cell_quadratic.cross_row (Q y) (R y) (W y) (fun d => V d y) (fun d => Z d y) c
      = Q y * (R y)⁻¹ * W y * (V (c + 1) y * Z (c + 2) y - V (c + 2) y * Z (c + 1) y) := by
    intro y
    fin_cases c <;> rfl
  have D : (cell_quadratic.cross_formula v z q r wt c).Denotes (fun y =>
      (cell_quadratic.cross_row (Q y) (R y) (W y) (fun d => V d y) (fun d => Z d y) c : ℂ)) := by
    refine ⟨_, _, ⟨_, _, ⟨_, _, hq, ⟨_, hr, fun _ => rfl⟩, fun _ => rfl⟩, hw, fun _ => rfl⟩,
      ⟨_, _, ⟨_, _, hv (c + 1), hz (c + 2), fun _ => rfl⟩,
        ⟨_, ⟨_, _, hv (c + 2), hz (c + 1), fun _ => rfl⟩, fun _ => rfl⟩, fun _ => rfl⟩, fun y => ?_⟩
    dsimp only
    rw [row y]
    push_cast
    ring
  have e := _root_.BallExpr.eval_encloses M keepLow (cell_quadratic.cross_formula v z q r wt c)
    ⟨⟨⟨trivial, trivial⟩, trivial⟩, ⟨trivial, trivial⟩, trivial, trivial⟩ D x
  simpa using e.1

/-! ## Trigonometric polynomials: products and exact sampling -/

/-- A finite sum of harmonics with `|m₁| ≤ J1`, `|m₂| ≤ J2`. -/
private def Harm (J1 J2 : ℕ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ (ι : Type) (S : Finset ι) (c : ι → ℂ) (m : ι → ℤ × ℤ),
    (∀ j ∈ S, |(m j).1| ≤ (J1 : ℤ) ∧ |(m j).2| ≤ (J2 : ℤ)) ∧ f = fun a1 a2 => ∑ j ∈ S, (c j * wave (m j) a1 a2).re

private lemma wave_plus (k l : ℤ × ℤ) (a1 a2 : ℝ) : wave (k + l) a1 a2 = wave k a1 a2 * wave l a1 a2 := by
  simp only [wave, Prod.fst_add, Prod.snd_add, Int.cast_add, mul_add, add_mul, Complex.exp_add]
  ring

private lemma wave_star (l : ℤ × ℤ) (a1 a2 : ℝ) : (starRingEnd ℂ) (wave l a1 a2) = wave (-l) a1 a2 := by
  simp only [wave, map_mul, ← Complex.exp_conj, Complex.conj_I, Complex.conj_ofReal, map_intCast, Prod.fst_neg,
    Prod.snd_neg, Int.cast_neg, neg_mul, mul_neg]

private lemma Harm.mode {J1 J2 : ℕ} (K : List Label) (nodup : K.Nodup)
    (degree : ∀ h ∈ K, |h.1| ≤ (J1 : ℤ) ∧ |h.2| ≤ (J2 : ℤ)) (A : Label → ℂ) :
    Harm J1 J2 (fun a1 a2 => modeSum K A (a1, a2)) := by
  refine ⟨Label, K.toFinset, fun k => ((k.mult : ℝ) : ℂ) * A k, fun k => k,
    fun k hk => degree k (List.mem_toFinset.1 hk), ?_⟩
  funext a1 a2
  rw [modeSum_waves K nodup]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_assoc, Complex.re_ofReal_mul]

private lemma Harm.mul {I1 I2 J1 J2 : ℕ} {f g : ℝ → ℝ → ℝ} (hf : Harm I1 I2 f) (hg : Harm J1 J2 g) :
    Harm (I1 + J1) (I2 + J2) (fun a1 a2 => f a1 a2 * g a1 a2) := by
  obtain ⟨ι, S, c, m, hm, rfl⟩ := hf
  obtain ⟨κ, T, d, n, hn, rfl⟩ := hg
  refine ⟨(ι × κ) ⊕ (ι × κ), (S ×ˢ T).disjSum (S ×ˢ T),
    Sum.elim (fun p => c p.1 * d p.2 / 2) (fun p => c p.1 * (starRingEnd ℂ) (d p.2) / 2),
    Sum.elim (fun p => m p.1 + n p.2) (fun p => m p.1 - n p.2), fun j hj => ?_, ?_⟩
  · rcases Finset.mem_disjSum.1 hj with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · have a := hm _ (Finset.mem_product.1 hp).1
      have b := hn _ (Finset.mem_product.1 hp).2
      simp only [Sum.elim_inl, Prod.fst_add, Prod.snd_add, Nat.cast_add]
      exact ⟨(abs_add_le _ _).trans (add_le_add a.1 b.1), (abs_add_le _ _).trans (add_le_add a.2 b.2)⟩
    · have a := hm _ (Finset.mem_product.1 hp).1
      have b := hn _ (Finset.mem_product.1 hp).2
      simp only [Sum.elim_inr, Prod.fst_sub, Prod.snd_sub, Nat.cast_add]
      exact ⟨(abs_sub _ _).trans (add_le_add a.1 b.1), (abs_sub _ _).trans (add_le_add a.2 b.2)⟩
  · funext a1 a2
    rw [Finset.sum_disjSum, ← Finset.sum_add_distrib, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Sum.elim_inl, Sum.elim_inr]
    have e1 : c p.1 * d p.2 / 2 * wave (m p.1 + n p.2) a1 a2
        = (c p.1 * wave (m p.1) a1 a2) * (d p.2 * wave (n p.2) a1 a2) / 2 := by rw [wave_plus]; ring
    have e2 : c p.1 * (starRingEnd ℂ) (d p.2) / 2 * wave (m p.1 - n p.2) a1 a2
        = (c p.1 * wave (m p.1) a1 a2) * (starRingEnd ℂ) (d p.2 * wave (n p.2) a1 a2) / 2 := by
      rw [sub_eq_add_neg, wave_plus, ← wave_star, map_mul]; ring
    have pr : ∀ X Y : ℂ, X.re * Y.re = (X * Y / 2).re + (X * (starRingEnd ℂ) Y / 2).re := by
      intro X Y
      simp only [Complex.div_ofNat_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    rw [e1, e2]
    exact pr _ _

private lemma Harm.sampled {J1 J2 N1 N2 : ℕ} {f : ℝ → ℝ → ℝ} (h : Harm J1 J2 f) (h1 : J1 < N1) (h2 : J2 < N2) :
    SampleExact N1 N2 f := by
  obtain ⟨ι, S, c, m, hm, rfl⟩ := h
  refine SampleExact.sum _ _ fun j hj => sampleExact_wave (by omega) (by omega) _ _ ?_ ?_
  · exact (hm j hj).1.trans_lt (by exact_mod_cast h1)
  · exact (hm j hj).2.trans_lt (by exact_mod_cast h2)

/-! ## Conclusion 2: the step to the integral -/

/-- The samples of the plan resolve `|ω|² |U|²`: if all keys have `|k₁| ≤ J₁`, `|k₂| ≤ J₂` and there are at least
`4J + 1` samples in each angle (`plan_quadratic`, item 5), the mean over the samples is the mean over the torus. -/
theorem cell_quadratic.samples_exact (q R : ℝ) (K : List Label) (nodup : K.Nodup) {J1 J2 N1 N2 : ℕ}
    (degree : ∀ h ∈ K, |h.1| ≤ (J1 : ℤ) ∧ |h.2| ≤ (J2 : ℤ)) (samples1 : 4 * J1 < N1) (samples2 : 4 * J2 < N2)
    (Ao Av : Fin 3 → Label → ℂ) :
    SampleExact N1 N2 (fun a1 a2 => cell_quadratic.curl_sq q R (fun c => modeSum K (Ao c) (a1, a2)) *
      cell_quadratic.vel_sq q (fun c => modeSum K (Av c) (a1, a2))) := by
  have mo := fun A : Label → ℂ => Harm.mode K nodup degree A
  have term : ∀ c d : Fin 3, SampleExact N1 N2 (fun a1 a2 =>
      (modeSum K (Ao c) (a1, a2) * modeSum K (Ao c) (a1, a2)) *
        (modeSum K (Av d) (a1, a2) * modeSum K (Av d) (a1, a2))) := fun c d =>
    (((mo (Ao c)).mul (mo (Ao c))).mul ((mo (Av d)).mul (mo (Av d)))).sampled (by omega) (by omega)
  obtain ⟨g, hg⟩ : ∃ g : Fin 3 → ℝ, g = ![1, q, q] := ⟨_, rfl⟩
  have e : (fun a1 a2 => cell_quadratic.curl_sq q R (fun c => modeSum K (Ao c) (a1, a2)) *
        cell_quadratic.vel_sq q (fun c => modeSum K (Av c) (a1, a2)))
      = fun a1 a2 => ∑ c : Fin 3, ∑ d : Fin 3, (R⁻¹ ^ 2 * g c * g d) *
          ((modeSum K (Ao c) (a1, a2) * modeSum K (Ao c) (a1, a2)) *
            (modeSum K (Av d) (a1, a2) * modeSum K (Av d) (a1, a2))) := by
    funext a1 a2
    have g0 : g 0 = 1 := by rw [hg]; rfl
    have g1 : g 1 = q := by rw [hg]; rfl
    have g2 : g 2 = q := by rw [hg]; rfl
    simp only [cell_quadratic.curl_sq, cell_quadratic.vel_sq, Fin.sum_univ_three, g0, g1, g2]
    ring
  rw [e]
  exact SampleExact.sum _ _ fun c _ => SampleExact.sum _ _ fun d _ => SampleExact.const_mul _ (term c d)

/-- **Conclusion 2 of `cell_quadratic`, to the integral over the cell.** The cell comes in the slabs `a`, the slab `a`
in `Bk a ≤ c` blocks, the block `b` with `size a b` nodes; together these are the nodes of the cell. `B a` is the matrix
`bound` of the slab `a`. `node` is the point of a node, `W` the number that its weight ball `"ow"` encloses.
`q p`, `R p` are `q̂` and the radius at the point `p`, `Ao i d p`, `Av i d p` the amplitudes of the component `d` of
`R ω_i` and of `U_i`, for one fixed `κ`. The balls `curl`, `vel` enclose `|ω_i|²` and `|U_l|²` at the samples (contracts
of `torus_samples` and of the kernel, `cell_quadratic.sq_kernel`).

Then every entry is `≥ 0`, `+∞` or not a number. If the entries of all slabs are finite, then for every measure `μ`
(`dμ` on the cell) for which the weights bound integrals of admissible functions from above, and admissible mean
`G = mean of |ω_i|² |U_l|²` (planned degrees `"ow"`):
`(1 − (C + c + 4) u) ∫ G dμ − 10²⁰·2⁻¹⁰⁷³·(number of nodes) ≤ Σ_a B a i l`. -/
theorem cell_quadratic.integral (M M0 : ArithModel) (lastError : List Bool → Prog ℤ) {Sl P : Type} [Fintype Sl]
    [MeasurableSpace P] {k N1 N2 C c : ℕ} {Bk : Sl → ℕ} {size : (a : Sl) → Fin (Bk a) → ℕ}
    {w : (a : Sl) → (b : Fin (Bk a)) → Fin (size a b) → RealBall}
    {curl vel : (a : Sl) → (b : Fin (Bk a)) → Fin k → Fin (size a b) → Fin (N1 * N2) → RealBall}
    {B : Sl → Fin k → Fin k → Float64Val}
    (result : ∀ a, B a ∈ cell_quadratic M M0 lastError (w a) (curl a) (vel a))
    (last_reported : ∀ l s, s ∈ lastError (l ++ [false]) → s ≠ 0)
    (kept : ∀ s, s ∈ lastError [false, true] → s ≠ 0)
    (block : ∀ a b, 0 < size a b ∧ size a b * (N1 * N2) ≤ C)
    (C5 : C ≤ 5 * 10 ^ 7) (count : ∀ a, Bk a ≤ c) (few : c ≤ 10 ^ 9)
    (K : List Label) (nodup : K.Nodup) {J1 J2 : ℕ} (degree : ∀ h ∈ K, |h.1| ≤ (J1 : ℤ) ∧ |h.2| ≤ (J2 : ℤ))
    (samples1 : 4 * J1 < N1) (samples2 : 4 * J2 < N2)
    (node : (Σ a : Sl, Σ b : Fin (Bk a), Fin (size a b)) → P)
    (W : (Σ a : Sl, Σ b : Fin (Bk a), Fin (size a b)) → ℝ)
    (q R : P → ℝ) (Ao Av : Fin k → Fin 3 → P → Label → ℂ)
    (w_encl : ∀ a b ν, Encloses (w a b ν) (W ⟨a, b, ν⟩))
    (curl_encl : ∀ a b i ν (s : Fin N1 × Fin N2), Encloses (curl a b i ν (finProdFinEquiv s))
      (cell_quadratic.curl_sq (q (node ⟨a, b, ν⟩)) (R (node ⟨a, b, ν⟩)) (fun d =>
        modeSum K (Ao i d (node ⟨a, b, ν⟩)) (2 * Real.pi * (s.1 : ℕ) / N1, 2 * Real.pi * (s.2 : ℕ) / N2))))
    (vel_encl : ∀ a b l ν (s : Fin N1 × Fin N2), Encloses (vel a b l ν (finProdFinEquiv s))
      (cell_quadratic.vel_sq (q (node ⟨a, b, ν⟩)) (fun d =>
        modeSum K (Av l d (node ⟨a, b, ν⟩)) (2 * Real.pi * (s.1 : ℕ) / N1, 2 * Real.pi * (s.2 : ℕ) / N2))))
    (q0 : ∀ p, 0 ≤ q p) (i l : Fin k)
    (small : ∀ a b ν (s : Fin N1 × Fin N2), cell_quadratic.vel_sq (q (node ⟨a, b, ν⟩)) (fun d =>
      modeSum K (Av l d (node ⟨a, b, ν⟩)) (2 * Real.pi * (s.1 : ℕ) / N1, 2 * Real.pi * (s.2 : ℕ) / N2)) ≤ 10 ^ 20) :
    let G : P → ℝ := fun p => cell_quadratic.mean_product (q p) (R p) K (fun d => Ao i d p) (fun d => Av l d p)
    (∀ a, NonNegOrInf (B a i l)) ∧
    ((∀ a, (B a i l).IsFin) →
      ∀ (μ : MeasureTheory.Measure P) (Adm : (P → ℝ) → Prop), UpperRule W node μ Adm → Adm G →
        (1 - ((C : ℝ) + c + 4) * u) * ∫ p, G p ∂μ
          - 10 ^ 20 * 2 ^ (-1073 : ℤ) * ((∑ a, ∑ b, size a b : ℕ) : ℝ) ≤ ∑ a, (B a i l).val) := by
  intro G
  have u0 := u_nonneg
  have N1pos : 0 < N1 := by omega
  have N2pos : 0 < N2 := by omega
  have nsq : ∀ p (o : Fin 3 → ℝ), 0 ≤ cell_quadratic.vel_sq (q p) o := fun p o =>
    add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg (q0 p) (sq_nonneg _))) (mul_nonneg (q0 p) (sq_nonneg _))
  have csq : ∀ p (r : ℝ) (o : Fin 3 → ℝ), 0 ≤ cell_quadratic.curl_sq (q p) r o := fun p r o =>
    mul_nonneg (sq_nonneg _) (nsq p o)
  -- the exact numbers at the samples, in the order of the program
  obtain ⟨x, hx⟩ : ∃ x : (a : Sl) → (b : Fin (Bk a)) → Fin (size a b) → Fin (N1 * N2) → ℝ, x = fun a b ν s =>
      cell_quadratic.curl_sq (q (node ⟨a, b, ν⟩)) (R (node ⟨a, b, ν⟩)) (fun d => modeSum K (Ao i d (node ⟨a, b, ν⟩))
        (2 * Real.pi * ((finProdFinEquiv.symm s).1 : ℕ) / N1, 2 * Real.pi * ((finProdFinEquiv.symm s).2 : ℕ) / N2)) :=
    ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : (a : Sl) → (b : Fin (Bk a)) → Fin (size a b) → Fin (N1 * N2) → ℝ, y = fun a b ν s =>
      cell_quadratic.vel_sq (q (node ⟨a, b, ν⟩)) (fun d => modeSum K (Av l d (node ⟨a, b, ν⟩))
        (2 * Real.pi * ((finProdFinEquiv.symm s).1 : ℕ) / N1, 2 * Real.pi * ((finProdFinEquiv.symm s).2 : ℕ) / N2)) :=
    ⟨_, rfl⟩
  have curl_all : ∀ a b i' ν s, Encloses (curl a b i' ν s)
      (cell_quadratic.curl_sq (q (node ⟨a, b, ν⟩)) (R (node ⟨a, b, ν⟩)) (fun d => modeSum K (Ao i' d (node ⟨a, b, ν⟩))
        (2 * Real.pi * ((finProdFinEquiv.symm s).1 : ℕ) / N1,
          2 * Real.pi * ((finProdFinEquiv.symm s).2 : ℕ) / N2))) := fun a b i' ν s => by
    have h := curl_encl a b i' ν (finProdFinEquiv.symm s)
    rwa [Equiv.apply_symm_apply] at h
  have vel_all : ∀ a b l' ν s, Encloses (vel a b l' ν s)
      (cell_quadratic.vel_sq (q (node ⟨a, b, ν⟩)) (fun d => modeSum K (Av l' d (node ⟨a, b, ν⟩))
        (2 * Real.pi * ((finProdFinEquiv.symm s).1 : ℕ) / N1,
          2 * Real.pi * ((finProdFinEquiv.symm s).2 : ℕ) / N2))) := fun a b l' ν s => by
    have h := vel_encl a b l' ν (finProdFinEquiv.symm s)
    rwa [Equiv.apply_symm_apply] at h
  have xe : ∀ a b ν s, Encloses (curl a b i ν s) (x a b ν s) := fun a b ν s => by rw [hx]; exact curl_all a b i ν s
  have ye : ∀ a b ν s, Encloses (vel a b l ν s) (y a b ν s) := fun a b ν s => by rw [hy]; exact vel_all a b l ν s
  have x0 : ∀ a b ν s, 0 ≤ x a b ν s := fun a b ν s => by rw [hx]; exact csq _ _ _
  have y0 : ∀ a b ν s, 0 ≤ y a b ν s := fun a b ν s => by rw [hy]; exact nsq _ _
  have y1 : ∀ a b ν s, y a b ν s ≤ 10 ^ 20 := fun a b ν s => by rw [hy]; exact small a b ν _
  -- one slab: the contract of `box.lean`
  have slab : ∀ a, NonNegOrInf (B a i l) ∧ ((B a i l).IsFin → (∀ b ν, 0 ≤ W ⟨a, b, ν⟩) →
      (1 - ((C : ℝ) + Bk a + 4) * u) * (∑ b, ∑ ν, W ⟨a, b, ν⟩ * ((∑ s, x a b ν s * y a b ν s) / ((N1 * N2 : ℕ) : ℝ)))
        - 10 ^ 20 * 2 ^ (-1073 : ℤ) * ((∑ b, size a b : ℕ) : ℝ) ≤ (B a i l).val) := by
    intro a
    by_cases h0 : Bk a = 0
    · have noB : IsEmpty (Fin (Bk a)) := by rw [h0]; infer_instance
      have Bz : B a = fun _ _ => float64Zero := by
        have h := result a
        have e : List.finRange (Bk a) = [] := List.eq_nil_iff_forall_not_mem.2 fun b _ => noB.elim b
        rw [cell_quadratic_def, e, List.foldlM_nil] at h
        simpa only [Prog.mem_pure] using h
      refine ⟨by rw [Bz]; exact nonNegOrInf_zero, fun _ _ => ?_⟩
      rw [Bz]
      simp [float64Zero, Float64Val.val]
    · have b0 : Fin (Bk a) := ⟨0, Nat.pos_of_ne_zero h0⟩
      have nsC : N1 * N2 ≤ C := le_trans (Nat.le_mul_of_pos_left _ (block a b0).1) (block a b0).2
      -- the other two parts of the contract are not used here: any balls
      obtain ⟨ec, hec⟩ := cell_quadratic.curl_error.exists_result M (m := 1) (ns := N1 * N2)
        (fun _ _ _ => ⟨float64Zero, float64Zero, float64Zero⟩)
      obtain ⟨ex, hex⟩ := cell_quadratic.cross_error.exists_result M (N := 0) (fun p => p.elim0)
      have h := cell_quadratic.contract M M0 lastError (C := C) (result a) last_reported kept
        (Nat.mul_pos N1pos N2pos) (block a) C5 ((count a).trans few)
        (fun b i' ν s => (upper_end.contract M _ _ (curl_all a b i' ν s)).1)
        (fun b l' ν s => (upper_end.contract M _ _ (vel_all a b l' ν s)).1)
        (fun b ν => (upper_end.contract M _ _ (w_encl a b ν)).1) hec hex Nat.one_pos (by omega) (by omega)
      obtain ⟨nn, hB⟩ := h.1 i l
      exact ⟨nn, fun fin W0 => hB fin (x a) (y a) (fun b ν => W ⟨a, b, ν⟩) (xe a) (ye a) (w_encl a) W0 (x0 a) (y0 a)
        (y1 a)⟩
  refine ⟨fun a => (slab a).1, fun fin μ Adm rule adm => ?_⟩
  have G0 : ∀ p, 0 ≤ G p := fun p => by
    change 0 ≤ torus_mean _
    unfold torus_mean
    have pi0 : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    exact mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (intervalIntegral.integral_nonneg pi0 fun a1 _ =>
      intervalIntegral.integral_nonneg pi0 fun a2 _ => mul_nonneg (csq _ _ _) (nsq _ _))
  -- the mean over the samples is the mean over the torus
  have mean : ∀ a b ν, (∑ s, x a b ν s * y a b ν s) / ((N1 * N2 : ℕ) : ℝ) = G (node ⟨a, b, ν⟩) := by
    intro a b ν
    have h := (cell_quadratic.samples_exact (q (node ⟨a, b, ν⟩)) (R (node ⟨a, b, ν⟩)) K nodup degree samples1 samples2
      (fun d => Ao i d (node ⟨a, b, ν⟩)) (fun d => Av l d (node ⟨a, b, ν⟩))).2
    refine Eq.trans (congrArg (· / ((N1 * N2 : ℕ) : ℝ)) ?_) h
    rw [hx, hy]
    exact Equiv.sum_comp finProdFinEquiv.symm (fun t : Fin N1 × Fin N2 =>
      cell_quadratic.curl_sq (q (node ⟨a, b, ν⟩)) (R (node ⟨a, b, ν⟩)) (fun d => modeSum K (Ao i d (node ⟨a, b, ν⟩))
          (2 * Real.pi * (t.1 : ℕ) / N1, 2 * Real.pi * (t.2 : ℕ) / N2)) *
        cell_quadratic.vel_sq (q (node ⟨a, b, ν⟩)) (fun d => modeSum K (Av l d (node ⟨a, b, ν⟩))
          (2 * Real.pi * (t.1 : ℕ) / N1, 2 * Real.pi * (t.2 : ℕ) / N2)))
  have total : ∑ n, W n * G (node n) = ∑ a, ∑ b, ∑ ν, W ⟨a, b, ν⟩ * G (node ⟨a, b, ν⟩) := by
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun a _ => by rw [Fintype.sum_sigma]
  have fac : 0 ≤ 1 - ((C : ℝ) + c + 4) * u := by
    have h1 : (C : ℝ) ≤ 5 * 10 ^ 7 := by exact_mod_cast C5
    have h2 : (c : ℝ) ≤ 10 ^ 9 := by exact_mod_cast few
    have h3 := mul_le_mul_of_nonneg_right
      (show (C : ℝ) + c + 4 ≤ 5 * 10 ^ 7 + 10 ^ 9 + 4 by linarith) u0
    have h4 : (5 * 10 ^ 7 + 10 ^ 9 + 4 : ℝ) * u ≤ 1 := by unfold u; norm_num
    linarith
  have each : ∀ a, (1 - ((C : ℝ) + c + 4) * u) * (∑ b, ∑ ν, W ⟨a, b, ν⟩ * G (node ⟨a, b, ν⟩))
      - 10 ^ 20 * 2 ^ (-1073 : ℤ) * ((∑ b, size a b : ℕ) : ℝ) ≤ (B a i l).val := by
    intro a
    have h := (slab a).2 (fin a) (fun b ν => rule.1 _)
    simp only [mean] at h
    have S0 : 0 ≤ ∑ b, ∑ ν, W ⟨a, b, ν⟩ * G (node ⟨a, b, ν⟩) :=
      Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun ν _ => mul_nonneg (rule.1 _) (G0 _)
    have le : (Bk a : ℝ) ≤ c := by exact_mod_cast count a
    have h1 := mul_le_mul_of_nonneg_right
      (show (C : ℝ) + Bk a + 4 ≤ C + c + 4 by linarith) u0
    have h2 := mul_le_mul_of_nonneg_right
      (show 1 - ((C : ℝ) + c + 4) * u ≤ 1 - ((C : ℝ) + Bk a + 4) * u by linarith) S0
    exact (sub_le_sub_right h2 _).trans h
  have sum := Finset.sum_le_sum (s := Finset.univ) fun a _ => each a
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← total, ← Nat.cast_sum] at sum
  exact (sub_le_sub_right (mul_le_mul_of_nonneg_left (rule.2 G adm G0).2 fac) _).trans sum

/-! ## Conclusion 3: the pairings with the adjoint fields -/

private lemma l2_equiv {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (f : κ → ℝ) :
    l2 (fun p => f (e p)) = l2 f := by
  unfold l2
  rw [Equiv.sum_comp e (fun t => f t ^ 2)]

/-- The parts (B) and (C) of `cell_quadratic.contract` alone: the error lengths of one row of `curl_mid` and of one row
of `cross_mid`. -/
private lemma row_errors (M M0 : ArithModel) (lastError : List Bool → Prog ℤ)
    (last_reported : ∀ l s, s ∈ lastError (l ++ [false]) → s ≠ 0)
    (kept : ∀ s, s ∈ lastError [false, true] → s ≠ 0)
    {m ns N : ℕ} (ns0 : 0 < ns) (m0 : 0 < m) (curl_len : 3 * (m * ns) ≤ 2 * 10 ^ 8) (cross_len : N ≤ 2 * 10 ^ 8)
    {curl_balls : Fin 3 → Fin m → Fin ns → RealBall} {e_curl : Float64Val}
    (curl_result : e_curl ∈ cell_quadratic.curl_error M curl_balls)
    {cross_balls : Fin N → RealBall} {e_cross : Float64Val}
    (cross_result : e_cross ∈ cell_quadratic.cross_error M cross_balls) :
    (NonNegOrInf e_curl ∧ (e_curl.IsFin →
      (∀ c ν s, (curl_balls c ν s).lo.IsFin ∧ (curl_balls c ν s).rad.IsFin) ∧
      ∀ F : Fin 3 → Fin m → Fin ns → ℝ, (∀ c ν s, Encloses (curl_balls c ν s) (F c ν s)) →
        (∀ c ν s, (curl_balls c ν s).hi.IsFin) →
        l2 (fun p : Fin 3 × Fin m × Fin ns => (curl_balls p.1 p.2.1 p.2.2).hi.val - F p.1 p.2.1 p.2.2)
          ≤ (1 + 2 / 10 ^ 8) * e_curl.val + 1 / 10 ^ 157)) ∧
    (NonNegOrInf e_cross ∧ (e_cross.IsFin →
      (∀ q, (cross_balls q).lo.IsFin ∧ (cross_balls q).rad.IsFin) ∧
      ∀ F : Fin N → ℝ, (∀ q, Encloses (cross_balls q) (F q)) → (∀ q, (cross_balls q).hi.IsFin) →
        l2 (fun q => (cross_balls q).hi.val - F q) ≤ (1 + 2 / 10 ^ 8) * e_cross.val + 1 / 10 ^ 157)) := by
  -- no block: the matrix is zero, and the first part of the contract says nothing
  have empty : (fun _ _ => float64Zero : Fin 0 → Fin 0 → Float64Val) ∈ cell_quadratic M M0 lastError
      (Bk := 0) (k := 0) (ns := ns) (size := fun _ => 0) (fun b => b.elim0) (fun b => b.elim0) (fun b => b.elim0) := by
    rw [cell_quadratic_def, List.finRange_zero, List.foldlM_nil]
    simp
  exact (cell_quadratic.contract M M0 lastError (C := 0) empty last_reported kept ns0 (fun b => b.elim0)
    (by norm_num) (by norm_num) (fun b => b.elim0) (fun b => b.elim0) (fun b => b.elim0) curl_result cross_result m0
    curl_len cross_len).2


/-- `(ω × v) · z = ω · (v × z)` as the program uses it: the stored slots `o = R ω` times the three numbers of
`cross_program` are the weight times `(ω × v) · z`. -/
theorem cell_quadratic.triple (q R w : ℝ) (o v z : Fin 3 → ℝ) :
    ∑ c, o c * cell_quadratic.cross_row q R w v z c
      = w * cell_quadratic.dot q (cell_quadratic.cross q R o v) z := by
  simp [Fin.sum_univ_three, cell_quadratic.cross_row, cell_quadratic.dot, cell_quadratic.cross]
  ring

/-- The exact scalar product of the two long rows of a tangent `i` (of `curl_mid`) and of a tangent `l` with an adjoint
field `j` (of `cross_mid`, weight `W / ns`, line 782) is `Σ_ν W_ν mean((ω_i × U_l) · ζ_j)`. -/
theorem cell_quadratic.long_rows {m ns : ℕ} (q R W : Fin m → ℝ) (o v z : Fin 3 → Fin m → Fin ns → ℝ) :
    ∑ p : Fin (3 * (m * ns)),
      o (cell_quadratic.flat m ns p).1 (cell_quadratic.flat m ns p).2.1 (cell_quadratic.flat m ns p).2.2 *
      cell_quadratic.cross_row (q (cell_quadratic.flat m ns p).2.1) (R (cell_quadratic.flat m ns p).2.1)
        (W (cell_quadratic.flat m ns p).2.1 / ns)
        (fun d => v d (cell_quadratic.flat m ns p).2.1 (cell_quadratic.flat m ns p).2.2)
        (fun d => z d (cell_quadratic.flat m ns p).2.1 (cell_quadratic.flat m ns p).2.2)
        (cell_quadratic.flat m ns p).1
      = cell_quadratic.number q R W o v z := by
  rw [Equiv.sum_comp (cell_quadratic.flat m ns) (fun t : Fin 3 × Fin m × Fin ns => o t.1 t.2.1 t.2.2 *
      cell_quadratic.cross_row (q t.2.1) (R t.2.1) (W t.2.1 / ns) (fun d => v d t.2.1 t.2.2)
        (fun d => z d t.2.1 t.2.2) t.1), Fintype.sum_prod_type_right, Fintype.sum_prod_type]
  dsimp only
  unfold cell_quadratic.number
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  exact (cell_quadratic.triple (q ν) (R ν) (W ν / ns) (fun c => o c ν s) (fun d => v d ν s) (fun d => z d ν s)).trans
    (by ring)

/-- `cell_quadratic.second_order` with the mean over the samples: `o`, `v`, `z` are any exact numbers at the samples. -/
private theorem second_order_samples (M M0 : ArithModel) (lastError : List Bool → Prog ℤ) {k nz m ns : ℕ}
    {curl_balls : Fin k → Fin 3 → Fin m → Fin ns → RealBall}
    {cross_balls : Fin (k * nz) → Fin 3 → Fin m → Fin ns → RealBall}
    {curl_err : Fin k → Float64Val} {cross_err : Fin (k * nz) → Float64Val}
    {acc out : Fin k → Fin (k * nz) → Float64Val × Float64Val}
    (curl_result : ∀ i, curl_err i ∈ cell_quadratic.curl_error M (curl_balls i))
    (cross_result : ∀ r, cross_err r ∈ cell_quadratic.cross_error M (fun p =>
      cross_balls r (cell_quadratic.flat m ns p).1 (cell_quadratic.flat m ns p).2.1 (cell_quadratic.flat m ns p).2.2))
    (result : out ∈ add_pairing M M0 lastError (cell_quadratic.long_row curl_balls) curl_err
      (cell_quadratic.long_row cross_balls) cross_err id acc)
    (last_reported : ∀ l s, s ∈ lastError (l ++ [false]) → s ≠ 0)
    (kept : ∀ s, s ∈ lastError [false, true] → s ≠ 0)
    (m0 : 0 < m) (ns0 : 0 < ns) (P0 : ∀ i r, NonNegOrInf (acc i r).2)
    (q R W : Fin m → ℝ) (o v : Fin k → Fin 3 → Fin m → Fin ns → ℝ) (z : Fin nz → Fin 3 → Fin m → Fin ns → ℝ)
    (curl_encl : ∀ i c ν s, Encloses (curl_balls i c ν s) (o i c ν s))
    (cross_encl : ∀ l j c ν s, Encloses (cross_balls (finProdFinEquiv (l, j)) c ν s)
      (cell_quadratic.cross_row (q ν) (R ν) (W ν / ns) (fun d => v l d ν s) (fun d => z j d ν s) c)) :
    ∀ (i l : Fin k) (j : Fin nz),
      let r := finProdFinEquiv (l, j)
      let N := cell_quadratic.number q R W (o i) (v l) (z j)
      NonNegOrInf (out i r).2 ∧
      ((out i r).2.IsFin →
        (acc i r).1.IsFin ∧ (acc i r).2.IsFin ∧ (out i r).1.IsFin ∧ (curl_err i).IsFin ∧ (cross_err r).IsFin ∧
        (acc i r).2.val ≤ (out i r).2.val ∧
        ∀ L : ℝ, 1 ≤ L →
          ((curl_err i).val < 2 / 10 ^ 149 →
            l2 (fun p => (cell_quadratic.long_row curl_balls i p).val) < 1 / 10 ^ 132 →
            l2 (fun p => (cell_quadratic.long_row cross_balls r p).val) ≤ L ∧ (cross_err r).val ≤ L) →
          ((cross_err r).val < 2 / 10 ^ 149 →
            l2 (fun p => (cell_quadratic.long_row cross_balls r p).val) < 1 / 10 ^ 132 →
            l2 (fun p => (cell_quadratic.long_row curl_balls i p).val) ≤ L ∧ (curl_err i).val ≤ L) →
          ∃ loss : ℝ, 0 ≤ loss ∧ loss ≤ 7 * L / 10 ^ 157 ∧
            (¬ ((curl_err i).val < 2 / 10 ^ 149 ∧
                  l2 (fun p => (cell_quadratic.long_row curl_balls i p).val) < 1 / 10 ^ 132) →
              ¬ ((cross_err r).val < 2 / 10 ^ 149 ∧
                  l2 (fun p => (cell_quadratic.long_row cross_balls r p).val) < 1 / 10 ^ 132) → loss = 0) ∧
            (∀ S : ℝ, |S - (acc i r).1.val| ≤ (acc i r).2.val →
              |S + N - (out i r).1.val| ≤ (out i r).2.val + loss) ∧
            ∀ S lam : ℝ, |S - (acc i r).1.val| ≤ (1 - 3 / 10 ^ 7) * (acc i r).2.val + lam →
              |S + N - (out i r).1.val| ≤ (1 - 3 / 10 ^ 7) * (out i r).2.val + lam + loss) := by
  have short : 3 * (m * ns) < 2 * 10 ^ 8 := by
    have h := result
    rw [add_pairing_def] at h
    simp only [Prog.mem_bind, Prog.mem_require] at h
    obtain ⟨_, short, _⟩ := h
    exact short
  intro i l j r N
  have errs := fun (i' : Fin k) (r' : Fin (k * nz)) => row_errors M M0 lastError last_reported kept ns0 m0
    (by omega) (by omega) (curl_result i') (cross_result r')
  have h := (add_pairing.contract M M0 lastError result Function.injective_id last_reported kept
    (fun i' => (errs i' r).1.1) (fun r' => (errs i r').2.1) (fun i' r' => P0 i' r')).2 i r
  simp only [id_eq] at h
  refine ⟨h.1, fun fin => ?_⟩
  obtain ⟨m1, p1, m2, ea, ec, af, cf, grows, pay⟩ := h.2 fin
  refine ⟨m1, p1, m2, ea, ec, grows, fun L L1 ta tc => ?_⟩
  -- the two rows against the exact numbers, with the error lengths of `cell_quadratic.contract`
  have ha : l2 (fun p => (cell_quadratic.long_row curl_balls i p).val
        - o i (cell_quadratic.flat m ns p).1 (cell_quadratic.flat m ns p).2.1 (cell_quadratic.flat m ns p).2.2)
      ≤ (1 + 2 / 10 ^ 8) * (curl_err i).val + 1 / 10 ^ 157 := by
    have hi : ∀ c ν s, (curl_balls i c ν s).hi.IsFin := fun c ν s => by
      have h := af ((cell_quadratic.flat m ns).symm (c, ν, s))
      unfold cell_quadratic.long_row at h
      rwa [Equiv.apply_symm_apply] at h
    refine le_of_eq_of_le ?_ (((errs i r).1.2 ea).2 (o i) (curl_encl i) hi)
    exact l2_equiv (cell_quadratic.flat m ns) (fun t => (curl_balls i t.1 t.2.1 t.2.2).hi.val - o i t.1 t.2.1 t.2.2)
  have hc := ((errs i r).2.2 ec).2 (fun p => cell_quadratic.cross_row (q (cell_quadratic.flat m ns p).2.1)
      (R (cell_quadratic.flat m ns p).2.1) (W (cell_quadratic.flat m ns p).2.1 / ns)
      (fun d => v l d (cell_quadratic.flat m ns p).2.1 (cell_quadratic.flat m ns p).2.2)
      (fun d => z j d (cell_quadratic.flat m ns p).2.1 (cell_quadratic.flat m ns p).2.2)
      (cell_quadratic.flat m ns p).1) (fun p => cross_encl l j _ _ _) cf
  obtain ⟨loss, loss0, loss1, lossz, one, two⟩ := pay
    (fun p => o i (cell_quadratic.flat m ns p).1 (cell_quadratic.flat m ns p).2.1 (cell_quadratic.flat m ns p).2.2)
    (fun p => cell_quadratic.cross_row (q (cell_quadratic.flat m ns p).2.1)
      (R (cell_quadratic.flat m ns p).2.1) (W (cell_quadratic.flat m ns p).2.1 / ns)
      (fun d => v l d (cell_quadratic.flat m ns p).2.1 (cell_quadratic.flat m ns p).2.2)
      (fun d => z j d (cell_quadratic.flat m ns p).2.1 (cell_quadratic.flat m ns p).2.2)
      (cell_quadratic.flat m ns p).1) L ha hc L1 ta tc
  have number := cell_quadratic.long_rows q R W (o i) (v l) (z j)
  refine ⟨loss, loss0, loss1, lossz, fun S hS => ?_, fun S lam hS => ?_⟩
  · have h := one S hS
    rwa [number] at h
  · have h := two S lam hS
    rwa [number] at h

/-- The samples of the plan resolve `(ω × U) · ζ`: if the keys of the tangents have `|k₁| ≤ J₁`, `|k₂| ≤ J₂`, those of
the adjoint fields `|k₁| ≤ Z₁`, `|k₂| ≤ Z₂`, and there are more than `2J + Z` samples in each angle (test of line 727),
the mean over the samples is the mean over the torus. -/
theorem cell_quadratic.samples_exact_triple (q R : ℝ) (K Kz : List Label) (nodup : K.Nodup) (nodupz : Kz.Nodup)
    {J1 J2 Z1 Z2 N1 N2 : ℕ} (degree : ∀ h ∈ K, |h.1| ≤ (J1 : ℤ) ∧ |h.2| ≤ (J2 : ℤ))
    (degreez : ∀ h ∈ Kz, |h.1| ≤ (Z1 : ℤ) ∧ |h.2| ≤ (Z2 : ℤ)) (samples1 : 2 * J1 + Z1 < N1)
    (samples2 : 2 * J2 + Z2 < N2) (Ao Av Az : Fin 3 → Label → ℂ) :
    SampleExact N1 N2 (fun a1 a2 => cell_quadratic.dot q (cell_quadratic.cross q R
      (fun c => modeSum K (Ao c) (a1, a2)) (fun c => modeSum K (Av c) (a1, a2)))
      (fun c => modeSum Kz (Az c) (a1, a2))) := by
  have term : ∀ a b c : Fin 3, SampleExact N1 N2 (fun a1 a2 =>
      modeSum K (Ao a) (a1, a2) * modeSum K (Av b) (a1, a2) * modeSum Kz (Az c) (a1, a2)) := fun a b c =>
    (((Harm.mode K nodup degree (Ao a)).mul (Harm.mode K nodup degree (Av b))).mul
      (Harm.mode Kz nodupz degreez (Az c))).sampled (by omega) (by omega)
  have e : (fun a1 a2 => cell_quadratic.dot q (cell_quadratic.cross q R
        (fun c => modeSum K (Ao c) (a1, a2)) (fun c => modeSum K (Av c) (a1, a2)))
        (fun c => modeSum Kz (Az c) (a1, a2)))
      = fun a1 a2 => ∑ c : Fin 3, ((R⁻¹ * q) *
            (modeSum K (Ao c) (a1, a2) * modeSum K (Av (c + 1)) (a1, a2) * modeSum Kz (Az (c + 2)) (a1, a2))
          + -(R⁻¹ * q) *
            (modeSum K (Ao c) (a1, a2) * modeSum K (Av (c + 2)) (a1, a2) * modeSum Kz (Az (c + 1)) (a1, a2))) := by
    funext a1 a2
    simp [Fin.sum_univ_three, cell_quadratic.dot, cell_quadratic.cross]
    ring
  rw [e]
  exact SampleExact.sum _ _ fun c _ => SampleExact.add (SampleExact.const_mul _ (term _ _ _))
    (SampleExact.const_mul _ (term _ _ _))

/-- The number of `cell_quadratic.long_rows`, for fields given by their amplitudes: the mean over the `N1 × N2` samples
is the mean over the two angles, so it is `Σ_ν W_ν mean((ω × U) · ζ)`. -/
theorem cell_quadratic.number_mean {m N1 N2 J1 J2 Z1 Z2 : ℕ} (q R W : Fin m → ℝ) (K Kz : List Label)
    (nodup : K.Nodup) (nodupz : Kz.Nodup) (degree : ∀ h ∈ K, |h.1| ≤ (J1 : ℤ) ∧ |h.2| ≤ (J2 : ℤ))
    (degreez : ∀ h ∈ Kz, |h.1| ≤ (Z1 : ℤ) ∧ |h.2| ≤ (Z2 : ℤ)) (samples1 : 2 * J1 + Z1 < N1)
    (samples2 : 2 * J2 + Z2 < N2) (Ao Av Az : Fin 3 → Fin m → Label → ℂ) :
    cell_quadratic.number (ns := N1 * N2) q R W
      (fun c ν s => modeSum K (Ao c ν) (2 * Real.pi * ((finProdFinEquiv.symm s).1 : ℕ) / N1,
        2 * Real.pi * ((finProdFinEquiv.symm s).2 : ℕ) / N2))
      (fun c ν s => modeSum K (Av c ν) (2 * Real.pi * ((finProdFinEquiv.symm s).1 : ℕ) / N1,
        2 * Real.pi * ((finProdFinEquiv.symm s).2 : ℕ) / N2))
      (fun c ν s => modeSum Kz (Az c ν) (2 * Real.pi * ((finProdFinEquiv.symm s).1 : ℕ) / N1,
        2 * Real.pi * ((finProdFinEquiv.symm s).2 : ℕ) / N2))
      = ∑ ν, W ν * cell_quadratic.triple_mean (q ν) (R ν) K Kz (fun c => Ao c ν) (fun c => Av c ν)
          (fun c => Az c ν) := by
  unfold cell_quadratic.number cell_quadratic.triple_mean
  refine Finset.sum_congr rfl fun ν _ => congrArg (W ν * ·) ?_
  have h := (cell_quadratic.samples_exact_triple (q ν) (R ν) K Kz nodup nodupz degree degreez samples1 samples2
    (fun c => Ao c ν) (fun c => Av c ν) (fun c => Az c ν)).2
  refine Eq.trans (congrArg (· / ((N1 * N2 : ℕ) : ℝ)) ?_) h
  exact Equiv.sum_comp finProdFinEquiv.symm (fun t : Fin N1 × Fin N2 =>
    cell_quadratic.dot (q ν) (cell_quadratic.cross (q ν) (R ν)
      (fun c => modeSum K (Ao c ν) (2 * Real.pi * (t.1 : ℕ) / N1, 2 * Real.pi * (t.2 : ℕ) / N2))
      (fun c => modeSum K (Av c ν) (2 * Real.pi * (t.1 : ℕ) / N1, 2 * Real.pi * (t.2 : ℕ) / N2)))
      (fun c => modeSum Kz (Az c ν) (2 * Real.pi * (t.1 : ℕ) / N1, 2 * Real.pi * (t.2 : ℕ) / N2)))

/-- **Conclusion 3 of `cell_quadratic`, one block** (lines 772-803). `curl_balls i c` is the ball of slot `3 + c` of the
tangent `i`, at all nodes and at the `N1 × N2` samples; `cross_balls r c` the ball of the component `c` of
`cross_program` for the row `r = l * nz + j`. `curl_err`, `cross_err` are the error lengths of the rows as the program
forms them, `acc` and `out` the table `"second_order_tests"` before and after the call of `add_pairing` (line 801).
`Ao i c ν`, `Av l c ν`, `Az j c ν` are the amplitudes of the component `c` of `R ω_i`, `U_l`, `ζ_j` at the node `ν`,
`W ν` the number `W°` of the node. The curl balls enclose `R ω_i` at the samples, the cross balls
`q̂ R⁻¹ (W/ns) (U_l × ζ_j)`
(contracts of `torus_samples`, of the ball of `W°/ns` and of the kernel, `cell_quadratic.cross_kernel`).

Then for each entry `(i, l * nz + j)`, with `N = Σ_ν W_ν mean((ω_i × U_l) · ζ_j)`, the mean over the two angles: the new
radius is `≥ 0`, `+∞` or not a number. If it is finite, `add_pairing.contract` holds with `α · γ = N`: every `S` within
the old radius of the old middle gives `S + N` within the new radius plus `loss` of the new middle, and the sharper form
that `add_pairing.loss` needs. `loss = 0` if neither row is tiny; `L` bounds the length and the error length of the
other row if one row is tiny (`Common/Lengths.md`). -/
theorem cell_quadratic.second_order (M M0 : ArithModel) (lastError : List Bool → Prog ℤ)
    {k nz m N1 N2 J1 J2 Z1 Z2 : ℕ}
    {curl_balls : Fin k → Fin 3 → Fin m → Fin (N1 * N2) → RealBall}
    {cross_balls : Fin (k * nz) → Fin 3 → Fin m → Fin (N1 * N2) → RealBall}
    {curl_err : Fin k → Float64Val} {cross_err : Fin (k * nz) → Float64Val}
    {acc out : Fin k → Fin (k * nz) → Float64Val × Float64Val}
    (curl_result : ∀ i, curl_err i ∈ cell_quadratic.curl_error M (curl_balls i))
    (cross_result : ∀ r, cross_err r ∈ cell_quadratic.cross_error M (fun p =>
      cross_balls r (cell_quadratic.flat m (N1 * N2) p).1 (cell_quadratic.flat m (N1 * N2) p).2.1
        (cell_quadratic.flat m (N1 * N2) p).2.2))
    (result : out ∈ add_pairing M M0 lastError (cell_quadratic.long_row curl_balls) curl_err
      (cell_quadratic.long_row cross_balls) cross_err id acc)
    (last_reported : ∀ l s, s ∈ lastError (l ++ [false]) → s ≠ 0)
    (kept : ∀ s, s ∈ lastError [false, true] → s ≠ 0)
    (m0 : 0 < m) (P0 : ∀ i r, NonNegOrInf (acc i r).2)
    (q R W : Fin m → ℝ) (K Kz : List Label) (nodup : K.Nodup) (nodupz : Kz.Nodup)
    (degree : ∀ h ∈ K, |h.1| ≤ (J1 : ℤ) ∧ |h.2| ≤ (J2 : ℤ))
    (degreez : ∀ h ∈ Kz, |h.1| ≤ (Z1 : ℤ) ∧ |h.2| ≤ (Z2 : ℤ)) (samples1 : 2 * J1 + Z1 < N1)
    (samples2 : 2 * J2 + Z2 < N2)
    (Ao Av : Fin k → Fin 3 → Fin m → Label → ℂ) (Az : Fin nz → Fin 3 → Fin m → Label → ℂ)
    (curl_encl : ∀ i c ν (s : Fin N1 × Fin N2), Encloses (curl_balls i c ν (finProdFinEquiv s))
      (modeSum K (Ao i c ν) (2 * Real.pi * (s.1 : ℕ) / N1, 2 * Real.pi * (s.2 : ℕ) / N2)))
    (cross_encl : ∀ l j c ν (s : Fin N1 × Fin N2),
      Encloses (cross_balls (finProdFinEquiv (l, j)) c ν (finProdFinEquiv s))
        (cell_quadratic.cross_row (q ν) (R ν) (W ν / ((N1 * N2 : ℕ) : ℝ))
          (fun d => modeSum K (Av l d ν) (2 * Real.pi * (s.1 : ℕ) / N1, 2 * Real.pi * (s.2 : ℕ) / N2))
          (fun d => modeSum Kz (Az j d ν) (2 * Real.pi * (s.1 : ℕ) / N1, 2 * Real.pi * (s.2 : ℕ) / N2)) c)) :
    ∀ (i l : Fin k) (j : Fin nz),
      let r := finProdFinEquiv (l, j)
      let N := ∑ ν, W ν * cell_quadratic.triple_mean (q ν) (R ν) K Kz (fun c => Ao i c ν) (fun c => Av l c ν)
        (fun c => Az j c ν)
      NonNegOrInf (out i r).2 ∧
      ((out i r).2.IsFin →
        (acc i r).1.IsFin ∧ (acc i r).2.IsFin ∧ (out i r).1.IsFin ∧ (curl_err i).IsFin ∧ (cross_err r).IsFin ∧
        (acc i r).2.val ≤ (out i r).2.val ∧
        ∀ L : ℝ, 1 ≤ L →
          ((curl_err i).val < 2 / 10 ^ 149 →
            l2 (fun p => (cell_quadratic.long_row curl_balls i p).val) < 1 / 10 ^ 132 →
            l2 (fun p => (cell_quadratic.long_row cross_balls r p).val) ≤ L ∧ (cross_err r).val ≤ L) →
          ((cross_err r).val < 2 / 10 ^ 149 →
            l2 (fun p => (cell_quadratic.long_row cross_balls r p).val) < 1 / 10 ^ 132 →
            l2 (fun p => (cell_quadratic.long_row curl_balls i p).val) ≤ L ∧ (curl_err i).val ≤ L) →
          ∃ loss : ℝ, 0 ≤ loss ∧ loss ≤ 7 * L / 10 ^ 157 ∧
            (¬ ((curl_err i).val < 2 / 10 ^ 149 ∧
                  l2 (fun p => (cell_quadratic.long_row curl_balls i p).val) < 1 / 10 ^ 132) →
              ¬ ((cross_err r).val < 2 / 10 ^ 149 ∧
                  l2 (fun p => (cell_quadratic.long_row cross_balls r p).val) < 1 / 10 ^ 132) → loss = 0) ∧
            (∀ S : ℝ, |S - (acc i r).1.val| ≤ (acc i r).2.val →
              |S + N - (out i r).1.val| ≤ (out i r).2.val + loss) ∧
            ∀ S lam : ℝ, |S - (acc i r).1.val| ≤ (1 - 3 / 10 ^ 7) * (acc i r).2.val + lam →
              |S + N - (out i r).1.val| ≤ (1 - 3 / 10 ^ 7) * (out i r).2.val + lam + loss) := by
  intro i l j r N
  have N0 : 0 < N1 * N2 := Nat.mul_pos (by omega) (by omega)
  have h := second_order_samples M M0 lastError curl_result cross_result result last_reported kept m0 N0 P0 q R W
    (fun i c ν s => modeSum K (Ao i c ν) (2 * Real.pi * ((finProdFinEquiv.symm s).1 : ℕ) / N1,
      2 * Real.pi * ((finProdFinEquiv.symm s).2 : ℕ) / N2))
    (fun l c ν s => modeSum K (Av l c ν) (2 * Real.pi * ((finProdFinEquiv.symm s).1 : ℕ) / N1,
      2 * Real.pi * ((finProdFinEquiv.symm s).2 : ℕ) / N2))
    (fun j c ν s => modeSum Kz (Az j c ν) (2 * Real.pi * ((finProdFinEquiv.symm s).1 : ℕ) / N1,
      2 * Real.pi * ((finProdFinEquiv.symm s).2 : ℕ) / N2))
    (fun i c ν s => by
      have h := curl_encl i c ν (finProdFinEquiv.symm s)
      rwa [Equiv.apply_symm_apply] at h)
    (fun l j c ν s => by
      have h := cross_encl l j c ν (finProdFinEquiv.symm s)
      rwa [Equiv.apply_symm_apply] at h) i l j
  have e : cell_quadratic.number (ns := N1 * N2) q R W
      (fun c ν s => modeSum K (Ao i c ν) (2 * Real.pi * ((finProdFinEquiv.symm s).1 : ℕ) / N1,
        2 * Real.pi * ((finProdFinEquiv.symm s).2 : ℕ) / N2))
      (fun c ν s => modeSum K (Av l c ν) (2 * Real.pi * ((finProdFinEquiv.symm s).1 : ℕ) / N1,
        2 * Real.pi * ((finProdFinEquiv.symm s).2 : ℕ) / N2))
      (fun c ν s => modeSum Kz (Az j c ν) (2 * Real.pi * ((finProdFinEquiv.symm s).1 : ℕ) / N1,
        2 * Real.pi * ((finProdFinEquiv.symm s).2 : ℕ) / N2)) = N :=
    cell_quadratic.number_mean q R W K Kz nodup nodupz degree degreez samples1 samples2 (Ao i) (Av l) (Az j)
  dsimp only at h
  rw [e] at h
  exact h

/-! ## The assumptions can all hold -/

private lemma fault_word : ∃ lastError : List Bool → Prog ℤ, (0 : ℤ) ∈ lastError [true] ∧
    (0 : ℤ) ∈ lastError [true, true] ∧ (∀ l s, s ∈ lastError (l ++ [false]) → s ≠ 0) ∧
    (∀ s, s ∈ lastError [false, true] → s ≠ 0) := by
  refine ⟨fun l => if l = [true] ∨ l = [true, true] then pure 0 else pure 1, by simp, by simp,
    fun l s hs => ?_, fun s hs => ?_⟩
  · have h1 : l ++ [false] ≠ [true] := fun e => by
      have := congrArg (fun x => false ∈ x) e
      simp at this
    have h2 : l ++ [false] ≠ [true, true] := fun e => by
      have := congrArg (fun x => false ∈ x) e
      simp at this
    simp only [h1, h2, or_self, if_false, Prog.mem_pure] at hs
    omega
  · have h1 : ([false, true] : List Bool) ≠ [true] := by decide
    have h2 : ([false, true] : List Bool) ≠ [true, true] := by decide
    simp only [h1, h2, or_self, if_false, Prog.mem_pure] at hs
    omega

private lemma zero_ball : Encloses ⟨float64Zero, float64Zero, float64Zero⟩ 0 :=
  encloses_point (h := float64Zero) trivial

/-- `cell_quadratic.integral`: one slab, one block, one node, one sample, no key (all fields zero), weight 1. -/
example : ∃ (M M0 : ArithModel) (lastError : List Bool → Prog ℤ) (B : Unit → Fin 1 → Fin 1 → Float64Val),
    (∀ a, B a ∈ cell_quadratic M M0 lastError (Bk := 1) (ns := 1 * 1) (size := fun _ => 1)
      (fun _ _ => ⟨float64One, float64Zero, float64Zero⟩) (fun _ _ _ _ => ⟨float64Zero, float64Zero, float64Zero⟩)
      (fun _ _ _ _ => ⟨float64Zero, float64Zero, float64Zero⟩)) ∧
    (∀ l s, s ∈ lastError (l ++ [false]) → s ≠ 0) ∧ (∀ s, s ∈ lastError [false, true] → s ≠ 0) ∧
    Encloses ⟨float64One, float64Zero, float64Zero⟩ 1 ∧
    Encloses ⟨float64Zero, float64Zero, float64Zero⟩
      (cell_quadratic.curl_sq 0 0 (fun _ => modeSum [] (fun _ => 0) (0, 0))) ∧
    Encloses ⟨float64Zero, float64Zero, float64Zero⟩
      (cell_quadratic.vel_sq 0 (fun _ => modeSum [] (fun _ => 0) (0, 0))) ∧
    UpperRule (fun _ : (Σ _ : Unit, Σ _ : Fin 1, Fin 1) => (1 : ℝ)) (fun _ => ()) (MeasureTheory.Measure.dirac ())
      (fun _ => True) := by
  obtain ⟨M⟩ := arith_exists
  obtain ⟨lastError, one, two, lr, kept⟩ := fault_word
  obtain ⟨B, hB⟩ := cell_quadratic.exists_result M M (lastError := lastError) one two (Bk := 1) (k := 1) (ns := 1 * 1)
    (size := fun _ => 1) (fun _ _ => ⟨float64One, float64Zero, float64Zero⟩)
    (fun _ _ _ _ => ⟨float64Zero, float64Zero, float64Zero⟩) (fun _ _ _ _ => ⟨float64Zero, float64Zero, float64Zero⟩)
    (by decide)
  refine ⟨M, M, lastError, fun _ => B, fun _ => hB, lr, kept, ?_, ?_, ?_, fun _ => zero_le_one,
    fun G _ _ => ⟨MeasureTheory.integrable_dirac enorm_lt_top, ?_⟩⟩
  · exact encloses_point (h := float64One) trivial
  · simpa [cell_quadratic.curl_sq] using zero_ball
  · simpa [cell_quadratic.vel_sq, modeSum] using zero_ball
  · simp

/-- `cell_quadratic.second_order`: one tangent, one adjoint field, one node, one sample, no key (all numbers zero). -/
example : ∃ (M M0 : ArithModel) (lastError : List Bool → Prog ℤ) (curl_err : Fin 1 → Float64Val)
    (cross_err : Fin (1 * 1) → Float64Val) (out : Fin 1 → Fin (1 * 1) → Float64Val × Float64Val),
    (∀ i, curl_err i ∈ cell_quadratic.curl_error M (m := 1) (ns := 1 * 1)
      (fun _ _ _ => ⟨float64Zero, float64Zero, float64Zero⟩)) ∧
    (∀ r, cross_err r ∈ cell_quadratic.cross_error M (N := 3 * (1 * (1 * 1)))
      (fun _ => ⟨float64Zero, float64Zero, float64Zero⟩)) ∧
    out ∈ add_pairing M M0 lastError
      (cell_quadratic.long_row (n := 1) (m := 1) (ns := 1 * 1) (fun _ _ _ _ => ⟨float64Zero, float64Zero, float64Zero⟩))
      curl_err
      (cell_quadratic.long_row (n := 1 * 1) (m := 1) (ns := 1 * 1)
        (fun _ _ _ _ => ⟨float64Zero, float64Zero, float64Zero⟩))
      cross_err id (fun _ _ => (float64Zero, float64Zero)) ∧
    (∀ l s, s ∈ lastError (l ++ [false]) → s ≠ 0) ∧ (∀ s, s ∈ lastError [false, true] → s ≠ 0) ∧
    NonNegOrInf float64Zero ∧
    Encloses ⟨float64Zero, float64Zero, float64Zero⟩ (modeSum [] (fun _ => 0) (0, 0)) ∧
    (∀ c, Encloses ⟨float64Zero, float64Zero, float64Zero⟩ (cell_quadratic.cross_row 0 0 (0 / ((1 * 1 : ℕ) : ℝ))
      (fun _ => modeSum [] (fun _ => 0) (0, 0)) (fun _ => modeSum [] (fun _ => 0) (0, 0)) c)) := by
  obtain ⟨M⟩ := arith_exists
  obtain ⟨lastError, one, two, lr, kept⟩ := fault_word
  obtain ⟨ec, hec⟩ := cell_quadratic.curl_error.exists_result M (m := 1) (ns := 1 * 1)
    (fun _ _ _ => ⟨float64Zero, float64Zero, float64Zero⟩)
  obtain ⟨ex, hex⟩ := cell_quadratic.cross_error.exists_result M (N := 3 * (1 * (1 * 1)))
    (fun _ => ⟨float64Zero, float64Zero, float64Zero⟩)
  obtain ⟨out, h⟩ := add_pairing.exists_result M M (lastError := lastError) one two
    (cell_quadratic.long_row (n := 1) (m := 1) (ns := 1 * 1)
      (fun _ _ _ _ => ⟨float64Zero, float64Zero, float64Zero⟩))
    (fun _ => ec)
    (cell_quadratic.long_row (n := 1 * 1) (m := 1) (ns := 1 * 1)
      (fun _ _ _ _ => ⟨float64Zero, float64Zero, float64Zero⟩))
    (fun _ => ex) id (fun _ _ => (float64Zero, float64Zero)) (by norm_num) (by decide)
  refine ⟨M, M, lastError, fun _ => ec, fun _ => ex, out, fun _ => hec, fun _ => hex, h, lr, kept, nonNegOrInf_zero,
    by simpa [modeSum] using zero_ball, fun c => ?_⟩
  have e : cell_quadratic.cross_row 0 0 (0 / ((1 * 1 : ℕ) : ℝ)) (fun _ => modeSum [] (fun _ => 0) (0, 0))
      (fun _ => modeSum [] (fun _ => 0) (0, 0)) c = 0 := by
    fin_cases c <;> simp [cell_quadratic.cross_row]
  rw [e]
  exact zero_ball

#print axioms cell_quadratic.sq_kernel
#print axioms cell_quadratic.cross_kernel
#print axioms cell_quadratic.samples_exact
#print axioms cell_quadratic.integral
#print axioms cell_quadratic.triple
#print axioms cell_quadratic.long_rows
#print axioms cell_quadratic.samples_exact_triple
#print axioms cell_quadratic.number_mean
#print axioms cell_quadratic.second_order

end orbit.box
