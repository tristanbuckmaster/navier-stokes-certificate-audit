import Audit.holds.EnclosuresCellSupport
import Audit.holds.EnclosuresCellDeriv
import Audit.holds.EnclosuresCellStages

/-!
# `holds/enclosures.py`, `HoldErrors.cell`: the four matrix products in a row

Helper file of `enclosures.lean`. `S1` to `S4` are the exact majorants, `c1` to `c4` the exact coefficients. The
values of any run are within `700 u S4` of `c4` (`vChain`); the held majorants of a run are within `364 u` of `S4`
(`aEntry`, `bEntry`).
-/

open NSOrbit NSOrbit.KitFloat Common Assume
open holds.enclosures.celltree

namespace holds.enclosures.cellproof

variable {n : ℕ}

/-! ## The exact majorants -/

noncomputable def S1 (t0 P : Fin n → Fin n → ℝ) (j i : Fin n) : ℝ := ∑ s, t0 j s * P s i
noncomputable def S2 (t0 t1 P : Fin n → Fin n → ℝ) (j k : Fin n) : ℝ := ∑ i, S1 t0 P j i * t1 k i
noncomputable def S3 (D0 t0 t1 P : Fin n → Fin n → ℝ) (m k : Fin n) : ℝ := ∑ j, D0 m j * S2 t0 t1 P j k
noncomputable def S4 (D0 D1 t0 t1 P : Fin n → Fin n → ℝ) (m q : Fin n) : ℝ := ∑ k, S3 D0 t0 t1 P m k * D1 q k

/-- What the four products need to be numbers `>= 0`. -/
structure Signs (D0 D1 t0 t1 : Fin n → Fin n → ℝ) : Prop where
  D0 : ∀ r c, 0 ≤ D0 r c
  D1 : ∀ r c, 0 ≤ D1 r c
  t0 : ∀ r c, 0 ≤ t0 r c
  t1 : ∀ r c, 0 ≤ t1 r c

variable {D0 D1 t0 t1 P Q : Fin n → Fin n → ℝ}

lemma S1_nonneg (s : Signs D0 D1 t0 t1) (hP : ∀ r c, 0 ≤ P r c) (j i : Fin n) : 0 ≤ S1 t0 P j i :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (s.t0 _ _) (hP _ _)
lemma S2_nonneg (s : Signs D0 D1 t0 t1) (hP : ∀ r c, 0 ≤ P r c) (j k : Fin n) : 0 ≤ S2 t0 t1 P j k :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (S1_nonneg s hP _ _) (s.t1 _ _)
lemma S3_nonneg (s : Signs D0 D1 t0 t1) (hP : ∀ r c, 0 ≤ P r c) (m k : Fin n) : 0 ≤ S3 D0 t0 t1 P m k :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (s.D0 _ _) (S2_nonneg s hP _ _)
lemma S4_nonneg (s : Signs D0 D1 t0 t1) (hP : ∀ r c, 0 ≤ P r c) (m q : Fin n) : 0 ≤ S4 D0 D1 t0 t1 P m q :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (S3_nonneg s hP _ _) (s.D1 _ _)

lemma S1_le (s : Signs D0 D1 t0 t1) {c : ℝ} (h : ∀ r q, P r q ≤ c * Q r q) (j i : Fin n) :
    S1 t0 P j i ≤ c * S1 t0 Q j i := by
  unfold S1
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  exact (mul_le_mul_of_nonneg_left (h k i) (s.t0 j k)).trans (le_of_eq (by ring))
lemma S2_le (s : Signs D0 D1 t0 t1) {c : ℝ} (h : ∀ r q, P r q ≤ c * Q r q) (j k : Fin n) :
    S2 t0 t1 P j k ≤ c * S2 t0 t1 Q j k := by
  unfold S2
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  exact (mul_le_mul_of_nonneg_right (S1_le s h j i) (s.t1 k i)).trans (le_of_eq (by ring))
lemma S3_le (s : Signs D0 D1 t0 t1) {c : ℝ} (h : ∀ r q, P r q ≤ c * Q r q) (m k : Fin n) :
    S3 D0 t0 t1 P m k ≤ c * S3 D0 t0 t1 Q m k := by
  unfold S3
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  exact (mul_le_mul_of_nonneg_left (S2_le s h j k) (s.D0 m j)).trans (le_of_eq (by ring))
lemma S4_le (s : Signs D0 D1 t0 t1) {c : ℝ} (h : ∀ r q, P r q ≤ c * Q r q) (m q : Fin n) :
    S4 D0 D1 t0 t1 P m q ≤ c * S4 D0 D1 t0 t1 Q m q := by
  unfold S4
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  exact (mul_le_mul_of_nonneg_right (S3_le s h m k) (s.D1 q k)).trans (le_of_eq (by ring))

/-- At the entry `(m, q)`: each of the four sums is 0 term by term, or not below `tau`. -/
structure Qs (D0 D1 t0 t1 P : Fin n → Fin n → ℝ) (tau : ℝ) (m q : Fin n) : Prop where
  q1 : ∀ j i, (∀ s, t0 j s * P s i = 0) ∨ tau ≤ S1 t0 P j i
  q2 : ∀ j k, (∀ i, S1 t0 P j i * t1 k i = 0) ∨ tau ≤ S2 t0 t1 P j k
  q3 : ∀ k, (∀ j, D0 m j * S2 t0 t1 P j k = 0) ∨ tau ≤ S3 D0 t0 t1 P m k
  q4 : (∀ k, S3 D0 t0 t1 P m k * D1 q k = 0) ∨ tau ≤ S4 D0 D1 t0 t1 P m q

/-- The same for numbers near `P`. -/
lemma Qs_near (s : Signs D0 D1 t0 t1) (hP : ∀ r c, 0 ≤ P r c) (hQ : ∀ r c, 0 ≤ Q r c) {c : ℝ} (c0 : 0 ≤ c)
    (c2 : c ≤ 64) (h1 : ∀ r q, P r q ≤ c * Q r q) (h2 : ∀ r q, Q r q ≤ c * P r q) {m q : Fin n}
    (w : Qs D0 D1 t0 t1 P ((2 : ℝ) ^ (-1004 : ℤ)) m q) : Qs D0 D1 t0 t1 Q ((2 : ℝ) ^ (-1010 : ℤ)) m q := by
  have thr : ∀ a b : ℝ, 0 ≤ b → (2 : ℝ) ^ (-1004 : ℤ) ≤ a → a ≤ c * b → (2 : ℝ) ^ (-1010 : ℤ) ≤ b := by
    intro a b b0 ha hab
    have e : (2 : ℝ) ^ (-1004 : ℤ) = 64 * 2 ^ (-1010 : ℤ) := by
      rw [show (-1004 : ℤ) = 6 + -1010 by norm_num, zpow_add₀ two_ne_zero]; norm_num
    have := mul_le_mul_of_nonneg_right c2 b0
    linarith
  have zero : ∀ x y : ℝ, x = 0 → 0 ≤ y → y ≤ c * x → y = 0 := by
    intro x y hx y0 hy
    rw [hx, mul_zero] at hy
    exact le_antisymm hy y0
  refine ⟨fun j i => ?_, fun j k => ?_, fun k => ?_, ?_⟩
  · rcases w.q1 j i with z | big
    · refine Or.inl fun k => ?_
      rcases mul_eq_zero.1 (z k) with a | a
      · rw [a, zero_mul]
      · rw [zero _ _ a (hQ k i) (h2 k i), mul_zero]
    · exact Or.inr (thr _ _ (S1_nonneg s hQ j i) big (S1_le s h1 j i))
  · rcases w.q2 j k with z | big
    · refine Or.inl fun i => ?_
      rcases mul_eq_zero.1 (z i) with a | a
      · rw [zero _ _ a (S1_nonneg s hQ j i) (S1_le s h2 j i), zero_mul]
      · rw [a, mul_zero]
    · exact Or.inr (thr _ _ (S2_nonneg s hQ j k) big (S2_le s h1 j k))
  · rcases w.q3 k with z | big
    · refine Or.inl fun j => ?_
      rcases mul_eq_zero.1 (z j) with a | a
      · rw [a, zero_mul]
      · rw [zero _ _ a (S2_nonneg s hQ j k) (S2_le s h2 j k), mul_zero]
    · exact Or.inr (thr _ _ (S3_nonneg s hQ m k) big (S3_le s h1 m k))
  · rcases w.q4 with z | big
    · refine Or.inl fun k => ?_
      rcases mul_eq_zero.1 (z k) with a | a
      · rw [zero _ _ a (S3_nonneg s hQ m k) (S3_le s h2 m k), zero_mul]
      · rw [a, mul_zero]
    · exact Or.inr (thr _ _ (S4_nonneg s hQ m q) big (S4_le s h1 m q))

/-! ## The exact coefficients -/

noncomputable def c1 (T0 : Fin n → Fin n → ℝ) (g : Fin n → Fin n → ℂ) (j i : Fin n) : ℂ := ∑ s, (T0 j s : ℂ) * g s i
noncomputable def c2 (T0 T1 : Fin n → Fin n → ℝ) (g : Fin n → Fin n → ℂ) (j k : Fin n) : ℂ :=
  ∑ i, (T1 k i : ℂ) * c1 T0 g j i
noncomputable def c3 (D0 T0 T1 : Fin n → Fin n → ℝ) (g : Fin n → Fin n → ℂ) (m k : Fin n) : ℂ :=
  ∑ j, (D0 m j : ℂ) * c2 T0 T1 g j k
noncomputable def c4 (D0 D1 T0 T1 : Fin n → Fin n → ℝ) (g : Fin n → Fin n → ℂ) (m q : Fin n) : ℂ :=
  ∑ k, (D1 q k : ℂ) * c3 D0 T0 T1 g m k

variable {T0 T1 : Fin n → Fin n → ℝ} {g : Fin n → Fin n → ℂ}

/-- The exact numbers are not larger than the exact majorants. -/
lemma cBounds (s : Signs D0 D1 (fun r q => |T0 r q|) (fun r q => |T1 r q|)) {α : ℝ}
    (hg : ∀ r q, ‖g r q‖ ≤ α * P r q) :
    (∀ j i, ‖c1 T0 g j i‖ ≤ α * S1 (fun r q => |T0 r q|) P j i) ∧
    (∀ j k, ‖c2 T0 T1 g j k‖ ≤ α * S2 (fun r q => |T0 r q|) (fun r q => |T1 r q|) P j k) ∧
    (∀ m k, ‖c3 D0 T0 T1 g m k‖ ≤ α * S3 D0 (fun r q => |T0 r q|) (fun r q => |T1 r q|) P m k) ∧
    (∀ m q, ‖c4 D0 D1 T0 T1 g m q‖ ≤ α * S4 D0 D1 (fun r q => |T0 r q|) (fun r q => |T1 r q|) P m q) := by
  have h1 : ∀ j i, ‖c1 T0 g j i‖ ≤ α * S1 (fun r q => |T0 r q|) P j i := fun j i =>
    vExact (T0 j) (fun s => P s i) (fun s => g s i) (fun s => hg s i)
  have h2 : ∀ j k, ‖c2 T0 T1 g j k‖ ≤ α * S2 (fun r q => |T0 r q|) (fun r q => |T1 r q|) P j k := by
    intro j k
    have := vExact (T1 k) (fun i => S1 (fun r q => |T0 r q|) P j i) (fun i => c1 T0 g j i) (fun i => h1 j i)
    refine this.trans (le_of_eq ?_)
    unfold S2
    exact congrArg _ (Finset.sum_congr rfl fun i _ => mul_comm _ _)
  have h3 : ∀ m k, ‖c3 D0 T0 T1 g m k‖ ≤ α * S3 D0 (fun r q => |T0 r q|) (fun r q => |T1 r q|) P m k := by
    intro m k
    have := vExact (D0 m) (fun j => S2 (fun r q => |T0 r q|) (fun r q => |T1 r q|) P j k)
      (fun j => c2 T0 T1 g j k) (fun j => h2 j k)
    refine this.trans (le_of_eq ?_)
    unfold S3
    exact congrArg _ (Finset.sum_congr rfl fun j _ => by rw [abs_of_nonneg (s.D0 m j)])
  refine ⟨h1, h2, h3, fun m q => ?_⟩
  have := vExact (D1 q) (fun k => S3 D0 (fun r q => |T0 r q|) (fun r q => |T1 r q|) P m k)
    (fun k => c3 D0 T0 T1 g m k) (fun k => h3 m k)
  refine this.trans (le_of_eq ?_)
  unfold S4
  exact congrArg _ (Finset.sum_congr rfl fun k _ => by rw [abs_of_nonneg (s.D1 q k), mul_comm])

/-! ## The held values -/

/-- What the values of one run need to know of the scaled tables. -/
structure TabV (Th : Fin n → Fin n → Float64Val) (T : Fin n → Fin n → ℝ) : Prop where
  err : ∀ r q, (Th r q).IsFin → |(Th r q).val - T r q| ≤ 17 * u * |T r q|

/-- What the values of one run need to know of one held derivative matrix, of the order `e`. -/
structure DerV (Dh : Fin n → Fin n → Float64Val) (D : Fin n → Fin n → ℝ) (e : ℕ) : Prop where
  le : e ≤ 2
  err : ∀ r q, (Dh r q).IsFin → |(Dh r q).val - D r q| ≤ epsD e * D r q

theorem vChain (hn : n ≤ 49) {Th0 Th1 Dh0 Dh1 : Fin n → Fin n → Float64Val} {e0 e1 : ℕ}
    (s : Signs D0 D1 (fun r q => |T0 r q|) (fun r q => |T1 r q|)) (tab0 : TabV Th0 T0) (tab1 : TabV Th1 T1)
    (der0 : DerV Dh0 D0 e0) (der1 : DerV Dh1 D1 e1) (sum : e0 + e1 ≤ 2) (hP : ∀ r q, 0 ≤ P r q)
    {gh C1 C V1 V : Fin n → Fin n → ComplexF} (hg : ∀ r q, ‖(gh r q).val‖ ≤ (1 + 8 * u) * P r q)
    (k1 : ∀ r c, RealComplexEntry (Th0 r) (fun s => gh s c) (C1 r c))
    (k2 : ∀ r c, RealComplexEntry (Th1 c) (fun i => C1 r i) (C r c))
    (k3 : ∀ r c, RealComplexEntry (Dh0 r) (fun j => C j c) (V1 r c))
    (k4 : ∀ r c, RealComplexEntry (Dh1 c) (fun j => V1 r j) (V r c))
    {m q : Fin n} (quiet : Qs D0 D1 (fun r q => |T0 r q|) (fun r q => |T1 r q|) P ((2 : ℝ) ^ (-1010 : ℤ)) m q)
    (fin : (V m q).IsFin) :
    ‖(V m q).val - c4 D0 D1 T0 T1 (fun r q => (gh r q).val) m q‖
      ≤ 700 * u * S4 D0 D1 (fun r q => |T0 r q|) (fun r q => |T1 r q|) P m q := by
  have hu : u ≤ 1 / 10 ^ 15 := u_le
  have hu0 := u_nonneg
  obtain ⟨cb1, cb2, cb3, cb4⟩ := cBounds (g := fun r q => (gh r q).val) s hg
  have f4 := (realComplex_facts hn (k4 m q) fin).1
  have f3 : ∀ k j, (Dh0 m j).IsFin ∧ (C j k).IsFin := fun k j => (realComplex_facts hn (k3 m k) (f4 k).2).1 j
  have f2 : ∀ j k i, (Th1 k i).IsFin ∧ (C1 j i).IsFin := fun j k i => (realComplex_facts hn (k2 j k) (f3 k j).2).1 i
  -- the first product
  have e1' : ∀ j i, ‖(C1 j i).val - c1 T0 (fun r q => (gh r q).val) j i‖
      ≤ 191 * u * S1 (fun r q => |T0 r q|) P j i := by
    intro j i
    have C1f : (C1 j i).IsFin := (f2 j j i).2
    have := vStage hn (k1 j i) C1f (T0 j) (fun s => P s i) (fun s => (gh s i).val) (ε := 17 * u) (β := 0)
      (γ := 172 * u) (by linarith) le_rfl (tab0.err j) (fun s => hP s i) (fun s => hg s i)
      (fun k _ => by simp) (by linarith) (quiet.q1 j i)
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (S1_nonneg s hP j i))
    unfold u; norm_num
  -- the second product
  have e2' : ∀ j k, ‖(C j k).val - c2 T0 T1 (fun r q => (gh r q).val) j k‖
      ≤ 382 * u * S2 (fun r q => |T0 r q|) (fun r q => |T1 r q|) P j k := by
    intro j k
    have eS : ∑ i, |T1 k i| * S1 (fun r q => |T0 r q|) P j i
        = S2 (fun r q => |T0 r q|) (fun r q => |T1 r q|) P j k := by
      unfold S2; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hQ : (∀ i, |T1 k i| * S1 (fun r q => |T0 r q|) P j i = 0) ∨
        (2 : ℝ) ^ (-1010 : ℤ) ≤ ∑ i, |T1 k i| * S1 (fun r q => |T0 r q|) P j i := by
      rw [eS]
      exact (quiet.q2 j k).imp (fun h i => by rw [mul_comm]; exact h i) id
    have := vStage hn (k2 j k) (f3 k j).2 (T1 k) (fun i => S1 (fun r q => |T0 r q|) P j i)
      (fun i => c1 T0 (fun r q => (gh r q).val) j i) (ε := 17 * u) (β := 191 * u) (γ := 172 * u) (by linarith)
      (by linarith) (tab1.err k) (fun i => S1_nonneg s hP j i) (fun i => cb1 j i) (fun i _ => e1' j i)
      (by linarith) hQ
    rw [eS] at this
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (S2_nonneg s hP j k))
    unfold u; norm_num
  -- the third product
  have β3 : 382 * u + stepD e0 ≤ 700 * u := by
    have : stepD e0 ≤ 215 * u := by unfold stepD; split_ifs <;> linarith
    linarith
  have st0 : 0 ≤ stepD e0 := by unfold stepD; split_ifs <;> linarith
  have gam : ∀ e : ℕ, 981 / 10 * u ≤ if e = 0 then 981 / 10 * u else 148 * u := by
    intro e; split_ifs <;> linarith
  have dabs : ∀ {Dh : Fin n → Fin n → Float64Val} {D : Fin n → Fin n → ℝ} {e : ℕ} (d : DerV Dh D e)
      (D0' : ∀ r q, 0 ≤ D r q) (r q : Fin n), (Dh r q).IsFin → |(Dh r q).val - D r q| ≤ epsD e * |D r q| := by
    intro Dh D e d D0' r q f
    rw [abs_of_nonneg (D0' r q)]
    exact d.err r q f
  have e3' : ∀ k, ‖(V1 m k).val - c3 D0 T0 T1 (fun r q => (gh r q).val) m k‖
      ≤ (382 * u + stepD e0) * S3 D0 (fun r q => |T0 r q|) (fun r q => |T1 r q|) P m k := by
    intro k
    have eS : ∑ j, |D0 m j| * S2 (fun r q => |T0 r q|) (fun r q => |T1 r q|) P j k
        = S3 D0 (fun r q => |T0 r q|) (fun r q => |T1 r q|) P m k := by
      unfold S3; exact Finset.sum_congr rfl fun j _ => by rw [abs_of_nonneg (s.D0 m j)]
    have hQ : (∀ j, |D0 m j| * S2 (fun r q => |T0 r q|) (fun r q => |T1 r q|) P j k = 0) ∨
        (2 : ℝ) ^ (-1010 : ℤ) ≤ ∑ j, |D0 m j| * S2 (fun r q => |T0 r q|) (fun r q => |T1 r q|) P j k := by
      rw [eS]
      exact (quiet.q3 k).imp (fun h j => by rw [abs_of_nonneg (s.D0 m j)]; exact h j) id
    have := vStage hn (k3 m k) (f4 k).2 (D0 m) (fun j => S2 (fun r q => |T0 r q|) (fun r q => |T1 r q|) P j k)
      (fun j => c2 T0 T1 (fun r q => (gh r q).val) j k) (ε := epsD e0) (β := 382 * u)
      (γ := if e0 = 0 then 981 / 10 * u else 148 * u) (epsD_range e0).1 (by linarith) (dabs der0 s.D0 m)
      (fun j => S2_nonneg s hP j k) (fun j => cb2 j k) (fun j _ => e2' j k) (gam e0) hQ
    rw [eS] at this
    exact this.trans (mul_le_mul_of_nonneg_right
      (stepD_bound der0.le (by linarith) (by linarith)) (S3_nonneg s hP m k))
  -- the fourth product
  have eS : ∑ k, |D1 q k| * S3 D0 (fun r q => |T0 r q|) (fun r q => |T1 r q|) P m k
      = S4 D0 D1 (fun r q => |T0 r q|) (fun r q => |T1 r q|) P m q := by
    unfold S4; exact Finset.sum_congr rfl fun k _ => by rw [abs_of_nonneg (s.D1 q k), mul_comm]
  have hQ : (∀ k, |D1 q k| * S3 D0 (fun r q => |T0 r q|) (fun r q => |T1 r q|) P m k = 0) ∨
      (2 : ℝ) ^ (-1010 : ℤ) ≤ ∑ k, |D1 q k| * S3 D0 (fun r q => |T0 r q|) (fun r q => |T1 r q|) P m k := by
    rw [eS]
    exact quiet.q4.imp (fun h k => by rw [abs_of_nonneg (s.D1 q k), mul_comm]; exact h k) id
  have := vStage hn (k4 m q) fin (D1 q) (fun k => S3 D0 (fun r q => |T0 r q|) (fun r q => |T1 r q|) P m k)
    (fun k => c3 D0 T0 T1 (fun r q => (gh r q).val) m k) (ε := epsD e1) (β := 382 * u + stepD e0)
    (γ := if e1 = 0 then 981 / 10 * u else 148 * u) (epsD_range e1).1 (by linarith) (dabs der1 s.D1 q)
    (fun k => S3_nonneg s hP m k) (fun k => cb3 m k) (fun k _ => e3' k) (gam e1) hQ
  rw [eS] at this
  refine this.trans (mul_le_mul_of_nonneg_right ?_ (S4_nonneg s hP m q))
  refine (stepD_bound der1.le (by linarith) β3).trans ?_
  have : stepD e0 + stepD e1 ≤ 318 * u := by
    have l0 := der0.le
    have l1 := der1.le
    have : (e0 = 0 ∧ e1 = 0) ∨ (e0 = 0 ∧ e1 = 1) ∨ (e0 = 0 ∧ e1 = 2) ∨ (e0 = 1 ∧ e1 = 0) ∨ (e0 = 1 ∧ e1 = 1) ∨
        (e0 = 2 ∧ e1 = 0) := by omega
    rcases this with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> subst a b <;>
      norm_num [stepD] <;> linarith
  linarith

/-! ## The held majorants -/

/-- What the majorants of one run need to know of the scaled tables of lines 320-323. -/
structure TabA (Th : Fin n → Fin n → Float64Val) (t : Fin n → Fin n → ℝ) : Prop where
  nn : ∀ r q, NonNegOrInf (Th r q)
  err : ∀ r q, (Th r q).IsFin → (1 - 17 * u) * t r q ≤ (Th r q).val ∧ (Th r q).val ≤ (1 + 17 * u) * t r q

variable {Th0 Th1 raised A1 Atil : Fin n → Fin n → Float64Val}

/-- The first two products, at an entry where the result is finite. -/
theorem aEntry (M : ArithModel) (hn : n ≤ 49) (s : Signs D0 D1 t0 t1) (tab0 : TabA Th0 t0) (tab1 : TabA Th1 t1)
    (nnr : ∀ r q, NonNegOrInf (raised r q))
    (k1 : ∀ r c, CheckedSigned (Th0 r) (fun s => raised s c) (A1 r c))
    (k2 : ∀ r c, CheckedSigned (A1 r) (fun i => Th1 c i) (Atil r c))
    (ne1 : Quiet Th0 raised) (ne2 : Quiet A1 (fun r c => Th1 c r)) {j k : Fin n} (fin : (Atil j k).IsFin) :
    (∀ i, (A1 j i).IsFin ∧ (Th1 k i).IsFin) ∧ (∀ i s, (Th0 j s).IsFin ∧ (raised s i).IsFin) ∧
    (1 - 134 * u) * S2 t0 t1 (fun r q => (raised r q).val) j k ≤ (Atil j k).val ∧
    ((∀ i, S1 t0 (fun r q => (raised r q).val) j i * t1 k i = 0) ∨
      (2 : ℝ) ^ (-1004 : ℤ) ≤ S2 t0 t1 (fun r q => (raised r q).val) j k) ∧
    (∀ i, (∀ s, t0 j s * (raised s i).val = 0) ∨
      (2 : ℝ) ^ (-1004 : ℤ) ≤ S1 t0 (fun r q => (raised r q).val) j i) := by
  have hu : u ≤ 1 / 10 ^ 15 := u_le
  have hu0 := u_nonneg
  have nn1 : ∀ r c, NonNegOrInf (A1 r c) := fun r c => mm_nni M (k1 r c) (tab0.nn r) (fun s => nnr s c)
  have P0 : ∀ r q, 0 ≤ (raised r q).val := fun r q => val_nonneg (nnr r q)
  obtain ⟨f2, _⟩ := mm_quiet M (k2 j k) (by omega) (fun i => val_nonneg (nn1 j i)) (fun i => val_nonneg (tab1.nn k i))
    (fun i => ne2 j k i) fin
  have first := fun i => majStage M hn (k1 j i) (tab0.nn j) (fun s => nnr s i) (fun s => ne1 j i s) (f2 i).1
    (t0 j) (fun s => (raised s i).val) (s.t0 j) (fun s => P0 s i) (eu := 17 * u) (ev := 0) (δ := 67 * u)
    (by linarith) (by linarith) le_rfl (by norm_num) (fun s f => tab0.err j s f)
    (fun s _ => by simp) (by unfold u; norm_num) (by unfold u; norm_num)
  have second := majStage M hn (k2 j k) (nn1 j) (tab1.nn k) (fun i => ne2 j k i) fin
    (fun i => S1 t0 (fun r q => (raised r q).val) j i) (t1 k) (fun i => S1_nonneg s P0 j i) (s.t1 k)
    (eu := 67 * u) (ev := 17 * u) (δ := 134 * u) (by linarith) (by linarith) (by linarith) (by linarith)
    (fun i _ => ⟨(first i).2.1, (first i).2.2.1⟩) (fun i f => tab1.err k i f) (by unfold u; norm_num)
    (by unfold u; norm_num)
  exact ⟨f2, fun i s => (first i).1 s, second.2.1, second.2.2.2, fun i => (first i).2.2.2⟩

/-- All four products, at an entry `(m, q)` where the result is finite. -/
theorem bEntry (M : ArithModel) (hn : n ≤ 49) (s : Signs D0 D1 t0 t1) (tab0 : TabA Th0 t0) (tab1 : TabA Th1 t1)
    (nnr : ∀ r q, NonNegOrInf (raised r q))
    (k1 : ∀ r c, CheckedSigned (Th0 r) (fun s => raised s c) (A1 r c))
    (k2 : ∀ r c, CheckedSigned (A1 r) (fun i => Th1 c i) (Atil r c))
    (ne1 : Quiet Th0 raised) (ne2 : Quiet A1 (fun r c => Th1 c r))
    {Dh0 Dh1 E1 E2 : Fin n → Fin n → Float64Val}
    (nn0 : ∀ r q, NonNegOrInf (Dh0 r q)) (nn1' : ∀ r q, NonNegOrInf (Dh1 r q))
    (d0 : ∀ r q, (Dh0 r q).IsFin → (1 - 65 * u) * D0 r q ≤ (Dh0 r q).val ∧ (Dh0 r q).val ≤ (1 + 65 * u) * D0 r q)
    (d1 : ∀ r q, (Dh1 r q).IsFin → (1 - 65 * u) * D1 r q ≤ (Dh1 r q).val ∧ (Dh1 r q).val ≤ (1 + 65 * u) * D1 r q)
    (k3 : ∀ r c, CheckedSigned (Dh0 r) (fun j => Atil j c) (E1 r c))
    (k4 : ∀ r c, CheckedSigned (E1 r) (fun j => Dh1 c j) (E2 r c))
    (ne3 : Quiet Dh0 Atil) (ne4 : Quiet E1 (fun r c => Dh1 c r)) {m q : Fin n} (fin : (E2 m q).IsFin) :
    (1 - 364 * u) * S4 D0 D1 t0 t1 (fun r q => (raised r q).val) m q ≤ (E2 m q).val ∧
    (∀ r c, (raised r c).IsFin) ∧
    Qs D0 D1 t0 t1 (fun r q => (raised r q).val) ((2 : ℝ) ^ (-1004 : ℤ)) m q := by
  have hu : u ≤ 1 / 10 ^ 15 := u_le
  have hu0 := u_nonneg
  have P0 : ∀ r q, 0 ≤ (raised r q).val := fun r q => val_nonneg (nnr r q)
  have nnA1 : ∀ r c, NonNegOrInf (A1 r c) := fun r c => mm_nni M (k1 r c) (tab0.nn r) (fun s => nnr s c)
  have nnA : ∀ r c, NonNegOrInf (Atil r c) := fun r c => mm_nni M (k2 r c) (nnA1 r) (tab1.nn c)
  have nnE1 : ∀ r c, NonNegOrInf (E1 r c) := fun r c => mm_nni M (k3 r c) (nn0 r) (fun j => nnA j c)
  obtain ⟨f4, _⟩ := mm_quiet M (k4 m q) (by omega) (fun k => val_nonneg (nnE1 m k)) (fun k => val_nonneg (nn1' q k))
    (fun k => ne4 m q k) fin
  have f3 : ∀ k j, (Dh0 m j).IsFin ∧ (Atil j k).IsFin := fun k =>
    (mm_quiet M (k3 m k) (by omega) (fun j => val_nonneg (nn0 m j)) (fun j => val_nonneg (nnA j k)) (fun j => ne3 m k j)
      (f4 k).1).1
  have low := fun j k => aEntry (M := M) hn s tab0 tab1 nnr k1 k2 ne1 ne2 (f3 k j).2
  have high : ∀ j k, (Atil j k).IsFin → (Atil j k).val ≤ (1 + 134 * u) * S2 t0 t1 (fun r q => (raised r q).val) j k := by
    intro j k f
    have first := fun i => majStage M hn (k1 j i) (tab0.nn j) (fun s => nnr s i) (fun s => ne1 j i s)
      ((low j k).1 i).1 (t0 j) (fun s => (raised s i).val) (s.t0 j) (fun s => P0 s i) (eu := 17 * u) (ev := 0)
      (δ := 67 * u) (by linarith) (by linarith) le_rfl (by norm_num) (fun s f => tab0.err j s f)
      (fun s _ => by simp) (by unfold u; norm_num) (by unfold u; norm_num)
    exact (majStage M hn (k2 j k) (nnA1 j) (tab1.nn k) (fun i => ne2 j k i) f
      (fun i => S1 t0 (fun r q => (raised r q).val) j i) (t1 k) (fun i => S1_nonneg s P0 j i) (s.t1 k)
      (eu := 67 * u) (ev := 17 * u) (δ := 134 * u) (by linarith) (by linarith) (by linarith) (by linarith)
      (fun i _ => ⟨(first i).2.1, (first i).2.2.1⟩) (fun i f => tab1.err k i f) (by unfold u; norm_num)
      (by unfold u; norm_num)).2.2.1
  have third := fun k => majStage M hn (k3 m k) (nn0 m) (fun j => nnA j k) (fun j => ne3 m k j) (f4 k).1
    (D0 m) (fun j => S2 t0 t1 (fun r q => (raised r q).val) j k) (s.D0 m) (fun j => S2_nonneg s P0 j k)
    (eu := 65 * u) (ev := 134 * u) (δ := 249 * u) (by linarith) (by linarith) (by linarith) (by linarith)
    (fun j f => d0 m j f) (fun j f => ⟨(low j k).2.2.1, high j k f⟩) (by unfold u; norm_num)
    (by unfold u; norm_num)
  have fourth := majStage M hn (k4 m q) (nnE1 m) (nn1' q) (fun k => ne4 m q k) fin
    (fun k => S3 D0 t0 t1 (fun r q => (raised r q).val) m k) (D1 q) (fun k => S3_nonneg s P0 m k) (s.D1 q)
    (eu := 249 * u) (ev := 65 * u) (δ := 364 * u) (by linarith) (by linarith) (by linarith) (by linarith)
    (fun k _ => ⟨(third k).2.1, (third k).2.2.1⟩) (fun k f => d1 q k f) (by unfold u; norm_num)
    (by unfold u; norm_num)
  refine ⟨fourth.2.1, fun r c => ((low r r).2.1 c r).2, ?_⟩
  exact ⟨fun j i => (low j j).2.2.2.2 i, fun j k => (low j k).2.2.2.1, fun k => (third k).2.2.2, fourth.2.2.2⟩

end holds.enclosures.cellproof
