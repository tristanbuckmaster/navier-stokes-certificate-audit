import Audit.assembly.final_system
import Audit.elimination.numeric

/-!
# The two stages of the last system, and the whole form

`assembly/final_system.py`: `FinalSystem.complex_stage` (lines 425-481), `FinalSystem.real_stage` (483-587),
`sweep_phase` (641-717). Page: `Audit/assembly/final_system.md`.

* `complex_stage`, `real_stage`: conclusion 1 of the two functions, from the inequality (E) of `eliminate_fronts` and
  the leaves that `load` supplies. They are what `sweep_phase.contract` takes as hypotheses.
* `last_system`: the two together, conclusion 1 of `sweep_phase`.
* `whole_form`: what `n_neg` means for the sum of all leaves of all blocks, before any elimination.

**(E)** enters as `good` and `E`: the two conclusions of `elimination.gap_mixed.contract` (`Audit/Common/GapMixed.lean`)
or of `eliminate_fronts.contract`, for the fronts `done f`, `f < nF`, of the call at line 471 or 581. Nothing here is
rounded: the rounding is in the functions that supply (E) and the leaves.
-/

open Common
open scoped BigOperators Matrix

namespace assembly.final_stages

open Cells (qf)
open elimination.numeric

/-- The vector on the places of the elimination that has the value `z k` at the place `rank k` (`symbolic_fronts`
numbers the unknowns by places), and 0 where no unknown is. -/
noncomputable def onPlaces {K : Type} (rank : K → ℕ) (z : K → ℂ) : ℕ → ℂ := Function.extend rank z 0

lemma onPlaces_at {K : Type} {rank : K → ℕ} (inj : Function.Injective rank) (z : K → ℂ) (k : K) :
    onPlaces rank z (rank k) = z k := inj.extend_apply z 0 k

lemma onPlaces_add {K : Type} {rank : K → ℕ} (z w : K → ℂ) :
    onPlaces rank (z + w) = onPlaces rank z + onPlaces rank w := by
  have h := Function.extend_add rank z w (0 : ℕ → ℂ) 0
  rwa [add_zero] at h

lemma onPlaces_smul {K : Type} {rank : K → ℕ} (r : ℂ) (z : K → ℂ) :
    onPlaces rank (r • z) = r • onPlaces rank z := by
  have h := Function.extend_smul r rank z (0 : ℕ → ℂ)
  rwa [smul_zero] at h

/-- The functional of one negative column of front `s`, as a function of the values at the keys. -/
noncomputable def functional {K : Type} (rank : K → ℕ) (s : eliminate_fronts.Left) (c : Fin s.cnt) :
    (K → ℂ) →ₗ[ℂ] ℂ where
  toFun z := star (s.vec c) ⬝ᵥ (onPlaces rank z ∘ s.ids)
  map_add' z w := by rw [onPlaces_add]; exact dotProduct_add _ _ _
  map_smul' r z := by rw [onPlaces_smul]; exact dotProduct_smul _ _ _

/-- The number of negative columns of all fronts: the number `n_neg` in the record of `eliminate_fronts`
(`_fronts_ok`, line 603). -/
def negatives (nF : ℕ) (done : ℕ → eliminate_fronts.Left) : ℕ := ∑ f : Fin nF, (done f).cnt

/-- The pivot terms are `≥ 0`, and `> 0` if the vector is not 0 at a pivot. -/
private lemma pivots_pos {nF : ℕ} {done : ℕ → eliminate_fronts.Left} (good : ∀ f < nF, (done f).Good) (x : ℕ → ℂ) :
    0 ≤ ∑ f ∈ Finset.range nF, (done f).piv x ∧
    ((∃ f < nF, ∃ i : Fin (done f).n, (i : ℕ) < (done f).k ∧ x ((done f).ids i) ≠ 0) →
      0 < ∑ f ∈ Finset.range nF, (done f).piv x) := by
  have each : ∀ f ∈ Finset.range nF, 0 ≤ (done f).piv x := fun f hf =>
    Finset.sum_nonneg fun i _ => mul_nonneg ((good f (Finset.mem_range.1 hf)).2.1 i) (sq_nonneg _)
  refine ⟨Finset.sum_nonneg each, ?_⟩
  rintro ⟨f, hf, i, ik, xi⟩
  refine Finset.sum_pos' each ⟨f, Finset.mem_range.2 hf, ?_⟩
  exact Finset.sum_pos' (fun j _ => mul_nonneg ((good f hf).2.1 j) (sq_nonneg _))
    ⟨i, Finset.mem_univ _, mul_pos ((good f hf).2.2 i ik) (pow_pos (norm_pos_iff.2 xi) 2)⟩

/-- **`FinalSystem.complex_stage`** (lines 425-481), conclusion 1.

The keys are `KP` (passive, kept) and `KF` (the others); `rank` is the place of a key (453). `β` the blocks `l ≥ l1`:
root `S l`, row `a` belongs to the key `key l a` with the sign `sg l a` (`I.C[l]`, 431, 468). `τ` the credits: matrix
`H t`, losses `s t`, keys `at' t` (439-441, 463).

Hypotheses, with their suppliers:
* `inj`: conclusion 1 of `symbolic_fronts`;
* `good`, `E`: (E) of `eliminate_fronts` for the call at 471; `leafB`, `leafC` are the values of its leaves;
* `block`: a root enters by `relabel_form` with its signs, exactly (`numeric.py:179`; page `stored_forms.md`);
* `credit`: conclusion of `credit_leaf` (464), by `form_from_pieces`;
* `kept`: row `j` of what is left belongs to the `j`-th kept key (452-453, `check_elimination_order`, 455);
* `pivots`: every key that is not kept is a pivot of a front (455).

Concludes the hypotheses `complex_stage`, `p_nonneg`, `p_pos` of `sweep_phase.contract`; the number of functionals is
the number of negative columns of all fronts. -/
theorem complex_stage {KP KF β τ : Type} [Fintype β] [Fintype τ] (rank : KP ⊕ KF → ℕ)
    (inj : Function.Injective rank) (nF : ℕ) (done : ℕ → eliminate_fronts.Left) (good : ∀ f < nF, (done f).Good)
    (leafB : β → (ℕ → ℂ) → ℝ) (leafC : τ → (ℕ → ℂ) → ℝ)
    (E : ∀ x : ℕ → ℂ, (∑ f ∈ Finset.range nF, (done f).piv x) + (done (nF - 1)).value x
      ≤ ((∑ l, leafB l x) + ∑ t, leafC t x) + ∑ f ∈ Finset.range nF, (done f).neg x)
    {n : β → ℕ} (S : ∀ l, Matrix (Fin (n l)) (Fin (n l)) ℂ) (key : ∀ l, Fin (n l) → KP ⊕ KF)
    (sg : ∀ l, Fin (n l) → ℝ) (block : ∀ l x, leafB l x = qf (S l) fun a => (sg l a : ℂ) * x (rank (key l a)))
    {m : τ → ℕ} (H : ∀ t, Matrix (Fin (m t)) (Fin (m t)) ℂ) (s : ∀ t, Fin (m t) → ℝ)
    (at' : ∀ t, Fin (m t) → KP ⊕ KF)
    (credit : ∀ t x, leafC t x ≤ qf (H t - Matrix.diagonal fun a => (s t a : ℂ)) fun a => x (rank (at' t a)))
    (κ : Fin (done (nF - 1)).m → KP) (kept : ∀ j, (done (nF - 1)).form.ids j = rank (Sum.inl (κ j)))
    (pivots : ∀ k : KF, ∃ f < nF, ∃ i : Fin (done f).n, (i : ℕ) < (done f).k ∧ (done f).ids i = rank (Sum.inr k)) :
    ∃ (p : (KP ⊕ KF → ℂ) → ℝ) (c : Fin (negatives nF done) → ((KP ⊕ KF → ℂ) →ₗ[ℂ] ℂ)),
      (∀ z, qf (done (nF - 1)).form.value (fun j => z (Sum.inl (κ j))) + p z
        ≤ ((∑ l, qf (S l) fun a => (sg l a : ℂ) * z (key l a))
          + ∑ t, qf (H t - Matrix.diagonal fun a => (s t a : ℂ)) fun a => z (at' t a)) + ∑ j, ‖c j z‖ ^ 2) ∧
      (∀ z, 0 ≤ p z) ∧ ∀ z, (∃ k, z (Sum.inr k) ≠ 0) → 0 < p z := by
  refine ⟨fun z => ∑ f ∈ Finset.range nF, (done f).piv (onPlaces rank z),
    fun j => functional rank (done (finSigmaFinEquiv.symm j).1) (finSigmaFinEquiv.symm j).2, fun z => ?_,
    fun z => (pivots_pos good _).1, fun z ⟨k, hk⟩ => (pivots_pos good _).2 ?_⟩
  · have squares : ∑ j : Fin (negatives nF done),
        ‖functional rank (done (finSigmaFinEquiv.symm j).1) (finSigmaFinEquiv.symm j).2 z‖ ^ 2
        = ∑ f ∈ Finset.range nF, (done f).neg (onPlaces rank z) := by
      rw [Finset.sum_range]
      refine (Equiv.sum_comp finSigmaFinEquiv.symm
        (fun q : (f : Fin nF) × Fin (done f).cnt => ‖functional rank (done q.1) q.2 z‖ ^ 2)).trans ?_
      rw [Fintype.sum_sigma]
      rfl
    have h := E (onPlaces rank z)
    have b : ∑ l, leafB l (onPlaces rank z) = ∑ l, qf (S l) fun a => (sg l a : ℂ) * z (key l a) :=
      Finset.sum_congr rfl fun l _ => by simp only [block, onPlaces_at inj]
    have t : ∑ t, leafC t (onPlaces rank z)
        ≤ ∑ t, qf (H t - Matrix.diagonal fun a => (s t a : ℂ)) fun a => z (at' t a) :=
      Finset.sum_le_sum fun t _ => (credit t _).trans_eq (by simp only [onPlaces_at inj])
    have v : (done (nF - 1)).value (onPlaces rank z)
        = qf (done (nF - 1)).form.value (fun j => z (Sum.inl (κ j))) := by
      unfold eliminate_fronts.Left.value
      congr 1
      funext j
      change onPlaces rank z ((done (nF - 1)).form.ids j) = _
      rw [kept, onPlaces_at inj]
    rw [squares]
    rw [v, b] at h
    linarith
  · obtain ⟨f, hf, i, ik, e⟩ := pivots k
    exact ⟨f, hf, i, ik, by rw [e, onPlaces_at inj]; exact hk⟩

/-- **`FinalSystem.real_stage`** (lines 483-587), conclusion 1. The variables are `Fin n`, `rank` their places (546).
`ι` the leaves of line 526: the complement, the roots, `G`, the ties.

Hypotheses, with their suppliers:
* `inj`, `good`, `E`: as in `complex_stage`, for the call at 581;
* `real`: with `cx = 0` the factor and its signs are arrays of doubles without imaginary part (`factor.py:663`), so the
  negative columns are real. Without this a column would cost two real squares;
* `leaves`: each leaf is not above its form. For the complement (`2 C[P x]`), a root (`2 S_l[A_l x]`, `S_0[A_0 x]`):
  `real_form.contract` with the factor 2 or 1 (577, 579); for `G`: `form_from_pieces` (573); for the ties: `pack_form`
  (568);
* `total`: the forms add up to `2 C[P x] + R x`;
* `pivots`: every variable is a pivot of a front, nothing is kept (548); `nothing`: `S is None` (584).

Concludes the hypothesis `real_stage` of `sweep_phase.contract`. -/
theorem real_stage {n : ℕ} {KP ι : Type} [Fintype ι] (rank : Fin n → ℕ) (inj : Function.Injective rank) (nF : ℕ)
    (done : ℕ → eliminate_fronts.Left) (good : ∀ f < nF, (done f).Good) (leaf : ι → (ℕ → ℂ) → ℝ)
    (E : ∀ x : ℕ → ℂ, (∑ f ∈ Finset.range nF, (done f).piv x) + (done (nF - 1)).value x
      ≤ (∑ i, leaf i x) + ∑ f ∈ Finset.range nF, (done f).neg x)
    (real : ∀ f < nF, ∀ c i, ((done f).vec c i).im = 0)
    (P : (Fin n → ℝ) → (KP → ℂ)) (C : (KP → ℂ) → ℝ) (R : (Fin n → ℝ) → ℝ) (form : ι → (Fin n → ℝ) → ℝ)
    (leaves : ∀ i x, leaf i (onPlaces rank fun k => (x k : ℂ)) ≤ form i x)
    (total : ∀ x, ∑ i, form i x = 2 * C (P x) + R x) (nothing : (done (nF - 1)).m = 0)
    (pivots : ∀ k, ∃ f < nF, ∃ i : Fin (done f).n, (i : ℕ) < (done f).k ∧ (done f).ids i = rank k) :
    ∃ d : Fin (negatives nF done) → ((Fin n → ℝ) →ₗ[ℝ] ℝ),
      ∀ x, x ≠ 0 → 0 < 2 * C (P x) + R x + ∑ j, d j x ^ 2 := by
  let up : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℂ) :=
    { toFun := fun x k => (x k : ℂ)
      map_add' := fun x y => by funext k; simp
      map_smul' := fun r x => by funext k; simp }
  let d : (f : Fin nF) → Fin (done f).cnt → ((Fin n → ℝ) →ₗ[ℝ] ℝ) := fun f c =>
    Complex.reLm ∘ₗ ((functional rank (done f) c).restrictScalars ℝ) ∘ₗ up
  refine ⟨fun j => d (finSigmaFinEquiv.symm j).1 (finSigmaFinEquiv.symm j).2, fun x hx => ?_⟩
  set X : ℕ → ℂ := onPlaces rank (up x) with hX
  have Xim : ∀ q, (X q).im = 0 := by
    intro q
    by_cases h : ∃ k, rank k = q
    · obtain ⟨k, rfl⟩ := h
      rw [hX, onPlaces_at inj]; exact Complex.ofReal_im _
    · rw [hX]; unfold onPlaces; rw [Function.extend_apply' _ _ _ h]; rfl
  have squares : ∑ j : Fin (negatives nF done), d (finSigmaFinEquiv.symm j).1 (finSigmaFinEquiv.symm j).2 x ^ 2
      = ∑ f ∈ Finset.range nF, (done f).neg X := by
    rw [Finset.sum_range]
    refine (Equiv.sum_comp finSigmaFinEquiv.symm
      (fun q : (f : Fin nF) × Fin (done f).cnt => d q.1 q.2 x ^ 2)).trans ?_
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun c _ => ?_
    change (star ((done f).vec c) ⬝ᵥ (X ∘ (done f).ids)).re ^ 2 = ‖star ((done f).vec c) ⬝ᵥ (X ∘ (done f).ids)‖ ^ 2
    have im0 : (star ((done f).vec c) ⬝ᵥ (X ∘ (done f).ids)).im = 0 := by
      unfold dotProduct
      rw [Complex.im_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [Complex.mul_im, real f f.2 c i, Xim]
    rw [Complex.sq_norm, Complex.normSq_apply, im0]
    ring
  have h := E X
  have v : (done (nF - 1)).value X = 0 := by
    have e : IsEmpty (Fin (done (nF - 1)).m) := by rw [nothing]; infer_instance
    unfold eliminate_fronts.Left.value qf dotProduct
    rw [Finset.univ_eq_empty, Finset.sum_empty, Complex.zero_re]
  have l : ∑ i, leaf i X ≤ 2 * C (P x) + R x := (Finset.sum_le_sum fun i _ => leaves i x).trans_eq (total x)
  have pos : 0 < ∑ f ∈ Finset.range nF, (done f).piv X := by
    obtain ⟨k, hk⟩ : ∃ k, x k ≠ 0 := by
      by_contra c
      push Not at c
      exact hx (funext c)
    obtain ⟨f, hf, i, ik, e⟩ := pivots k
    refine (pivots_pos good X).2 ⟨f, hf, i, ik, ?_⟩
    rw [e, hX, onPlaces_at inj]
    exact Complex.ofReal_ne_zero.2 hk
  rw [squares]
  linarith

/-- **The last system from the two stages**: `sweep_phase.contract` with the conclusions of `complex_stage` and
`real_stage` in place of its hypotheses. `x`: the real variables, `w`: the keys of the complex stage that are not
passive. -/
theorem last_system {ρ β : Type} [Fintype ρ] [Fintype β] (t_real : ρ → ℕ) (t_block : β → ℕ) (t_c t_r : ℕ)
    {n : ℕ} {KP KF : Type} (P : (Fin n → ℝ) →ₗ[ℝ] (KP → ℂ)) (S : (KP ⊕ KF → ℂ) → ℝ) (C : (KP → ℂ) → ℝ)
    (R : (Fin n → ℝ) → ℝ) (C0 : C 0 = 0) (R0 : R 0 = 0)
    (complex : ∃ (p : (KP ⊕ KF → ℂ) → ℝ) (c : Fin t_c → ((KP ⊕ KF → ℂ) →ₗ[ℂ] ℂ)),
      (∀ z, C (fun k => z (Sum.inl k)) + p z ≤ S z + ∑ j, ‖c j z‖ ^ 2) ∧ (∀ z, 0 ≤ p z) ∧
        ∀ z, (∃ k, z (Sum.inr k) ≠ 0) → 0 < p z)
    (reals : ∃ d : Fin t_r → ((Fin n → ℝ) →ₗ[ℝ] ℝ), ∀ x, x ≠ 0 → 0 < 2 * C (P x) + R x + ∑ j, d j x ^ 2) :
    ∃ e : Fin (2 * t_c + t_r) → (((Fin n → ℝ) × (KF → ℂ)) →ₗ[ℝ] ℝ),
      ∀ y : (Fin n → ℝ) × (KF → ℂ), y ≠ 0 → 0 < R y.1 + 2 * S (Sum.elim (P y.1) y.2) + ∑ j, e j y ^ 2 := by
  obtain ⟨p, c, h1, h2, h3⟩ := complex
  obtain ⟨d, h4⟩ := reals
  obtain ⟨e, he, -⟩ := final_system.sweep_phase.contract t_real t_block t_c t_r P S p C c R d C0 R0 h1 h2 h3 h4
  exact ⟨e, he⟩

/-! ## The whole form -/

section Whole

variable {ρ β Y : Type} [Fintype ρ] [Fintype β] [AddCommGroup Y] [Module ℝ Y] {Zr Kr : ρ → Type} {Zc Kc : β → Type}
  [∀ a, AddCommGroup (Zr a)] [∀ a, Module ℝ (Zr a)] [∀ a, AddCommGroup (Kr a)] [∀ a, Module ℝ (Kr a)]
  [∀ l, AddCommGroup (Zc l)] [∀ l, Module ℝ (Zc l)] [∀ l, AddCommGroup (Kc l)] [∀ l, Module ℝ (Kc l)]

/-- The whole form at `v = (z, y)`: the leaves of the real block once and those of the complex blocks twice, and what
enters at the last system only (credits twice, `G`, ties). `z`: the unknowns that the blocks eliminate; `y`: the
unknowns of the last system; `Ar a y`, `Ac l y`: the kept unknowns of a block (`Identification`). -/
def wholeForm (Mr : ∀ a, Zr a × Kr a → ℝ) (Mc : ∀ l, Zc l × Kc l → ℝ) (Ar : ∀ a, Y →ₗ[ℝ] Kr a)
    (Ac : ∀ l, Y →ₗ[ℝ] Kc l) (rest : Y → ℝ) (v : ((∀ a, Zr a) × (∀ l, Zc l)) × Y) : ℝ :=
  (∑ a, Mr a (v.1.1 a, Ar a v.2)) + 2 * (∑ l, Mc l (v.1.2 l, Ac l v.2)) + rest v.2

/-- **The whole form** (page, `sweep_phase`): what `n_neg` means before any elimination.

Hypotheses, with their suppliers. `Mr a`, `Mc l`: the sum of the leaves of a block; `Sr a`, `Sc l`: its root.
* `real_block`, `complex_block`: (E) of the tree of one block (`Audit/count/tree_stage.md`, `run`, conclusion 1), with
  `t_real a` real and `t_block l` complex functionals; `gr`, `gc`: its pivot terms `Σ g_p |z_p|^2`, all `g_p > 0`;
* `zero`: every form is 0 at 0;
* `last`: conclusion 1 of `sweep_phase` (`last_system`), `Y` its real coordinates.

Concludes: with `n_neg = t_0 + 2 Σ t_l + 2 t_c + t_r`, the number of line 694,
1. there are `n_neg` real linear functionals whose squares make the whole form positive;
2. so every subspace on which the whole form is `≤ 0` has dimension at most `n_neg`. -/
theorem whole_form (Mr : ∀ a, Zr a × Kr a → ℝ) (Mc : ∀ l, Zc l × Kc l → ℝ) (Ar : ∀ a, Y →ₗ[ℝ] Kr a)
    (Ac : ∀ l, Y →ₗ[ℝ] Kc l) (rest : Y → ℝ) (Sr : ∀ a, Kr a → ℝ) (Sc : ∀ l, Kc l → ℝ) (gr : ∀ a, Zr a → ℝ)
    (gc : ∀ l, Zc l → ℝ) (t_real : ρ → ℕ) (t_block : β → ℕ) (t_c t_r : ℕ)
    (cr : ∀ a, Fin (t_real a) → ((Zr a × Kr a) →ₗ[ℝ] ℝ)) (cc : ∀ l, Fin (t_block l) → ((Zc l × Kc l) →ₗ[ℝ] ℂ))
    (real_block : ∀ a v, gr a v.1 + Sr a v.2 ≤ Mr a v + ∑ j, cr a j v ^ 2)
    (complex_block : ∀ l v, gc l v.1 + Sc l v.2 ≤ Mc l v + ∑ j, ‖cc l j v‖ ^ 2)
    (gr0 : ∀ a z, 0 ≤ gr a z ∧ (z ≠ 0 → 0 < gr a z)) (gc0 : ∀ l z, 0 ≤ gc l z ∧ (z ≠ 0 → 0 < gc l z))
    (zero : (∀ a, Sr a 0 = 0) ∧ (∀ l, Sc l 0 = 0) ∧ rest 0 = 0) (e : Fin (2 * t_c + t_r) → (Y →ₗ[ℝ] ℝ))
    (last : ∀ y, y ≠ 0 →
      0 < (∑ a, Sr a (Ar a y)) + 2 * (∑ l, Sc l (Ac l y)) + rest y + ∑ j, e j y ^ 2) :
    (∃ E : Fin (final_system.sweep_phase t_real t_block t_c t_r) → ((((∀ a, Zr a) × (∀ l, Zc l)) × Y) →ₗ[ℝ] ℝ),
      ∀ v, v ≠ 0 → 0 < wholeForm Mr Mc Ar Ac rest v + ∑ j, E j v ^ 2) ∧
    ∀ V : Submodule ℝ (((∀ a, Zr a) × (∀ l, Zc l)) × Y), (∀ v ∈ V, wholeForm Mr Mc Ar Ac rest v ≤ 0) →
      Module.finrank ℝ V ≤ final_system.sweep_phase t_real t_block t_c t_r := by
  have first : ∃ E : Fin (final_system.sweep_phase t_real t_block t_c t_r) →
      ((((∀ a, Zr a) × (∀ l, Zc l)) × Y) →ₗ[ℝ] ℝ),
      ∀ v, v ≠ 0 → 0 < wholeForm Mr Mc Ar Ac rest v + ∑ j, E j v ^ 2 := by
    let inr : ∀ a, (((∀ a, Zr a) × (∀ l, Zc l)) × Y) →ₗ[ℝ] (Zr a × Kr a) := fun a =>
      LinearMap.prod (LinearMap.proj a ∘ₗ LinearMap.fst ℝ _ _ ∘ₗ LinearMap.fst ℝ _ _) (Ar a ∘ₗ LinearMap.snd ℝ _ _)
    let inc : ∀ l, (((∀ a, Zr a) × (∀ l, Zc l)) × Y) →ₗ[ℝ] (Zc l × Kc l) := fun l =>
      LinearMap.prod (LinearMap.proj l ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ LinearMap.fst ℝ _ _) (Ac l ∘ₗ LinearMap.snd ℝ _ _)
    let I : Type := ((Σ a, Fin (t_real a)) ⊕ ((Σ l, Fin (t_block l)) ⊕ (Σ l, Fin (t_block l)))) ⊕ Fin (2 * t_c + t_r)
    let all : I → ((((∀ a, Zr a) × (∀ l, Zc l)) × Y) →ₗ[ℝ] ℝ) :=
      Sum.elim (Sum.elim (fun q => cr q.1 q.2 ∘ₗ inr q.1)
        (Sum.elim (fun q => √2 • (Complex.reLm ∘ₗ cc q.1 q.2 ∘ₗ inc q.1))
          fun q => √2 • (Complex.imLm ∘ₗ cc q.1 q.2 ∘ₗ inc q.1)))
        fun j => e j ∘ₗ LinearMap.snd ℝ _ _
    have card : Fintype.card I = final_system.sweep_phase t_real t_block t_c t_r := by
      unfold final_system.sweep_phase
      simp only [I, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
      omega
    let σ : I ≃ Fin (final_system.sweep_phase t_real t_block t_c t_r) := Fintype.equivFinOfCardEq card
    refine ⟨fun j => all (σ.symm j), fun v hv => ?_⟩
    have two : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have squares : ∑ j, all (σ.symm j) v ^ 2 = (∑ a, ∑ j, cr a j (v.1.1 a, Ar a v.2) ^ 2)
        + 2 * (∑ l, ∑ j, ‖cc l j (v.1.2 l, Ac l v.2)‖ ^ 2) + ∑ j, e j v.2 ^ 2 := by
      rw [Equiv.sum_comp σ.symm (fun k => all k v ^ 2), Fintype.sum_sum_type, Fintype.sum_sum_type,
        Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma, Fintype.sum_sigma, ← Finset.sum_add_distrib,
        Finset.mul_sum]
      congr 2
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change (√2 * (cc l j (v.1.2 l, Ac l v.2)).re) ^ 2 + (√2 * (cc l j (v.1.2 l, Ac l v.2)).im) ^ 2 = _
      rw [mul_pow, mul_pow, two, Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [squares]
    have hr := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => real_block a (v.1.1 a, Ar a v.2)
    have hc := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => complex_block l (v.1.2 l, Ac l v.2)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hr hc
    dsimp only at hr hc
    have pr : 0 ≤ ∑ a, gr a (v.1.1 a) := Finset.sum_nonneg fun a _ => (gr0 a _).1
    have pc : 0 ≤ ∑ l, gc l (v.1.2 l) := Finset.sum_nonneg fun l _ => (gc0 l _).1
    unfold wholeForm
    by_cases y0 : v.2 = 0
    · have some_z : 0 < (∑ a, gr a (v.1.1 a)) + 2 * ∑ l, gc l (v.1.2 l) := by
        by_cases r0 : v.1.1 = 0
        · have c0 : v.1.2 ≠ 0 := fun h => hv (Prod.ext (Prod.ext r0 h) y0)
          obtain ⟨l, hl⟩ := Function.ne_iff.1 c0
          have := Finset.sum_pos' (fun l _ => (gc0 l (v.1.2 l)).1) ⟨l, Finset.mem_univ _, (gc0 l _).2 hl⟩
          linarith
        · obtain ⟨a, ha⟩ := Function.ne_iff.1 r0
          have := Finset.sum_pos' (fun a _ => (gr0 a (v.1.1 a)).1) ⟨a, Finset.mem_univ _, (gr0 a _).2 ha⟩
          linarith
      have s1 : ∑ a, Sr a (Ar a v.2) = 0 := Finset.sum_eq_zero fun a _ => by rw [y0, map_zero, zero.1]
      have s2 : ∑ l, Sc l (Ac l v.2) = 0 := Finset.sum_eq_zero fun l _ => by rw [y0, map_zero, zero.2.1]
      have s3 : rest v.2 = 0 := by rw [y0, zero.2.2]
      have s4 : 0 ≤ ∑ j, e j v.2 ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    · have := last v.2 y0
      linarith
  refine ⟨first, fun V neg => ?_⟩
  obtain ⟨E, hE⟩ := first
  let L : V →ₗ[ℝ] (Fin (final_system.sweep_phase t_real t_block t_c t_r) → ℝ) := LinearMap.pi E ∘ₗ V.subtype
  have inj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun v hv => ?_
    by_contra v0
    have h := hE v fun c => v0 (Subtype.ext c)
    have z : ∑ j, E j v ^ 2 = 0 := Finset.sum_eq_zero fun j _ => by
      have : E j v = 0 := congrFun hv j
      rw [this]; norm_num
    have := neg v v.2
    linarith
  exact (LinearMap.finrank_le_finrank_of_injective inj).trans_eq (Module.finrank_fin_fun ℝ)

end Whole

end assembly.final_stages

#print axioms assembly.final_stages.complex_stage
#print axioms assembly.final_stages.real_stage
#print axioms assembly.final_stages.last_system
#print axioms assembly.final_stages.whole_form
