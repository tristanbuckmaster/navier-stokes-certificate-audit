import Audit.models.CellModelsEncloseMajAll
import Audit.models.CellModelsPrim

/-!
# `models/cell_models.py`, `majorants` joined with `_primitive_bounds`

One variable, ellipse and piece: the finite entry of `majorants` bounds the deviation at every point of
`E_κ × [-1, 1]`. The 11 numbers come in through `PrimConclusion` (`_primitive_bounds.contract`).

In the model part, `majorants.contract` counts a stored coefficient of modulus below `2^-900` as 0. What these
coefficients can add stands here as `maj_lost`: it is 0 if every coefficient is 0 or at least `2^-900` in modulus.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace models.cell_models

/-- The norming factors of a model: `√(2a+1) / √area` in `u_ρ`, `√(2b+1)` in `u_z`. -/
noncomputable def maj_nu1 {d : ℕ} (box : Cells.Box) (a : Fin (d + 1)) : ℝ :=
  Real.sqrt (2 * a.val + 1) / Real.sqrt (box_area box)

noncomputable def maj_nu2 {d : ℕ} (b : Fin (d + 1)) : ℝ := Real.sqrt (2 * b.val + 1)

/-- The model part of the coefficients that `majorants.contract` does not count. -/
noncomputable def maj_lost (n : Fin 11 → ℝ) {d m : ℕ} (area : ℝ)
    (p : Fin m → Fin (d + 1) → Fin (d + 1) → ComplexF) : ℝ :=
  maj_model_exact n area fun c a b => ‖(p c a b).val‖ - kept (p c a b)

/-- Nothing is lost if every coefficient is 0 or at least `2^-900` in modulus. -/
theorem maj_lost_eq_zero (n : Fin 11 → ℝ) {d m : ℕ} (area : ℝ)
    (p : Fin m → Fin (d + 1) → Fin (d + 1) → ComplexF)
    (h : ∀ c a b, ‖(p c a b).val‖ = 0 ∨ (2 : ℝ) ^ (-900 : ℤ) ≤ ‖(p c a b).val‖) : maj_lost n area p = 0 := by
  have z : ∀ c a b, ‖(p c a b).val‖ - kept (p c a b) = 0 := by
    intro c a b
    unfold kept
    split_ifs with k
    · exact sub_self _
    · rcases h c a b with e | e
      · rw [e, sub_zero]
      · exact (k e).elim
  simp [maj_lost, maj_model_exact, z]

/-- What `majorants` needs of the 11 numbers follows from the conclusion of `_primitive_bounds`. -/
theorem NumbersOk.of_prim {G : Mesh} {rc : ℝ} {box : Cells.Box} {p : Piece G} {a : Fin 2} {κ : ℝ}
    {N : Fin 11 → Float64Val} (h : PrimConclusion G rc box p a κ N) : NumbersOk p.starts N := by
  rcases h with h | ⟨fin, -, -, low, mid, start, last⟩
  · refine ⟨fun i => ?_, fun f => ?_⟩
    · rw [h i]; exact ⟨by simp, fun f => f.elim⟩
    · have f0 := f 0
      rw [h 0] at f0
      exact f0.elim
  · refine ⟨fun i => nonNegOrInf_of_fin (fin i) ?_, fun _ => ⟨low, mid, last⟩⟩
    by_cases h4 : i.val < 4
    · exact zero_le_one.trans (low i h4)
    by_cases h10 : i.val < 10
    · by_cases s : p.starts ∧ i = 7
      · rw [s.2, start s.1]; simp [float64Zero, Float64Val.val]
      · exact le_trans (by positivity) (mid i (by omega) h10 s)
    · have : i = 10 := by
        apply Fin.ext
        have := i.isLt
        show i.val = 10
        omega
      rw [this]; exact last

/-- The exact amplitudes at a point of the piece are within the amplitude part of the majorant. `coef` are the
exact coefficients, with `A` from `_prepare`; `pt >= 0` on a piece that starts at the origin is that of the maker
of the rows. -/
theorem majorants.amp_on_ellipse {G : Mesh} {rc : ℝ} {box : Cells.Box} {p : Piece G} {a : Fin 2} {κ : ℝ}
    {N : Fin 11 → Float64Val} (prim : PrimConclusion G rc box p a κ N) (fin : all_fin N)
    {m nt nx : ℕ} (coef : Fin m → Fin nt → Fin nx → ℂ) (A : Fin m → Fin nt → Fin nx → ℝ)
    (pt ps : Fin m → ℤ) (pd nq : Fin m → ℕ) (hA : ∀ c k l, ‖coef c k l‖ ≤ A c k l)
    (start : p.starts → ∀ c, 0 ≤ pt c) {σ o : ℂ} (hσ : σ ∈ bernsteinRegion κ) (ho : o ∈ segmentC) :
    let f := prim_exact G p.i p.j rc box p.row p.u0 p.u1 (at_var a σ o).1 (at_var a σ o).2
    l2 (fun c => amp_fun (coef c) (pt c) (ps c) (pd c) (nq c) (f 0) (f 1) (f 4) (f 5) (f 6) (f 9))
      ≤ Real.sqrt (∑ c, maj_comp (fun i => (N i).val) (A c) (pt c) (ps c) (pd c) (nq c) ^ 2) := by
  intro f
  rcases prim with inf | ⟨-, -, bounds, -⟩
  · have f0 := fin 0
    rw [inf 0] at f0
    exact f0.elim
  obtain ⟨half, size, -, arg⟩ := bounds o ho σ hσ
  change ∀ i : Fin 11, i.val < 4 → halfAxes (f i) ≤ (N i).val at half
  change ∀ i : Fin 11, 4 ≤ i.val → i.val < 10 → ¬(p.starts ∧ i = 7) → ‖f i‖ ≤ (N i).val at size
  have sz : ∀ i : Fin 11, 4 ≤ i.val → i.val < 10 → i ≠ 7 → ‖f i‖ ≤ (N i).val :=
    fun i h1 h2 h3 => size i h1 h2 fun h => h3 h.2
  -- `1/t` and `1/s` of the amplitude against the numbers 8 and 9 of the page
  have tinv : ∀ c, pt c < 0 → ‖(f 4)⁻¹‖ ≤ (N 7).val := by
    intro c neg
    have ns : ¬p.starts := fun s => absurd (start s c) (not_le.2 neg)
    have b7 := size 7 (by decide) (by decide) fun h => ns h.1
    set R := holds.covers.param_map.RC p.row p.u0 p.u1 (at_var a σ o).1 (at_var a σ o).2
    have e4 : f 4 = R * (R + (G.L0.val : ℂ))⁻¹ := rfl
    have e7 : f 7 = R⁻¹ * (G.L0.val : ℂ) + 1 := rfl
    by_cases R0 : R = 0
    · rw [e4, R0, zero_mul, inv_zero, norm_zero]
      exact (norm_nonneg _).trans b7
    · have e : (f 4)⁻¹ = f 7 := by
        rw [e4, e7, mul_inv, inv_inv, mul_add, inv_mul_cancel₀ R0, add_comm]
      rw [e]; exact b7
  have sinv : ‖(f 5)⁻¹‖ ≤ (N 8).val := by
    have e : (f 5)⁻¹ = f 8 := by
      set R := holds.covers.param_map.RC p.row p.u0 p.u1 (at_var a σ o).1 (at_var a σ o).2
      have e5 : f 5 = (R + (G.L0.val : ℂ))⁻¹ * (G.L0.val : ℂ) := rfl
      have e8 : f 8 = (R + (G.L0.val : ℂ)) * (G.L0.val : ℂ)⁻¹ := rfl
      rw [e5, e8, mul_inv, inv_inv]
    rw [e]; exact sz 8 (by decide) (by decide) (by decide)
  have h := (majorants.contract.2 m nt nx 0 coef A pt ps pd nq (fun _ _ _ => 0) (fun _ => 0) (fun _ => 0)
    (fun i => (N i).val) 0 0 (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 9) (f 10) hA (fun _ => le_rfl)
    (fun _ => le_rfl) (half 0 (by decide)) (half 1 (by decide)) (half 2 (by decide)) (half 3 (by decide))
    (sz 4 (by decide) (by decide) (by decide)) (sz 5 (by decide) (by decide) (by decide))
    (sz 6 (by decide) (by decide) (by decide)) tinv sinv (sz 9 (by decide) (by decide) (by decide))
    (by
      have e : (f 10).im = (prim_W rc p.row p.u0 p.u1 (at_var a σ o).1 (at_var a σ o).2).arg := Complex.log_im _
      rw [e]; exact arg)).2
  exact h

/-- **`majorants` on the whole ellipse.** `X` is any vector within the amplitude part of the majorant: the exact
amplitudes (`majorants.amp_on_ellipse`), or for the symmetric part a vector with a smaller norm. A label that is
not stored in the mesh cell has `X = 0`. The hypotheses on `cell`, `K`, `box` and the exponents are those of
`majorants.rounding`. -/
theorem majorants.on_ellipse (M : ArithModel) {H d : ℕ} (G : Mesh) (rc : ℝ) (box : Cells.Box) (p : Piece G)
    (a : Fin 2) (κ : ℝ) (N : Fin 11 → Float64Val) (prim : PrimConclusion G rc box p a κ N)
    (cell : Option (MajCell H)) (K : MajKept H d) (h : Fin H) (q : Fin 4)
    (hcell : ∀ c, cell = some c → Function.Injective c.idx ∧ c.nt ≤ 100 ∧ c.nx ≤ 100 ∧ 1 ≤ c.nt ∧ 1 ≤ c.nx ∧
      c.nt * c.nx ≤ 2500 ∧ ∀ k n k' l, NonNegOrInf (c.A k n k' l))
    (hd : d ≤ 100) (hlab : Function.Injective K.lab) (s1 : Side box.r1 box.r2) (s2 : Side box.z1 box.z2)
    (hwt : ∀ j, (K.wt (K.lab j)).IsFin) (hbeta : K.beta.IsFin)
    (pt ps : Fin 24 → ℤ) (pd nq : Fin 24 → ℕ)
    (hex : ∀ c k, cell = some c → c.idx k = h → ∀ n, ExOk (c.ex k n) (pt n) (ps n) (pd n) (nq n))
    (out : Float64Val) (hout : out ∈ majorants_entry M N cell K box h q) (fin : out.IsFin)
    (σ o : ℂ) (hσ : σ ∈ bernsteinRegion κ) (ho : o ∈ segmentC) :
    let f := prim_exact G p.i p.j rc box p.row p.u0 p.u1 (at_var a σ o).1 (at_var a σ o).2
    let phase := Complex.exp (Complex.I * (((K.wt h).val * (K.beta.val / 2) : ℝ) : ℂ) * f 10)
    let model := fun j c => model_fun (fun x y => (K.models q j c x y).val) (maj_nu1 box) maj_nu2 (f 2) (f 3)
    let lost := fun j => maj_lost (fun i => (N i).val) (box_area box) (K.models q j)
    all_fin N ∧
    (∀ c k, cell = some c → c.idx k = h → ∀ X : Fin (qsize q) → ℂ,
      l2 X ≤ Real.sqrt (∑ n : Fin (qsize q), maj_comp (fun i => (N i).val)
          (fun k' l => (c.A k (qcomp q n) k' l).val) (pt (qcomp q n)) (ps (qcomp q n)) (pd (qcomp q n))
          (nq (qcomp q n)) ^ 2) →
      (∀ j, K.lab j = h → l2 (fun n => X n * phase - model j n) ≤ out.val + lost j ∧ l2 X ≤ out.val) ∧
      ((¬∃ j, K.lab j = h) → l2 X ≤ out.val)) ∧
    ((∀ c, cell = some c → ¬∃ k, c.idx k = h) → ∀ j, K.lab j = h → l2 (model j) ≤ out.val + lost j) := by
  intro f phase model lost
  have ok := NumbersOk.of_prim prim
  obtain ⟨-, -, R⟩ := majorants.contract.1 M H d p.starts N cell K box h q ok hcell hd hlab s1 s2 hwt hbeta
    pt ps pd nq hex out hout
  obtain ⟨nf, -, stored, absent⟩ := R fin
  have bounds := prim
  rcases bounds with inf | ⟨-, -, bounds, -⟩
  · have f0 := nf 0
    rw [inf 0] at f0
    exact f0.elim
  obtain ⟨half, -, -, arg⟩ := bounds o ho σ hσ
  change ∀ i : Fin 11, i.val < 4 → halfAxes (f i) ≤ (N i).val at half
  have hρ : halfAxes (f 2) ≤ (N 2).val := half 2 (by decide)
  have hz : halfAxes (f 3) ≤ (N 3).val := half 3 (by decide)
  have hlog : |(f 10).im| / 2 ≤ (N 10).val := by
    have e : (f 10).im = (prim_W rc p.row p.u0 p.u1 (at_var a σ o).1 (at_var a σ o).2).arg :=
      Complex.log_im _
    rw [e]; exact arg
  have v1 : ∀ x : Fin (d + 1), 0 ≤ maj_nu1 box x := fun x => div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have v2 : ∀ x : Fin (d + 1), 0 ≤ maj_nu2 x := fun x => Real.sqrt_nonneg _
  -- the model part with all coefficients is the counted part and the lost part
  have split : ∀ j, (∑ x : Fin (d + 1), ∑ y : Fin (d + 1), (∑ c, ‖(K.models q j c x y).val‖)
        * (maj_nu1 box x * maj_nu2 y) * (N 2).val ^ x.val * (N 3).val ^ y.val)
      = maj_model_exact (fun i => (N i).val) (box_area box) (fun c x y => kept (K.models q j c x y)) + lost j := by
    intro j
    simp only [lost, maj_lost, maj_model_exact, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_sub_distrib]
    unfold maj_nu1 maj_nu2
    ring
  have main : ∀ j (X : Fin (qsize q) → ℂ) (amp : ℝ), l2 X ≤ amp → K.lab j = h →
      l2 (fun n => X n * phase - model j n)
          ≤ amp * Real.exp (|(K.wt h).val| * |K.beta.val| * (N 10).val)
            + maj_model_exact (fun i => (N i).val) (box_area box) (fun c x y => kept (K.models q j c x y)) + lost j ∧
        l2 (model j) ≤ maj_model_exact (fun i => (N i).val) (box_area box)
            (fun c x y => kept (K.models q j c x y)) + lost j := by
    intro j X amp hX _
    have b := majorants.bound_of_norm (qsize q) d (fun c x y => (K.models q j c x y).val) (maj_nu1 box) maj_nu2
      (fun i => (N i).val) (K.wt h).val K.beta.val (f 2) (f 3) (f 10) X amp v1 v2 hρ hz hlog hX
    have e := split j
    refine ⟨?_, ?_⟩
    · rw [add_assoc, ← e]; exact b.1
    · rw [← e]; exact b.2
  refine ⟨nf, fun c k hc hk X hX => ?_, fun no j hj => ?_⟩
  · obtain ⟨withK, without⟩ := stored c k hc hk
    refine ⟨fun j hj => ⟨?_, ?_⟩, fun no => hX.trans (without no)⟩
    · exact (main j X _ hX hj).1.trans (add_le_add (withK j hj) le_rfl)
    · have m0 : 0 ≤ maj_model_exact (fun i => (N i).val) (box_area box)
          (fun c x y => kept (K.models q j c x y)) := by
        refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
        have n2 : 0 ≤ (N 2).val := le_trans (by positivity) ((ok.2 nf).1 2 (by decide))
        have n3 : 0 ≤ (N 3).val := le_trans (by positivity) ((ok.2 nf).1 3 (by decide))
        exact mul_nonneg (mul_nonneg (mul_nonneg (Finset.sum_nonneg fun c _ => kept_nonneg _)
          (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)))
          (pow_nonneg n2 _)) (pow_nonneg n3 _)
      have amp0 : 0 ≤ Real.sqrt (∑ n : Fin (qsize q), maj_comp (fun i => (N i).val)
          (fun k' l => (c.A k (qcomp q n) k' l).val) (pt (qcomp q n)) (ps (qcomp q n)) (pd (qcomp q n))
          (nq (qcomp q n)) ^ 2) := Real.sqrt_nonneg _
      have grow : 1 ≤ Real.exp (|(K.wt h).val| * |K.beta.val| * (N 10).val) := by
        refine Real.one_le_exp (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) ?_)
        exact (div_nonneg (abs_nonneg _) zero_le_two).trans hlog
      refine hX.trans (le_trans ?_ (withK j hj))
      exact (le_mul_of_one_le_right amp0 grow).trans (le_add_of_nonneg_right m0)
  · have z : l2 (fun _ : Fin (qsize q) => (0 : ℂ)) ≤ 0 := by simp [l2]
    exact (main j _ 0 z hj).2.trans (add_le_add ((absent no).1 j hj) le_rfl)

#print axioms majorants.on_ellipse
#print axioms majorants.amp_on_ellipse

end models.cell_models
