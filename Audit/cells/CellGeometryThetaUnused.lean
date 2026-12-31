import Audit.cells.CellGeometryThetaAlgebra
import Audit.cells.CellGeometryThetaJoin

/-!
# `CellGeometry._construct_theta`: conclusion 6 and the second sentence of conclusion 5

Page: `cell_geometry.md`, lines 204-268. `thetaUnused` is `ThetaUnused`. It follows from `thetaAlgebra`, applied to
the mode whose numbers are all 0 except the four values of `ψ`.
-/

open NSOrbit NSOrbit.KitFloat Common arith.backends arith.kernels.balls
open scoped Matrix

noncomputable section
namespace cells.cell_geometry

private lemma fin4_cases : ∀ c : Fin 4, c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by decide

/-- All numbers 0, the four values of `ψ` equal to `p`. -/
def psiNumbers (p : ℂ) : ModeNumbers where
  v := fun _ _ _ => 0
  s := fun _ _ _ _ => 0
  tR := fun _ _ _ => 0
  tZ := fun _ _ _ => 0
  mZ := fun _ _ _ => 0
  fR := fun _ _ _ _ => 0
  fZ := fun _ _ _ _ => 0
  co := fun _ _ _ => 0
  psi := fun _ _ => p
  pr := fun _ _ => 0

lemma nNum_zero (k : ℤ) (a : Fin 3) : nNum k (fun _ => 0) a = 0 := by
  fin_cases a <;> simp [nNum]

lemma psiNumbers_rel {Q : ℕ} (d : ThetaData Q) (q : ℕ) (axis : Bool) (k : ℤ) (p : ℂ)
    (h : p = 0 ∨ axis = false) : ThetaRel d q axis k (psiNumbers p) := by
  constructor <;> intros <;> (try simp [psiNumbers, nNum_zero])
  rcases h with h | h
  · exact Or.inr (by simp [h])
  · simp [h]

lemma psiNumbers_free (p : ℂ) (e : FreeKey) : (psiNumbers p).free e = 0 := by
  cases e with
  | trace f a i => fin_cases f <;> rfl
  | _ => rfl

lemma psiNumbers_bdry (p : ℂ) (e : BdryKey) (h : ∀ j i, e ≠ .corner j i 3) : (psiNumbers p).bdry e = 0 := by
  cases e with
  | vel f a i => fin_cases f <;> rfl
  | grad f c i => fin_cases f <;> rfl
  | pres f i => rfl
  | corner j i c =>
    have hc : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := fin4_cases c
    rcases hc with rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · rfl
    · exact absurd rfl (h j i)

lemma psiNumbers_zero_bdry (e : BdryKey) : (psiNumbers 0).bdry e = 0 := by
  cases e with
  | vel f a i => fin_cases f <;> rfl
  | grad f c i => fin_cases f <;> rfl
  | pres f i => rfl
  | corner j i c =>
    have hc : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := fin4_cases c
    rcases hc with rfl | rfl | rfl | rfl <;> rfl

lemma col_of_mulVec_single {m w : ℕ} (M : Matrix (Fin m) (Fin w) ℂ) (c : Fin w)
    (h : M *ᵥ Pi.single c 1 = 0) (r : Fin m) : M r c = 0 := by
  have := congrFun h r
  simpa using this

lemma sum_cols {m w : ℕ} (M : Matrix (Fin m) (Fin w) ℂ) (c : Fin 2 → Fin 2 → Fin w)
    (h : M *ᵥ (∑ j, ∑ i, Pi.single (c j i) (1 : ℂ)) = 0) (r : Fin m) : ∑ j, ∑ i, M r (c j i) = 0 := by
  have := congrFun h r
  simp only [Matrix.mulVec_sum, Matrix.mulVec_single_one, Finset.sum_apply, Matrix.col_apply, Pi.zero_apply] at this
  exact this

section

variable {Q q xq : ℕ} {axis : Bool} {k : ℤ} (d : ThetaData Q) (τ : ModeNumbers)
  (w : Fin (Theta.wd Q q xq axis k) → ℂ)

/-- If the numbers of `τ` satisfy the relations and `w` holds them, a matrix of `τ` with all numbers 0 gives 0. -/
lemma vanish (sz : Sizes Q q) (hk : axis = true → k = 0) (good : d.Good q axis) (p : ℂ)
    (hp : p = 0 ∨ axis = false) (fr : FreeNumbers Q q xq axis k (psiNumbers p) w)
    (bd : BoundaryNumbers q axis k (psiNumbers p) (xPart w)) :
    (∀ a, thetaV d q xq axis k a *ᵥ w = 0) ∧ (∀ a b, thetaS d q xq axis k a b *ᵥ w = 0) ∧
      ∀ f a b, thetaFS d q xq axis k f a b *ᵥ w = 0 := by
  obtain ⟨sides, interior⟩ := thetaAlgebra Q q xq axis k sz hk d good _ (psiNumbers_rel d q axis k p hp) w bd
  have tv := interior fr
  refine ⟨fun a => ?_, fun a b => ?_, fun f a b => ?_⟩
  · funext r
    obtain ⟨⟨j, l⟩, rfl⟩ := finProdFinEquiv.surjective r
    exact tv.vel a j l
  · funext r
    obtain ⟨⟨j, l⟩, rfl⟩ := finProdFinEquiv.surjective r
    exact tv.strain a b j l
  · have faces : f = faceR 0 ∨ f = faceR 1 ∨ f = faceZ 0 ∨ f = faceZ 1 := by
      revert f
      decide
    funext l
    rcases faces with rfl | rfl | rfl | rfl
    · by_cases ha : axis = true
      · have z := (thetaIdentities Q q xq axis k d).2.2.2 ha a b
        change (thetaFS d q xq axis k 0 a b *ᵥ w) l = 0
        rw [z, Matrix.zero_mulVec]
        rfl
      · exact sides.sideR 0 (fun h => absurd h ha) a b l
    · exact sides.sideR 1 (fun _ => rfl) a b l
    · exact sides.sideZ 0 a b l
    · exact sides.sideZ 1 a b l

end

lemma xPart_apply {Q q xq : ℕ} {axis : Bool} {k : ℤ} (w : Fin (Theta.wd Q q xq axis k) → ℂ) (e : BdryKey)
    (he : e.Valid q) : xAt q (xPart w) e = w ⟨nY Q q xq axis (decide (k = 0)) + nXi Q q xq axis (decide (k = 0)) +
      posX q e, Nat.add_lt_add_left (posX_lt he) _⟩ := by
  unfold xAt colOf
  rw [dif_pos (posX_lt he)]
  rfl

lemma free_of_zero_low {Q q xq : ℕ} {axis : Bool} {k : ℤ} (w : Fin (Theta.wd Q q xq axis k) → ℂ) (p : ℂ)
    (h : ∀ c : Fin (Theta.wd Q q xq axis k),
      c.val < nY Q q xq axis (decide (k = 0)) + nXi Q q xq axis (decide (k = 0)) → w c = 0) :
    FreeNumbers Q q xq axis k (psiNumbers p) w := by
  intro e _
  rw [psiNumbers_free]
  cases hc : freeCol Q q xq axis (decide (k = 0)) e with
  | none => rfl
  | some c => exact h c (freeCol_lt hc)

/-- **Conclusion 6 and the second sentence of conclusion 5.** -/
theorem thetaUnused : ThetaUnused := by
  intro Q q xq axis k sz hk d good
  refine ⟨fun c hc => ?_, fun e he hu c hcol => ?_, fun k0 hax c hcol => ?_⟩
  · have bd : BoundaryNumbers q axis k (psiNumbers 0) (xPart (Pi.single c 1)) := by
      intro e he _
      rw [psiNumbers_zero_bdry, xPart_apply _ e he, Pi.single_eq_of_ne]
      intro h
      have := congrArg Fin.val h
      simp only at this
      omega
    obtain ⟨sides, -⟩ := thetaAlgebra Q q xq axis k sz hk d good _
      (psiNumbers_rel d q axis k 0 (Or.inl rfl)) _ bd
    refine ⟨fun f a b r => col_of_mulVec_single _ c ?_ r, fun f r => ?_⟩
    · have faces : f = faceR 0 ∨ f = faceR 1 ∨ f = faceZ 0 ∨ f = faceZ 1 := by
        revert f
        decide
      funext l
      rcases faces with rfl | rfl | rfl | rfl
      · by_cases ha : axis = true
        · have z := (thetaIdentities Q q xq axis k d).2.2.2 ha a b
          change (thetaFS d q xq axis k 0 a b *ᵥ _) l = 0
          rw [z, Matrix.zero_mulVec]
          rfl
        · exact sides.sideR 0 (fun h => absurd h ha) a b l
      · exact sides.sideR 1 (fun _ => rfl) a b l
      · exact sides.sideZ 0 a b l
      · exact sides.sideZ 1 a b l
    · have no : xCol Q q xq axis (decide (k = 0)) (.pres f r) ≠ some c := by
        intro h
        have := xCol_val h
        omega
      change (if xCol Q q xq axis (decide (k = 0)) (.pres f r) = some c then (1 : ℂ) else 0) = 0
      rw [if_neg no]
  · have cv := xCol_val hcol
    have low : ∀ c' : Fin (Theta.wd Q q xq axis k),
        c'.val < nY Q q xq axis (decide (k = 0)) + nXi Q q xq axis (decide (k = 0)) →
          (Pi.single c 1 : Fin (Theta.wd Q q xq axis k) → ℂ) c' = 0 := by
      intro c' h
      rw [Pi.single_eq_of_ne]
      intro h'
      rw [h'] at h
      omega
    have bd : BoundaryNumbers q axis k (psiNumbers 0) (xPart (Pi.single c 1)) := by
      intro e' he' hu'
      rw [psiNumbers_zero_bdry, xPart_apply _ e' he', Pi.single_eq_of_ne]
      intro h
      have := congrArg Fin.val h
      simp only at this
      have same : e' = e := posX_inj he' he (by omega)
      exact hu' (same ▸ hu)
    have z := vanish d _ sz hk good 0 (Or.inl rfl) (free_of_zero_low _ 0 low) bd
    exact ⟨fun a r => col_of_mulVec_single _ c (z.1 a) r, fun a b r => col_of_mulVec_single _ c (z.2.1 a b) r,
      fun f a b r => col_of_mulVec_single _ c (z.2.2 f a b) r⟩
  · have cv : ∀ j i, (c j i).val = nY Q q xq axis (decide (k = 0)) + nXi Q q xq axis (decide (k = 0)) +
        posX q (.corner j i 3) := fun j i => xCol_val (hcol j i)
    set v : Fin (Theta.wd Q q xq axis k) → ℂ := ∑ j, ∑ i, Pi.single (c j i) (1 : ℂ) with hv
    have val : ∀ c', v c' = ∑ j, ∑ i, if c' = c j i then (1 : ℂ) else 0 := by
      intro c'
      rw [hv]
      simp only [Finset.sum_apply, Pi.single_apply]
    have low : ∀ c' : Fin (Theta.wd Q q xq axis k),
        c'.val < nY Q q xq axis (decide (k = 0)) + nXi Q q xq axis (decide (k = 0)) → v c' = 0 := by
      intro c' h
      rw [val]
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i _ => if_neg fun h' => ?_
      rw [h', cv] at h
      omega
    have bd : BoundaryNumbers q axis k (psiNumbers 1) (xPart v) := by
      intro e he _
      rw [xPart_apply _ e he, val]
      by_cases hpsi : ∃ j i, e = .corner j i 3
      · obtain ⟨j0, i0, rfl⟩ := hpsi
        have eq : ∀ j i, ((⟨nY Q q xq axis (decide (k = 0)) + nXi Q q xq axis (decide (k = 0)) +
            posX q (.corner j0 i0 3), Nat.add_lt_add_left (posX_lt he) _⟩ : Fin (Theta.wd Q q xq axis k)) = c j i)
            ↔ (j = j0 ∧ i = i0) := by
          intro j i
          rw [Fin.ext_iff, cv]
          simp only [posX]
          have h1 := j.isLt
          have h2 := i.isLt
          have h3 := j0.isLt
          have h4 := i0.isLt
          rw [Fin.ext_iff, Fin.ext_iff]
          omega
        have one : (psiNumbers 1).bdry (.corner j0 i0 3) = 1 := rfl
        simp only [eq, one, ite_and, Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.mem_univ, if_true,
          Finset.sum_const_zero]
      · have ne : ∀ j i, e ≠ .corner j i 3 := fun j i h => hpsi ⟨j, i, h⟩
        rw [psiNumbers_bdry 1 e ne]
        refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i _ => if_neg fun h => ?_
        have := congrArg Fin.val h
        simp only [cv] at this
        exact ne j i (posX_inj he trivial (by omega))
    have z := vanish d v sz hk good 1 (Or.inr hax) (free_of_zero_low _ 1 low) bd
    exact ⟨fun a r => sum_cols _ c (z.1 a) r, fun a b r => sum_cols _ c (z.2.1 a b) r,
      fun f a b r => sum_cols _ c (z.2.2 f a b) r⟩

end cells.cell_geometry
end

#print axioms cells.cell_geometry.thetaUnused
