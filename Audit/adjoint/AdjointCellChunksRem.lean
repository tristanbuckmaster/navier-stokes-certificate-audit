import Audit.adjoint.AdjointCellChunks
import Audit.adjoint.AdjointCellRemainderProof
import Audit.adjoint.AdjointCellValue

/-!
# `adjoint/adjoint_defect.py`: REMAINDER, VALUE and GRADIENT of `cell_bounds` over the chunks of nodes

`cell_bounds.analysis_pieces`: modes that `analysis` gives piece by piece are analysed node by node on all the nodes.
`cell_bounds.remainder_pieces`: the sum over the pieces of what `remainder` gives is a result of `remainderFrom` on
all the nodes, with such modes; so `cell_bounds.remainderFrom_rounding.contract` holds for the column that the program
forms in pieces. `cell_bounds.pairColumn_pieces`: the same for VALUE and GRADIENT.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace adjoint.adjoint_defect

open adjoint.adjoint_defect.parts

namespace cell_bounds

/-- **REMAINDER in pieces.** The nodes of piece `c` are `finSigmaFinEquiv ⟨c, m⟩`. -/
theorem remainderFrom_pieces (M : ArithModel) {C K : ℕ} {n : Fin C → ℕ} (hn : ∀ c, 0 < n c)
    (x q : Fin (∑ c, n c) → Float64Val) (G : Fin 3 → Fin (∑ c, n c) → Fin K → ComplexF)
    (a1 a2 a3 : Fin 3 → Fin (∑ c, n c) → Fin K → Option (ComplexF × Float64Val)) (pot : Fin K → Bool)
    (P : Fin 3 → Fin (∑ c, n c) → Fin K → ComplexF) (Pr : Fin 3 → Fin (∑ c, n c) → Fin K → Float64Val)
    (hw : Fin 3 → Fin K → Float64Val) (weight : Fin (∑ c, n c) → Float64Val) (s : Fin C → Float64Val)
    (h : ∀ c, s c ∈ cell_bounds.remainderFrom M (fun i m k => G i (finSigmaFinEquiv ⟨c, m⟩) k)
      (fun m => x (finSigmaFinEquiv ⟨c, m⟩)) (fun m => q (finSigmaFinEquiv ⟨c, m⟩))
      (fun i m k => a1 i (finSigmaFinEquiv ⟨c, m⟩) k) (fun i m k => a2 i (finSigmaFinEquiv ⟨c, m⟩) k)
      (fun i m k => a3 i (finSigmaFinEquiv ⟨c, m⟩) k) pot (fun i m k => P i (finSigmaFinEquiv ⟨c, m⟩) k)
      (fun i m k => Pr i (finSigmaFinEquiv ⟨c, m⟩) k) hw (fun m => weight (finSigmaFinEquiv ⟨c, m⟩))) :
    (List.ofFn s).foldl (fun S y => M.add_rn S y) float64Zero ∈
      cell_bounds.remainderFrom M G x q a1 a2 a3 pot P Pr hw weight := by
  have run : ∀ c, ∃ t : Fin 3 → Fin (n c) → Fin K → ComplexF × Float64Val,
      (∀ i m k, t i m k ∈ (do
        let s1 ← cell_bounds.add M (G i (finSigmaFinEquiv ⟨c, m⟩) k, float64Zero) (a1 i (finSigmaFinEquiv ⟨c, m⟩) k)
        let s2 ← cell_bounds.add M s1 (a2 i (finSigmaFinEquiv ⟨c, m⟩) k)
        cell_bounds.add M s2 (a3 i (finSigmaFinEquiv ⟨c, m⟩) k) : Prog (ComplexF × Float64Val))) ∧
      s c ∈ cell_bounds.hardy M (fun m => x (finSigmaFinEquiv ⟨c, m⟩)) (fun m => q (finSigmaFinEquiv ⟨c, m⟩))
        (fun i m k => (t i m k).1) (fun i m k => (t i m k).2) pot (fun i m k => P i (finSigmaFinEquiv ⟨c, m⟩) k)
        (fun i m k => Pr i (finSigmaFinEquiv ⟨c, m⟩) k) hw (fun m => weight (finSigmaFinEquiv ⟨c, m⟩)) := by
    intro c
    have hc := h c
    unfold cell_bounds.remainderFrom at hc
    obtain ⟨t, ht, hc⟩ := Prog.mem_bind.1 hc
    exact ⟨t, fun i m k => Prog.mem_each.1 (Prog.mem_each.1 (Prog.mem_each.1 ht i) m) k, hc⟩
  choose t ht hh using run
  set T : Fin 3 → Fin (∑ c, n c) → Fin K → ComplexF × Float64Val := fun i nd k =>
    t (finSigmaFinEquiv.symm nd).1 i (finSigmaFinEquiv.symm nd).2 k with hT
  have at_node : ∀ nd : Fin (∑ c, n c),
      finSigmaFinEquiv ⟨(finSigmaFinEquiv.symm nd).1, (finSigmaFinEquiv.symm nd).2⟩ = nd := fun nd =>
    finSigmaFinEquiv.apply_symm_apply nd
  have glue : ∀ (c : Fin C) (m : Fin (n c)) i k, T i (finSigmaFinEquiv ⟨c, m⟩) k = t c i m k := fun c m i k =>
    congrArg (fun p : Σ c, Fin (n c) => t p.1 i p.2 k) (finSigmaFinEquiv.symm_apply_apply _)
  unfold cell_bounds.remainderFrom
  refine Prog.mem_bind.2 ⟨T, Prog.mem_each.2 fun i => Prog.mem_each.2 fun nd => Prog.mem_each.2 fun k => ?_, ?_⟩
  · have h1 := ht (finSigmaFinEquiv.symm nd).1 i (finSigmaFinEquiv.symm nd).2 k
    rwa [at_node nd] at h1
  · refine hardy_pieces M hn x q _ _ pot P Pr hw weight s fun c => ?_
    simp only [glue]
    exact hh c

/-- Modes analysed node by node on each piece are analysed node by node on all the nodes. -/
theorem analysed_pieces {C N1 N2 K : ℕ} {n : Fin C → ℕ} (F : Fin N1 → Fin (∑ c, n c) → Fin N2 → Float64Val)
    (keys : Fin K → ℤ × ℤ) (G : (c : Fin C) → Fin (n c) → Fin K → ComplexF)
    (h : ∀ c, cell_bounds.Analysed (fun n1 m n2 => F n1 (finSigmaFinEquiv ⟨c, m⟩) n2) keys (G c)) :
    cell_bounds.Analysed F keys (fun nd k => G (finSigmaFinEquiv.symm nd).1 (finSigmaFinEquiv.symm nd).2 k) := by
  intro nd Y Y0 hF hG
  have at_node : finSigmaFinEquiv ⟨(finSigmaFinEquiv.symm nd).1, (finSigmaFinEquiv.symm nd).2⟩ = nd :=
    finSigmaFinEquiv.apply_symm_apply nd
  have h1 := h (finSigmaFinEquiv.symm nd).1 (finSigmaFinEquiv.symm nd).2 Y Y0
    (fun n1 n2 => by dsimp only; rw [at_node]; exact hF n1 n2) hG
  simp only [at_node] at h1
  exact h1

/-- **VALUE and GRADIENT in pieces.** -/
theorem pairColumn_pieces (M : ArithModel) (col : Fin 2) {C T N1 N2 : ℕ} {n : Fin C → ℕ} (hn : ∀ c, 0 < n c)
    (smp : Fin T → Fin 16 → Fin N1 → Fin (∑ c, n c) → Fin N2 → Float64Val)
    (e A : Fin T → Fin 16 → Fin (∑ c, n c) → Float64Val) (rho : Fin T → Float64Val)
    (zs : Fin 16 → Fin N1 → Fin (∑ c, n c) → Fin N2 → Float64Val)
    (ez Az : Fin 16 → Fin (∑ c, n c) → Float64Val) (x q wt : Fin (∑ c, n c) → Float64Val) (s : Fin C → Float64Val)
    (h : ∀ c, s c ∈ cell_bounds.pairColumn M col (fun i k n1 m n2 => smp i k n1 (finSigmaFinEquiv ⟨c, m⟩) n2)
      (fun i k m => e i k (finSigmaFinEquiv ⟨c, m⟩)) (fun i k m => A i k (finSigmaFinEquiv ⟨c, m⟩)) rho
      (fun k n1 m n2 => zs k n1 (finSigmaFinEquiv ⟨c, m⟩) n2) (fun k m => ez k (finSigmaFinEquiv ⟨c, m⟩))
      (fun k m => Az k (finSigmaFinEquiv ⟨c, m⟩)) (fun m => x (finSigmaFinEquiv ⟨c, m⟩))
      (fun m => q (finSigmaFinEquiv ⟨c, m⟩)) (fun m => wt (finSigmaFinEquiv ⟨c, m⟩))) :
    (List.ofFn s).foldl (fun S y => M.add_rn S y) float64Zero ∈
      cell_bounds.pairColumn M col smp e A rho zs ez Az x q wt := by
  unfold cell_bounds.pairColumn at h ⊢
  simp only [Prog.mem_bind, Prog.mem_each, Prog.mem_pure] at h ⊢
  choose terr h1 aerr h2 t h3 r hr hs using h
  have at_node : ∀ nd : Fin (∑ c, n c),
      finSigmaFinEquiv ⟨(finSigmaFinEquiv.symm nd).1, (finSigmaFinEquiv.symm nd).2⟩ = nd := fun nd =>
    finSigmaFinEquiv.apply_symm_apply nd
  have back : ∀ (c : Fin C) (m : Fin (n c)),
      finSigmaFinEquiv.symm (finSigmaFinEquiv (⟨c, m⟩ : Σ c, Fin (n c))) = ⟨c, m⟩ := fun c m =>
    finSigmaFinEquiv.symm_apply_apply _
  set Te : Fin T → Fin (∑ c, n c) → Float64Val := fun i nd =>
    terr (finSigmaFinEquiv.symm nd).1 i (finSigmaFinEquiv.symm nd).2 with hTe
  set Ae : Fin (∑ c, n c) → Float64Val := fun nd =>
    aerr (finSigmaFinEquiv.symm nd).1 (finSigmaFinEquiv.symm nd).2 with hAe
  set Tt : Fin (∑ c, n c) → Float64Val := fun nd =>
    t (finSigmaFinEquiv.symm nd).1 (finSigmaFinEquiv.symm nd).2 with hTt
  have gTe : ∀ (c : Fin C) (i : Fin T) (m : Fin (n c)), Te i (finSigmaFinEquiv ⟨c, m⟩) = terr c i m :=
    fun c i m => congrArg (fun p : Σ c, Fin (n c) => terr p.1 i p.2) (back c m)
  have gAe : ∀ (c : Fin C) (m : Fin (n c)), Ae (finSigmaFinEquiv ⟨c, m⟩) = aerr c m :=
    fun c m => congrArg (fun p : Σ c, Fin (n c) => aerr p.1 p.2) (back c m)
  have gTt : ∀ (c : Fin C) (m : Fin (n c)), Tt (finSigmaFinEquiv ⟨c, m⟩) = t c m :=
    fun c m => congrArg (fun p : Σ c, Fin (n c) => t p.1 p.2) (back c m)
  refine ⟨Te, fun i nd => ?_, Ae, fun nd => ?_, Tt, fun nd => ?_,
    (List.ofFn r).foldl (fun S y => M.add_rn S y) float64Zero, ?_, ?_⟩
  · have h := h1 (finSigmaFinEquiv.symm nd).1 i (finSigmaFinEquiv.symm nd).2
    simpa only [at_node nd] using h
  · have h := h2 (finSigmaFinEquiv.symm nd).1 (finSigmaFinEquiv.symm nd).2
    simpa only [at_node nd] using h
  · have h := h3 (finSigmaFinEquiv.symm nd).1 (finSigmaFinEquiv.symm nd).2
    simpa only [at_node nd, hTe, hAe] using h
  · refine sum_pieces M hn Tt r fun c => ?_
    simp only [gTt]
    exact hr c
  · have e1 : s = r := funext fun c => by rw [hs c, add_rn_zero_left]
    rw [e1, add_rn_zero_left]

end cell_bounds

#print axioms adjoint.adjoint_defect.cell_bounds.remainderFrom_pieces
#print axioms adjoint.adjoint_defect.cell_bounds.analysed_pieces
#print axioms adjoint.adjoint_defect.cell_bounds.pairColumn_pieces

end adjoint.adjoint_defect
