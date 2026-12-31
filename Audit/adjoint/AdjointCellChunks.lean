import Audit.adjoint.AdjointCellRemainder
import Audit.adjoint.AdjointBoundsHardyProof
import Audit.adjoint.AdjointBoundsGrowth

/-!
# `adjoint/adjoint_defect.py`: the sums of `cell_bounds` over the chunks of nodes

`cell_bounds` cuts the nodes of a cell into consecutive pieces (`chunks`, lines 417-419) and adds what each piece gives
to `S`, which starts at 0. The sum in each piece is a sum in some order. So `S` is a sum of all terms of the cell in
some order: **a result of the program in pieces is a result of the program on all nodes at once**, and every statement
on the program on all nodes holds for the program in pieces. Here for `hardy` (the columns REMAINDER, SHARP), GROWTH and
ROUNDING. The nodes of piece `c` are `finSigmaFinEquiv ⟨c, m⟩`, `m < n c`.

The sums over the cells are those of `evaluate`; `dual_norm_bounds.contract` has them.
-/

open NSOrbit NSOrbit.KitFloat Common
open NSOrbit.OutsideFactsV2 (SumTree)
open NSOrbit.OutsideFactsV3 (IsSumTreeResult)

namespace adjoint.adjoint_defect

open adjoint.adjoint_defect.parts

namespace cell_bounds

/-- `S += t` with `S = 0`. -/
lemma add_rn_zero_left (M : ArithModel) (a : Float64Val) : M.add_rn float64Zero a = a := by
  rw [M.add_rn_eq]
  cases a with
  | finite x hx =>
    change roundRNVal M.rn M.rn_mem (0 + x) = _
    rw [zero_add]
    exact roundRNVal_eq_self M hx
  | posInf => rfl
  | negInf => rfl
  | nan => rfl

/-- The additions `S += t_c` in the order of the pieces, continued from a sum. -/
lemma fold_tree (M : ArithModel) (l : List SumTree) (T : SumTree) :
    ∃ T' : SumTree, T'.leafVals = T.leafVals ++ l.flatMap SumTree.leafVals ∧
      T'.evalRN M = (l.map fun t => t.evalRN M).foldl (fun s x => M.add_rn s x) (T.evalRN M) := by
  induction l generalizing T with
  | nil => exact ⟨T, by simp, rfl⟩
  | cons a l ih =>
    obtain ⟨T', h1, h2⟩ := ih (.add T a)
    refine ⟨T', ?_, ?_⟩
    · rw [h1]
      simp [SumTree.leafVals, List.append_assoc]
    · rw [h2]
      rfl

/-- **The pieces make one sum.** `t c` a sum of the numbers of piece `c`, not empty; then `S`, the sum of the `t c` from
0, is a sum of all the numbers. -/
theorem sum_pieces (M : ArithModel) {C : ℕ} {n : Fin C → ℕ} (hn : ∀ c, 0 < n c)
    (x : Fin (∑ c, n c) → Float64Val) (t : Fin C → Float64Val)
    (h : ∀ c, t c ∈ Assume.torch.sum M fun m => x (finSigmaFinEquiv ⟨c, m⟩)) :
    (List.ofFn t).foldl (fun s y => M.add_rn s y) float64Zero ∈ Assume.torch.sum M x := by
  have tree : ∀ c, ∃ T : SumTree, T.leafVals.Perm (List.ofFn fun m => x (finSigmaFinEquiv ⟨c, m⟩)) ∧
      t c = T.evalRN M := by
    intro c
    rcases h c with h | ⟨h, -⟩
    · exact h
    · exact absurd h (hn c).ne'
  choose T hT using tree
  rcases Nat.eq_zero_or_pos C with hC | hC
  · subst hC
    exact Or.inr ⟨by simp, by simp⟩
  obtain ⟨C', rfl⟩ : ∃ C', C = C' + 1 := ⟨C - 1, by omega⟩
  left
  obtain ⟨T', h1, h2⟩ := fold_tree M (List.ofFn fun c : Fin C' => T c.succ) (T 0)
  refine ⟨T', ?_, ?_⟩
  · have all : T'.leafVals = (List.ofFn fun c => (T c).leafVals).flatten := by
      rw [h1, List.ofFn_succ, List.flatten_cons, List.flatMap_def, List.map_ofFn]
      rfl
    have each : (List.ofFn fun c => (T c).leafVals).flatten.Perm
        (List.ofFn fun c => List.ofFn fun m => x (finSigmaFinEquiv ⟨c, m⟩)).flatten := by
      refine List.Perm.flatten_congr ?_
      rw [List.forall₂_iff_get]
      refine ⟨by simp, fun i h₁ h₂ => ?_⟩
      simp only [List.get_eq_getElem, List.getElem_ofFn]
      exact (hT _).1
    have whole : (List.ofFn fun c => List.ofFn fun m => x (finSigmaFinEquiv ⟨c, m⟩)).flatten.Perm
        (List.ofFn x) := by
      set L : List (Fin (∑ c, n c)) :=
        (List.finRange (C' + 1)).flatMap fun c => (List.finRange (n c)).map fun m => finSigmaFinEquiv ⟨c, m⟩ with hL
      have e1 : (List.ofFn fun c => List.ofFn fun m => x (finSigmaFinEquiv ⟨c, m⟩)).flatten = L.map x := by
        rw [hL, List.map_flatMap, List.flatMap_def, List.ofFn_eq_map]
        simp only [List.ofFn_eq_map, List.map_map, Function.comp_def]
      have nodup : L.Nodup := by
        refine List.nodup_flatMap.2 ⟨fun c _ => ?_, ?_⟩
        · refine (List.nodup_finRange _).map fun a b h => ?_
          exact eq_of_heq (Sigma.mk.inj (finSigmaFinEquiv.injective h)).2
        · refine (List.nodup_finRange _).imp fun {a b} ab => ?_
          intro i hi hj
          obtain ⟨m, -, rfl⟩ := List.mem_map.1 hi
          obtain ⟨m', -, h⟩ := List.mem_map.1 hj
          exact ab (Sigma.mk.inj (finSigmaFinEquiv.injective h)).1.symm
      have perm : L.Perm (List.finRange (∑ c, n c)) := by
        refine (List.perm_ext_iff_of_nodup nodup (List.nodup_finRange _)).2 fun i => ?_
        refine iff_of_true ?_ (List.mem_finRange _)
        refine List.mem_flatMap.2 ⟨(finSigmaFinEquiv.symm i).1, List.mem_finRange _, ?_⟩
        refine List.mem_map.2 ⟨(finSigmaFinEquiv.symm i).2, List.mem_finRange _, ?_⟩
        exact finSigmaFinEquiv.apply_symm_apply i
      rw [e1, List.ofFn_eq_map]
      exact perm.map x
    rw [all]
    exact each.trans whole
  · rw [h2, List.ofFn_succ, List.foldl_cons, add_rn_zero_left, (hT 0).2, List.map_ofFn]
    congr 1
    exact congrArg List.ofFn (funext fun c => (hT c.succ).2)

/-- **`hardy` in pieces** (lines 404-415 inside the loops of lines 508-546). -/
theorem hardy_pieces (M : ArithModel) {C K : ℕ} {n : Fin C → ℕ} (hn : ∀ c, 0 < n c)
    (x q : Fin (∑ c, n c) → Float64Val) (G : Fin 3 → Fin (∑ c, n c) → Fin K → ComplexF)
    (R : Fin 3 → Fin (∑ c, n c) → Fin K → Float64Val) (pot : Fin K → Bool)
    (P : Fin 3 → Fin (∑ c, n c) → Fin K → ComplexF) (Pr : Fin 3 → Fin (∑ c, n c) → Fin K → Float64Val)
    (hw : Fin 3 → Fin K → Float64Val) (weight : Fin (∑ c, n c) → Float64Val) (t : Fin C → Float64Val)
    (h : ∀ c, t c ∈ cell_bounds.hardy M (fun m => x (finSigmaFinEquiv ⟨c, m⟩))
      (fun m => q (finSigmaFinEquiv ⟨c, m⟩)) (fun i m k => G i (finSigmaFinEquiv ⟨c, m⟩) k)
      (fun i m k => R i (finSigmaFinEquiv ⟨c, m⟩) k) pot (fun i m k => P i (finSigmaFinEquiv ⟨c, m⟩) k)
      (fun i m k => Pr i (finSigmaFinEquiv ⟨c, m⟩) k) hw (fun m => weight (finSigmaFinEquiv ⟨c, m⟩))) :
    (List.ofFn t).foldl (fun s y => M.add_rn s y) float64Zero ∈
      cell_bounds.hardy M x q G R pot P Pr hw weight := by
  have run : ∀ c, ∃ (v : Fin (n c) → Fin K → Fin 3 → Float64Val) (w : Fin 3 → Fin (n c) → Float64Val),
      (∀ m k, v m k ∈ cell_bounds.hardy_key M (x (finSigmaFinEquiv ⟨c, m⟩)) (q (finSigmaFinEquiv ⟨c, m⟩))
        (fun i => G i (finSigmaFinEquiv ⟨c, m⟩) k) (fun i => R i (finSigmaFinEquiv ⟨c, m⟩) k) (pot k)
        (fun i => P i (finSigmaFinEquiv ⟨c, m⟩) k) (fun i => Pr i (finSigmaFinEquiv ⟨c, m⟩) k)
        (fun d => hw d k)) ∧
      (∀ d m, w d m ∈ Assume.torch.sum M fun k => v m k d) ∧
      t c ∈ Assume.torch.sum M fun m => M.mul_rn (M.add_rn (M.mul_rn (q (finSigmaFinEquiv ⟨c, m⟩))
        (M.add_rn (w 0 m) (w 1 m))) (w 2 m)) (weight (finSigmaFinEquiv ⟨c, m⟩)) := by
    intro c
    have hc := h c
    unfold cell_bounds.hardy at hc
    obtain ⟨v, hv, hc⟩ := Prog.mem_bind.1 hc
    obtain ⟨w, hw', hc⟩ := Prog.mem_bind.1 hc
    exact ⟨v, w, fun m k => Prog.mem_each.1 (Prog.mem_each.1 hv m) k,
      fun d m => Prog.mem_each.1 (Prog.mem_each.1 hw' d) m, hc⟩
  choose v w hv hw' ht using run
  unfold cell_bounds.hardy
  have at_node : ∀ i : Fin (∑ c, n c),
      finSigmaFinEquiv ⟨(finSigmaFinEquiv.symm i).1, (finSigmaFinEquiv.symm i).2⟩ = i := fun i =>
    finSigmaFinEquiv.apply_symm_apply i
  refine Prog.mem_bind.2 ⟨fun i => v (finSigmaFinEquiv.symm i).1 (finSigmaFinEquiv.symm i).2,
    Prog.mem_each.2 fun i => Prog.mem_each.2 fun k => ?_, Prog.mem_bind.2
    ⟨fun d i => w (finSigmaFinEquiv.symm i).1 d (finSigmaFinEquiv.symm i).2,
      Prog.mem_each.2 fun d => Prog.mem_each.2 fun i => hw' _ _ _, ?_⟩⟩
  · have h := hv (finSigmaFinEquiv.symm i).1 (finSigmaFinEquiv.symm i).2 k
    rwa [at_node i] at h
  · refine sum_pieces M hn _ t fun c => ?_
    have e : ∀ m : Fin (n c), (⟨(finSigmaFinEquiv.symm (finSigmaFinEquiv (⟨c, m⟩ : Σ c, Fin (n c)))).1,
        (finSigmaFinEquiv.symm (finSigmaFinEquiv (⟨c, m⟩ : Σ c, Fin (n c)))).2⟩ : Σ c, Fin (n c)) = ⟨c, m⟩ :=
      fun m => finSigmaFinEquiv.symm_apply_apply _
    have f : ∀ (m : Fin (n c)) (d : Fin 3),
        w (finSigmaFinEquiv.symm (finSigmaFinEquiv (⟨c, m⟩ : Σ c, Fin (n c)))).1 d
          (finSigmaFinEquiv.symm (finSigmaFinEquiv (⟨c, m⟩ : Σ c, Fin (n c)))).2 = w c d m :=
      fun m d => congrArg (fun p : Σ c, Fin (n c) => w p.1 d p.2) (e m)
    simp only [f]
    exact ht c

/-- **ROUNDING in pieces** (lines 517-537 of the loop). -/
theorem rounding_pieces (M : ArithModel) {C : ℕ} {n : Fin C → ℕ} (hn : ∀ c, 0 < n c)
    (A e : Fin 12 → Fin (∑ c, n c) → Float64Val) (Aw ew : Fin 15 → Fin (∑ c, n c) → Float64Val) (g : Float64Val)
    (wt : Fin (∑ c, n c) → Float64Val) (t : Fin C → Float64Val)
    (h : ∀ c, t c ∈ cell_bounds.rounding M (fun s m => A s (finSigmaFinEquiv ⟨c, m⟩))
      (fun s m => e s (finSigmaFinEquiv ⟨c, m⟩)) (fun s m => Aw s (finSigmaFinEquiv ⟨c, m⟩))
      (fun s m => ew s (finSigmaFinEquiv ⟨c, m⟩)) g (fun m => wt (finSigmaFinEquiv ⟨c, m⟩))) :
    (List.ofFn t).foldl (fun s y => M.add_rn s y) float64Zero ∈ cell_bounds.rounding M A e Aw ew g wt := by
  unfold cell_bounds.rounding at h ⊢
  simp only [Prog.mem_bind, Prog.mem_each, Prog.mem_pure] at h ⊢
  choose Av h1 Aa h2 ev h3 ea h4 Bv h5 Ba h6 dv h7 da h8 s hs ht using h
  have at_node : ∀ i : Fin (∑ c, n c),
      finSigmaFinEquiv ⟨(finSigmaFinEquiv.symm i).1, (finSigmaFinEquiv.symm i).2⟩ = i := fun i =>
    finSigmaFinEquiv.apply_symm_apply i
  have glue : ∀ (f : (c : Fin C) → Fin (n c) → Float64Val) (c : Fin C) (m : Fin (n c)),
      f (finSigmaFinEquiv.symm (finSigmaFinEquiv (⟨c, m⟩ : Σ c, Fin (n c)))).1
        (finSigmaFinEquiv.symm (finSigmaFinEquiv (⟨c, m⟩ : Σ c, Fin (n c)))).2 = f c m := fun f c m =>
    congrArg (fun p : Σ c, Fin (n c) => f p.1 p.2) (finSigmaFinEquiv.symm_apply_apply _)
  have part : ∀ (f : (c : Fin C) → Fin (n c) → Float64Val) (F : Fin (∑ c, n c) → Prog Float64Val),
      (∀ c m, f c m ∈ F (finSigmaFinEquiv ⟨c, m⟩)) →
      ∀ i, f (finSigmaFinEquiv.symm i).1 (finSigmaFinEquiv.symm i).2 ∈ F i := by
    intro f F hf i
    have h := hf (finSigmaFinEquiv.symm i).1 (finSigmaFinEquiv.symm i).2
    rwa [at_node i] at h
  have total := sum_pieces M hn (fun i =>
    let AN := M.add_rn (M.mul_rn (Av (finSigmaFinEquiv.symm i).1 (finSigmaFinEquiv.symm i).2)
        (Ba (finSigmaFinEquiv.symm i).1 (finSigmaFinEquiv.symm i).2))
      (M.mul_rn (Bv (finSigmaFinEquiv.symm i).1 (finSigmaFinEquiv.symm i).2)
        (Aa (finSigmaFinEquiv.symm i).1 (finSigmaFinEquiv.symm i).2))
    let H := M.add_rn (M.add_rn (M.add_rn (M.add_rn
      (M.mul_rn (Av (finSigmaFinEquiv.symm i).1 (finSigmaFinEquiv.symm i).2)
        (da (finSigmaFinEquiv.symm i).1 (finSigmaFinEquiv.symm i).2))
      (M.mul_rn (ev (finSigmaFinEquiv.symm i).1 (finSigmaFinEquiv.symm i).2)
        (Ba (finSigmaFinEquiv.symm i).1 (finSigmaFinEquiv.symm i).2)))
      (M.mul_rn (Bv (finSigmaFinEquiv.symm i).1 (finSigmaFinEquiv.symm i).2)
        (ea (finSigmaFinEquiv.symm i).1 (finSigmaFinEquiv.symm i).2)))
      (M.mul_rn (dv (finSigmaFinEquiv.symm i).1 (finSigmaFinEquiv.symm i).2)
        (Aa (finSigmaFinEquiv.symm i).1 (finSigmaFinEquiv.symm i).2))) (M.mul_rn g AN)
    M.mul_rn (M.mul_rn (lit M 12) (M.mul_rn H H)) (wt i)) s (fun c => by
      simp only [glue Av, glue Aa, glue ev, glue ea, glue Bv, glue Ba, glue dv, glue da]
      exact hs c)
  have et : t = s := funext fun c => (ht c).trans (add_rn_zero_left M _)
  refine ⟨_, part Av _ h1, _, part Aa _ h2, _, part ev _ h3, _, part ea _ h4, _, part Bv _ h5, _, part Ba _ h6,
    _, part dv _ h7, _, part da _ h8, _, total, ?_⟩
  rw [et, add_rn_zero_left]

/-- **GROWTH in pieces** (lines 498-502 and line 515 of the loop). -/
theorem growth_pieces (M : ArithModel) {C Ka K : ℕ} {n : Fin C → ℕ} (hn : ∀ c, 0 < n c) (col : Fin Ka → Fin K)
    (w : Fin Ka → ℤ) (x q : Fin (∑ c, n c) → Float64Val) (zm : Fin 3 → Fin (∑ c, n c) → Fin Ka → ComplexF)
    (zr : Fin 3 → Fin (∑ c, n c) → Fin Ka → Float64Val) (hw : Fin 3 → Fin K → Float64Val)
    (weight : Fin (∑ c, n c) → Float64Val) (t : Fin C → Float64Val)
    (h : ∀ c, t c ∈ cell_bounds.growth M col w (fun m => x (finSigmaFinEquiv ⟨c, m⟩))
      (fun m => q (finSigmaFinEquiv ⟨c, m⟩)) (fun i m k => zm i (finSigmaFinEquiv ⟨c, m⟩) k)
      (fun i m k => zr i (finSigmaFinEquiv ⟨c, m⟩) k) hw (fun m => weight (finSigmaFinEquiv ⟨c, m⟩))) :
    (List.ofFn t).foldl (fun s y => M.add_rn s y) float64Zero ∈ cell_bounds.growth M col w x q zm zr hw weight := by
  have run : ∀ c, ∃ (mo : Fin 3 → Fin (n c) → Fin Ka → Float64Val) (s : Float64Val),
      (∀ i m k, mo i m k ∈ torch_modulus (zm i (finSigmaFinEquiv ⟨c, m⟩) k)) ∧
      s ∈ cell_bounds.hardy M (fun m => x (finSigmaFinEquiv ⟨c, m⟩)) (fun m => q (finSigmaFinEquiv ⟨c, m⟩))
        (fun i m => Function.extend col (fun k => cell_bounds.rmul M (lit M (w k : ℝ))
          (zm i (finSigmaFinEquiv ⟨c, m⟩) k)) fun _ => (float64Zero, float64Zero))
        (fun i m => Function.extend col (fun k => M.mul_rn (M.add_rn (zr i (finSigmaFinEquiv ⟨c, m⟩) k)
          (M.mul_rn (lit M (2 * u)) (mo i m k))) (lit M (|w k| : ℤ))) fun _ => float64Zero)
        (fun _ => false) (fun _ _ _ => (float64Zero, float64Zero)) (fun _ _ _ => float64Zero) hw
        (fun m => weight (finSigmaFinEquiv ⟨c, m⟩)) ∧ t c = M.add_rn float64Zero s := by
    intro c
    have hc := h c
    unfold cell_bounds.growth at hc
    obtain ⟨mo, hmo, hc⟩ := Prog.mem_bind.1 hc
    obtain ⟨s, hs, hc⟩ := Prog.mem_bind.1 hc
    exact ⟨mo, s, fun i m k => Prog.mem_each.1 (Prog.mem_each.1 (Prog.mem_each.1 hmo i) m) k, hs,
      Prog.mem_pure.1 hc⟩
  choose mo s hmo hs ht using run
  have at_node : ∀ i : Fin (∑ c, n c),
      finSigmaFinEquiv ⟨(finSigmaFinEquiv.symm i).1, (finSigmaFinEquiv.symm i).2⟩ = i := fun i =>
    finSigmaFinEquiv.apply_symm_apply i
  unfold cell_bounds.growth
  refine Prog.mem_bind.2 ⟨fun i j => mo (finSigmaFinEquiv.symm j).1 i (finSigmaFinEquiv.symm j).2,
    Prog.mem_each.2 fun i => Prog.mem_each.2 fun j => Prog.mem_each.2 fun k => ?_, Prog.mem_bind.2
    ⟨(List.ofFn s).foldl (fun s y => M.add_rn s y) float64Zero, ?_, ?_⟩⟩
  · have h := hmo (finSigmaFinEquiv.symm j).1 i (finSigmaFinEquiv.symm j).2 k
    rwa [at_node j] at h
  · refine hardy_pieces M hn _ _ _ _ _ _ _ _ _ s fun c => ?_
    have glue : ∀ (i : Fin 3) (m : Fin (n c)),
        mo (finSigmaFinEquiv.symm (finSigmaFinEquiv (⟨c, m⟩ : Σ c, Fin (n c)))).1 i
          (finSigmaFinEquiv.symm (finSigmaFinEquiv (⟨c, m⟩ : Σ c, Fin (n c)))).2 = mo c i m := fun i m =>
      congrArg (fun p : Σ c, Fin (n c) => mo p.1 i p.2) (finSigmaFinEquiv.symm_apply_apply _)
    simp only [glue]
    exact hs c
  · have et : t = s := funext fun c => (ht c).trans (add_rn_zero_left M _)
    rw [et, add_rn_zero_left]
    rfl

#print axioms adjoint.adjoint_defect.cell_bounds.sum_pieces
#print axioms adjoint.adjoint_defect.cell_bounds.hardy_pieces
#print axioms adjoint.adjoint_defect.cell_bounds.rounding_pieces
#print axioms adjoint.adjoint_defect.cell_bounds.growth_pieces

end cell_bounds

end adjoint.adjoint_defect
