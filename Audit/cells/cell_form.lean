import Audit.cells.CellFormFrame
import Audit.cells.CellFormOwn
import Audit.cells.CellFormRows
import Audit.cells.CellFormPotentials

/-!
# `cells/cell_form.py`: the matrix of a cell

Page: `cell_form.md`. Here are the definitions of the 18 functions of the page that have Lean, under the names of the
program, and their contracts `<name>.contract`. Beside this file:

* `CellFormFrame.lean`: the frame (read it first: unknowns, state, value, `Adds`, `CellCalls`) and shared helpers;
* `CellFormOwn.lean`, `CellFormRows.lean`, `CellFormPotentials.lean`: helpers and long proofs that use no function of
  this file;
* `CellFormInto.lean`: the steps that call `add_into`;
* `CellFormRounds.lean` (imports this file): the rounds of `_own_and_cross_potentials` chained.

Lean reads a file only after its imports, so what uses a function that is defined here (steps with their lemmas, and
the proofs of the contracts) stands here too.

Every definition and contract is stated for every `CellCalls` (head of `CellFormFrame.lean`): the products and sums of
`arith/` and, for the rows of other blocks, `closing_factor_lazy` and `ports_times` of `cells/band_closing.py`.
`CellCalls.backend` is the instance with the definitions of `arith/backends.lean` and `BandTerms.lean`; it assumes
`BackendFits`. The `exists_result` theorems also assume `CellCalls.Total` (each call has a run without report), proved
for `CellCalls.anyResult` only. No stand-in is left.
-/

open NSOrbit NSOrbit.KitFloat Common Cells arith.backends
open scoped Matrix

namespace cells.cell_form

/- The calls into `arith/` and `band_closing.py`: see the head of `CellFormFrame.lean`. -/
variable [CellCalls]

/-! ## `add_pair`, `leak`, `subtract_square`, `_substitution`, `_curl_pairing` -/

section Writers

open NSOrbit NSOrbit.KitFloat Common Cells arith.backends

open scoped Matrix

variable {n J m p q : ℕ} {d : Fin J → ℕ} {k k₁ k₂ : Kind}

section add_pair

variable (P : Places n J) (i j : Fin J)

/-! ## `_CellFormPart2.add_pair` (lines 177-197) -/

/-- `_CellFormPart2.add_pair`. `LEAN_SCOPE.md` asks for lines 195-197 (`add_pair.block`). Lines 187-194 are here as well,
since the signs of the placed blocks stand there. `yy` says whether the returned matrix is asked for; it is asked only
where `y_i` and `y_j` have the same length. The returned triple: the state, the matrix, the mark of the fault word. -/
noncomputable def _CellFormPart2.add_pair (M : ArithModel) (S : BallForm n J d)
    (B : BallMat .complex (d i + P.z i) (d j + P.z j)) (f : ℚ) (yy : Bool) (same : yy = true → d i = d j) :
    Prog (BallForm n J d × Option (BallMat .complex (d i) (d j)) × Bool) := do
  let s1 ← symStep S (P.x i) (P.x j) (pick B (Fin.natAdd (d i)) (Fin.natAdd (d j))) f
  let s2 ← fyStep s1.1 i (P.x j) (pick B (Fin.castAdd (P.z i)) (Fin.natAdd (d j))) f
  let s3 ← fyStep s2.1 j (P.x i) (BallBackend.adjoint (pick B (Fin.natAdd (d i)) (Fin.castAdd (P.z j)))) f
  let K ← _CellFormPart2.add_pair.asked M (pick B (Fin.castAdd (P.z i)) (Fin.castAdd (P.z j))) f yy same
  pure ({ s3.1 with touched := addList (addList s3.1.touched i (P.xs j)) j (P.xs i) }, K, s1.2 || s2.2 || s3.2)

/-- **`add_pair`**, without a report, for every exact `Y` in `B`:
1. the balls then enclose `E + pairTerm`: the value grows by `2 f Re T_i* Y T_j - 2 f Re y_i* Y_yy y_j`; `F` and `H`
   stay Hermitian (`Adds.grows`); the part between `y_i` and `y_j` is left out;
2. if the matrix is asked for, it encloses `f (Y_yy + Y_yy*)`; if not, nothing is returned;
3. `t_i` gets the group of `(ξ_j, x_j)`, `t_j` that of `(ξ_i, x_i)`, and `Clean` is kept.
Assumes the places of `(ξ, x)` of each of the two modes to be different (`_offsets`). Calls of `CellCalls` used:
`accumulate` and `scale`. -/
theorem _CellFormPart2.add_pair.contract (M : ArithModel) (S : BallForm n J d)
    (B : BallMat .complex (d i + P.z i) (d j + P.z j)) (f : ℚ) (yy : Bool) (same : yy = true → d i = d j)
    (hi : Function.Injective (P.x i)) (hj : Function.Injective (P.x j))
    {out : BallForm n J d × Option (BallMat .complex (d i) (d j)) × Bool}
    (h : out ∈ _CellFormPart2.add_pair P i j M S B f yy same) (fault : out.2.2 = false)
    {Y : Matrix (Fin (d i + P.z i)) (Fin (d j + P.z j)) ℂ} (hB : EnclosesMat B Y) :
    Adds S out.1 (pairTerm P i j f Y) ∧ Herm (pairTerm P i j f Y) ∧
    (∀ v y, (pairTerm P i j f Y).value v y = 2 * f * (star (modeVec P v y i) ⬝ᵥ (Y *ᵥ modeVec P v y j)).re -
      2 * f * (star (y i) ⬝ᵥ (Y.submatrix (Fin.castAdd (P.z i)) (Fin.castAdd (P.z j)) *ᵥ y j)).re) ∧
    (∀ e : yy = true, ∃ K, out.2.1 = some K ∧
      EnclosesMat K (blockTerm f (same e) (Y.submatrix (Fin.castAdd (P.z i)) (Fin.castAdd (P.z j))))) ∧
    (yy = false → out.2.1 = none) ∧
    out.1.touched = addList (addList S.touched i (P.xs j)) j (P.xs i) ∧
    ∀ always, S.Clean always → out.1.Clean always := by
  simp only [_CellFormPart2.add_pair, Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨s1, h1, s2, h2, s3, h3, K, hK, rfl⟩ := h
  simp only [Bool.or_eq_false_iff] at fault
  obtain ⟨⟨f1, f2⟩, f3⟩ := fault
  obtain ⟨a1, y1, -, t1⟩ := symStep_spec hi hj h1 f1
  obtain ⟨a2, -, -, t2, c2⟩ := fyStep_spec hj h2 f2
  obtain ⟨a3, -, -, t3, c3⟩ := fyStep_spec hi h3 f3
  have touched : s3.1.touched = S.touched := by rw [t3, t2, t1]
  refine ⟨?_, herm_pairTerm _ _ _ _ _, value_pairTerm _ _ _ _ _, ?_, ?_, ?_, ?_⟩
  · have A := ((a1 _ (pick_encloses hB _ _)).trans (a2 _ (pick_encloses hB _ _))).trans
      (a3 _ ((BallBackend.adjoint.contract _).1 _ (pick_encloses hB _ _)))
    exact fun E hE => A E hE
  · intro e
    rw [_CellFormPart2.add_pair.asked, dif_pos e] at hK
    obtain ⟨K', hK', e'⟩ := Prog.mem_bind.1 hK
    exact ⟨K', Prog.mem_pure.1 e', add_pair_block hK' (pick_encloses hB _ _)⟩
  · intro e
    rw [_CellFormPart2.add_pair.asked, dif_neg (by rw [e]; decide)] at hK
    exact Prog.mem_pure.1 hK
  · change addList (addList s3.1.touched i (P.xs j)) j (P.xs i) = _
    rw [touched]
  · intro always hc
    refine clean_of hc (fun l => ?_) (fun l c hcl _ r => ?_)
    · change S.touched l ⊆ addList (addList s3.1.touched i (P.xs j)) j (P.xs i) l
      rw [touched]
      exact (subset_addList _ _ _ _).trans (subset_addList _ _ _ _)
    · change c ∉ addList (addList s3.1.touched i (P.xs j)) j (P.xs i) l at hcl
      change s3.1.Fy l r c = S.Fy l r c
      rw [c3 l c ?_ r, c2 l c ?_ r, y1]
      · rintro rfl ⟨x, rfl⟩
        exact hcl (subset_addList _ _ _ _ (mem_addList_self _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))))
      · rintro rfl ⟨x, rfl⟩
        exact hcl (mem_addList_self _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)))

/-- There is a result without a report. -/
theorem _CellFormPart2.add_pair.exists_result [CellCalls.Total] (M : ArithModel) (S : BallForm n J d)
    (B : BallMat .complex (d i + P.z i) (d j + P.z j)) (f : ℚ) (yy : Bool) (same : yy = true → d i = d j) :
    ∃ out, out ∈ _CellFormPart2.add_pair P i j M S B f yy same ∧ out.2.2 = false := by
  obtain ⟨s1, h1⟩ := symStep.exists_result S (P.x i) (P.x j) (pick B (Fin.natAdd (d i)) (Fin.natAdd (d j))) f
  obtain ⟨s2, h2⟩ := fyStep.exists_result s1 i (P.x j) (pick B (Fin.castAdd (P.z i)) (Fin.natAdd (d j))) f
  obtain ⟨s3, h3⟩ := fyStep.exists_result s2 j (P.x i)
    (BallBackend.adjoint (pick B (Fin.natAdd (d i)) (Fin.castAdd (P.z j)))) f
  have hK : ∃ K, K ∈ _CellFormPart2.add_pair.asked M
      (pick B (Fin.castAdd (P.z i)) (Fin.castAdd (P.z j))) f yy same := by
    unfold _CellFormPart2.add_pair.asked _CellFormPart2.add_pair.block
    split_ifs
    · exact Prog.exists_bind (Prog.exists_bind (calls.scale.exists_result _ _) fun _ _ =>
        Prog.exists_bind (calls.scale.exists_result _ _) fun _ _ => Prog.exists_pure _) fun _ _ => Prog.exists_pure _
    · exact Prog.exists_pure _
  obtain ⟨K, hK⟩ := hK
  exact ⟨_, ⟨_, h1, _, h2, _, h3, K, hK, rfl⟩, rfl⟩

/-- The hypotheses of `add_pair.contract` can hold together, for every exact `Y`. -/
example  [CellCalls.Total](M : ArithModel) (S : BallForm n J d) (hP : P.Good)
    (Y : Matrix (Fin (d i + P.z i)) (Fin (d i + P.z i)) ℂ) :
    ∃ B out, Function.Injective (P.x i) ∧ EnclosesMat B Y ∧
      out ∈ _CellFormPart2.add_pair P i i M S B (1 / 2) true (fun _ => rfl) ∧ out.2.2 = false := by
  obtain ⟨out, h, fault⟩ := _CellFormPart2.add_pair.exists_result P i i M S
    (fun _ _ => .unknown .complex) (1 / 2) true (fun _ => rfl)
  exact ⟨_, out, hP.x_injective i, fun _ _ => BallOf.unknown_encloses .complex (fun h => by cases h), h, fault⟩

end add_pair

/-! ## `_CellFormPart4.leak` (lines 985-998) -/

/-- `_CellFormPart4.leak`. `X` has one column for each row unknown of the seers, in their order. `stored` is the Gram
matrix from the store, if there is one; else it is formed. -/
noncomputable def _CellFormPart4.leak (P : Places n J) (S : BallForm n J d) (seers : Fin m → Fin J) {R : ℕ}
    (X : BallMat .complex R (∑ a, P.r (seers a)))
    (stored : Option (BallMat .complex (∑ a, P.r (seers a)) (∑ a, P.r (seers a)))) (f : ℚ) :
    Prog (BallForm n J d × Bool) := do
  let G ← _CellFormPart4.leak.gram X stored
  let F ← calls.accumulate S.F (joined fun a => P.u (seers a)) (joined fun a => P.u (seers a)) G.1 (-f)
  pure ({ S with F := F.1 }, G.2 || F.2)

/-- **`leak`**, without a report, for every exact `Y` in `X`: the balls then enclose `E + gramTerm`, so the value grows
by exactly `-f |Y u|²`, `u` the row unknowns of the seers. Only `F` changes. `f` may have any sign here.
Assumes: the rows of the seers are different places (distinct own modes; `_offsets`); a matrix out of the store
encloses `Y* Y` (the key determines `X* X`: page, section `CellForm.memoized`, the key argument). Calls of `CellCalls`
used: `hm` and `accumulate`. -/
theorem _CellFormPart4.leak.contract (P : Places n J) (S : BallForm n J d) (seers : Fin m → Fin J) {R : ℕ}
    (X : BallMat .complex R (∑ a, P.r (seers a)))
    (stored : Option (BallMat .complex (∑ a, P.r (seers a)) (∑ a, P.r (seers a)))) (f : ℚ)
    (different : Function.Injective (joined fun a => P.u (seers a)))
    {out : BallForm n J d × Bool} (h : out ∈ _CellFormPart4.leak P S seers X stored f) (fault : out.2 = false)
    {Y : Matrix (Fin R) (Fin (∑ a, P.r (seers a))) ℂ} (hX : EnclosesMat X Y)
    (hstored : ∀ G, stored = some G → EnclosesMat G (Yᴴ * Y)) :
    Adds S out.1 (gramTerm (joined fun a => P.u (seers a)) f Y) ∧
    Herm (gramTerm (joined fun a => P.u (seers a)) f Y : Form n J d) ∧
    (∀ v (y : ∀ j, Fin (d j) → ℂ), (gramTerm (joined fun a => P.u (seers a)) f Y : Form n J d).value v y =
      -(f : ℝ) * sq (Y *ᵥ (v ∘ joined fun a => P.u (seers a)))) ∧
    out.1.Fy = S.Fy ∧ out.1.H = S.H ∧ out.1.touched = S.touched ∧ ∀ always, S.Clean always → out.1.Clean always := by
  simp only [_CellFormPart4.leak, Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨⟨G, g⟩, hG, ⟨F, f'⟩, hF, rfl⟩ := h
  simp only [Bool.or_eq_false_iff] at fault
  have gram : EnclosesMat G (Yᴴ * Y) := by
    cases e : stored with
    | some G₀ =>
      rw [e, _CellFormPart4.leak.gram, Prog.mem_pure] at hG
      obtain ⟨rfl, -⟩ := Prod.mk.inj hG
      exact hstored _ e
    | none =>
      rw [e, _CellFormPart4.leak.gram] at hG
      exact CellCalls.hm_ok _ _ _ hG fault.1 Y Y hX hX
  refine ⟨fun E hE => ?_, herm_gramTerm _ _ _, value_gramTerm _ _ _, rfl, rfl, rfl, fun always hc => hc⟩
  have e := (hF fault.2 different different).2 E.F _ hE.1 gram
  exact ⟨e, fun j => by simpa [gramTerm, Form.onlyF] using hE.2.1 j,
    fun j => by simpa [gramTerm, Form.onlyF] using hE.2.2 j⟩

/-- There is a result without a report. -/
theorem _CellFormPart4.leak.exists_result [CellCalls.Total] (P : Places n J) (S : BallForm n J d) (seers : Fin m → Fin J) {R : ℕ}
    (X : BallMat .complex R (∑ a, P.r (seers a)))
    (stored : Option (BallMat .complex (∑ a, P.r (seers a)) (∑ a, P.r (seers a)))) (f : ℚ) :
    ∃ out, out ∈ _CellFormPart4.leak P S seers X stored f ∧ out.2 = false := by
  have hG : ∃ G, (G, false) ∈ _CellFormPart4.leak.gram X stored := by
    cases stored with
    | some G => exact ⟨G, rfl⟩
    | none => exact calls.hm.exists_result X X
  obtain ⟨G, hG⟩ := hG
  obtain ⟨F, hF⟩ := calls.accumulate.exists_result S.F (joined fun a => P.u (seers a))
    (joined fun a => P.u (seers a)) G (-f)
  exact ⟨_, ⟨_, hG, _, hF, rfl⟩, rfl⟩

/-- The hypotheses of `leak.contract` can hold together: distinct seers, nothing in the store. -/
example  [CellCalls.Total](P : Places n J) (hP : P.Good) (S : BallForm n J d) (seers : Fin m → Fin J) (hs : Function.Injective seers)
    {R : ℕ} (Y : Matrix (Fin R) (Fin (∑ a, P.r (seers a))) ℂ) (f : ℚ) :
    ∃ X out, Function.Injective (joined fun a => P.u (seers a)) ∧ EnclosesMat X Y ∧
      out ∈ _CellFormPart4.leak P S seers X none f ∧ out.2 = false := by
  obtain ⟨out, h, fault⟩ := _CellFormPart4.leak.exists_result P S seers (R := R)
    (fun _ _ => .unknown .complex) none f
  exact ⟨_, out, hP.joined_u_injective hs, fun _ _ => BallOf.unknown_encloses .complex (fun h => by cases h), h, fault⟩

section subtract_square

variable (P : Places n J) {R c : ℕ} (js : Fin m → Fin J)

/-! ## `_CellFormPart2.subtract_square` (lines 216-255) -/

/-- `_CellFormPart2.subtract_square`. `js` is the list `J` of the page, `Y a` the matrix of the mode `js a`, `rest` the
matrices of `rest` side by side, with the places `cols`. The norms of lines 240-243 only choose the shares; so here they
are any numbers of the form of line 244, and the test of line 245 is made. -/
noncomputable def _CellFormPart2.subtract_square (M : ArithModel) (S : BallForm n J d)
    (Y : ∀ a, BallMat .complex R (d (js a) + P.z (js a))) (rest : BallMat .complex R c) (cols : Fin c → Fin n)
    (f : ℚ) (touched_by : Finset (Fin n)) (skip_y : Bool) : Prog (BallForm n J d × Bool) := do
  let vars := squareVars P js cols
  let C := squareC P js Y rest
  let N := (∑ a, P.z (js a)) + c
  let F ← squareLoop S.F vars C f ((N + squareStep N - 1) / squareStep N)
  if skip_y then pure ({ S with F := F.1 }, F.2) else do
    let s ← Prog.any (α := Fin m → ℚ) fun s => ∀ a, ∃ w : ℕ, s a = w / 2 ^ 30 + 1 / 2 ^ 40
    Prog.require (∑ a, s a ≤ 1)
    let YC ← calls.hm (squareYa P js Y) C
    let YY ← calls.hm (squareYa P js Y) (squareYa P js Y)
    (List.finRange m).foldlM (fun acc a => do
      let r ← squareRow M acc.1 (js a) vars (pick YC.1 (fun y => finSigmaFinEquiv ⟨a, y⟩) id)
        (pick YY.1 (fun y => finSigmaFinEquiv ⟨a, y⟩) (fun y => finSigmaFinEquiv ⟨a, y⟩)) f (s a)
        (touched_by ∪ Finset.univ.biUnion fun a => P.xs (js a))
      pure (r.1, acc.2 || r.2)) ({ S with F := F.1 }, F.2 || YC.2 || YY.2)

/-- **`subtract_square`**, without a report, for every exact `Y j` and `rest` in the balls. Assumes the places of
`(ξ_j, x_j)`, `j ∈ J`, and the columns of `rest` to be different (the test of lines 1168-1169 of `arith/balls.py`).
The balls then enclose `E + Δ`, `Δ` Hermitian, and:
* `skip_y` set: the value grows by exactly `-f |Z(v, 0)|²`, `Z` without the parts on `y`; only `F` changes;
* `skip_y` not set: with shares `s_j > 0`, `Σ s_j ≤ 1`, `Δ` is `squareTerm`; if `f ≥ 0` the value grows by at most
  `-f |Z|²`; each `t_j`, `j ∈ J`, gets the groups of all `(ξ_k, x_k)`, `k ∈ J`, and `touched_by`;
* `Clean` is kept, if each column of `rest` is named in `touched_by` or is always read (only needed without `skip_y`).
Calls of `CellCalls` used: `hm`, `accumulate` and `scale`. -/
theorem _CellFormPart2.subtract_square.contract (M : ArithModel) (S : BallForm n J d)
    (Y : ∀ a, BallMat .complex R (d (js a) + P.z (js a))) (rest : BallMat .complex R c) (cols : Fin c → Fin n)
    (f : ℚ) (touched_by : Finset (Fin n)) (skip_y : Bool)
    (different : Function.Injective (squareVars P js cols))
    {out : BallForm n J d × Bool}
    (h : out ∈ _CellFormPart2.subtract_square P js M S Y rest cols f touched_by skip_y) (fault : out.2 = false)
    {Yx : ∀ a, Matrix (Fin R) (Fin (d (js a) + P.z (js a))) ℂ} {Rx : Matrix (Fin R) (Fin c) ℂ}
    (hY : ∀ a, EnclosesMat (Y a) (Yx a)) (hR : EnclosesMat rest Rx) :
    ∃ Δ : Form n J d, Adds S out.1 Δ ∧ Herm Δ ∧
      (skip_y = true → (∀ v y, Δ.value v y = -(f : ℝ) * sq (squareZ P js Yx Rx cols v (fun _ => 0))) ∧
        out.1.Fy = S.Fy ∧ out.1.H = S.H ∧ out.1.touched = S.touched) ∧
      (skip_y = false →
        (∃ s : Fin m → ℚ, (∀ a, 0 < s a) ∧ ∑ a, s a ≤ 1 ∧ Δ = squareTerm P js Yx Rx cols f s) ∧
        (0 ≤ f → ∀ v y, Δ.value v y ≤ -(f : ℝ) * sq (squareZ P js Yx Rx cols v y)) ∧
        ∀ j, out.1.touched j = if j ∈ Set.range js
          then S.touched j ∪ (touched_by ∪ Finset.univ.biUnion fun a => P.xs (js a)) else S.touched j) ∧
      ∀ always, (skip_y = false → ∀ i, cols i ∈ touched_by ∨ cols i ∈ always) → S.Clean always →
        out.1.Clean always := by
  simp only [_CellFormPart2.subtract_square, Prog.mem_bind] at h
  obtain ⟨F, hF, h⟩ := h
  have hC : EnclosesMat (squareC P js Y rest) (squareCx P js Yx Rx) :=
    hcat_encloses (fun r k => hY _ r _) hR
  -- the part in `F`
  have gram : F.2 = false → Adds S { S with F := F.1 } (gramTerm (squareVars P js cols) f (squareCx P js Yx Rx)) := by
    intro f0 E hE
    have e := squareLoop_spec different hC hE.1 _ F hF f0
    have full : (Matrix.of fun (i j : Fin ((∑ a, P.z (js a)) + c)) =>
        if j.1 < (((∑ a, P.z (js a)) + c + squareStep ((∑ a, P.z (js a)) + c) - 1) /
          squareStep ((∑ a, P.z (js a)) + c)) * squareStep ((∑ a, P.z (js a)) + c)
        then ((squareCx P js Yx Rx)ᴴ * squareCx P js Yx Rx) i j else 0) =
        (squareCx P js Yx Rx)ᴴ * squareCx P js Yx Rx := by
      ext i j
      rw [Matrix.of_apply, if_pos]
      refine lt_of_lt_of_le j.2 ?_
      generalize (∑ a, P.z (js a)) + c = N
      unfold squareStep
      split_ifs <;> omega
    rw [full] at e
    exact ⟨e, fun j => by simpa [gramTerm, Form.onlyF] using hE.2.1 j,
      fun j => by simpa [gramTerm, Form.onlyF] using hE.2.2 j⟩
  cases skip_y with
  | true =>
    rw [if_pos rfl, Prog.mem_pure] at h
    subst h
    refine ⟨_, gram fault, herm_gramTerm _ _ _, fun _ => ⟨fun v y => ?_, rfl, rfl, rfl⟩,
      fun c => absurd c (by decide), fun always _ hc => hc⟩
    rw [value_gramTerm, squareZ_split]
    simp
  | false =>
    rw [if_neg (by decide)] at h
    simp only [Prog.mem_bind, Prog.mem_any, Prog.mem_require] at h
    obtain ⟨s, hs, _, test, YC, hYC, YY, hYY, h⟩ := h
    have pos : ∀ a, 0 < s a := fun a => by
      obtain ⟨w, hw⟩ := hs a
      rw [hw]; positivity
    have hYa : EnclosesMat (squareYa P js Y) (Matrix.of fun r => joined fun a b => Yx a r (Fin.castAdd _ b)) :=
      fun r k => hY _ r _
    -- the flags of the start of the loop are read off the end
    have flags : (F.2 || YC.2 || YY.2) = false := by
      have mono : ∀ (l : List (Fin m)) (start o : BallForm n J d × Bool), o ∈ l.foldlM (fun acc a => do
          let r ← squareRow M acc.1 (js a) (squareVars P js cols)
            (pick YC.1 (fun y => finSigmaFinEquiv ⟨a, y⟩) id)
            (pick YY.1 (fun y => finSigmaFinEquiv ⟨a, y⟩) (fun y => finSigmaFinEquiv ⟨a, y⟩)) f (s a)
            (touched_by ∪ Finset.univ.biUnion fun a => P.xs (js a))
          pure (r.1, acc.2 || r.2)) start → o.2 = false → start.2 = false := by
        intro l
        induction l with
        | nil =>
          intro start o ho fo
          rw [List.foldlM_nil, Prog.mem_pure] at ho
          rw [← ho]; exact fo
        | cons a l ih =>
          intro start o ho fo
          rw [List.foldlM_cons] at ho
          obtain ⟨mid, hmid, rest⟩ := Prog.mem_bind.1 ho
          obtain ⟨r, _, e⟩ := Prog.mem_bind.1 hmid
          rw [Prog.mem_pure] at e
          have := ih _ _ rest fo
          rw [e] at this
          exact (Bool.or_eq_false_iff.1 this).1
      exact mono _ _ _ h fault
    simp only [Bool.or_eq_false_iff] at flags
    obtain ⟨⟨f0, f1⟩, f2⟩ := flags
    have yc : ∀ a, EnclosesMat (pick YC.1 (fun y => finSigmaFinEquiv ⟨a, y⟩) id)
        ((squareYy P js Yx a)ᴴ * squareCx P js Yx Rx) := by
      intro a
      have e := pick_encloses (hYC f1 _ _ hYa hC) (fun y => finSigmaFinEquiv ⟨a, y⟩) id
      intro i j
      have := e i j
      simpa only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        joined_apply, squareYy, id] using this
    have yy : ∀ a, EnclosesMat (pick YY.1 (fun y => finSigmaFinEquiv ⟨a, y⟩) (fun y => finSigmaFinEquiv ⟨a, y⟩))
        ((squareYy P js Yx a)ᴴ * squareYy P js Yx a) := by
      intro a
      have e := pick_encloses (hYY f2 _ _ hYa hYa) (fun y => finSigmaFinEquiv ⟨a, y⟩) (fun y => finSigmaFinEquiv ⟨a, y⟩)
      intro i j
      have := e i j
      simpa only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        joined_apply, squareYy, id] using this
    obtain ⟨-, adds, -, t, same⟩ := squareRows_spec js different _ _ f s _ _ _ yc yy _ _ _ h fault
    rw [← Fin.sum_univ_def] at adds
    have mem : ∀ j, j ∈ (List.finRange m).map js ↔ j ∈ Set.range js := fun j => by
      simp [List.mem_map, List.mem_finRange]
    have touched : ∀ j, out.1.touched j = if j ∈ Set.range js
        then S.touched j ∪ (touched_by ∪ Finset.univ.biUnion fun a => P.xs (js a)) else S.touched j := fun j => by
      rw [t j]; exact if_congr (mem j) rfl rfl
    refine ⟨squareTerm P js Yx Rx cols f s, (gram f0).trans adds, herm_squareTerm _ _ _ _ _ _ _,
      fun c => absurd c (by decide), fun _ => ⟨⟨s, pos, test, rfl⟩, fun hf v y => ?_, touched⟩,
      fun always hcols hc => ?_⟩
    · rw [value_squareTerm]
      have key := sq_sum_le_shares (fun a => squareYy P js Yx a *ᵥ y (js a)) (fun a => (s a : ℝ))
        (fun a => by exact_mod_cast pos a) (by exact_mod_cast test)
      have f0 : (0 : ℝ) ≤ f := by exact_mod_cast hf
      refine mul_le_mul_of_nonpos_left ?_ (neg_nonpos.2 f0)
      linarith
    · refine clean_of hc (fun j => ?_) (fun j x hx ha r => ?_)
      · rw [touched j]
        split_ifs
        · exact Finset.subset_union_left
        · exact subset_rfl
      · refine same j x (fun hj hr => ?_) r
        have new : x ∈ touched_by ∪ Finset.univ.biUnion fun a => P.xs (js a) := by
          obtain ⟨k, rfl⟩ := hr
          revert ha
          unfold squareVars
          refine Fin.addCases (fun k _ => ?_) (fun k ha => ?_) k
          · rw [Fin.append_left]
            exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ (finSigmaFinEquiv.symm k).1,
              Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
          · rw [Fin.append_right] at ha ⊢
            exact Finset.mem_union_left _ ((hcols rfl k).resolve_right ha)
        refine hx ?_
        rw [touched j, if_pos ((mem j).1 hj)]
        exact Finset.mem_union_right _ new

/-- There is a result without a report (the shares exist for at most `2^40` modes, far more than memory holds). -/
theorem _CellFormPart2.subtract_square.exists_result [CellCalls.Total] (M : ArithModel) (S : BallForm n J d)
    (Y : ∀ a, BallMat .complex R (d (js a) + P.z (js a))) (rest : BallMat .complex R c) (cols : Fin c → Fin n)
    (f : ℚ) (touched_by : Finset (Fin n)) (skip_y : Bool) (modes : m ≤ 2 ^ 40) :
    ∃ out, out ∈ _CellFormPart2.subtract_square P js M S Y rest cols f touched_by skip_y ∧ out.2 = false := by
  obtain ⟨F, hF⟩ := squareLoop.exists_result S.F (squareVars P js cols) (squareC P js Y rest) f
    (((∑ a, P.z (js a)) + c + squareStep ((∑ a, P.z (js a)) + c) - 1) / squareStep ((∑ a, P.z (js a)) + c))
  cases skip_y with
  | true => exact ⟨({ S with F := F }, false), ⟨_, hF, rfl⟩, rfl⟩
  | false =>
    obtain ⟨YC, hYC⟩ := calls.hm.exists_result (squareYa P js Y) (squareC P js Y rest)
    obtain ⟨YY, hYY⟩ := calls.hm.exists_result (squareYa P js Y) (squareYa P js Y)
    have loop : ∀ (yc : ∀ a, BallMat .complex (d (js a)) ((∑ a, P.z (js a)) + c))
        (yy : ∀ a, BallMat .complex (d (js a)) (d (js a))) (s : Fin m → ℚ) (new : Finset (Fin n))
        (l : List (Fin m)) (start : BallForm n J d), ∃ S', (S', false) ∈ l.foldlM (fun acc a => do
          let r ← squareRow M acc.1 (js a) (squareVars P js cols) (yc a) (yy a) f (s a) new
          pure (r.1, acc.2 || r.2)) (start, false) := by
      intro yc yy s new l
      induction l with
      | nil => exact fun start => ⟨start, rfl⟩
      | cons a l ih =>
        intro start
        obtain ⟨r, hr⟩ := squareRow.exists_result M start (js a) (squareVars P js cols) (yc a) (yy a) f (s a) new
        obtain ⟨S', hS'⟩ := ih r
        refine ⟨S', ?_⟩
        rw [List.foldlM_cons]
        exact Prog.mem_bind.2 ⟨(r, false), Prog.mem_bind.2 ⟨_, hr, rfl⟩, hS'⟩
    obtain ⟨S', hS'⟩ := loop (fun a => pick YC (fun y => finSigmaFinEquiv ⟨a, y⟩) id)
      (fun a => pick YY (fun y => finSigmaFinEquiv ⟨a, y⟩) (fun y => finSigmaFinEquiv ⟨a, y⟩))
      (fun _ => 1 / 2 ^ 40) (touched_by ∪ Finset.univ.biUnion fun a => P.xs (js a)) (List.finRange m)
      { S with F := F }
    have test : ∑ _a : Fin m, (1 / 2 ^ 40 : ℚ) ≤ 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div, div_le_one (by positivity)]
      exact_mod_cast modes
    have shares : ∀ a : Fin m, ∃ w : ℕ, (1 / 2 ^ 40 : ℚ) = w / 2 ^ 30 + 1 / 2 ^ 40 := fun _ => ⟨0, by simp⟩
    refine ⟨(S', false), ?_, rfl⟩
    refine Prog.mem_bind.2 ⟨(F, false), hF, ?_⟩
    rw [if_neg (by decide)]
    refine Prog.mem_bind.2 ⟨fun _ => 1 / 2 ^ 40, shares, Prog.mem_bind.2 ⟨(), test, ?_⟩⟩
    exact Prog.mem_bind.2 ⟨(YC, false), hYC, Prog.mem_bind.2 ⟨(YY, false), hYY, hS'⟩⟩

/-- The hypotheses of `subtract_square.contract` can hold together (here without further columns). -/
example  [CellCalls.Total](M : ArithModel) (S : BallForm n J d) (hP : P.Good) (hs : Function.Injective js) (modes : m ≤ 2 ^ 40)
    (Yx : ∀ a, Matrix (Fin R) (Fin (d (js a) + P.z (js a))) ℂ) (f : ℚ) :
    ∃ Y rest out, Function.Injective (squareVars P js (Fin.elim0 : Fin 0 → Fin n)) ∧ (∀ a, EnclosesMat (Y a) (Yx a)) ∧
      EnclosesMat (k := .complex) rest (0 : Matrix (Fin R) (Fin 0) ℂ) ∧
      out ∈ _CellFormPart2.subtract_square P js M S Y rest Fin.elim0 f ∅ false ∧ out.2 = false := by
  obtain ⟨out, h, fault⟩ := _CellFormPart2.subtract_square.exists_result P js M S
    (fun _ _ _ => .unknown .complex) (fun _ k => k.elim0) Fin.elim0 f ∅ false modes
  exact ⟨_, _, out, squareVars_injective hP hs (fun a => a.elim0) (fun k => k.elim0),
    fun _ _ _ => BallOf.unknown_encloses .complex (fun h => by cases h), fun _ k => k.elim0, h, fault⟩

end subtract_square

/-! ## `_CellFormPart2._substitution` (lines 353-365) -/

/-- `_CellFormPart2._substitution`. -/
noncomputable def _CellFormPart2._substitution (M : ArithModel) {b z : ℕ} (K0 : BallMat .complex b z) :
    Substitution b z where
  shift X := _CellFormPart2._substitution.shift M K0 X
  two_sided X := do
    let A ← _CellFormPart2._substitution.shift M K0 X
    let B ← _CellFormPart2._substitution.shift M K0 (BallBackend.adjoint A.1)
    pure (BallBackend.adjoint B.1, A.2 || B.2)

/-- **`_substitution`.** `K` is any one exact matrix in `K0`; it is the same in all calls of both maps. Without a
report: the first map encloses `X T`, the second `T* X T`, with `T = (I, -K; 0, I)`, `T (y, z) = (y - K z, z)`.
Calls of `CellCalls` used: `mm`. -/
theorem _CellFormPart2._substitution.contract (M : ArithModel) {b z : ℕ} (K0 : BallMat .complex b z)
    {K : Matrix (Fin b) (Fin z) ℂ} (hK : EnclosesMat K0 K) :
    (∀ {k : Kind} {m : ℕ} (X : BallMat k m (b + z)) (out), out ∈ (_CellFormPart2._substitution M K0).shift X →
      out.2 = false → ∀ Xx, EnclosesMat X Xx → EnclosesMat out.1 (Xx * shiftMat K)) ∧
    (∀ {k : Kind} (X : BallMat k (b + z) (b + z)) (out), out ∈ (_CellFormPart2._substitution M K0).two_sided X →
      out.2 = false → ∀ Xx, EnclosesMat X Xx → EnclosesMat out.1 ((shiftMat K)ᴴ * Xx * shiftMat K)) ∧
    ∀ y x, shiftMat K *ᵥ Fin.append y x = Fin.append (y - K *ᵥ x) x := by
  refine ⟨fun X out h fault Xx hX => shift_encloses hK h fault hX, fun X out h fault Xx hX => ?_,
    shiftMat_mulVec K⟩
  simp only [_CellFormPart2._substitution, Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨A, hA, B, hB, rfl⟩ := h
  simp only [Bool.or_eq_false_iff] at fault
  have a := shift_encloses hK hA fault.1 hX
  have b' := shift_encloses hK hB fault.2 ((BallBackend.adjoint.contract A.1).1 _ a)
  have e := (BallBackend.adjoint.contract B.1).1 _ b'
  rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc] at e

/-- Both maps have a result without a report. -/
theorem _CellFormPart2._substitution.exists_result [CellCalls.Total] (M : ArithModel) {b z : ℕ} (K0 : BallMat .complex b z) :
    (∀ {k : Kind} {m : ℕ} (X : BallMat k m (b + z)),
      ∃ out, out ∈ (_CellFormPart2._substitution M K0).shift X ∧ out.2 = false) ∧
    ∀ {k : Kind} (X : BallMat k (b + z) (b + z)),
      ∃ out, out ∈ (_CellFormPart2._substitution M K0).two_sided X ∧ out.2 = false := by
  have one : ∀ {k : Kind} {m : ℕ} (X : BallMat k m (b + z)),
      ∃ out, out ∈ _CellFormPart2._substitution.shift M K0 X ∧ out.2 = false := by
    intro k m X
    obtain ⟨P, hP⟩ := calls.mm.exists_result (pick X id (Fin.castAdd z)) K0
    exact ⟨_, ⟨_, hP, rfl⟩, rfl⟩
  refine ⟨fun X => one X, fun X => ?_⟩
  obtain ⟨A, hA, fA⟩ := one X
  obtain ⟨B, hB, fB⟩ := one (BallBackend.adjoint A.1)
  exact ⟨_, ⟨A, hA, B, hB, rfl⟩, by simp [fA, fB]⟩

/-- The hypotheses of `_substitution.contract` can hold together, for every exact `K` and `X`. -/
example  [CellCalls.Total](M : ArithModel) {b z : ℕ} (K : Matrix (Fin b) (Fin z) ℂ) (Xx : Matrix (Fin m) (Fin (b + z)) ℂ) :
    ∃ K0 X out, EnclosesMat (k := .complex) K0 K ∧ EnclosesMat (k := .complex) X Xx ∧
      out ∈ (_CellFormPart2._substitution M K0).shift X ∧ out.2 = false := by
  obtain ⟨out, h, fault⟩ := (_CellFormPart2._substitution.exists_result M (b := b) (z := z)
    (fun _ _ => .unknown .complex)).1 (k := .complex) (m := m) (fun _ _ => .unknown .complex)
  exact ⟨_, _, out, fun _ _ => BallOf.unknown_encloses .complex (fun h => by cases h),
    fun _ _ => BallOf.unknown_encloses .complex (fun h => by cases h), h, fault⟩

/-! ## `_CellFormPart2._curl_pairing` (lines 492-499) -/

/-- `_CellFormPart2._curl_pairing`. `lg` is `LG_low[a]`, `sm` is `S_mult[a]`, `gS, gOm, gV` the matrices of the mode
`i`, `S_j, V_j, Om_j` those of `j`. Real matrices enter by `toC`, which rounds nothing. -/
noncomputable def _CellFormPart2._curl_pairing (M : ArithModel) {r1 r2 r3 ci cj : ℕ} (lg : BallMat .complex r1 r3)
    (sm : BallMat .complex r2 r2) (gS : BallMat .complex r1 ci) (gOm : BallMat .complex r2 ci)
    (gV : BallMat .complex r3 ci) (S_j : BallMat .complex r1 cj) (V_j : BallMat .complex r3 cj)
    (Om_j : BallMat .complex r2 cj) : Prog (BallMat .complex ci cj × Bool) := do
  let t1 ← calls.mm lg V_j
  let u1 ← calls.scale (1 / 2) t1.1
  let h1 ← calls.hm gS u1
  let t2 ← calls.mm sm Om_j
  let h2 ← calls.hm gOm t2.1
  let t3 ← calls.mm (trM lg) S_j
  let u3 ← calls.scale (1 / 2) t3.1
  let h3 ← calls.hm gV u3
  pure (addM M (addM M h1.1 (negM h2.1)) h3.1, t1.2 || h1.2 || t2.2 || h2.2 || t3.2 || h3.2)

/-- **`_curl_pairing`.** Without a report, the result encloses `B` for all exact matrices in the balls.
Assumes what `_field_tables` and `_prepare_modes` conclude: the balls enclose `L_a`, `Σ_a` and the transformed
matrices of the two modes. Calls of `CellCalls` used: `mm`, `hm` and `scale`. -/
theorem _CellFormPart2._curl_pairing.contract (M : ArithModel) {r1 r2 r3 ci cj : ℕ} {lg : BallMat .complex r1 r3}
    {sm : BallMat .complex r2 r2} {gS : BallMat .complex r1 ci} {gOm : BallMat .complex r2 ci}
    {gV : BallMat .complex r3 ci} {S_j : BallMat .complex r1 cj} {V_j : BallMat .complex r3 cj}
    {Om_j : BallMat .complex r2 cj} {out : BallMat .complex ci cj × Bool}
    (h : out ∈ _CellFormPart2._curl_pairing M lg sm gS gOm gV S_j V_j Om_j) (fault : out.2 = false)
    {L Sg Si Oi Vi Sj Vj Oj} (hL : EnclosesMat lg L) (hSg : EnclosesMat sm Sg) (hSi : EnclosesMat gS Si)
    (hOi : EnclosesMat gOm Oi) (hVi : EnclosesMat gV Vi) (hSj : EnclosesMat S_j Sj) (hVj : EnclosesMat V_j Vj)
    (hOj : EnclosesMat Om_j Oj) : EnclosesMat out.1 (curlPair L Sg Si Oi Vi Sj Vj Oj) := by
  simp only [_CellFormPart2._curl_pairing, Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨t1, ht1, u1, hu1, h1, hh1, t2, ht2, h2, hh2, t3, ht3, u3, hu3, h3, hh3, rfl⟩ := h
  simp only [Bool.or_eq_false_iff] at fault
  obtain ⟨⟨⟨⟨⟨f1, f2⟩, f3⟩, f4⟩, f5⟩, f6⟩ := fault
  have a := hh1 f2 _ _ hSi (hu1 _ (ht1 f1 _ _ hL hVj))
  have b := hh2 f4 _ _ hOi (ht2 f3 _ _ hSg hOj)
  have c := hh3 f6 _ _ hVi (hu3 _ (ht3 f5 _ _ (trM_encloses hL) hSj))
  have e := addM_encloses M (addM_encloses M a (negM_encloses b)) c
  have half : ((1 / 2 : ℚ) : ℂ) = 1 / 2 := by push_cast; ring
  rw [half] at e
  simp only [Matrix.mul_smul, ← Matrix.mul_assoc, ← sub_eq_add_neg] at e
  exact e

/-- There is a result without a report. -/
theorem _CellFormPart2._curl_pairing.exists_result [CellCalls.Total] (M : ArithModel) {r1 r2 r3 ci cj : ℕ}
    (lg : BallMat .complex r1 r3) (sm : BallMat .complex r2 r2) (gS : BallMat .complex r1 ci)
    (gOm : BallMat .complex r2 ci) (gV : BallMat .complex r3 ci) (S_j : BallMat .complex r1 cj)
    (V_j : BallMat .complex r3 cj) (Om_j : BallMat .complex r2 cj) :
    ∃ out, out ∈ _CellFormPart2._curl_pairing M lg sm gS gOm gV S_j V_j Om_j ∧ out.2 = false := by
  obtain ⟨t1, h1⟩ := calls.mm.exists_result lg V_j
  obtain ⟨u1, h2⟩ := calls.scale.exists_result (1 / 2) t1
  obtain ⟨a, h3⟩ := calls.hm.exists_result gS u1
  obtain ⟨t2, h4⟩ := calls.mm.exists_result sm Om_j
  obtain ⟨b, h5⟩ := calls.hm.exists_result gOm t2
  obtain ⟨t3, h6⟩ := calls.mm.exists_result (trM lg) S_j
  obtain ⟨u3, h7⟩ := calls.scale.exists_result (1 / 2) t3
  obtain ⟨c, h8⟩ := calls.hm.exists_result gV u3
  exact ⟨_, ⟨_, h1, _, h2, _, h3, _, h4, _, h5, _, h6, _, h7, _, h8, rfl⟩, rfl⟩

/-- The hypotheses of `_curl_pairing.contract` can hold together: all eight balls enclose any matrix, and there is a
result. -/
example  [CellCalls.Total](M : ArithModel) {r1 r2 r3 ci cj : ℕ} :
    ∃ lg sm gS gOm gV S_j V_j Om_j out,
      out ∈ _CellFormPart2._curl_pairing (r1 := r1) (r2 := r2) (r3 := r3) (ci := ci) (cj := cj)
        M lg sm gS gOm gV S_j V_j Om_j ∧ out.2 = false ∧
      (∀ X, EnclosesMat lg X) ∧ (∀ X, EnclosesMat sm X) ∧ (∀ X, EnclosesMat gS X) ∧ (∀ X, EnclosesMat gOm X) ∧
      (∀ X, EnclosesMat gV X) ∧ (∀ X, EnclosesMat S_j X) ∧ (∀ X, EnclosesMat V_j X) ∧ ∀ X, EnclosesMat Om_j X := by
  let u : ∀ a b : ℕ, BallMat .complex a b := fun _ _ _ _ => .unknown .complex
  have hu : ∀ (a b : ℕ) (X : Matrix (Fin a) (Fin b) ℂ), EnclosesMat (u a b) X := fun _ _ _ _ _ =>
    BallOf.unknown_encloses .complex (fun h => by cases h)
  obtain ⟨out, h, fault⟩ := _CellFormPart2._curl_pairing.exists_result M (r1 := r1) (r2 := r2) (r3 := r3)
    (ci := ci) (cj := cj) (u _ _) (u _ _) (u _ _) (u _ _) (u _ _) (u _ _) (u _ _) (u _ _)
  exact ⟨_, _, _, _, _, _, _, _, out, h, fault, hu _ _, hu _ _, hu _ _, hu _ _, hu _ _, hu _ _, hu _ _, hu _ _⟩

end Writers

/-! ## The functions that form the own terms of a cell -/

section Own

open NSOrbit NSOrbit.KitFloat Common Cells arith.backends

open scoped Matrix

variable {n J m p q : ℕ} {d : Fin J → ℕ} {k k₁ k₂ k₃ : Kind}

/-! ## `_CellFormPart2.lg_tables` (lines 263-275, with `curl_combine`, lines 257-261) -/

/-- `_CellFormPart2.lg_tables`. `mult g` is the output of `self.mult` for the entry `g` of `G`. -/
noncomputable def _CellFormPart2.lg_tables (Q : ℕ) (mult : Fin 9 → BallMat k (nS Q) (nS Q)) :
    Prog ((BallMat (Kind.join .real k) (9 * nS Q) (3 * nV Q) × BallMat (Kind.join .real k) (3 * nS Q) (9 * nS Q))
      × Bool) := do
  let M ← calls.mm (BallBackend.data (k := .real) lgArr) (flat9 mult)
  pure ((fun r cc => M.1 (finProdFinEquiv ((finProdFinEquiv.symm r).1, (finProdFinEquiv.symm cc).1))
          (finProdFinEquiv ((finProdFinEquiv.symm r).2, lowv Q (finProdFinEquiv.symm cc).2)),
        fun r cc => M.1 (finProdFinEquiv ((finProdFinEquiv.symm cc).1, (finProdFinEquiv.symm r).1))
          (finProdFinEquiv ((finProdFinEquiv.symm r).2, (finProdFinEquiv.symm cc).2))), M.2)

/-- **`lg_tables`.** Without a report, for all exact matrices in the balls of `mult`: `low` and `full` enclose the
tables of `Σ_g LG_TABLE[g, c, s] m_g`. With `lg_identity` these are the entries of `L_G e_c`
(`lg_tables.integrals`). Calls of `CellCalls` used: `mm`. -/
theorem _CellFormPart2.lg_tables.contract (Q : ℕ) (mult : Fin 9 → BallMat k (nS Q) (nS Q)) {out}
    (h : out ∈ _CellFormPart2.lg_tables Q mult) (fault : out.2 = false)
    {mG : Fin 9 → Matrix (Fin (nS Q)) (Fin (nS Q)) ℂ} (hm : ∀ g, EnclosesMat (mult g) (mG g)) :
    EnclosesMat out.1.1 (lgLow Q mG) ∧ EnclosesMat out.1.2 (lgFull Q mG) := by
  simp only [_CellFormPart2.lg_tables, Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨M, hM, rfl⟩ := h
  have e := hM fault _ _ lgArr_encloses (flat9_encloses hm)
  refine ⟨fun r cc => ?_, fun r cc => ?_⟩
  · have := e (finProdFinEquiv ((finProdFinEquiv.symm r).1, (finProdFinEquiv.symm cc).1))
      (finProdFinEquiv ((finProdFinEquiv.symm r).2, lowv Q (finProdFinEquiv.symm cc).2))
    rwa [lg_product] at this
  · have := e (finProdFinEquiv ((finProdFinEquiv.symm cc).1, (finProdFinEquiv.symm r).1))
      (finProdFinEquiv ((finProdFinEquiv.symm r).2, (finProdFinEquiv.symm cc).2))
    rwa [lg_product] at this

theorem _CellFormPart2.lg_tables.exists_result [CellCalls.Total] (Q : ℕ) (mult : Fin 9 → BallMat k (nS Q) (nS Q)) :
    ∃ out, out ∈ _CellFormPart2.lg_tables Q mult ∧ out.2 = false := by
  obtain ⟨M, hM⟩ := calls.mm.exists_result (BallBackend.data (k := .real) lgArr) (flat9 mult)
  exact ⟨_, ⟨_, hM, rfl⟩, rfl⟩

/-- The hypotheses of `lg_tables.contract` can hold together, for all exact tables. -/
example  [CellCalls.Total](Q : ℕ) (mG : Fin 9 → Matrix (Fin (nS Q)) (Fin (nS Q)) ℂ) :
    ∃ (mult : Fin 9 → BallMat .complex (nS Q) (nS Q)) (out : _), (∀ g, EnclosesMat (mult g) (mG g)) ∧
      out ∈ _CellFormPart2.lg_tables Q mult ∧ out.2 = false := by
  obtain ⟨out, h, fault⟩ := _CellFormPart2.lg_tables.exists_result (k := .complex) Q
    (fun _ _ _ => .unknown .complex)
  exact ⟨_, out, fun _ _ _ => BallOf.unknown_encloses .complex (fun h => by cases h), h, fault⟩

/-! ## `_CellFormPart2._prepare_modes` (lines 391-396) -/

/-- Lines 389-396 of `_CellFormPart2._prepare_modes`, for one mode with a new key. `k0` is the matrix `K0` as stored
numbers; `gS`, `gV` are the matrices of the geometry. -/
noncomputable def _CellFormPart2._prepare_modes (M : ArithModel) {b z N NV : ℕ} {kS kV : Kind}
    (k0 : Arr .complex b z) (gS : BallMat kS (9 * N) (b + z)) (gV : BallMat kV (3 * NV) (b + z)) :
    Prog (Prepared b z N NV × Bool) := do
  let T := _CellFormPart2._substitution M (BallBackend.data (k := .complex) k0)
  let S ← T.shift gS
  let V ← T.shift gV
  let P ← calls.mm (BallBackend.data (k := .real) curlArr)
    (fun (e : Fin 9) z => S.1 (finProdFinEquiv (e, (finProdFinEquiv.symm z).1)) (finProdFinEquiv.symm z).2)
  let Om : BallMat .complex (3 * N) (b + z) :=
    fun r col => P.1 (finProdFinEquiv.symm r).1 (finProdFinEquiv ((finProdFinEquiv.symm r).2, col))
  pure (⟨S.1, V.1, Om, vcat Om V.1⟩, S.2 || V.2 || P.2)

/-- **`_prepare_modes`**, the step of `LEAN_SCOPE.md`. Without a report, with `K` the exact value of `k0` (a part that is
not finite counts as 0), `T = (I, -K; 0, I)`, so `T (y, x) = (y - K x, x)`, and all exact `Sx`, `Vx` of the geometry:
the new `S`, `V`, `Om`, `OmV` enclose `Sx T`, `Vx T`, `(C ⊗ I) Sx T`, and the last above `Vx T`. The columns of `y`
are those of `Sx`, `Vx`, `(C ⊗ I) Sx`. Calls of `CellCalls` used: `mm`. -/
theorem _CellFormPart2._prepare_modes.contract (M : ArithModel) {b z N NV : ℕ} {kS kV : Kind}
    (k0 : Arr .complex b z) (gS : BallMat kS (9 * N) (b + z)) (gV : BallMat kV (3 * NV) (b + z)) {out}
    (h : out ∈ _CellFormPart2._prepare_modes M k0 gS gV) (fault : out.2 = false)
    {Sx : Matrix (Fin (9 * N)) (Fin (b + z)) ℂ} {Vx : Matrix (Fin (3 * NV)) (Fin (b + z)) ℂ}
    (hS : EnclosesMat gS Sx) (hV : EnclosesMat gV Vx) :
    EnclosesMat out.1.S (Sx * shiftMat k0.exact) ∧
    EnclosesMat out.1.V (Vx * shiftMat k0.exact) ∧
    EnclosesMat out.1.Om (curlRows (Sx * shiftMat k0.exact)) ∧
    EnclosesMat out.1.OmV (vcatM (curlRows (Sx * shiftMat k0.exact)) (Vx * shiftMat k0.exact)) ∧
    (Sx * shiftMat k0.exact).submatrix id (Fin.castAdd z) = Sx.submatrix id (Fin.castAdd z) ∧
    (Vx * shiftMat k0.exact).submatrix id (Fin.castAdd z) = Vx.submatrix id (Fin.castAdd z) ∧
    (curlRows (Sx * shiftMat k0.exact)).submatrix id (Fin.castAdd z) =
      (curlRows Sx).submatrix id (Fin.castAdd z) ∧
    ∀ y x, shiftMat k0.exact *ᵥ Fin.append y x = Fin.append (y - k0.exact *ᵥ x) x := by
  simp only [_CellFormPart2._prepare_modes, Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨S, hs, V, hv, P, hP, rfl⟩ := h
  simp only [Bool.or_eq_false_iff] at fault
  obtain ⟨⟨f1, f2⟩, f3⟩ := fault
  have hK := (BallBackend.data.contract (k := .complex) k0).2.1
  have sub := _CellFormPart2._substitution.contract M _ hK
  have eS := sub.1 gS S hs f1 Sx hS
  have eV := sub.1 gV V hv f2 Vx hV
  have eOm : EnclosesMat (k := .complex)
      (fun (r : Fin (3 * N)) col => P.1 (finProdFinEquiv.symm r).1 (finProdFinEquiv ((finProdFinEquiv.symm r).2, col)))
      (curlRows (Sx * shiftMat k0.exact)) := by
    intro r col
    have flat : EnclosesMat (k := .complex)
        (fun (e : Fin 9) z' => S.1 (finProdFinEquiv (e, (finProdFinEquiv.symm z').1)) (finProdFinEquiv.symm z').2)
        (Matrix.of fun (e : Fin 9) z' => (Sx * shiftMat k0.exact)
          (finProdFinEquiv (e, (finProdFinEquiv.symm z').1)) (finProdFinEquiv.symm z').2) := fun _ _ => eS _ _
    have := hP f3 _ _ curlArr_encloses flat (finProdFinEquiv.symm r).1
      (finProdFinEquiv ((finProdFinEquiv.symm r).2, col))
    rw [Matrix.mul_apply] at this
    simp only [Matrix.of_apply, Equiv.symm_apply_apply] at this
    exact this
  refine ⟨eS, eV, eOm, vcat_encloses eOm eV, shiftMat_ycols _ _, shiftMat_ycols _ _, ?_, shiftMat_mulVec _⟩
  rw [curlRows_mul, shiftMat_ycols]

theorem _CellFormPart2._prepare_modes.exists_result [CellCalls.Total] (M : ArithModel) {b z N NV : ℕ} {kS kV : Kind}
    (k0 : Arr .complex b z) (gS : BallMat kS (9 * N) (b + z)) (gV : BallMat kV (3 * NV) (b + z)) :
    ∃ out, out ∈ _CellFormPart2._prepare_modes M k0 gS gV ∧ out.2 = false := by
  have sub := _CellFormPart2._substitution.exists_result M (BallBackend.data (k := .complex) k0)
  obtain ⟨S, hS, fS⟩ := sub.1 gS
  obtain ⟨V, hV, fV⟩ := sub.1 gV
  obtain ⟨P, hP⟩ := calls.mm.exists_result (BallBackend.data (k := .real) curlArr)
    (fun (e : Fin 9) z' => S.1 (finProdFinEquiv (e, (finProdFinEquiv.symm z').1)) (finProdFinEquiv.symm z').2)
  exact ⟨_, ⟨S, hS, V, hV, _, hP, rfl⟩, by simp [fS, fV]⟩

/-- The hypotheses of `_prepare_modes.contract` can hold together. -/
example  [CellCalls.Total](M : ArithModel) {b z N NV : ℕ} (k0 : Arr .complex b z) (Sx : Matrix (Fin (9 * N)) (Fin (b + z)) ℂ)
    (Vx : Matrix (Fin (3 * NV)) (Fin (b + z)) ℂ) :
    ∃ (gS : BallMat .complex (9 * N) (b + z)) (gV : BallMat .complex (3 * NV) (b + z)) (out : _),
      EnclosesMat gS Sx ∧ EnclosesMat gV Vx ∧ out ∈ _CellFormPart2._prepare_modes M k0 gS gV ∧ out.2 = false := by
  obtain ⟨out, h, fault⟩ := _CellFormPart2._prepare_modes.exists_result M (kS := .complex) (kV := .complex) k0
    (fun (_ : Fin (9 * N)) _ => .unknown .complex) (fun (_ : Fin (3 * NV)) _ => .unknown .complex)
  exact ⟨_, _, out, fun _ _ => BallOf.unknown_encloses .complex (fun h => by cases h),
    fun _ _ => BallOf.unknown_encloses .complex (fun h => by cases h), h, fault⟩

section own_terms

variable {kE kW kT kg1 kg2 kg3 ky kz kv : Kind} {b z r : ℕ}

/-! ## `_CellFormPart2._own_terms` (lines 409-450) -/

private lemma two_spec (M : ArithModel) {K0 : BallMat .complex b z} {K : Matrix (Fin b) (Fin z) ℂ}
    (hK : EnclosesMat K0 K) (X : BallMat k (b + z) (b + z)) {out}
    (h : out ∈ (_CellFormPart2._substitution M K0).two_sided X) (fault : out.2 = false)
    (Xx : Matrix (Fin (b + z)) (Fin (b + z)) ℂ) (hX : EnclosesMat X Xx) :
    EnclosesMat out.1 ((shiftMat K)ᴴ * Xx * shiftMat K) :=
  (_CellFormPart2._substitution.contract M K0 hK).2.1 X out h fault Xx hX

private lemma two_ex [CellCalls.Total] (M : ArithModel) (K0 : BallMat .complex b z) (X : BallMat k (b + z) (b + z)) :
    ∃ out, out ∈ (_CellFormPart2._substitution M K0).two_sided X ∧ out.2 = false :=
  (_CellFormPart2._substitution.exists_result M K0).2 X

private lemma shift_spec (M : ArithModel) {K0 : BallMat .complex b z} {K : Matrix (Fin b) (Fin z) ℂ}
    (hK : EnclosesMat K0 K) (X : BallMat k m (b + z)) {out}
    (h : out ∈ (_CellFormPart2._substitution M K0).shift X) (fault : out.2 = false)
    (Xx : Matrix (Fin m) (Fin (b + z)) ℂ) (hX : EnclosesMat X Xx) : EnclosesMat out.1 (Xx * shiftMat K) :=
  (_CellFormPart2._substitution.contract M K0 hK).1 X out h fault Xx hX

private lemma shift_ex [CellCalls.Total] (M : ArithModel) (K0 : BallMat .complex b z) (X : BallMat k m (b + z)) :
    ∃ out, out ∈ (_CellFormPart2._substitution M K0).shift X ∧ out.2 = false :=
  (_CellFormPart2._substitution.exists_result M K0).1 X

private lemma weighted_spec {M : ArithModel} {K0 : BallMat .complex b z} {K : Matrix (Fin b) (Fin z) ℂ}
    (hK : EnclosesMat K0 K) {stored minus : Bool} {w1 w2 w3 : ℚ} {A : BallMat k₁ (b + z) (b + z)}
    {B : BallMat k₂ (b + z) (b + z)} {C : BallMat k₃ (b + z) (b + z)} {out}
    (h : out ∈ _CellFormPart2._own_terms.weighted M (_CellFormPart2._substitution M K0) stored minus w1 w2 w3 A B C)
    (fault : out.2 = false) {X Y Z : Matrix (Fin (b + z)) (Fin (b + z)) ℂ} (hA : EnclosesMat A X)
    (hB : EnclosesMat B Y) (hC : EnclosesMat C Z) :
    EnclosesMat out.1 (formT (shiftMat K) (comb minus w1 w2 w3 X Y Z)) := by
  unfold _CellFormPart2._own_terms.weighted at h
  cases stored with
  | true =>
    rw [if_pos rfl] at h
    simp only [Prog.mem_bind, Prog.mem_pure] at h
    obtain ⟨a, ha, b', hb, c, hc, s, hs, rfl⟩ := h
    simp only [Bool.or_eq_false_iff] at fault
    rw [formT_comb]
    exact combine_spec hs (two_spec M hK A ha fault.1.1 X hA) (two_spec M hK B hb fault.1.2 Y hB)
      (two_spec M hK C hc fault.2 Z hC)
  | false =>
    rw [if_neg (by decide)] at h
    obtain ⟨s, hs, h⟩ := Prog.mem_bind.1 h
    exact two_spec M hK s h fault _ (combine_spec hs hA hB hC)

private lemma weighted_exists [CellCalls.Total] (M : ArithModel) (K0 : BallMat .complex b z) (stored minus : Bool) (w1 w2 w3 : ℚ)
    (A : BallMat k₁ (b + z) (b + z)) (B : BallMat k₂ (b + z) (b + z)) (C : BallMat k₃ (b + z) (b + z)) :
    ∃ out, out ∈ _CellFormPart2._own_terms.weighted M (_CellFormPart2._substitution M K0) stored minus w1 w2 w3 A B C
      ∧ out.2 = false := by
  have comb_ex : ∀ {k₁ k₂ k₃ : Kind} (A : BallMat k₁ (b + z) (b + z)) (B : BallMat k₂ (b + z) (b + z))
      (C : BallMat k₃ (b + z) (b + z)), ∃ s, s ∈ _CellFormPart2._own_terms.combine M minus w1 w2 w3 A B C := by
    intro _ _ _ A B C
    obtain ⟨a, ha⟩ := calls.scale.exists_result w1 A
    obtain ⟨b', hb⟩ := calls.scale.exists_result w2 B
    obtain ⟨c, hc⟩ := calls.scale.exists_result w3 C
    exact ⟨_, a, ha, b', hb, c, hc, rfl⟩
  unfold _CellFormPart2._own_terms.weighted
  cases stored with
  | true =>
    obtain ⟨a, ha, fa⟩ := two_ex M K0 A
    obtain ⟨b', hb, fb⟩ := two_ex M K0 B
    obtain ⟨c, hc, fc⟩ := two_ex M K0 C
    obtain ⟨s, hs⟩ := comb_ex a.1 b'.1 c.1
    exact ⟨_, ⟨a, ha, b', hb, c, hc, s, hs, rfl⟩, by simp [fa, fb, fc]⟩
  | false =>
    obtain ⟨s, hs⟩ := comb_ex A B C
    obtain ⟨o, ho, fo⟩ := two_ex M K0 s
    exact ⟨o, Prog.mem_bind.2 ⟨s, hs, ho⟩, fo⟩

private lemma rows_spec {M : ArithModel} {f : OwnFlags} {n : OwnNums} {K0 : BallMat .complex b z}
    {K : Matrix (Fin b) (Fin z) ℂ} (hK : EnclosesMat K0 K)
    {g : OwnGeo kE kW kT kg1 kg2 kg3 ky kz kv b z r} {X : OwnX b z r} (hg : g.Encloses X) {out}
    (h : out ∈ _CellFormPart2._own_terms.rows_step M f n (_CellFormPart2._substitution M K0) g)
    (fault : out.2 = false) :
    EnclosesMat out.1.1 (ownExact f.part n (shiftMat K) X) ∧
      Has f.freq out.1.2 (Complex.I • (X.yV * shiftMat K)) := by
  obtain ⟨-, -, -, -, -, -, h0, hZ, hV⟩ := hg
  simp only [_CellFormPart2._own_terms.rows_step, Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨sz, hsz, row0, hr0, rowV, hrV, t, ht, fr, hfr, own, hown, rfl⟩ := h
  simp only [Bool.or_eq_false_iff] at fault
  have e0 := shift_spec M hK _ hr0 fault.1 _ (addM_encloses M h0 (hsz _ hZ))
  have eV := shift_spec M hK _ hrV fault.2 _ hV
  have et := ht _ eV
  refine ⟨?_, ?_⟩
  · unfold ownExact
    change EnclosesMat own _
    unfold _CellFormPart2._own_terms.own_step at hown
    cases hp : f.part <;> rw [hp] at hown
    · change own ∈ (pure (addC M row0.1 t) : Prog _) at hown
      rw [Prog.mem_pure] at hown; subst hown; exact addC_encloses M e0 et
    · change own ∈ (pure row0.1 : Prog _) at hown
      rw [Prog.mem_pure] at hown; subst hown; exact e0
    · exact hown _ eV
  · unfold Has
    change if f.freq = true then ∃ A, fr = some A ∧ _ else fr = none
    unfold _CellFormPart2._own_terms.freq_step at hfr
    cases hf : f.freq <;> rw [hf] at hfr
    · rw [if_neg (by decide), Prog.mem_pure] at hfr
      rw [if_neg (by decide)]; exact hfr
    · rw [if_pos rfl] at hfr
      rw [if_pos rfl]
      obtain ⟨s, hs, e⟩ := Prog.mem_bind.1 hfr
      exact ⟨s, Prog.mem_pure.1 e, hs _ eV⟩

private lemma rows_exists [CellCalls.Total] (M : ArithModel) (f : OwnFlags) (n : OwnNums) (K0 : BallMat .complex b z)
    (g : OwnGeo kE kW kT kg1 kg2 kg3 ky kz kv b z r) :
    ∃ out, out ∈ _CellFormPart2._own_terms.rows_step M f n (_CellFormPart2._substitution M K0) g ∧
      out.2 = false := by
  obtain ⟨sz, hsz⟩ := calls.scale.exists_result n.z1 g.yZ
  obtain ⟨row0, hr0, f0⟩ := shift_ex M K0 (addM M g.y0 sz)
  obtain ⟨rowV, hrV, fV⟩ := shift_ex M K0 g.yV
  obtain ⟨t, ht⟩ := calls.scaleC.exists_result (Complex.I * (n.omega : ℂ)) rowV.1
  have hfr : ∃ fr, fr ∈ _CellFormPart2._own_terms.freq_step f.freq rowV.1 := by
    unfold _CellFormPart2._own_terms.freq_step
    cases f.freq
    · exact ⟨none, rfl⟩
    · obtain ⟨s, hs⟩ := calls.scaleC.exists_result Complex.I rowV.1
      exact ⟨some s, Prog.mem_bind.2 ⟨s, hs, rfl⟩⟩
  obtain ⟨fr, hfr⟩ := hfr
  have hown : ∃ own, own ∈ _CellFormPart2._own_terms.own_step M f.part n.omega row0.1 rowV.1 t := by
    unfold _CellFormPart2._own_terms.own_step
    cases f.part
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact calls.scaleC.exists_result _ _
  obtain ⟨own, hown⟩ := hown
  exact ⟨_, ⟨sz, hsz, row0, hr0, rowV, hrV, t, ht, fr, hfr, own, hown, rfl⟩, by simp [f0, fV]⟩

/-- `_CellFormPart2._own_terms`. `T` is the pair of maps of `_substitution` for the mode. A matrix taken from the
store is taken to enclose the same exact matrix (the key determines it: page, section `CellForm.memoized`, the key
argument). -/
noncomputable def _CellFormPart2._own_terms (M : ArithModel) (f : OwnFlags) (n : OwnNums) (T : Substitution b z)
    (g : OwnGeo kE kW kT kg1 kg2 kg3 ky kz kv b z r) : Prog (OwnOut b z r × Bool) := do
  let energy ← optM f.part.hasB
    (_CellFormPart2._own_terms.weighted M T f.stored true n.e n.eom n.avK g.E g.Ew g.Et)
  let pot ← optM f.part.hasB
    (_CellFormPart2._own_terms.weighted M T f.stored false n.aom n.as_ n.av g.gOm g.gS g.gV)
  let yg ← optM (f.crossed n)
    (_CellFormPart2._own_terms.weighted M T f.stored false n.yom n.ys n.yv g.gOm g.gS g.gV)
  let ygp ← optM (n.yport.isSome && f.portw) (_CellFormPart2._own_terms.weighted M T false false
    (n.yport.getD 0).1 (n.yport.getD 0).2.1 (n.yport.getD 0).2.2 g.gOm g.gS g.gV)
  let xpot ← optM (n.x.isSome && f.part.hasB) (_CellFormPart2._own_terms.weighted M T f.stored false
    (n.x.getD 0).1 (n.x.getD 0).2.1 (n.x.getD 0).2.2 g.gOm g.gS g.gV)
  let rows ← optM f.rows (_CellFormPart2._own_terms.rows_step M f n T g)
  pure (⟨energy.1, pot.1, yg.1, ygp.1, xpot.1, rows.1.map Prod.fst, rows.1.bind Prod.snd⟩,
    energy.2 || pot.2 || yg.2 || ygp.2 || xpot.2 || rows.2)

/-- **`_own_terms`.** Without a report, with `K` any exact matrix in `K0`, `T = (I, -K; 0, I)` and all exact matrices
`X` of the geometry. With `P(G) = T* G T`:
* `energy = P(e E + e_om E_om - a_vK E_top)`, "none" without part B;
* `pot = P(a_om G_om + a_s G_s + a_v G_v)`, "none" without part B;
* `yg = P(y_om G_om + y_s G_s + y_v G_v)`, if `crossed` (line 434), else "none";
* `yg_port`, the same with the numbers of `y_port`, if the mode has them and a port matrix;
* `xpot = P(x_om G_om + x_s G_s + x_v G_v)`, if the mode has these numbers and there is part B;
* `own`: `(y0 + z1 yZ) T + i ω yV T` in part AB, the first term in part A, the second in part B;
* `own_row_freq = i yV T` with `frequency_form`.
Calls of `CellCalls` used: `mm`, `scale` and `scaleC`. -/
theorem _CellFormPart2._own_terms.contract (M : ArithModel) (f : OwnFlags) (n : OwnNums) (K0 : BallMat .complex b z)
    {K : Matrix (Fin b) (Fin z) ℂ} (hK : EnclosesMat K0 K)
    (g : OwnGeo kE kW kT kg1 kg2 kg3 ky kz kv b z r) {X : OwnX b z r} (hg : g.Encloses X) {out}
    (h : out ∈ _CellFormPart2._own_terms M f n (_CellFormPart2._substitution M K0) g) (fault : out.2 = false) :
    Has f.part.hasB out.1.energy (formT (shiftMat K) (comb true n.e n.eom n.avK X.E X.Ew X.Et)) ∧
    Has f.part.hasB out.1.pot (formT (shiftMat K) (comb false n.aom n.as_ n.av X.gOm X.gS X.gV)) ∧
    Has (f.crossed n) out.1.yg (formT (shiftMat K) (comb false n.yom n.ys n.yv X.gOm X.gS X.gV)) ∧
    Has (n.yport.isSome && f.portw) out.1.yg_port
      (formT (shiftMat K) (comb false (n.yport.getD 0).1 (n.yport.getD 0).2.1 (n.yport.getD 0).2.2
        X.gOm X.gS X.gV)) ∧
    Has (n.x.isSome && f.part.hasB) out.1.xpot
      (formT (shiftMat K) (comb false (n.x.getD 0).1 (n.x.getD 0).2.1 (n.x.getD 0).2.2 X.gOm X.gS X.gV)) ∧
    Has f.rows out.1.own (ownExact f.part n (shiftMat K) X) ∧
    Has (f.rows && f.freq) out.1.row_freq (Complex.I • (X.yV * shiftMat K)) := by
  simp only [_CellFormPart2._own_terms, Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨energy, h1, pot, h2, yg, h3, ygp, h4, xpot, h5, rows, h6, rfl⟩ := h
  simp only [Bool.or_eq_false_iff] at fault
  obtain ⟨⟨⟨⟨⟨f1, f2⟩, f3⟩, f4⟩, f5⟩, f6⟩ := fault
  obtain ⟨gE, gW, gT, g1, g2, g3, -, -, -⟩ := id hg
  have row := optM_spec h6 f6
  refine ⟨optM_has h1 f1 fun x hx fx => weighted_spec hK hx fx gE gW gT,
    optM_has h2 f2 fun x hx fx => weighted_spec hK hx fx g1 g2 g3,
    optM_has h3 f3 fun x hx fx => weighted_spec hK hx fx g1 g2 g3,
    optM_has h4 f4 fun x hx fx => weighted_spec hK hx fx g1 g2 g3,
    optM_has h5 f5 fun x hx fx => weighted_spec hK hx fx g1 g2 g3, ?_, ?_⟩
  · unfold Has
    change if f.rows = true then ∃ A, rows.1.map Prod.fst = some A ∧ _ else rows.1.map Prod.fst = none
    cases hr : f.rows
    · rw [if_neg (by decide), row.2 hr]; rfl
    · rw [if_pos rfl]
      obtain ⟨x, e, hx⟩ := row.1 hr
      exact ⟨x.1, by rw [e]; rfl, (rows_spec hK hg hx rfl).1⟩
  · unfold Has
    change if (f.rows && f.freq) = true then ∃ A, rows.1.bind Prod.snd = some A ∧ _ else rows.1.bind Prod.snd = none
    cases hr : f.rows
    · rw [Bool.false_and, if_neg (by decide), row.2 hr]; rfl
    · rw [Bool.true_and]
      obtain ⟨x, e, hx⟩ := row.1 hr
      have := (rows_spec hK hg hx rfl).2
      unfold Has at this
      rw [e]
      exact this

theorem _CellFormPart2._own_terms.exists_result [CellCalls.Total] (M : ArithModel) (f : OwnFlags) (n : OwnNums)
    (K0 : BallMat .complex b z) (g : OwnGeo kE kW kT kg1 kg2 kg3 ky kz kv b z r) :
    ∃ out, out ∈ _CellFormPart2._own_terms M f n (_CellFormPart2._substitution M K0) g ∧ out.2 = false := by
  obtain ⟨energy, h1, f1⟩ := optM_exists f.part.hasB
    (weighted_exists M K0 f.stored true n.e n.eom n.avK g.E g.Ew g.Et)
  obtain ⟨pot, h2, f2⟩ := optM_exists f.part.hasB
    (weighted_exists M K0 f.stored false n.aom n.as_ n.av g.gOm g.gS g.gV)
  obtain ⟨yg, h3, f3⟩ := optM_exists (f.crossed n)
    (weighted_exists M K0 f.stored false n.yom n.ys n.yv g.gOm g.gS g.gV)
  obtain ⟨ygp, h4, f4⟩ := optM_exists (n.yport.isSome && f.portw) (weighted_exists M K0 false false
    (n.yport.getD 0).1 (n.yport.getD 0).2.1 (n.yport.getD 0).2.2 g.gOm g.gS g.gV)
  obtain ⟨xpot, h5, f5⟩ := optM_exists (n.x.isSome && f.part.hasB) (weighted_exists M K0 f.stored false
    (n.x.getD 0).1 (n.x.getD 0).2.1 (n.x.getD 0).2.2 g.gOm g.gS g.gV)
  obtain ⟨rows, h6, f6⟩ := optM_exists f.rows (rows_exists M f n K0 g)
  exact ⟨_, ⟨energy, h1, pot, h2, yg, h3, ygp, h4, xpot, h5, rows, h6, rfl⟩, by simp [f1, f2, f3, f4, f5, f6]⟩

end own_terms

section xk_constant

variable (P : Places n J)

/-! ## `_CellFormPart2.xk_constant` (lines 457-490) -/

/-- `_CellFormPart2.xk_constant`. `Sm`, `Vm` are `S`, `V` of the mode `j` after the substitution. -/
noncomputable def _CellFormPart2.xk_constant (S : BallForm n J d) (j : Fin J) (Q : ℕ) (p : XkNums)
    (Sm : BallMat .complex (9 * nS Q) (d j + P.z j)) (Vm : BallMat .complex (3 * nV Q) (d j + P.z j)) :
    Prog (BallForm n J d × Bool) := do
  let xs := pick Sm (topS Q) (Fin.natAdd (d j))
  let xv := pick Vm (topV Q) (Fin.natAdd (d j))
  let gs ← calls.hm xs xs
  let gv ← calls.hm xv xv
  let s1 ← fStep S (P.x j) (P.x j) gs.1 (-(p.fs Q))
  let s2 ← fStep s1.1 (P.x j) (P.x j) gv.1 (-(p.fv Q))
  pure (s2.1, gs.2 || gv.2 || s1.2 || s2.2)

/-- **`xk_constant`.** Without a report, for all exact `Sx`, `Vx` in the balls: the value grows by exactly
`-(20 A c(Q+1)/beta_s) |top_Q S x|^2 - (20 a_v^2 c(Q)/beta_v) |top_(Q-1) V x|^2`, `x` the `(ξ, x)` of the mode `j`.
Only `F` changes. The places of `(ξ_j, x_j)` must be different. What this means for the tails is
`xk_constant.tail_bound`. Calls of `CellCalls` used: `hm` and `accumulate`. -/
theorem _CellFormPart2.xk_constant.contract (S : BallForm n J d) (j : Fin J) (Q : ℕ) (p : XkNums)
    (Sm : BallMat .complex (9 * nS Q) (d j + P.z j)) (Vm : BallMat .complex (3 * nV Q) (d j + P.z j))
    (hj : Function.Injective (P.x j)) {out} (h : out ∈ _CellFormPart2.xk_constant P S j Q p Sm Vm)
    (fault : out.2 = false) {Sx : Matrix (Fin (9 * nS Q)) (Fin (d j + P.z j)) ℂ}
    {Vx : Matrix (Fin (3 * nV Q)) (Fin (d j + P.z j)) ℂ} (hS : EnclosesMat Sm Sx) (hV : EnclosesMat Vm Vx) :
    Adds S out.1 (xkTerm P j Q p Sx Vx) ∧ Herm (xkTerm P j Q p Sx Vx) ∧
    (∀ v y, (xkTerm P j Q p Sx Vx).value v y =
      -((p.fs Q : ℝ) * sq (xsX P j Q Sx *ᵥ (v ∘ P.x j)) + (p.fv Q : ℝ) * sq (xvX P j Q Vx *ᵥ (v ∘ P.x j)))) ∧
    out.1.Fy = S.Fy ∧ out.1.H = S.H ∧ out.1.touched = S.touched := by
  simp only [_CellFormPart2.xk_constant, Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨gs, h1, gv, h2, s1, h3, s2, h4, rfl⟩ := h
  simp only [Bool.or_eq_false_iff] at fault
  obtain ⟨⟨⟨f1, f2⟩, f3⟩, f4⟩ := fault
  have es := h1 f1 _ _ (pick_encloses hS (topS Q) (Fin.natAdd (d j)))
    (pick_encloses hS (topS Q) (Fin.natAdd (d j)))
  have ev := h2 f2 _ _ (pick_encloses hV (topV Q) (Fin.natAdd (d j)))
    (pick_encloses hV (topV Q) (Fin.natAdd (d j)))
  obtain ⟨a1, y1, H1, t1⟩ := fStep_spec hj hj h3 f3
  obtain ⟨a2, y2, H2, t2⟩ := fStep_spec hj hj h4 f4
  exact ⟨(a1 _ es).trans (a2 _ ev), herm_xkTerm _ _ _ _ _ _, value_xkTerm _ _ _ _ _ _, y2.trans y1, H2.trans H1,
    t2.trans t1⟩

theorem _CellFormPart2.xk_constant.exists_result [CellCalls.Total] (S : BallForm n J d) (j : Fin J) (Q : ℕ) (p : XkNums)
    (Sm : BallMat .complex (9 * nS Q) (d j + P.z j)) (Vm : BallMat .complex (3 * nV Q) (d j + P.z j)) :
    ∃ out, out ∈ _CellFormPart2.xk_constant P S j Q p Sm Vm ∧ out.2 = false := by
  obtain ⟨gs, h1⟩ := calls.hm.exists_result (pick Sm (topS Q) (Fin.natAdd (d j)))
    (pick Sm (topS Q) (Fin.natAdd (d j)))
  obtain ⟨gv, h2⟩ := calls.hm.exists_result (pick Vm (topV Q) (Fin.natAdd (d j)))
    (pick Vm (topV Q) (Fin.natAdd (d j)))
  obtain ⟨s1, h3⟩ := fStep.exists_result S (P.x j) (P.x j) gs (-(p.fs Q))
  obtain ⟨s2, h4⟩ := fStep.exists_result s1 (P.x j) (P.x j) gv (-(p.fv Q))
  exact ⟨_, ⟨_, h1, _, h2, _, h3, _, h4, rfl⟩, rfl⟩

/-- The hypotheses of `xk_constant.contract` can hold together. -/
example  [CellCalls.Total](S : BallForm n J d) (hP : P.Good) (j : Fin J) (Q : ℕ) (p : XkNums)
    (Sx : Matrix (Fin (9 * nS Q)) (Fin (d j + P.z j)) ℂ) (Vx : Matrix (Fin (3 * nV Q)) (Fin (d j + P.z j)) ℂ) :
    ∃ Sm Vm out, Function.Injective (P.x j) ∧ EnclosesMat (k := .complex) Sm Sx ∧
      EnclosesMat (k := .complex) Vm Vx ∧ out ∈ _CellFormPart2.xk_constant P S j Q p Sm Vm ∧ out.2 = false := by
  obtain ⟨out, h, fault⟩ := _CellFormPart2.xk_constant.exists_result P S j Q p
    (fun _ _ => .unknown .complex) (fun _ _ => .unknown .complex)
  exact ⟨_, _, out, hP.x_injective j, fun _ _ => BallOf.unknown_encloses .complex (fun h => by cases h),
    fun _ _ => BallOf.unknown_encloses .complex (fun h => by cases h), h, fault⟩

end xk_constant

/-! ## `_CellFormPart3._xk_diagonal` (lines 692-853) -/

/-! ### Lines 819-837: the harmonics and their conjugates, packet by packet -/

local instance : DecidablePred lexNonneg := fun a => by unfold lexNonneg; infer_instance

variable {h : ℕ}

/-! ### Lines 839-853: `U* X U` and what `F` gets -/

/-- Lines 852-853: the term of `xk_constant`, only in part AB. -/
noncomputable def _CellFormPart3._xk_diagonal.xk_step (P : Places n J) (S : BallForm n J d) (part : Part) (j : Fin J)
    (Q : ℕ) (num : XkNums) (Sm : BallMat .complex (9 * nS Q) (d j + P.z j))
    (Vm : BallMat .complex (3 * nV Q) (d j + P.z j)) : Prog (BallForm n J d × Bool) :=
  match part with
  | .AB => _CellFormPart2.xk_constant P S j Q num Sm Vm
  | _ => pure (S, false)

/-- One round of the loop over the own modes (lines 839-853). `stored` is the matrix from the store, if there
is one. -/
noncomputable def _CellFormPart3._xk_diagonal.mode (P : Places n J) (S : BallForm n J d) (part : Part) (j : Fin J)
    (Q : ℕ) (stored : Option (BallMat .complex (P.z j) (P.z j)))
    (Xs : BallMat .complex J ((9 * nS Q + 3 * nV Q) * (9 * nS Q + 3 * nV Q)))
    (Xv : BallMat .complex J ((9 * nS Q) * (9 * nS Q)))
    (Sm : BallMat .complex (9 * nS Q) (d j + P.z j)) (Vm : BallMat .complex (3 * nV Q) (d j + P.z j))
    (num : XkNums) : Prog (BallForm n J d × Bool) := do
  let G ← _CellFormPart3._xk_diagonal.g_step stored Xs Xv j Sm Vm
  let s1 ← fStep S (P.x j) (P.x j) G.1 (-1)
  let s2 ← _CellFormPart3._xk_diagonal.xk_step P s1.1 part j Q num Sm Vm
  pure (s2.1, G.2 || s1.2 || s2.2)

private lemma mode_spec {P : Places n J} {S : BallForm n J d} {part : Part} {j : Fin J} {Q : ℕ}
    {stored : Option (BallMat .complex (P.z j) (P.z j))}
    {Xs : BallMat .complex J ((9 * nS Q + 3 * nV Q) * (9 * nS Q + 3 * nV Q))}
    {Xv : BallMat .complex J ((9 * nS Q) * (9 * nS Q))} {Sm : BallMat .complex (9 * nS Q) (d j + P.z j)}
    {Vm : BallMat .complex (3 * nV Q) (d j + P.z j)} {num : XkNums} (hj : Function.Injective (P.x j)) {out}
    (h : out ∈ _CellFormPart3._xk_diagonal.mode P S part j Q stored Xs Xv Sm Vm num) (fault : out.2 = false)
    {Ds : Matrix (Fin J) (Fin ((9 * nS Q + 3 * nV Q) * (9 * nS Q + 3 * nV Q))) ℂ}
    {Dv : Matrix (Fin J) (Fin ((9 * nS Q) * (9 * nS Q))) ℂ}
    {Sx : Matrix (Fin (9 * nS Q)) (Fin (d j + P.z j)) ℂ} {Vx : Matrix (Fin (3 * nV Q)) (Fin (d j + P.z j)) ℂ}
    (hs : EnclosesMat Xs Ds) (hv : EnclosesMat Xv Dv) (hS : EnclosesMat Sm Sx) (hV : EnclosesMat Vm Vx)
    {E : Matrix (Fin (P.z j)) (Fin (P.z j)) ℂ}
    (hE : stored = none → E = (uX Sx Vx)ᴴ * ((unflat Ds j + scatter (Fin.castAdd (3 * nV Q))
      (Fin.castAdd (3 * nV Q)) (unflat Dv j)) * uX Sx Vx))
    (hst : ∀ G, stored = some G → EnclosesMat G E) :
    Adds S out.1 (modeTerm P part j Q E num Sx Vx) ∧ out.1.Fy = S.Fy ∧ out.1.H = S.H ∧
      out.1.touched = S.touched := by
  simp only [_CellFormPart3._xk_diagonal.mode, Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨G, hG, s1, h1, s2, h2, rfl⟩ := h
  simp only [Bool.or_eq_false_iff] at fault
  obtain ⟨⟨f1, f2⟩, f3⟩ := fault
  have eG : EnclosesMat G.1 E := by
    unfold _CellFormPart3._xk_diagonal.g_step at hG
    cases e : stored with
    | some G₀ =>
      rw [e] at hG
      change G ∈ (pure (G₀, false) : Prog _) at hG
      rw [Prog.mem_pure] at hG
      subst hG
      exact hst _ e
    | none =>
      rw [e] at hG
      rw [hE e]
      exact gram_on_Ux_spec hG f1 hs hv hS hV
  obtain ⟨a1, y1, H1, t1⟩ := fStep_spec hj hj h1 f2
  have A1 := a1 _ eG
  unfold modeTerm
  unfold _CellFormPart3._xk_diagonal.xk_step at h2
  cases part with
  | AB =>
    obtain ⟨A2, -, -, y2, H2, t2⟩ := _CellFormPart2.xk_constant.contract P s1.1 j Q num Sm Vm hj h2 f3 hS hV
    exact ⟨A1.trans A2, y2.trans y1, H2.trans H1, t2.trans t1⟩
  | A =>
    change s2 ∈ (pure (s1.1, false) : Prog _) at h2
    rw [Prog.mem_pure] at h2; subst h2
    exact ⟨by rw [add_zero]; exact A1, y1, H1, t1⟩
  | B =>
    change s2 ∈ (pure (s1.1, false) : Prog _) at h2
    rw [Prog.mem_pure] at h2; subst h2
    exact ⟨by rw [add_zero]; exact A1, y1, H1, t1⟩

private lemma mode_exists [CellCalls.Total] (P : Places n J) (S : BallForm n J d) (part : Part) (j : Fin J) (Q : ℕ)
    (stored : Option (BallMat .complex (P.z j) (P.z j)))
    (Xs : BallMat .complex J ((9 * nS Q + 3 * nV Q) * (9 * nS Q + 3 * nV Q)))
    (Xv : BallMat .complex J ((9 * nS Q) * (9 * nS Q))) (Sm : BallMat .complex (9 * nS Q) (d j + P.z j))
    (Vm : BallMat .complex (3 * nV Q) (d j + P.z j)) (num : XkNums) :
    ∃ out, out ∈ _CellFormPart3._xk_diagonal.mode P S part j Q stored Xs Xv Sm Vm num ∧ out.2 = false := by
  unfold _CellFormPart3._xk_diagonal.mode
  have hG : ∃ G, (G, false) ∈ _CellFormPart3._xk_diagonal.g_step stored Xs Xv j Sm Vm := by
    unfold _CellFormPart3._xk_diagonal.g_step
    cases stored with
    | some G => exact ⟨G, rfl⟩
    | none =>
      obtain ⟨⟨G, g⟩, h, f⟩ := gram_on_Ux_exists Xs Xv j Sm Vm
      subst f
      exact ⟨G, h⟩
  obtain ⟨G, hG⟩ := hG
  obtain ⟨s1, h1⟩ := fStep.exists_result S (P.x j) (P.x j) G (-1)
  have h2 : ∃ s2, (s2, false) ∈ _CellFormPart3._xk_diagonal.xk_step P s1 part j Q num Sm Vm := by
    unfold _CellFormPart3._xk_diagonal.xk_step
    cases part with
    | AB =>
      obtain ⟨⟨s2, g⟩, h, f⟩ := _CellFormPart2.xk_constant.exists_result P s1 j Q num Sm Vm
      subst f
      exact ⟨s2, h⟩
    | A => exact ⟨s1, rfl⟩
    | B => exact ⟨s1, rfl⟩
  obtain ⟨s2, h2⟩ := h2
  exact ⟨(s2, false), ⟨(G, false), hG, (s1, false), h1, (s2, false), h2, rfl⟩, rfl⟩

/-! ### The whole function -/

/-- `_CellFormPart3._xk_diagonal`. `own j` is `is_own[j]`: only these modes get a term (line 791). The harmonics are `Fin h` with labels `alpha`, `neg a` is the number of `-a`.
`I a` are the outputs of `mult` for the harmonic `a`. `packets` cuts `upper` (six a time). `tgt j a` is what
`j + a` is. `stored j` is the matrix `U* X U` from the store, if there is one. The weights are proposals: any
fractions of the form of line 750 that pass the test of line 764. -/
noncomputable def _CellFormPart3._xk_diagonal (P : Places n J) (M : ArithModel) (S : BallForm n J d) (part : Part)
    (Q deg : ℕ) (flag : Bool) (I : Fin h → Tails k (nF Q deg) (nS Q)) (α : Fin h → ℤ × ℤ) (neg : Fin h → Fin h)
    (packets : List (List (Fin h))) (tgt : Fin J → Fin h → Target) (r_low theta : ℚ) (m : ℤ)
    (Sm : ∀ j, BallMat .complex (9 * nS Q) (d j + P.z j)) (Vm : ∀ j, BallMat .complex (3 * nV Q) (d j + P.z j))
    (stored : ∀ j, Option (BallMat .complex (P.z j) (P.z j))) (num : Fin J → XkNums) (own : Fin J → Bool) :
    Prog (XkOut n J d h × Bool) :=
  if part.hasA = false then pure (⟨S, none⟩, false) else do
    let ws ← Prog.any (α := Fin h → ℚ) Weights
    let wv ← Prog.any (α := Fin h → ℚ) Weights
    Prog.require (∑ a, ws a ≤ 19 / 20 ∧ ∑ a, wv a ≤ 19 / 20)
    let c := coeff own stored r_low theta m tgt ws wv
    let gr ← Prog.each fun a => _CellFormPart3._xk_diagonal.tail_gram_matrices Q flag
      (tailMap (Q + deg + 3) (Q + deg + 1) (Q + 1)) (tailMap (Q + deg + 3) (Q + deg + 1) Q) (I a)
    let X ← loopM (fun X P' => _CellFormPart3._xk_diagonal.packet M flag c (entries α neg (fun a => (gr a).1) P') X)
      packets ((fun _ _ => BallOf.point (k := .complex) (float64Zero, float64Zero),
        fun _ _ => BallOf.point (k := .complex) (float64Zero, float64Zero)), false)
    let T ← loopM (fun S' j => _CellFormPart3._xk_diagonal.mode P S' part j Q (stored j) X.1.1 X.1.2 (Sm j) (Vm j)
      (num j)) ((List.finRange J).filter own) (S, false)
    pure (⟨T.1, some (ws, wv)⟩, (upper α).any (fun a => (gr a).2) || X.2 || T.2)

/-- **`_xk_diagonal`.** Hypotheses: the balls of `mult`, `S`, `V` enclose exact matrices (`FieldMultiplier.__call__`,
`_prepare_modes`); `-a` has the label `-alpha` and the conjugate fields (`cells/suprema.py:180-184`,
`count/models_check.py:119-122`); the packets cut `upper`; `flag` is `has_s_only_band`; the places of `(ξ, x)` are
different; a matrix from the store encloses the same exact matrix (the key determines it: page, section
`CellForm.memoized`, the key argument). The numbers of the targets are positive.

In part B nothing changes. Else, without a report:
1. `w_alpha` are two tables of positive fractions, each with sum at most 19/20;
2. the balls enclose `E + Δ`, `Δ = Σ_(j own) (-U_j* X_j U_j at (ξ_j, x_j), and in part AB the term of `xk_constant`)`;
   `Δ` is Hermitian; only `F` changes;
3. `Δ.value = -Σ_(j own) (Σ_a (c̃1 |A_s U x|^2 + c̃2 |A_v S x|^2 + c̃3 |Y S x|^2) + xk)`;
4. if each factor is 0 or at least `2^-1023` (page: later tests `checks/underflow.py:206` and
   `checks/side_conditions.py:616-622`), then `c̃ ≥ c`, so the value grows by **at most** `-Σ_(j own) (Σ_a (c1 |...|^2 + c2 |...|^2 + c3 |...|^2) + xk)` with the exact factors `c`.
`A_s U x`, `A_v S x`, `Y S x` are coefficients; that they are the coefficients of the functions of the page is
`_xk_diagonal.nothing_cut_off`, `asX_function`, `ltX_function` and `tail_rows` below.
Calls of `CellCalls` used: `mm`, `hm`, `accumulate` and `scale`. -/
theorem _CellFormPart3._xk_diagonal.contract (P : Places n J) (M : ArithModel) (S : BallForm n J d) (part : Part)
    (Q deg : ℕ) (flag : Bool) (I : Fin h → Tails k (nF Q deg) (nS Q)) (α : Fin h → ℤ × ℤ) (neg : Fin h → Fin h)
    (packets : List (List (Fin h))) (tgt : Fin J → Fin h → Target) (r_low theta : ℚ) (m : ℤ)
    (Sm : ∀ j, BallMat .complex (9 * nS Q) (d j + P.z j)) (Vm : ∀ j, BallMat .complex (3 * nV Q) (d j + P.z j))
    (stored : ∀ j, Option (BallMat .complex (P.z j) (P.z j))) (num : Fin J → XkNums) (own : Fin J → Bool)
    {X : Fin h → TailsX (nF Q deg) (nS Q)} (hI : ∀ a, (I a).Encloses (X a))
    {Sx : ∀ j, Matrix (Fin (9 * nS Q)) (Fin (d j + P.z j)) ℂ} (hS : ∀ j, EnclosesMat (Sm j) (Sx j))
    {Vx : ∀ j, Matrix (Fin (3 * nV Q)) (Fin (d j + P.z j)) ℂ} (hV : ∀ j, EnclosesMat (Vm j) (Vx j))
    (inj : Function.Injective α) (hneg : ∀ a, α (neg a) = -α a)
    (cj : ∀ a g, (X (neg a)).s g = conjM ((X a).s g) ∧ (X (neg a)).g0 g = conjM ((X a).g0 g) ∧
      (X (neg a)).g1 g = conjM ((X a).g1 g))
    (cut : packets.flatten.Perm (upper α))
    (only : flag = false → ∀ j, own j = true → ∀ a n Ls, tgt j a ≠ .band n Ls none)
    (hx : ∀ j, Function.Injective (P.x j))
    (hr : 0 < r_low) (ht : 0 < theta) (pos : ∀ j, own j = true → ∀ a, (tgt j a).Pos m)
    {out : XkOut n J d h × Bool}
    (ran : out ∈ _CellFormPart3._xk_diagonal P M S part Q deg flag I α neg packets tgt r_low theta m Sm Vm stored num
      own)
    (fault : out.2 = false)
    (hst : ∀ j G, own j = true → stored j = some G → ∀ ws wv, out.1.w = some (ws, wv) →
      EnclosesMat G (xkE Q deg X M (fun a => factors r_low theta m (ws a) (wv a) (tgt j a)) (Sx j) (Vx j))) :
    (part.hasA = false → out.1.state = S) ∧
    (part.hasA = true → ∃ ws wv, out.1.w = some (ws, wv) ∧ (∀ a, 0 < ws a) ∧ (∀ a, 0 < wv a) ∧
      ∑ a, ws a ≤ 19 / 20 ∧ ∑ a, wv a ≤ 19 / 20 ∧
      ∃ Δ : Form n J d,
        Δ = (∑ j, if own j then modeTerm P part j Q
          (xkE Q deg X M (fun a => factors r_low theta m (ws a) (wv a) (tgt j a)) (Sx j) (Vx j)) (num j) (Sx j)
          (Vx j) else 0) ∧
        Adds S out.1.state Δ ∧ Herm Δ ∧ out.1.state.Fy = S.Fy ∧ out.1.state.H = S.H ∧
        out.1.state.touched = S.touched ∧
        (∀ v y, Δ.value v y = ∑ j, if own j then -(lossSum Q deg X
              (fun a => ctil M (factors r_low theta m (ws a) (wv a) (tgt j a)).1)
              (fun a => ctil M (factors r_low theta m (ws a) (wv a) (tgt j a)).2.1)
              (fun a => ctil M (factors r_low theta m (ws a) (wv a) (tgt j a)).2.2) (Sx j) (Vx j) (v ∘ P.x j)) +
            xkPart P part j Q (num j) (Sx j) (Vx j) v y else 0) ∧
        ((∀ j, own j = true → ∀ a, let c := factors r_low theta m (ws a) (wv a) (tgt j a)
            (c.1 = 0 ∨ (2 : ℝ) ^ (-1023 : ℤ) ≤ (c.1 : ℝ)) ∧ (c.2.1 = 0 ∨ (2 : ℝ) ^ (-1023 : ℤ) ≤ (c.2.1 : ℝ)) ∧
            (c.2.2 = 0 ∨ (2 : ℝ) ^ (-1023 : ℤ) ≤ (c.2.2 : ℝ))) →
          ∀ v y, Δ.value v y ≤ ∑ j, if own j then -(lossSum Q deg X
              (fun a => ((factors r_low theta m (ws a) (wv a) (tgt j a)).1 : ℝ))
              (fun a => ((factors r_low theta m (ws a) (wv a) (tgt j a)).2.1 : ℝ))
              (fun a => ((factors r_low theta m (ws a) (wv a) (tgt j a)).2.2 : ℝ)) (Sx j) (Vx j) (v ∘ P.x j)) +
            xkPart P part j Q (num j) (Sx j) (Vx j) v y else 0)) := by
  unfold _CellFormPart3._xk_diagonal at ran
  cases hA : part.hasA with
  | false =>
    rw [if_pos hA, Prog.mem_pure] at ran
    subst ran
    exact ⟨fun _ => rfl, fun c => Bool.noConfusion c⟩
  | true =>
    refine ⟨fun c => Bool.noConfusion c, fun _ => ?_⟩
    rw [if_neg (by rw [hA]; decide)] at ran
    simp only [Prog.mem_bind, Prog.mem_pure, Prog.mem_require, Prog.mem_any, Prog.mem_each] at ran
    obtain ⟨ws, hws, wv, hwv, _, test, gr, hgr, Xt, hXt, T, hT, rfl⟩ := ran
    simp only [Bool.or_eq_false_iff] at fault
    obtain ⟨⟨fg, fX⟩, fT⟩ := fault
    set c := coeff own stored r_low theta m tgt ws wv with hc
    set cf := fun j a => factors r_low theta m (ws a) (wv a) (tgt j a) with hcf
    have wpos := Weights.pos hws
    have vpos := Weights.pos hwv
    have formed : ∀ j, own j = true → stored j = none → c j = cf j := by
      intro j ho hn
      funext a
      simp [hc, hcf, coeff, ho, hn]
    have cpos : ∀ j a, 0 ≤ (c j a).1 ∧ 0 ≤ (c j a).2.1 ∧ 0 ≤ (c j a).2.2 := by
      intro j a
      simp only [hc, coeff]
      split_ifs with hf
      · rw [Bool.and_eq_true] at hf
        exact factors_nonneg hr ht (wpos a) (vpos a) (pos j hf.1 a)
      · exact ⟨le_rfl, le_rfl, le_rfl⟩
    have conly : flag = false → ∀ j a, (c j a).2.2 = 0 := by
      intro hf j a
      simp only [hc, coeff]
      split_ifs with hfo
      swap
      · rfl
      rw [Bool.and_eq_true] at hfo
      have := only hf j hfo.1 a
      cases e : tgt j a with
      | mode bs bv => rfl
      | neither => rfl
      | band n Ls Lv =>
        cases Lv with
        | none => exact absurd e (this n Ls)
        | some x => rfl
    -- the exact Gram matrices
    set G1 := fun a => (asA Q deg X a)ᴴ * asA Q deg X a with hG1
    set G2 := fun a => (avA Q deg X a)ᴴ * avA Q deg X a with hG2
    set G3 := fun a => (yA Q deg X a)ᴴ * yA Q deg X a with hG3
    have computed : ∀ b ∈ upper α, EnclosesMat (gr b).1.s (G1 b) ∧ EnclosesMat (gr b).1.v (G2 b) ∧
        (flag = true → EnclosesMat (gr b).1.y (G3 b)) := by
      intro b hb
      have nofault : (gr b).2 = false := by
        have := List.any_eq_false.1 fg b hb
        simpa using this
      exact tail_grams_spec (hI b) (hgr b) nofault
    have mirrored : ∀ b, G1 (neg b) = conjM (G1 b) ∧ G2 (neg b) = conjM (G2 b) ∧ G3 (neg b) = conjM (G3 b) := by
      intro b
      have e1 : asA Q deg X (neg b) = conjM (asA Q deg X b) := by
        unfold asA
        rw [funext fun g => (cj b g).1, funext fun g => (cj b g).2.1, asX_conj]
      have e2 : avA Q deg X (neg b) = conjM (avA Q deg X b) := by
        unfold avA
        rw [funext fun g => (cj b g).2.1, ltX_conj]
      have e3 : yA Q deg X (neg b) = conjM (yA Q deg X b) := by
        unfold yA
        rw [funext fun g => (cj b g).2.2, ltX_conj]
      simp only [hG1, hG2, hG3, e1, e2, e3]
      exact ⟨conjM_gram _, conjM_gram _, conjM_gram _⟩
    -- the loop over the packets
    have packets_spec := loop_spec (f := fun X P' => _CellFormPart3._xk_diagonal.packet M flag c
        (entries α neg (fun a => (gr a).1) P') X)
      (fun pre Y => EnclosesMat Y.1 (sumS M c G1 (pre.map (withNeg α neg)).flatten) ∧
        EnclosesMat Y.2 (sumV M c G2 G3 (pre.map (withNeg α neg)).flatten) ∧
        ∀ j, ∀ a ∈ (pre.map (withNeg α neg)).flatten, (lit M ((c j a).1 : ℝ)).IsFin ∧
          (lit M ((c j a).2.1 : ℝ)).IsFin ∧ (lit M ((c j a).2.2 : ℝ)).IsFin) packets
      (by
        intro pre P' Y r' hP' inv hr' fr'
        have inU : ∀ b ∈ P', b ∈ upper α := fun b hb =>
          cut.mem_iff.1 (List.mem_flatten.2 ⟨P', hP', hb⟩)
        have hL : ∀ e ∈ entries α neg (fun a => (gr a).1) P', EnclosesMat e.2.s (G1 e.1) ∧
            EnclosesMat e.2.v (G2 e.1) ∧ (flag = true → EnclosesMat e.2.y (G3 e.1)) := by
          intro e he
          rcases List.mem_append.1 he with he | he
          · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 he
            exact computed b (inU b hb)
          · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 he
            have cb := computed b (inU b (List.mem_filter.1 hb).1)
            obtain ⟨m1, m2, m3⟩ := mirrored b
            refine ⟨?_, ?_, fun hf => ?_⟩
            · change EnclosesMat (conjB (gr b).1.s) (G1 (neg b))
              rw [m1]; exact conjB_encloses cb.1
            · change EnclosesMat (conjB (gr b).1.v) (G2 (neg b))
              rw [m2]; exact conjB_encloses cb.2.1
            · change EnclosesMat (conjB (gr b).1.y) (G3 (neg b))
              rw [m3]; exact conjB_encloses (cb.2.2 hf)
        obtain ⟨a1, a2, a3⟩ := packet_spec cpos conly hL hr' fr' inv.1 inv.2.1
        rw [entries_fst] at a1 a2 a3
        have e : ((pre ++ [P']).map (withNeg α neg)).flatten =
            (pre.map (withNeg α neg)).flatten ++ withNeg α neg P' := by simp
        rw [e, sumS_append, sumV_append]
        refine ⟨a1, a2, fun j a ha => ?_⟩
        rcases List.mem_append.1 ha with ha | ha
        · exact inv.2.2 j a ha
        · exact a3 j a ha)
    have zero : (BallOf.point (k := .complex) (float64Zero, float64Zero)).Encloses 0 :=
      (zeroState_spec 1 0 (fun _ => 0)).1.1 0 0
    have start := (packets_spec [] _ _ hXt fX).2 ⟨fun _ _ => by simpa [sumS] using zero,
      fun _ _ => by simpa [sumV] using zero, fun _ a ha => by simp at ha⟩
    rw [List.nil_append] at start
    have cover := packets_cover α neg inj hneg packets cut
    obtain ⟨eXs, eXv, -⟩ := start
    -- the exact `E` of each mode
    have E_eq : ∀ j, own j = true → stored j = none → xkE Q deg X M (cf j) (Sx j) (Vx j) =
        (uX (Sx j) (Vx j))ᴴ * ((unflat (sumS M c G1 (packets.map (withNeg α neg)).flatten) j +
          scatter (Fin.castAdd (3 * nV Q)) (Fin.castAdd (3 * nV Q))
            (unflat (sumV M c G2 G3 (packets.map (withNeg α neg)).flatten) j)) * uX (Sx j) (Vx j)) := by
      intro j ho hn
      rw [← formed j ho hn]
      have es : unflat (sumS M c G1 (packets.map (withNeg α neg)).flatten) j =
          ∑ a, (ctil M (c j a).1 : ℂ) • G1 a := by
        ext u v
        simp only [unflat, sumS, Matrix.of_apply, Equiv.symm_apply_apply, Matrix.sum_apply, Matrix.smul_apply,
          smul_eq_mul]
        exact list_sum_perm cover _
      have ev : unflat (sumV M c G2 G3 (packets.map (withNeg α neg)).flatten) j =
          ∑ a, ((ctil M (c j a).2.1 : ℂ) • G2 a + (ctil M (c j a).2.2 : ℂ) • G3 a) := by
        ext u v
        simp only [unflat, sumV, Matrix.of_apply, Equiv.symm_apply_apply, Matrix.sum_apply, Matrix.add_apply,
          Matrix.smul_apply, smul_eq_mul]
        exact list_sum_perm cover _
      rw [es, ev]
      rfl
    -- the loop over the modes
    have modes_spec := loop_spec (f := fun S' j => _CellFormPart3._xk_diagonal.mode P S' part j Q (stored j)
        Xt.1.1 Xt.1.2 (Sm j) (Vm j) (num j))
      (fun pre S' => Adds S S' (pre.map fun j => modeTerm P part j Q (xkE Q deg X M (cf j) (Sx j) (Vx j)) (num j)
          (Sx j) (Vx j)).sum ∧ S'.Fy = S.Fy ∧ S'.H = S.H ∧ S'.touched = S.touched) ((List.finRange J).filter own)
      (by
        intro pre j Y r' hj inv hr' fr'
        have ho : own j = true := (List.mem_filter.1 hj).2
        obtain ⟨a1, a2, a3, a4⟩ := mode_spec (hx j) hr' fr' eXs eXv (hS j) (hV j) (E_eq j ho)
          (fun G hG => hst j G ho hG ws wv rfl)
        refine ⟨?_, a2.trans inv.2.1, a3.trans inv.2.2.1, a4.trans inv.2.2.2⟩
        rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        exact inv.1.trans a1)
    have done := (modes_spec [] _ _ hT fT).2 ⟨Adds.refl S, rfl, rfl, rfl⟩
    rw [List.nil_append, sum_map_filter_ite, ← Fin.sum_univ_def] at done
    obtain ⟨adds, yy, HH, tt⟩ := done
    have herm : Herm (∑ j, if own j then modeTerm P part j Q (xkE Q deg X M (cf j) (Sx j) (Vx j)) (num j) (Sx j)
        (Vx j) else 0) := by
      refine Herm.sum _ fun j _ => ?_
      split_ifs
      swap
      · exact Herm.zero
      refine Herm.add (herm_fTerm _ _ (xkE_herm _ _ _ _ _ _ _)) ?_
      cases part with
      | AB => exact herm_xkTerm _ _ _ _ _ _
      | A => exact Herm.zero
      | B => exact Herm.zero
    have value : ∀ v y, (∑ j, if own j then modeTerm P part j Q (xkE Q deg X M (cf j) (Sx j) (Vx j)) (num j) (Sx j)
          (Vx j) else 0).value v y =
        ∑ j, if own j then -(lossSum Q deg X (fun a => ctil M (cf j a).1) (fun a => ctil M (cf j a).2.1)
            (fun a => ctil M (cf j a).2.2) (Sx j) (Vx j) (v ∘ P.x j)) +
          xkPart P part j Q (num j) (Sx j) (Vx j) v y else 0 := by
      intro v y
      rw [value_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      swap
      · exact Form.value_zero _ _
      have first : (fTerm (P.x j) (P.x j) (-1) (xkE Q deg X M (cf j) (Sx j) (Vx j)) : Form n J d).value v y =
          -(lossSum Q deg X (fun a => ctil M (cf j a).1) (fun a => ctil M (cf j a).2.1)
            (fun a => ctil M (cf j a).2.2) (Sx j) (Vx j) (v ∘ P.x j)) := by
        rw [value_fTerm, ← qf_xkE, qf]
        push_cast; ring
      unfold modeTerm xkPart
      rw [value_add, first]
      cases part with
      | AB => rfl
      | A => simp [Form.value_zero]
      | B => simp [Form.value_zero]
    refine ⟨ws, wv, rfl, wpos, vpos, test.1, test.2, _, rfl, adds, herm, yy, HH, tt, value, fun low v y => ?_⟩
    rw [value]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with ho
    swap
    · exact le_rfl
    refine add_le_add (neg_le_neg ?_) le_rfl
    unfold lossSum
    refine Finset.sum_le_sum fun a _ => ?_
    have L := low j ho a
    exact add_le_add (add_le_add
      (mul_le_mul_of_nonneg_right (le_ctil M L.1) (sq_nonneg' _))
      (mul_le_mul_of_nonneg_right (le_ctil M L.2.1) (sq_nonneg' _)))
      (mul_le_mul_of_nonneg_right (le_ctil M L.2.2) (sq_nonneg' _))

/-- There is a result without a report, for at most `2^29` harmonics, if the factors of the smallest weights that are
converted can be written as doubles. -/
theorem _CellFormPart3._xk_diagonal.exists_result [CellCalls.Total] (P : Places n J) (M : ArithModel) (S : BallForm n J d) (part : Part)
    (Q deg : ℕ) (flag : Bool) (I : Fin h → Tails k (nF Q deg) (nS Q)) (α : Fin h → ℤ × ℤ) (neg : Fin h → Fin h)
    (packets : List (List (Fin h))) (tgt : Fin J → Fin h → Target) (r_low theta : ℚ) (m : ℤ)
    (Sm : ∀ j, BallMat .complex (9 * nS Q) (d j + P.z j)) (Vm : ∀ j, BallMat .complex (3 * nV Q) (d j + P.z j))
    (stored : ∀ j, Option (BallMat .complex (P.z j) (P.z j))) (num : Fin J → XkNums) (own : Fin J → Bool)
    (few : h ≤ 2 ^ 29)
    (fin : ∀ j, own j = true → ∀ a, let c := factors r_low theta m (1 / 2 ^ 30) (1 / 2 ^ 30) (tgt j a)
      (lit M (c.1 : ℝ)).IsFin ∧ (lit M (c.2.1 : ℝ)).IsFin ∧ (lit M (c.2.2 : ℝ)).IsFin) :
    ∃ out, out ∈ _CellFormPart3._xk_diagonal P M S part Q deg flag I α neg packets tgt r_low theta m Sm Vm stored num
      own ∧ out.2 = false := by
  unfold _CellFormPart3._xk_diagonal
  by_cases hA : part.hasA = false
  · rw [if_pos hA]
    exact ⟨_, rfl, rfl⟩
  rw [if_neg hA]
  have hw : Weights (h := h) fun _ => 1 / 2 ^ 30 := fun _ => ⟨0, by simp⟩
  have test : ∑ _a : Fin h, (1 / 2 ^ 30 : ℚ) ≤ 19 / 20 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (h : ℚ) ≤ 2 ^ 29 := by exact_mod_cast few
    calc (h : ℚ) * (1 / 2 ^ 30) ≤ 2 ^ 29 * (1 / 2 ^ 30) := mul_le_mul_of_nonneg_right this (by positivity)
      _ ≤ 19 / 20 := by norm_num
  have grams : ∀ a, ∃ o, o ∈ _CellFormPart3._xk_diagonal.tail_gram_matrices Q flag
      (tailMap (Q + deg + 3) (Q + deg + 1) (Q + 1)) (tailMap (Q + deg + 3) (Q + deg + 1) Q) (I a) ∧ o.2 = false :=
    fun a => tail_grams_exists _ _ _ _ _
  choose gr hgr fgr using grams
  set c := coeff own stored r_low theta m tgt (fun _ => 1 / 2 ^ 30) (fun _ => 1 / 2 ^ 30) with hc
  have finc : ∀ j a, (lit M ((c j a).1 : ℝ)).IsFin ∧ (lit M ((c j a).2.1 : ℝ)).IsFin ∧
      (lit M ((c j a).2.2 : ℝ)).IsFin := by
    intro j a
    simp only [hc, coeff]
    split_ifs with hf
    · rw [Bool.and_eq_true] at hf
      exact fin j hf.1 a
    · have z : (lit M ((0 : ℚ) : ℝ)).IsFin := by
        rw [Rat.cast_zero]; exact (lit_val M (by rw [abs_zero]; exact omegaMax_nonneg)).1
      exact ⟨z, z, z⟩
  obtain ⟨Xt, hXt, fX⟩ := loop_exists (f := fun X P' => _CellFormPart3._xk_diagonal.packet M flag c
      (entries α neg (fun a => (gr a).1) P') X) packets (fun Y P' _ => packet_exists M flag c _ Y finc)
    (fun _ _ => BallOf.point (k := .complex) (float64Zero, float64Zero),
      fun _ _ => BallOf.point (k := .complex) (float64Zero, float64Zero))
  obtain ⟨T, hT, fT⟩ := loop_exists (f := fun S' j => _CellFormPart3._xk_diagonal.mode P S' part j Q (stored j)
      Xt.1.1 Xt.1.2 (Sm j) (Vm j) (num j)) ((List.finRange J).filter own)
    (fun Y j _ => mode_exists P Y part j Q _ _ _ _ _ _) S
  have faults : (upper α).any (fun a => (gr a).2) = false := List.any_eq_false.2 fun a _ => by simp [fgr a]
  refine ⟨(⟨T.1, some (fun _ => 1 / 2 ^ 30, fun _ => 1 / 2 ^ 30)⟩, false), ?_, rfl⟩
  refine Prog.mem_bind.2 ⟨_, hw, Prog.mem_bind.2 ⟨_, hw, Prog.mem_bind.2 ⟨(), ⟨test, test⟩, ?_⟩⟩⟩
  refine Prog.mem_bind.2 ⟨gr, hgr, Prog.mem_bind.2 ⟨Xt, hXt, Prog.mem_bind.2 ⟨T, hT, ?_⟩⟩⟩
  rw [Prog.mem_pure, faults, fX, fT]
  rfl

/-! ## Added by the second reader

The second reader's own work, read since by a further reader: one corollary of `lg_tables`, small cases worked by
hand, and examples that the hypotheses can hold together. -/

/-! ### `lg_tables` with the integrals of the page -/

/-- **`low` and `full` enclose `M(s, c; p, q)`.** The hypothesis `hm` is conclusion 1 of the contract of
`FieldMultiplier.__call__`. `low` has the rows `(s, p)` and the columns `(c, q)` with `q` of degree `< Q`; `full` the
rows `(c, p)` and the columns `(s, q)`. -/
theorem _CellFormPart2.lg_tables.encloses_integrals (Q : ℕ) (mult : Fin 9 → BallMat k (nS Q) (nS Q)) {out}
    (h : out ∈ _CellFormPart2.lg_tables Q mult) (fault : out.2 = false) {k' : Kind} {deg : ℕ}
    (f : Fin 9 → Fin (deg + 1) → Fin (deg + 1) → NumOf k') (P Qz b cz : ℕ → Polynomial ℝ) (x : ℕ)
    (r1 r2 z1 z2 : ℝ)
    (hm : ∀ g (p q : Fin (nS Q)), (mult g p q).Encloses
      (cells.field_products.cellIntegral f P Qz b cz x r1 r2 z1 z2 g (finProdFinEquiv.symm p).1
        (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2)) :
    (∀ (s : Fin 9) (c : Fin 3) (p : Fin (nS Q)) (q : Fin (nV Q)),
      (out.1.1 (finProdFinEquiv (s, p)) (finProdFinEquiv (c, q))).Encloses
        (lgIntegral f P Qz b cz x r1 r2 z1 z2 s c p (lowv Q q))) ∧
    (∀ (s : Fin 9) (c : Fin 3) (p q : Fin (nS Q)),
      (out.1.2 (finProdFinEquiv (c, p)) (finProdFinEquiv (s, q))).Encloses
        (lgIntegral f P Qz b cz x r1 r2 z1 z2 s c p q)) := by
  have C := _CellFormPart2.lg_tables.contract Q mult h fault
    (mG := fun g => Matrix.of fun p q => cells.field_products.cellIntegral f P Qz b cz x r1 r2 z1 z2 g
      (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2)
    hm
  have E : ∀ (s : Fin 9) (c : Fin 3) (p q : Fin (nS Q)),
      lgExact (fun g => Matrix.of fun p q => cells.field_products.cellIntegral f P Qz b cz x r1 r2 z1 z2 g
        (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2)
        s c p q = lgIntegral f P Qz b cz x r1 r2 z1 z2 s c p q := fun s c p q =>
    _CellFormPart2.lg_tables.integrals f P Qz b cz x r1 r2 z1 z2 c s _ _ _ _
  refine ⟨fun s c p q => ?_, fun s c p q => ?_⟩
  · have := C.1 (finProdFinEquiv (s, p)) (finProdFinEquiv (c, q))
    simp only [lgLow, Matrix.of_apply, Equiv.symm_apply_apply] at this
    rwa [E] at this
  · have := C.2 (finProdFinEquiv (c, p)) (finProdFinEquiv (s, q))
    simp only [lgFull, Matrix.of_apply, Equiv.symm_apply_apply] at this
    rwa [E] at this

section examples

open Polynomial

/-! ### The hypotheses can hold together -/

/-- `_own_terms.contract`, for all exact matrices. -/
example  [CellCalls.Total](M : ArithModel) (f : OwnFlags) (nm : OwnNums) {b z r : ℕ} (K : Matrix (Fin b) (Fin z) ℂ) (X : OwnX b z r) :
    ∃ (K0 : BallMat .complex b z)
      (g : OwnGeo .complex .complex .complex .complex .complex .complex .complex .complex .complex b z r)
      (out : OwnOut b z r × Bool), EnclosesMat K0 K ∧ g.Encloses X ∧
        out ∈ _CellFormPart2._own_terms M f nm (_CellFormPart2._substitution M K0) g ∧ out.2 = false := by
  have u : ∀ {p q : ℕ} (Y : Matrix (Fin p) (Fin q) ℂ),
      EnclosesMat (k := .complex) (fun _ _ => .unknown .complex) Y := fun _ _ _ =>
    BallOf.unknown_encloses .complex (fun h => by cases h)
  obtain ⟨out, h, fault⟩ := _CellFormPart2._own_terms.exists_result M f nm (b := b) (z := z) (r := r)
    (fun _ _ => .unknown .complex)
    (⟨fun _ _ => .unknown .complex, fun _ _ => .unknown .complex, fun _ _ => .unknown .complex,
      fun _ _ => .unknown .complex, fun _ _ => .unknown .complex, fun _ _ => .unknown .complex,
      fun _ _ => .unknown .complex, fun _ _ => .unknown .complex, fun _ _ => .unknown .complex⟩ :
      OwnGeo .complex .complex .complex .complex .complex .complex .complex .complex .complex b z r)
  exact ⟨_, _, out, u K, ⟨u _, u _, u _, u _, u _, u _, u _, u _, u _⟩, h, fault⟩

/-- `_xk_diagonal.contract`: one harmonic `(0, 0)`, every target a mode with `beta = 1`, nothing stored. All its
hypotheses hold, and also the one of its last statement (no factor below `2^-1023`). -/
example  [CellCalls.Total](P : Places n J) (hP : P.Good) (M : ArithModel) (S : BallForm n J d) (Q deg : ℕ) (num : Fin J → XkNums) :
    ∃ (I : Fin 1 → Tails .complex (nF Q deg) (nS Q)) (Sm : ∀ j, BallMat .complex (9 * nS Q) (d j + P.z j))
      (Vm : ∀ j, BallMat .complex (3 * nV Q) (d j + P.z j)) (out : XkOut n J d 1 × Bool),
      out ∈ _CellFormPart3._xk_diagonal P M S .AB Q deg false I (fun _ => (0, 0)) id [[0]] (fun _ _ => .mode 1 1) 1
        (1 / 2) 1 Sm Vm (fun _ => none) num (fun _ => true) ∧ out.2 = false ∧
      ∃ ws wv, out.1.w = some (ws, wv) ∧
        (∀ a : Fin 1, (2 : ℝ) ^ (-1023 : ℤ) ≤ ((factors 1 (1 / 2) 1 (ws a) (wv a) (.mode 1 1)).1 : ℝ) ∧
          (2 : ℝ) ^ (-1023 : ℤ) ≤ ((factors 1 (1 / 2) 1 (ws a) (wv a) (.mode 1 1)).2.1 : ℝ)) ∧
        ∃ Δ : Form n J d, Adds S out.1.state Δ ∧ Herm Δ := by
  have big : ∀ x : ℚ, 0 ≤ x → x ≤ 2 ^ 30 → (lit M (x : ℝ)).IsFin := by
    intro x x0 x1
    refine (lit_val M ?_).1
    have a : (x : ℝ) ≤ 2 ^ 30 := by exact_mod_cast x1
    have b : (2 : ℝ) ^ 30 ≤ omegaMax := by
      unfold omegaMax
      have c : (2 : ℝ) ^ (971 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have e : (2 : ℝ) ^ (30 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have t : (2 : ℝ) ^ (1024 : ℤ) = 2 ^ (1023 : ℤ) * 2 := by
        rw [show (1024 : ℤ) = 1023 + 1 by norm_num, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
      have e' : (2 : ℝ) ^ (30 : ℤ) = 2 ^ (30 : ℕ) := zpow_natCast 2 30
      rw [t, ← e']
      revert c e
      generalize (2 : ℝ) ^ (971 : ℤ) = A
      generalize (2 : ℝ) ^ (1023 : ℤ) = B
      generalize (2 : ℝ) ^ (30 : ℤ) = C
      intro c e
      linarith
    rw [abs_of_nonneg (by exact_mod_cast x0)]
    exact a.trans b
  have u : ∀ {p q : ℕ} (Y : Matrix (Fin p) (Fin q) ℂ),
      EnclosesMat (k := .complex) (fun _ _ => .unknown .complex) Y := fun _ _ _ =>
    BallOf.unknown_encloses .complex (fun h => by cases h)
  set I : Fin 1 → Tails .complex (nF Q deg) (nS Q) := fun _ =>
    ⟨fun _ _ _ => .unknown .complex, fun _ _ _ => .unknown .complex, fun _ _ _ => .unknown .complex⟩
  set Sm : ∀ j, BallMat .complex (9 * nS Q) (d j + P.z j) := fun _ _ _ => .unknown .complex
  set Vm : ∀ j, BallMat .complex (3 * nV Q) (d j + P.z j) := fun _ _ _ => .unknown .complex
  obtain ⟨out, ran, fault⟩ := _CellFormPart3._xk_diagonal.exists_result P M S .AB Q deg false I (fun _ => (0, 0)) id
    [[0]] (fun _ _ => .mode 1 1) 1 (1 / 2) 1 Sm Vm (fun _ => none) num (fun _ => true) (by norm_num)
    (fun _ _ _ => by
      simp only [factors]
      exact ⟨big _ (by norm_num) (by norm_num), big _ (by norm_num) (by norm_num), big 0 le_rfl (by norm_num)⟩)
  have C := (_CellFormPart3._xk_diagonal.contract P M S .AB Q deg false I (fun _ => (0, 0)) id [[0]]
    (fun _ _ => .mode 1 1) 1 (1 / 2) 1 Sm Vm (fun _ => none) num (fun _ => true)
    (X := fun _ => ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩) (fun _ => ⟨fun _ => u _, fun _ => u _, fun _ => u _⟩)
    (Sx := fun _ => 0) (fun _ => u _) (Vx := fun _ => 0) (fun _ => u _)
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ => by simp)
    (fun _ _ => by
      have z : ∀ {p q : ℕ}, (0 : Matrix (Fin p) (Fin q) ℂ) = conjM 0 := fun {p q} => by
        ext i j; simp [conjM]
      exact ⟨z, z, z⟩)
    (by decide) (fun _ _ _ _ _ _ h => by cases h) (fun j => hP.x_injective j) (by norm_num) (by norm_num)
    (fun _ _ _ => ⟨one_pos, one_pos⟩) ran fault (fun _ _ _ h => by cases h)).2 rfl
  obtain ⟨ws, wv, hw, wpos, vpos, sw, sv, Δ, -, adds, herm, -⟩ := C
  refine ⟨I, Sm, Vm, out, ran, fault, ws, wv, hw, fun a => ?_, Δ, adds, herm⟩
  have one : ∀ w : Fin 1 → ℚ, (∀ a, 0 < w a) → ∑ a, w a ≤ 19 / 20 → 0 < (w a : ℝ) ∧ (w a : ℝ) ≤ 1 := by
    intro w p s
    rw [Fin.sum_univ_one, Subsingleton.elim (0 : Fin 1) a] at s
    have s' : (w a : ℝ) ≤ ((19 / 20 : ℚ) : ℝ) := by exact_mod_cast s
    exact ⟨by exact_mod_cast p a, s'.trans (by norm_num)⟩
  have q : (2 : ℝ) ^ (-1023 : ℤ) ≤ 1 / 4 := by
    have e : (2 : ℝ) ^ (-2 : ℤ) = 1 / 4 := by norm_num
    exact e ▸ zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨w0, w1⟩ := one ws wpos sw
  obtain ⟨v0, v1⟩ := one wv vpos sv
  simp only [factors]
  push_cast
  refine ⟨q.trans ?_, q.trans ?_⟩
  · rw [one_mul, div_le_div_iff₀ (by norm_num) w0]; linarith
  · rw [mul_one, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith

end examples

end Own

/-! ## The rows with multipliers -/

section Rows

open MeasureTheory
open scoped ComplexOrder

open NSOrbit NSOrbit.KitFloat Common Cells arith.backends MeasureTheory

open scoped Matrix ComplexOrder

variable {n J m p q R b nj nt G : ℕ} {d : Fin J → ℕ} {k : Kind}

/-! ## `_CellFormPart4.need` (lines 920-948) with `_cross_rows` (950-965) -/

/-- One batch of `need` (lines 938-948). `W z` is `W_rows` at the harmonic of pair `z`, `Wr z` the `O`-half of
`W_rows_r` (only with `with_r`), `phi z` the stacked test functions. -/
noncomputable def _CellFormPart4.need (M : ArithModel) (W : Fin b → BallMat .complex (2 * (3 * nj)) q)
    (Wr : Option (Fin b → BallMat .complex (3 * nj) q)) (phi : Fin b → BallMat .complex q (3 * nt)) :
    Prog (NeedOut b nj nt × Bool) := do
  let P ← arith.MatrixCalls.batch_plain M W phi
  let Pr ← needR M Wr phi
  pure (⟨fun z => _CellFormPart4._cross_rows M (halfPart (P.1 z) 0) true,
    fun z => _CellFormPart4._cross_rows M (halfPart (P.1 z) 1) false,
    Pr.1.map fun Q z => _CellFormPart4._cross_rows M (Q z) false⟩, P.2 || Pr.2)

/-- **`need`** (with `_cross_rows`), one batch, without a report. `W z` encloses the exact matrix `Wx z` and
`phi z c` encloses `Φ z c`. Let `Ψ z c` be the rows `ix_low_q` of `Φ z c`. Then for each pair `z`:
1. `row_W` encloses `F_{c+1} Ψ_{c+2} - F_{c+2} Ψ_{c+1}` with the blocks `F` of the `W`-half of `Wx`;
2. `row_O` encloses **minus** the same with the blocks of the `O`-half;
3. with `with_r`, `row_Or` encloses minus the same with the blocks of `W_rows_r`; without it there is no `row_Or`.
`need.meaning` says what these are as functions. -/
theorem _CellFormPart4.need.contract (M : ArithModel) {q1 Q1 : ℕ} (hq : q1 ≤ Q1)
    (W : Fin b → BallMat .complex (2 * (3 * nj)) (q1 * q1))
    (Wr : Option (Fin b → BallMat .complex (3 * nj) (q1 * q1)))
    (phi : Fin b → Fin 3 → BallMat k (Q1 * Q1) nt)
    {out : NeedOut b nj nt × Bool}
    (ran : out ∈ _CellFormPart4.need M W Wr (fun z => testPhi (phi z) (lowQ hq))) (fault : out.2 = false)
    {Wx : Fin b → Matrix (Fin (2 * (3 * nj))) (Fin (q1 * q1)) ℂ} (hW : ∀ z, EnclosesMat (W z) (Wx z))
    {Φ : Fin b → Fin 3 → Matrix (Fin (Q1 * Q1)) (Fin nt) ℂ} (hPhi : ∀ z c, EnclosesMat (phi z c) (Φ z c)) :
    (∀ z, EnclosesMat (out.1.W z) (rowsCrossMat (halfBlock (Wx z) 0) fun c => (Φ z c).submatrix (lowQ hq) id) ∧
      EnclosesMat (out.1.O z) (-rowsCrossMat (halfBlock (Wx z) 1) fun c => (Φ z c).submatrix (lowQ hq) id)) ∧
    (∀ Wr' (Wrx : Fin b → Matrix (Fin (3 * nj)) (Fin (q1 * q1)) ℂ), Wr = some Wr' →
      (∀ z, EnclosesMat (Wr' z) (Wrx z)) → ∃ Or, out.1.Or = some Or ∧
        ∀ z, EnclosesMat (Or z) (-rowsCrossMat (compBlock (Wrx z)) fun c => (Φ z c).submatrix (lowQ hq) id)) ∧
    (Wr = none → out.1.Or = none) := by
  simp only [_CellFormPart4.need, Prog.mem_bind] at ran
  obtain ⟨P, hP, Pr, hPr, e⟩ := ran
  rw [Prog.mem_pure] at e
  subst e
  simp only [Bool.or_eq_false_iff] at fault
  have hphi : ∀ z, EnclosesMat (testPhi (phi z) (lowQ hq)) (phiMat fun c => (Φ z c).submatrix (lowQ hq) id) :=
    fun z => testPhi_encloses (hPhi z) _
  refine ⟨fun z => ?_, fun Wr' Wrx hsome hWr => ?_, fun hnone => ?_⟩
  · have prod := (arith.MatrixCalls.batch_plain.contract M hP Wx _
      (fun z => arith.MatrixCalls.enclosesLowMat_of_enclosesMat (hW z))
      (fun z => arith.MatrixCalls.enclosesLowMat_of_enclosesMat (hphi z)) z).1
    have blocks : ∀ (w : Fin 2) fc pc, EnclosesMat (compPart (halfPart (P.1 z) w) fc pc)
        (halfBlock (Wx z) w fc * (Φ z pc).submatrix (lowQ hq) id) := by
      intro w fc pc j t
      have := prod (finProdFinEquiv (w, finProdFinEquiv (fc, j))) (finProdFinEquiv (pc, t))
      simpa only [compPart, halfPart, halfBlock, phiMat, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.of_apply,
        Equiv.symm_apply_apply, id] using this
    exact ⟨(cross_encloses M (blocks 0)).1, (cross_encloses M (blocks 1)).2⟩
  · subst hsome
    simp only [needR, Prog.mem_bind, Prog.mem_pure] at hPr
    obtain ⟨r, hr, e⟩ := hPr
    subst e
    refine ⟨_, rfl, fun z => (cross_encloses M fun fc pc j t => ?_).2⟩
    have := (arith.MatrixCalls.batch_plain.contract M hr Wrx _
      (fun z => arith.MatrixCalls.enclosesLowMat_of_enclosesMat (hWr z))
      (fun z => arith.MatrixCalls.enclosesLowMat_of_enclosesMat (hphi z)) z).1
      (finProdFinEquiv (fc, j)) (finProdFinEquiv (pc, t))
    simpa only [compPart, compBlock, phiMat, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.of_apply,
      Equiv.symm_apply_apply, id] using this
  · subst hnone
    simp only [needR, Prog.mem_pure] at hPr
    subst hPr
    rfl

/-- There is a result without a report, under the three size tests of `short_product_batch`. -/
theorem _CellFormPart4.need.exists_result (M : ArithModel) (W : Fin b → BallMat .complex (2 * (3 * nj)) q)
    (Wr : Option (Fin b → BallMat .complex (3 * nj) q)) (phi : Fin b → BallMat .complex q (3 * nt))
    (depth : q < 2 ^ 20) (count : b < 65536) (cols : 3 * nt ≤ 2097120) :
    ∃ out, out ∈ _CellFormPart4.need M W Wr phi ∧ out.2 = false := by
  obtain ⟨P, hP⟩ := arith.MatrixCalls.batch_plain.exists_result M W phi depth count cols
  have second : ∃ Pr, (Pr, false) ∈ needR M Wr phi := by
    cases Wr with
    | none => exact ⟨none, rfl⟩
    | some Wr =>
      obtain ⟨r, hr⟩ := arith.MatrixCalls.batch_plain.exists_result M Wr phi depth count cols
      exact ⟨some r, Prog.mem_bind.2 ⟨_, hr, rfl⟩⟩
  obtain ⟨Pr, hPr⟩ := second
  exact ⟨_, Prog.mem_bind.2 ⟨_, hP, Prog.mem_bind.2 ⟨_, hPr, rfl⟩⟩, rfl⟩

/-- The hypotheses of `need.contract` can hold together. -/
example (M : ArithModel) {q1 Q1 : ℕ} (hq : q1 ≤ Q1)
    (Wx : Fin b → Matrix (Fin (2 * (3 * nj))) (Fin (q1 * q1)) ℂ)
    (Φ : Fin b → Fin 3 → Matrix (Fin (Q1 * Q1)) (Fin nt) ℂ) (depth : q1 * q1 < 2 ^ 20) (count : b < 65536)
    (cols : 3 * nt ≤ 2097120) :
    ∃ (W : Fin b → BallMat .complex _ _) (phi : Fin b → Fin 3 → BallMat .complex _ _) (out : NeedOut b nj nt × Bool),
      out ∈ _CellFormPart4.need M W none (fun z => testPhi (phi z) (lowQ hq)) ∧ out.2 = false ∧
      (∀ z, EnclosesMat (W z) (Wx z)) ∧ ∀ z c, EnclosesMat (phi z c) (Φ z c) := by
  obtain ⟨out, h, f⟩ := _CellFormPart4.need.exists_result M (fun (_ : Fin b) _ _ => .unknown .complex) none
    (fun z => testPhi (nt := nt) (k := .complex) (N := Q1 * Q1) (fun _ _ _ => .unknown .complex) (lowQ hq))
    depth count cols
  exact ⟨_, fun _ _ _ _ => .unknown .complex, out, h, f, fun _ => unknownC_encloses _,
    fun _ _ => unknownC_encloses _⟩

/-! ## `_CellFormPart4.rows_against` (lines 973-983) -/

/-- One entry of the list of `rows_against`, after `need` (lines 979-981): `R* X`, conjugate transpose. -/
def _CellFormPart4.rows_against (s : Sizes) {w c : ℕ} (rowW rowO : BallMat .complex s.all w)
    (X : BallMat .complex s.low c) : Prog (BallMat .complex w c × Bool) :=
  calls.hm (rowsLow s rowW rowO) X

/-- **`rows_against`**, one target, without a report: the result encloses `R* X`, where `R` has the rows of `row_W` of
degrees `≤ Q` and below them those of `row_O` of degrees `≤ Q - 1`. So for the multipliers `u` and `x`:
`u* (R* X) x = (R_W u)* (X_Ω x) + (R_O u)* (X_V x)`, with the conjugate on the side of the rows.
`rows_against.integral` says that this is the integral. Calls of `CellCalls` used: `hm`. -/
theorem _CellFormPart4.rows_against.contract (s : Sizes) {w c : ℕ} (rowW rowO : BallMat .complex s.all w)
    (X : BallMat .complex s.low c) {out : BallMat .complex w c × Bool}
    (ran : out ∈ _CellFormPart4.rows_against s rowW rowO X) (fault : out.2 = false)
    {RW RO : Matrix (Fin s.all) (Fin w) ℂ} (hW : EnclosesMat rowW RW) (hO : EnclosesMat rowO RO)
    {Xx : Matrix (Fin s.low) (Fin c) ℂ} (hX : EnclosesMat X Xx) :
    EnclosesMat out.1 ((lowMat s RW RO)ᴴ * Xx) ∧
    ∀ (u : Fin w → ℂ) (x : Fin c → ℂ), star u ⬝ᵥ (((lowMat s RW RO)ᴴ * Xx) *ᵥ x) =
      star (RW.submatrix (lowPlaces s.Q1_jr s.Q1_jz) id *ᵥ u) ⬝ᵥ (Xx.submatrix (Fin.castAdd _) id *ᵥ x) +
      star (RO.submatrix (lowPlaces s.Q_jr s.Q_jz) id *ᵥ u) ⬝ᵥ (Xx.submatrix (Fin.natAdd _) id *ᵥ x) := by
  unfold _CellFormPart4.rows_against at ran
  refine ⟨CellCalls.hm_ok _ _ _ ran fault _ _ (rowsLow_encloses s hW hO) hX, fun u x => ?_⟩
  rw [dot_gram]
  unfold dotProduct
  rw [Fin.sum_univ_add]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_
  · simp only [lowMat, vcatM_castAdd, Matrix.mulVec, dotProduct, Pi.star_apply,
      Matrix.submatrix_apply, id]
  · simp only [lowMat, vcatM_natAdd, Matrix.mulVec, dotProduct, Pi.star_apply,
      Matrix.submatrix_apply, id]

theorem _CellFormPart4.rows_against.exists_result [CellCalls.Total] (s : Sizes) {w c : ℕ} (rowW rowO : BallMat .complex s.all w)
    (X : BallMat .complex s.low c) : ∃ T, (T, false) ∈ _CellFormPart4.rows_against s rowW rowO X := by
  obtain ⟨T, h⟩ := calls.hm.exists_result (rowsLow s rowW rowO) X
  exact ⟨T, h⟩

/-- The hypotheses of `rows_against.contract` can hold together. -/
example  [CellCalls.Total](s : Sizes) {w c : ℕ} (RW RO : Matrix (Fin s.all) (Fin w) ℂ) (Xx : Matrix (Fin s.low) (Fin c) ℂ) :
    ∃ (rowW rowO : BallMat .complex s.all w) (X : BallMat .complex s.low c) (out : BallMat .complex w c × Bool),
      out ∈ _CellFormPart4.rows_against s rowW rowO X ∧ out.2 = false ∧ EnclosesMat rowW RW ∧
      EnclosesMat rowO RO ∧ EnclosesMat X Xx := by
  obtain ⟨T, h⟩ := _CellFormPart4.rows_against.exists_result s (w := w) (c := c) (fun _ _ => .unknown .complex)
    (fun _ _ => .unknown .complex) (fun _ _ => .unknown .complex)
  exact ⟨_, _, _, (T, false), h, rfl, unknownC_encloses _, unknownC_encloses _, unknownC_encloses _⟩

/-! ## Steps of `row_terms` -/

private lemma cross_spec {s : Sizes} {R N : ℕ} {A : SeenMode s R N} {x : SeenExact s R N} (h : A.Encloses x)
    {out : BallMat .complex R N × Bool} (ran : out ∈ _CellFormPart4.rows_against s A.rowW A.rowO A.OmV)
    (fault : out.2 = false) : EnclosesMat out.1 x.cross :=
  (_CellFormPart4.rows_against.contract s _ _ _ ran fault h.1 h.2.1 h.2.2).1

section rows

variable {P : Places n J} {s : Sizes} {i : Fin J}

/-! ## `_CellFormPart4.row_terms` (lines 1115-1180) -/

/-- Lines 1157-1161 for one mode of another block: `R (Ω w)` at `(u_i, η)` and its adjoint. -/
noncomputable def rowsPortStep (S : BallForm n J d) (A : RowsOwn P d s i) (a : Fin A.m) :
    Prog (BallForm n J d × Bool) := do
  let Y ← calls.mm (A.seen a).OmV (A.w a)
  let X ← _CellFormPart4.rows_against s (A.seen a).rowW (A.seen a).rowO Y.1
  let S' ← symIntoStep S (P.u i) (A.colsW a) X.1
  pure (S'.1, Y.2 || X.2 || S'.2)

/-- Lines 1127-1133 and 1150-1166 for an own row mode. -/
noncomputable def _CellFormPart4.row_terms.own (S : BallForm n J d) (A : RowsOwn P d s i) :
    Prog (BallForm n J d × Bool) := do
  let s1 ← addRowStep P S i i A.own
  let s2 ← multStep s1.1 A
  let s3 ← loopM (fun S' a => rowsPortStep S' A a) (List.finRange A.m) (s2.1, s1.2 || s2.2)
  loopM (fun S' g => nearStep S' A g) (List.finRange A.nnear) s3

/-! ### A row of another block (lines 1167-1180) -/

/-- Lines 1167-1180 for a row mode of another block. With `m = 0` (no own mode seen) nothing happens. -/
noncomputable def _CellFormPart4.row_terms.other (M : ArithModel) (S : BallForm n J d) (A : SourceRow P d s) :
    Prog (BallForm n J d × Bool) :=
  if A.m = 0 then pure (S, false) else do
    let cross ← Prog.each fun a =>
      _CellFormPart4.rows_against s (A.seen a).rowW (A.seen a).rowO (A.seen a).OmV
    let cl ← cells.band_closing.closing_factor M CellCalls.ar CellCalls.dispatch CellCalls.smw A.Mcl
    let ports ← Prog.each fun b => calls.mm (cross (A.sel b)).1 (A.w b)
    let Mrho ← calls.mm A.Mcl A.rho
    let rest ← portRest cl.1 A.colsW A.colsU (sumM M fun b => (ports b).1) Mrho.1
    let Y ← Prog.each fun a => calls.mm cl.1 (cross a).1
    let f ← shareFactor cl.2.1
    let S1 ← _CellFormPart2.subtract_square P A.js M S (fun a => (Y a).1) rest.1.w rest.1.cols f ∅ false
    pure (S1.1, anyFlag (fun a => (cross a).2) || cl.2.2 || anyFlag (fun b => (ports b).2) || Mrho.2 || rest.2 ||
      anyFlag (fun a => (Y a).2) || S1.2)

/-- `_CellFormPart4.row_terms` as far as it changes the form. `.own`: an own row mode, in every part (part A:
`partB = false` and no ports). `.other`: a row mode of another block in part AB. For part B the ports and the rows of
other blocks are in `_row_terms_part_B`. -/
noncomputable def _CellFormPart4.row_terms (M : ArithModel) (S : BallForm n J d) :
    RowCase P d s → Prog (BallForm n J d × Bool)
  | .own _ A => _CellFormPart4.row_terms.own S A
  | .other A => _CellFormPart4.row_terms.other M S A

private lemma ownStep_spec (good : P.Good) {S : BallForm n J d} {A : RowsOwn P d s i} {x : RowsOwnExact A}
    (h : A.Encloses x) (hW : ∀ a, Function.Injective (A.colsW a)) (hU : Function.Injective A.colsU)
    {out : BallForm n J d × Bool} (ran : out ∈ _CellFormPart4.row_terms.own S A) (fault : out.2 = false) :
    Adds S out.1 (rowsOwnTerm A x) ∧ out.1.touched = addList S.touched i (P.us i) ∧
      ∀ always, S.Clean always → out.1.Clean always := by
  simp only [_CellFormPart4.row_terms.own, Prog.mem_bind] at ran
  obtain ⟨s1, h1, s2, h2, s3, h3, h4⟩ := ran
  have specA : ∀ (S' : BallForm n J d) (a : Fin A.m) r, r ∈ rowsPortStep S' A a → r.2 = false →
      Adds S' r.1 (symTerm (P.u i) (A.colsW a) 1 ((x.seen a).cross * x.w a)) ∧ r.1.Fy = S'.Fy ∧ r.1.H = S'.H ∧
        r.1.touched = S'.touched := by
    intro S' a r hr f
    simp only [rowsPortStep, Prog.mem_bind, Prog.mem_pure] at hr
    obtain ⟨Y, hY, X, hX, T, hT, rfl⟩ := hr
    simp only [Bool.or_eq_false_iff] at f
    obtain ⟨⟨f1, f2⟩, f3⟩ := f
    obtain ⟨e1, e2, e3⟩ := h.2.2.2.1 a
    have eY := hY f1 _ _ e3 (h.2.2.2.2.1 a)
    have eX := (_CellFormPart4.rows_against.contract s _ _ _ hX f2 e1 e2 eY).1
    rw [← Matrix.mul_assoc] at eX
    obtain ⟨adds, a1, a2, a3⟩ := symIntoStep_spec (good.u_injective i) (hW a) hT f3
    exact ⟨adds _ eX, a1, a2, a3⟩
  have specG : ∀ (S' : BallForm n J d) (g : Fin A.nnear) r, r ∈ nearStep S' A g → r.2 = false →
      Adds S' r.1 (symTerm (P.u i) A.colsU 1 (x.closing (A.near g) * x.rho)) ∧ r.1.Fy = S'.Fy ∧ r.1.H = S'.H ∧
        r.1.touched = S'.touched := by
    intro S' g r hr f
    simp only [nearStep, Prog.mem_bind, Prog.mem_pure] at hr
    obtain ⟨X, hX, T, hT, rfl⟩ := hr
    simp only [Bool.or_eq_false_iff] at f
    obtain ⟨adds, a1, a2, a3⟩ := symIntoStep_spec (good.u_injective i) hU hT f.2
    exact ⟨adds _ (hX f.1 _ _ (h.2.2.1 _) h.2.2.2.2.2), a1, a2, a3⟩
  obtain ⟨g0, addsG, yG, -, tG⟩ := foldSteps_spec specG _ _ _ h4 fault
  obtain ⟨g1, addsA, yA, -, tA⟩ := foldSteps_spec specA _ _ _ h3 g0
  simp only [Bool.or_eq_false_iff] at g1
  obtain ⟨a1, -, t1, c1⟩ := addRowStep_spec P (good.u_injective i) (good.x_injective i) h1 g1.1 h.1
  obtain ⟨a2, y2, -, t2⟩ := multStep_spec good h h2 g1.2
  rw [← Fin.sum_univ_def] at addsA addsG
  have Fy : out.1.Fy = s1.1.Fy := (yG.trans yA).trans y2
  have touched : out.1.touched = s1.1.touched := (tG.trans tA).trans t2
  refine ⟨((a1.trans a2).trans addsA).trans addsG, touched.trans t1, fun always hc => ?_⟩
  intro j c hj ha r
  rw [Fy]
  exact c1 always hc j c (by rwa [touched] at hj) ha r

private lemma sourceStep_spec (M : ArithModel) (good : P.Good) {S : BallForm n J d} {A : SourceRow P d s}
    {x : SourceExact A} (h : A.Encloses x) (sees : 0 < A.m) (js_inj : Function.Injective A.js)
    (hW : Function.Injective A.colsW) (hU : Function.Injective A.colsU)
    (apartW : ∀ c j z, A.colsW c ≠ P.x j z) (apartU : ∀ c j z, A.colsU c ≠ P.x j z)
    (herm : (∀ i j, (A.Mcl i j).hi.IsFin) → x.Mcl.IsHermitian) (order : A.R ≤ 2 ^ 20)
    {out : BallForm n J d × Bool} (ran : out ∈ _CellFormPart4.row_terms.other M S A) (fault : out.2 = false) :
    x.Mcl.PosDef ∧
    (∃ (Lx : Matrix (Fin A.R) (Fin A.R) ℂ) (eps : ℝ), 0 ≤ eps ∧ eps < 1 / 10 ^ 6 ∧
      AtMost S out.1 (fun v y => -(sq (Lx *ᵥ sourceVec A x v y) / (1 - eps))) ∧
      ∀ a, qf x.Mcl⁻¹ a ≤ sq (Lx *ᵥ a) / (1 - eps)) ∧
    (∀ j, out.1.touched j = if j ∈ Set.range A.js
      then S.touched j ∪ (Finset.univ.biUnion fun a => P.xs (A.js a)) else S.touched j) ∧
    ∀ always, (∀ c, A.colsW c ∈ always) → (∀ c, A.colsU c ∈ always) → S.Clean always → out.1.Clean always := by
  unfold _CellFormPart4.row_terms.other at ran
  rw [if_neg (Nat.pos_iff_ne_zero.1 sees)] at ran
  simp only [Prog.mem_bind, Prog.mem_each, Prog.mem_pure] at ran
  obtain ⟨cross, hcross, cl, hcl, ports, hports, Mrho, hMrho, rest, hrest, Y, hY, f, hf, S1, hS1, e⟩ := ran
  subst e
  simp only [Bool.or_eq_false_iff, anyFlag_false] at fault
  obtain ⟨⟨⟨⟨⟨⟨f1, f2⟩, f3⟩, f4⟩, f5⟩, f6⟩, f7⟩ := fault
  obtain ⟨hL, ⟨-, eps0, eps1⟩, -, pd, ineq⟩ := cells.band_closing.closing_factor.contract M CellCalls.ar CellCalls.fits CellCalls.dispatch
    CellCalls.smw h.2.1 herm order hcl f2
  set Lx := (BallBackend.mid cl.1).exact with hLx
  have eL : EnclosesMat cl.1 Lx := by
    have e := (BallBackend.data.contract (BallBackend.mid cl.1)).2.1
    rw [← hL.1] at e
    exact e
  have ecross : ∀ a, EnclosesMat (cross a).1 (x.seen a).cross := fun a => cross_spec (h.1 a) (hcross a) (f1 a)
  have eports : ∀ b, EnclosesMat (ports b).1 ((x.seen (A.sel b)).cross * x.w b) := fun b =>
    hports b (f3 b) _ _ (ecross _) (h.2.2.1 b)
  have eM := hMrho f4 _ _ h.2.1 h.2.2.2
  obtain ⟨cinj, only, Z, eZ, hZ⟩ := portRest_spec hrest f5 hW hU eL (sumM_encloses M eports) eM
  have eY : ∀ a, EnclosesMat (Y a).1 (Lx * (x.seen a).cross) := fun a => hY a (f6 a) _ _ eL (ecross a)
  have apart : ∀ c j z, rest.1.cols c ≠ P.x j z := by
    intro c j z
    rcases only c with ⟨i, hi⟩ | ⟨i, hi⟩
    · rw [← hi]; exact apartW _ _ _
    · rw [← hi]; exact apartU _ _ _
  obtain ⟨Δ, adds, hΔ, -, noskip, clean⟩ := _CellFormPart2.subtract_square.contract P A.js M S _ _ _ f ∅ false
    (squareVars_injective good js_inj cinj apart) hS1 f7 eY eZ
  obtain ⟨-, bound, touched⟩ := noskip rfl
  have fpos : (f : ℝ) = 1 / (1 - cl.2.1.val) := hf
  have den : 0 < 1 - cl.2.1.val := by
    have : (1 : ℝ) / 10 ^ 6 < 1 := by norm_num
    linarith
  have f0 : (0 : ℚ) ≤ f := by
    have : (0 : ℝ) ≤ f := by rw [fpos]; exact (one_div_pos.2 den).le
    exact_mod_cast this
  have Z_eq : ∀ v y, squareZ P A.js (fun a => Lx * (x.seen a).cross) Z rest.1.cols v y = Lx *ᵥ sourceVec A x v y := by
    intro v y
    rw [squareZ, hZ, sourceVec, Matrix.mulVec_sub, Matrix.mulVec_sum, sub_eq_add_neg]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun a _ => (Matrix.mulVec_mulVec _ _ _).symm) ?_
    rfl
  refine ⟨pd, ⟨Lx, cl.2.1.val, eps0, eps1, ?_, fun a => ?_⟩, fun j => ?_, fun always aW aU hc => ?_⟩
  · refine adds.atMost hΔ fun v y => ?_
    have := bound f0 v y
    rw [Z_eq, fpos] at this
    refine this.trans (le_of_eq ?_)
    ring
  · have := ineq a
    simpa only [qf, sq, Complex.normSq_eq_norm_sq] using this
  · rw [touched j, Finset.empty_union]
  · refine clean always (fun _ c => Or.inr ?_) hc
    rcases only c with ⟨i, hi⟩ | ⟨i, hi⟩
    · rw [← hi]; exact aW _
    · rw [← hi]; exact aU _

/-- **`row_terms`**, without a report.

**Own row mode** (first part). The balls then enclose `E + rowsOwnTerm`, and
`rowsOwnTerm = 2 Re u_i* G_i T_i - (1/τ+υ) u_i* Γ u_i - Σ_g u_i* M_ig u_i` (the last two only with part B)
`+ Σ_j 2 Re u_i* R_ij w_j η + Σ_near g 2 Re u_i* M_ig ρ_i η`. No term between own modes. `F` and `H` stay Hermitian if
`Γ` and the `M_ig` are (`CellGeometry._own_rows`, conclusion 2; `closing_inverse`, conclusion 2). `t_i` gets `u_i`.

**Row mode of another block** that sees an own mode (second part). The value falls by at least `z* M_il⁻¹ z`, with
`z = Σ_j R_ij T_j - [Σ_j R_ij w_j + M_il ρ_i] η`; more exactly by `|L z|² / (1-ε)` for one exact `L` and
`0 ≤ ε < 10^-6` with `a* M⁻¹ a ≤ |L a|² / (1-ε)` for all `a`; and `M_il` is positive definite. `t_j` gets all
`(ξ_k, x_k)`.

Assumes: different places (`_offsets`); port columns different from each other and from the places of `(ξ, x)`
(`_offsets`, `port_matrices`); the own modes `js` distinct (labels); `M` as `closing_inverse` gives it; at most `2^20`
rows. Proved for every `CellCalls`; `closing_factor` is the definition of `band_closing.lean` with `CellCalls.ar`,
`dispatch`, `smw`, and takes `CellCalls.fits` (`BackendFits`; supplier: the head of `CellFormFrame.lean`). -/
theorem _CellFormPart4.row_terms.contract (M : ArithModel) (S : BallForm n J d) (good : P.Good) :
    (∀ (i : Fin J) (A : RowsOwn P d s i) (x : RowsOwnExact A), A.Encloses x →
      (∀ a, Function.Injective (A.colsW a)) → Function.Injective A.colsU →
      ∀ out ∈ _CellFormPart4.row_terms M S (.own i A), out.2 = false →
        Adds S out.1 (rowsOwnTerm A x) ∧
        ((A.partB = true → x.Gamma.IsHermitian) → (A.partB = true → ∀ g, (x.closing g).IsHermitian) →
          Herm (rowsOwnTerm A x)) ∧
        (∀ v y, (rowsOwnTerm A x).value v y =
          2 * (star (v ∘ P.u i) ⬝ᵥ (x.own *ᵥ modeVec P v y i)).re +
          (if A.partB then -((1 / A.tau + A.ups : ℚ) : ℝ) * qf x.Gamma (v ∘ P.u i) - ∑ g, qf (x.closing g) (v ∘ P.u i)
            else 0) +
          ∑ a, 2 * (star (v ∘ P.u i) ⬝ᵥ (((x.seen a).cross * x.w a) *ᵥ (v ∘ A.colsW a))).re +
          ∑ g, 2 * (star (v ∘ P.u i) ⬝ᵥ ((x.closing (A.near g) * x.rho) *ᵥ (v ∘ A.colsU))).re) ∧
        out.1.touched = addList S.touched i (P.us i) ∧
        ∀ always, S.Clean always → out.1.Clean always) ∧
    (∀ (A : SourceRow P d s) (x : SourceExact A), A.Encloses x → 0 < A.m → Function.Injective A.js →
      Function.Injective A.colsW → Function.Injective A.colsU →
      (∀ c j z, A.colsW c ≠ P.x j z) → (∀ c j z, A.colsU c ≠ P.x j z) →
      ((∀ i j, (A.Mcl i j).hi.IsFin) → x.Mcl.IsHermitian) → A.R ≤ 2 ^ 20 →
      ∀ out ∈ _CellFormPart4.row_terms M S (.other A), out.2 = false →
        x.Mcl.PosDef ∧
        AtMost S out.1 (fun v y => -qf x.Mcl⁻¹ (sourceVec A x v y)) ∧
        (∃ (Lx : Matrix (Fin A.R) (Fin A.R) ℂ) (eps : ℝ), 0 ≤ eps ∧ eps < 1 / 10 ^ 6 ∧
          AtMost S out.1 (fun v y => -(sq (Lx *ᵥ sourceVec A x v y) / (1 - eps))) ∧
          ∀ a, qf x.Mcl⁻¹ a ≤ sq (Lx *ᵥ a) / (1 - eps)) ∧
        (∀ j, out.1.touched j = if j ∈ Set.range A.js
          then S.touched j ∪ (Finset.univ.biUnion fun a => P.xs (A.js a)) else S.touched j) ∧
        ∀ always, (∀ c, A.colsW c ∈ always) → (∀ c, A.colsU c ∈ always) → S.Clean always →
          out.1.Clean always) := by
  constructor
  · intro i A x h hW hU out ran fault
    obtain ⟨adds, t, c⟩ := ownStep_spec good h hW hU ran fault
    exact ⟨adds, herm_rowsOwnTerm A x, value_rowsOwnTerm A x, t, c⟩
  · intro A x h sees js hW hU aW aU herm order out ran fault
    obtain ⟨pd, ⟨Lx, eps, e0, e1, most, ineq⟩, t, c⟩ :=
      sourceStep_spec M good h sees js hW hU aW aU herm order ran fault
    refine ⟨pd, fun E hE hh => ?_, ⟨Lx, eps, e0, e1, most, ineq⟩, t, c⟩
    obtain ⟨E', a, b, le⟩ := most E hE hh
    exact ⟨E', a, b, fun v y => (le v y).trans (add_le_add le_rfl (neg_le_neg (ineq _)))⟩

/-- A result without a report exists: always for an own row; for a row of another block if the test of
`closing_factor` passes without a report. -/
theorem _CellFormPart4.row_terms.exists_result [CellCalls.Total] (M : ArithModel) (S : BallForm n J d) :
    (∀ (i : Fin J) (A : RowsOwn P d s i), ∃ out, out ∈ _CellFormPart4.row_terms M S (.own i A) ∧ out.2 = false) ∧
    (∀ A : SourceRow P d s,
      (∃ L eps, (L, eps, false) ∈ cells.band_closing.closing_factor M CellCalls.ar CellCalls.dispatch CellCalls.smw A.Mcl ∧
        eps.IsFin) → A.m ≤ 2 ^ 40 →
      ∃ out, out ∈ _CellFormPart4.row_terms M S (.other A) ∧ out.2 = false) := by
  constructor
  · intro i A
    obtain ⟨⟨s1, b1⟩, h1, f1⟩ := addRowStep.exists_result P S i i A.own
    obtain rfl : b1 = false := f1
    have mult : ∃ s2, (s2, false) ∈ multStep s1 A := by
      unfold multStep
      split_ifs
      · obtain ⟨s0, h0⟩ := fStep.exists_result s1 (P.u i) (P.u i) A.Gamma (-(1 / A.tau + A.ups))
        obtain ⟨⟨s2, b2⟩, h2, f2⟩ := loop_exists
          (f := fun S' g => fStep S' (P.u i) (P.u i) (A.closing g) (-1)) (List.finRange A.G)
          (fun S' g _ => by
            obtain ⟨T, hT⟩ := fStep.exists_result S' (P.u i) (P.u i) (A.closing g) (-1)
            exact ⟨(T, false), hT, rfl⟩) s0
        obtain rfl : b2 = false := f2
        exact ⟨s2, _, h0, h2⟩
      · exact ⟨s1, rfl⟩
    obtain ⟨s2, h2⟩ := mult
    obtain ⟨⟨s3, b3⟩, h3, f3⟩ := loop_exists (f := fun S' a => rowsPortStep S' A a) (List.finRange A.m) (fun S' a _ => by
      obtain ⟨Y, hY⟩ := calls.mm.exists_result (A.seen a).OmV (A.w a)
      obtain ⟨X, hX⟩ := _CellFormPart4.rows_against.exists_result s (A.seen a).rowW (A.seen a).rowO Y
      obtain ⟨T, hT⟩ := symIntoStep.exists_result S' (P.u i) (A.colsW a) X
      exact ⟨(T, false), ⟨_, hY, _, hX, _, hT, rfl⟩, rfl⟩) s2
    obtain rfl : b3 = false := f3
    obtain ⟨⟨s4, b4⟩, h4, f4⟩ := loop_exists (f := fun S' g => nearStep S' A g) (List.finRange A.nnear) (fun S' g _ => by
      obtain ⟨X, hX⟩ := calls.mm.exists_result (A.closing (A.near g)) A.rho
      obtain ⟨T, hT⟩ := symIntoStep.exists_result S' (P.u i) A.colsU X
      exact ⟨(T, false), ⟨_, hX, _, hT, rfl⟩, rfl⟩) s3
    obtain rfl : b4 = false := f4
    exact ⟨(s4, false), ⟨_, h1, _, h2, _, h3, h4⟩, rfl⟩
  · intro A ⟨L, eps, hcl, fin⟩ modes
    by_cases hm : A.m = 0
    · refine ⟨(S, false), ?_, rfl⟩
      change (S, false) ∈ _CellFormPart4.row_terms.other M S A
      unfold _CellFormPart4.row_terms.other
      rw [if_pos hm]
      rfl
    have cr := fun a => _CellFormPart4.rows_against.exists_result s (A.seen a).rowW (A.seen a).rowO (A.seen a).OmV
    choose cross hcross using cr
    have po := fun b => calls.mm.exists_result (cross (A.sel b)) (A.w b)
    choose ports hports using po
    obtain ⟨Mrho, hMrho⟩ := calls.mm.exists_result A.Mcl A.rho
    obtain ⟨rest, hrest⟩ := portRest_exists L A.colsW A.colsU (sumM M ports) Mrho
    have yy := fun a => calls.mm.exists_result L (cross a)
    choose Y hY using yy
    obtain ⟨f, hf⟩ := shareFactor_exists fin
    obtain ⟨S1, hS1, f1⟩ := _CellFormPart2.subtract_square.exists_result P A.js M S Y rest.w rest.cols f ∅ false modes
    obtain ⟨S1, b1⟩ := S1
    change b1 = false at f1
    subst f1
    refine ⟨(S1, false), ?_, rfl⟩
    change (S1, false) ∈ _CellFormPart4.row_terms.other M S A
    unfold _CellFormPart4.row_terms.other
    rw [if_neg hm]
    simp only [Prog.mem_bind, Prog.mem_each, Prog.mem_pure]
    refine ⟨fun a => (cross a, false), hcross, (L, eps, false), hcl, fun b => (ports b, false), hports,
      (Mrho, false), hMrho, (rest, false), hrest, fun a => (Y a, false), hY, f, hf, (S1, false), hS1, ?_⟩
    simp [anyFlag]

/-- The hypotheses of both parts of `row_terms.contract` can hold together, with ports: the place of `(ξ, x)` is 0, that
of `u` is 1, the port columns are 2 and 3. The own row has one closing matrix, one seen mode with a port matrix and one
near block; the row of the other block sees one mode with a port matrix and has port rows. -/
example  [CellCalls.Total](M : ArithModel) (s : Sizes) :
    ∃ (P : Places 4 1) (A : RowsOwn P (fun _ => 1) s 0) (x : RowsOwnExact A) (B : SourceRow P (fun _ => 1) s)
      (z : SourceExact B) (S : BallForm 4 1 (fun _ => 1)),
      P.Good ∧ A.Encloses x ∧ (∀ a, Function.Injective (A.colsW a)) ∧ Function.Injective A.colsU ∧
      x.Gamma.IsHermitian ∧ (∀ g, (x.closing g).IsHermitian) ∧ 0 < A.m ∧ 0 < A.nnear ∧
      B.Encloses z ∧ 0 < B.m ∧ Function.Injective B.js ∧ Function.Injective B.colsW ∧ Function.Injective B.colsU ∧
      (∀ c j k, B.colsW c ≠ P.x j k) ∧ (∀ c j k, B.colsU c ≠ P.x j k) ∧ 0 < B.nsel ∧ 0 < B.pu ∧
      z.Mcl.IsHermitian ∧ B.R ≤ 2 ^ 20 ∧
      (∃ out, out ∈ _CellFormPart4.row_terms M S (.own 0 A) ∧ out.2 = false) ∧
      ∃ out, out ∈ _CellFormPart4.row_terms M S (.other B) ∧ out.2 = false := by
  obtain ⟨C, L, X, eps, hC, hX, hcl⟩ := cells.band_closing.closing_factor.exists_result M CellCalls.ar CellCalls.dispatch
    CellCalls.smw
  let P : Places 4 1 := ⟨fun _ => 1, fun _ => 1, fun _ _ => 0, fun _ _ => 1⟩
  have good : P.Good := by unfold Places.Good; decide
  let u : ∀ r c : ℕ, BallMat .complex r c := fun _ _ _ _ => .unknown .complex
  let A : RowsOwn P (fun _ => 1) s 0 :=
    ⟨u _ _, true, u _ _, 1, 0, 1, fun _ => u _ _, 1, fun _ => 1, fun _ => 1, fun _ => ⟨u _ _, u _ _, u _ _⟩,
      fun _ => u _ _, fun _ _ => 2, 1, fun _ => 0, 1, u _ _, fun _ => 3⟩
  let x : RowsOwnExact A := ⟨0, 0, fun _ => 0, fun _ => ⟨0, 0, 0⟩, fun _ => 0, 0⟩
  let B : SourceRow P (fun _ => 1) s :=
    ⟨1, 1, fun _ => 0, fun _ => ⟨u _ _, u _ _, u _ _⟩, C, 1, fun _ => 0, 1, fun _ => u _ _, fun _ => 2, 1, u _ _,
      fun _ => 3⟩
  let z : SourceExact B := ⟨fun _ => ⟨0, 0, 0⟩, X, fun _ => 0, 0⟩
  have fin : eps.IsFin :=
    (cells.band_closing.closing_factor.contract M CellCalls.ar CellCalls.fits CellCalls.dispatch CellCalls.smw hC
      (fun _ => hX) (by norm_num) hcl rfl).2.1.1
  have ex := _CellFormPart4.row_terms.exists_result (P := P) (s := s) M (zeroState 4 1 (fun _ => 1))
  have one : ∀ c : Fin 4, Function.Injective (fun _ : Fin 1 => c) := fun _ a b _ => Subsingleton.elim a b
  have apart2 : (2 : Fin 4) ≠ 0 := by decide
  have apart3 : (3 : Fin 4) ≠ 0 := by decide
  exact ⟨P, A, x, B, z, zeroState 4 1 (fun _ => 1), good,
    ⟨unknownC_encloses _, unknownC_encloses _, fun _ => unknownC_encloses _,
      fun _ => ⟨unknownC_encloses _, unknownC_encloses _, unknownC_encloses _⟩, fun _ => unknownC_encloses _,
      unknownC_encloses _⟩,
    fun _ => one 2, one 3, Matrix.isHermitian_zero, fun _ => Matrix.isHermitian_zero,
    show 0 < 1 from Nat.one_pos, show 0 < 1 from Nat.one_pos,
    ⟨fun _ => ⟨unknownC_encloses _, unknownC_encloses _, unknownC_encloses _⟩, hC, fun _ => unknownC_encloses _,
      unknownC_encloses _⟩,
    Nat.one_pos, fun a b _ => Subsingleton.elim (α := Fin 1) a b, one 2, one 3, fun _ _ _ => apart2,
    fun _ _ _ => apart3, show 0 < 1 from Nat.one_pos, show 0 < 1 from Nat.one_pos, hX,
    show (1 : ℕ) ≤ 2 ^ 20 by norm_num, ex.1 0 A,
    ex.2 B ⟨L, eps, hcl, fin⟩ (show (1 : ℕ) ≤ 2 ^ 40 by norm_num)⟩

/-! ## `_CellFormPart4._row_terms_part_B` (lines 1182-1218) -/

/-- Lines 1195-1201 for one group. -/
noncomputable def groupStep (S : BallForm n J d) (A : PartBOwn P s i) (g : Fin A.G) :
    Prog (BallForm n J d × Bool) := do
  let cross ← Prog.each fun a => _CellFormPart4.rows_against s ((A.group g).seen a).rowW ((A.group g).seen a).rowO
    ((A.group g).seen a).OmV
  let X ← calls.ports_times (fun a => (cross a).1) (A.group g).w
  let S' ← symStep S (P.u i) (A.group g).colsW X.1 1
  pure (S'.1, anyFlag (fun a => (cross a).2) || X.2 || S'.2)

noncomputable def _CellFormPart4._row_terms_part_B.own (M : ArithModel) (S : BallForm n J d) (A : PartBOwn P s i) :
    Prog (BallForm n J d × Bool) := do
  let s1 ← loopM (fun S' g => groupStep S' A g) (List.finRange A.G) (S, false)
  let s2 ← closedStep M s1.1 A
  pure (s2.1, s1.2 || s2.2)

/-- Lines 1202-1213. With `m = 0` nothing is put on the list. -/
noncomputable def _CellFormPart4._row_terms_part_B.other (A : PartBSource P d s) : Prog (Option A.Entry × Bool) :=
  if A.m = 0 then pure (none, false) else do
    let cross ← Prog.each fun a =>
      _CellFormPart4.rows_against s (A.seen a).rowW (A.seen a).rowO (A.seen a).OmV
    let cl ← calls.closing_factor_lazy A.Mcl
    let Y ← calls.mm cl.1 (fun r => joined fun a c => (cross a).1 r c)
    let pW ← calls.ports_times (N := fun a => d (A.js a) + P.z (A.js a))
      (fun a r c => Y.1 r (finSigmaFinEquiv ⟨a, c⟩)) A.w
    let Mrho ← calls.mm A.Mcl A.rho
    let pU ← calls.mm cl.1 Mrho.1
    pure (some ⟨A.js, Y.1, A.colsW, pW.1, -1, A.colsU, pU.1, -1, cl.2.1⟩,
      anyFlag (fun a => (cross a).2) || cl.2.2 || Y.2 || pW.2 || Mrho.2 || pU.2)

noncomputable def _CellFormPart4._row_terms_part_B (M : ArithModel) (S : BallForm n J d) :
    (c : PartBCase P d s) → Prog c.Result
  | .own _ A => _CellFormPart4._row_terms_part_B.own M S A
  | .other A => _CellFormPart4._row_terms_part_B.other A

private lemma groupStep_spec (good : P.Good) {A : PartBOwn P s i} {x : PartBOwnExact A} (h : A.Encloses x)
    (hW : ∀ g, Function.Injective (A.group g).colsW) (S : BallForm n J d) (g : Fin A.G)
    (r : BallForm n J d × Bool) (ran : r ∈ groupStep S A g) (fault : r.2 = false) :
    Adds S r.1 (symTerm (P.u i) (A.group g).colsW 1 (x.group g).sum) ∧ r.1.Fy = S.Fy ∧ r.1.H = S.H ∧
      r.1.touched = S.touched := by
  simp only [groupStep, Prog.mem_bind, Prog.mem_each, Prog.mem_pure] at ran
  obtain ⟨cross, hc, X, hX, T, hT, rfl⟩ := ran
  simp only [Bool.or_eq_false_iff, anyFlag_false] at fault
  obtain ⟨⟨f1, f2⟩, f3⟩ := fault
  have ec : ∀ a, EnclosesMat (cross a).1 ((x.group g).seen a).cross := fun a =>
    cross_spec ((h.1 g).1 a) (hc a) (f1 a)
  obtain ⟨adds, a1, a2, a3⟩ := symStep_spec (good.u_injective i) (hW g) hT f3
  exact ⟨adds _ (hX f2 _ _ ec (h.1 g).2), a1, a2, a3⟩

private lemma partBOwn_spec (M : ArithModel) (good : P.Good) {S : BallForm n J d} {A : PartBOwn P s i}
    {x : PartBOwnExact A} (h : A.Encloses x) (hW : ∀ g, Function.Injective (A.group g).colsW)
    (hU : Function.Injective A.colsU) {out : BallForm n J d × Bool}
    (ran : out ∈ _CellFormPart4._row_terms_part_B.own M S A) (fault : out.2 = false) :
    Adds S out.1 (partBTerm A x) ∧ out.1.Fy = S.Fy ∧ out.1.H = S.H ∧ out.1.touched = S.touched := by
  simp only [_CellFormPart4._row_terms_part_B.own, Prog.mem_bind, Prog.mem_pure] at ran
  obtain ⟨s1, h1, s2, h2, rfl⟩ := ran
  simp only [Bool.or_eq_false_iff] at fault
  obtain ⟨-, adds, y1, H1, t1⟩ := foldSteps_spec (groupStep_spec good h hW) _ _ _ h1 fault.1
  rw [← Fin.sum_univ_def] at adds
  have two : Adds s1.1 s2.1 (symTerm (P.u i) A.colsU 1 ((∑ g, x.closing g) * x.rho)) ∧ s2.1.Fy = s1.1.Fy ∧
      s2.1.H = s1.1.H ∧ s2.1.touched = s1.1.touched := by
    unfold closedStep at h2
    split_ifs at h2 with hn
    · rw [Prog.mem_pure] at h2
      subst h2
      have : IsEmpty (Fin A.nnear) := by rw [hn]; exact Fin.isEmpty
      have zero : (symTerm (P.u i) A.colsU 1 ((∑ g, x.closing g) * x.rho) : Form n J d) = 0 := by
        rw [Finset.univ_eq_empty, Finset.sum_empty, Matrix.zero_mul]
        refine form_ext ?_ rfl rfl
        simp [symTerm, Form.onlyF, scatter]
      rw [zero]
      exact ⟨Adds.refl _, rfl, rfl, rfl⟩
    · simp only [Prog.mem_bind, Prog.mem_pure] at h2
      obtain ⟨X, hX, T, hT, rfl⟩ := h2
      have f := fault.2
      simp only [Bool.or_eq_false_iff] at f
      obtain ⟨a, a1, a2, a3⟩ := symStep_spec (good.u_injective i) hU hT f.2
      exact ⟨a _ (hX f.1 _ _ (sumM_encloses M h.2.1) h.2.2), a1, a2, a3⟩
  exact ⟨adds.trans two.1, two.2.1.trans y1, two.2.2.1.trans H1, two.2.2.2.trans t1⟩

private lemma partBSource_spec {A : PartBSource P d s} {x : PartBSourceExact A} (h : A.Encloses x) (sees : 0 < A.m)
    (herm : (∀ i j, (A.Mcl i j).hi.IsFin) → x.Mcl.IsHermitian) (order : A.R ≤ 2 ^ 20)
    {out : Option A.Entry × Bool} (ran : out ∈ _CellFormPart4._row_terms_part_B.other A) (fault : out.2 = false) :
    ∃ (E : A.Entry) (Lx : Matrix (Fin A.R) (Fin A.R) ℂ) (Yx : Matrix (Fin A.R) (Fin _) ℂ)
      (Wx : Matrix (Fin A.R) (Fin A.pw) ℂ) (Ux : Matrix (Fin A.R) (Fin A.pu) ℂ),
      out.1 = some E ∧ E.srcs = A.js ∧ E.colsW = A.colsW ∧ E.colsU = A.colsU ∧ E.factorW = -1 ∧ E.factorU = -1 ∧
      EnclosesMat E.Y Yx ∧ EnclosesMat E.portW Wx ∧ EnclosesMat E.portU Ux ∧
      (∀ v y, Yx *ᵥ (joined fun a => modeVec P v y (A.js a)) + (E.factorW : ℂ) • (Wx *ᵥ (v ∘ E.colsW)) +
        (E.factorU : ℂ) • (Ux *ᵥ (v ∘ E.colsU)) = Lx *ᵥ partBVec A x v y) ∧
      (E.eps.IsFin → 0 ≤ E.eps.val) ∧
      (E.eps.IsFin → E.eps.val < 1 → x.Mcl.PosDef ∧ ∀ a, qf x.Mcl⁻¹ a ≤ sq (Lx *ᵥ a) / (1 - E.eps.val)) := by
  unfold _CellFormPart4._row_terms_part_B.other at ran
  rw [if_neg (Nat.pos_iff_ne_zero.1 sees)] at ran
  simp only [Prog.mem_bind, Prog.mem_each, Prog.mem_pure] at ran
  obtain ⟨cross, hcross, cl, hcl, Y, hY, pW, hpW, Mrho, hMrho, pU, hpU, e⟩ := ran
  subst e
  simp only [Bool.or_eq_false_iff, anyFlag_false] at fault
  obtain ⟨⟨⟨⟨⟨f1, f2⟩, f3⟩, f4⟩, f5⟩, f6⟩ := fault
  obtain ⟨a, ha, rest⟩ := hcl f2
  obtain ⟨sign, bound⟩ := rest x.Mcl h.2.1 herm order
  have eL : EnclosesMat cl.1 a.exact := by rw [ha]; exact (BallBackend.data.contract a).2.1
  set Lx := a.exact with hLx
  have ecross : ∀ a, EnclosesMat (cross a).1 (x.seen a).cross := fun a => cross_spec (h.1 a) (hcross a) (f1 a)
  set C : Matrix (Fin A.R) (Fin (∑ a, (d (A.js a) + P.z (A.js a)))) ℂ :=
    Matrix.of fun r => joined fun a c => (x.seen a).cross r c with hC
  have eC : EnclosesMat (k := .complex) (fun r => joined fun a c => (cross a).1 r c) C :=
    fun r k => ecross _ r _
  have eY := hY f3 _ _ eL eC
  have eblock : ∀ b, EnclosesMat (k := .complex) (fun r c => Y.1 r (finSigmaFinEquiv ⟨b, c⟩))
      (Lx * (x.seen b).cross) := by
    intro b r c
    have e : (Lx * C) r (finSigmaFinEquiv ⟨b, c⟩) = (Lx * (x.seen b).cross) r c := by
      simp only [Matrix.mul_apply, hC, Matrix.of_apply, joined_apply]
    rw [← e]
    exact eY r (finSigmaFinEquiv ⟨b, c⟩)
  have epW := CellCalls.ports_times_ok _ _ _ hpW f4 _ _ eblock h.2.2.1
  have eU := hpU f6 _ _ eL (hMrho f5 _ _ h.2.1 h.2.2.2)
  refine ⟨_, Lx, Lx * C, ∑ a, Lx * (x.seen a).cross * x.w a, Lx * (x.Mcl * x.rho), rfl, rfl, rfl, rfl, rfl, rfl,
    eY, epW, eU, fun v y => ?_, sign, fun fin lt => bound fin lt⟩
  have stack : C *ᵥ (joined fun a => modeVec P v y (A.js a)) =
      ∑ a, (x.seen a).cross *ᵥ modeVec P v y (A.js a) := by
    funext r
    rw [Finset.sum_apply]
    refine Eq.trans ?_ (sum_joined fun a c => (x.seen a).cross r c * modeVec P v y (A.js a) c)
    change ∑ k, C r k * (joined fun a => modeVec P v y (A.js a)) k =
      ∑ k, joined (fun a c => (x.seen a).cross r c * modeVec P v y (A.js a) c) k
    exact Finset.sum_congr rfl fun k _ => rfl
  have W : (∑ a, Lx * (x.seen a).cross * x.w a) = Lx * ∑ a, (x.seen a).cross * x.w a := by
    rw [Matrix.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Matrix.mul_assoc _ _ _
  change (Lx * C) *ᵥ _ + ((-1 : ℚ) : ℂ) • ((∑ a, Lx * (x.seen a).cross * x.w a) *ᵥ (v ∘ A.colsW)) +
    ((-1 : ℚ) : ℂ) • ((Lx * (x.Mcl * x.rho)) *ᵥ (v ∘ A.colsU)) = _
  rw [W, Rat.cast_neg, Rat.cast_one, neg_one_smul, neg_one_smul, ← Matrix.mulVec_mulVec, stack,
    ← Matrix.mulVec_mulVec _ Lx, ← Matrix.mulVec_mulVec _ Lx, partBVec, Matrix.mulVec_sub, Matrix.mulVec_add,
    sub_add_eq_sub_sub, sub_eq_add_neg, sub_eq_add_neg]

/-- **`_row_terms_part_B`**, without a report.

**Own row mode** (first part). The balls then enclose `E + partBTerm`, and the value of this term is
`Σ_g 2 Re u_i* (Σ_{j in g} R_ij w_j) η + 2 Re u_i* (Σ_near g M_ig) ρ_i η`: the same two port terms as in `row_terms`.
`F j`, `H j` and `t_j` do not change.

**Row mode of another block** (second part). Nothing is added to the form. One entry is put on the waiting list; its
vector `Y T - portW η - portU η` is `L z` for one exact `L`, with the same `z` as in `row_terms`; both port factors are
`-1`. Nothing is tested here: if `eps` comes out finite and below 1, then `M` is positive definite and
`z* M⁻¹ z ≤ |L z|² / (1-eps)`; `close_sources` must test `eps`.

Assumes: different places; the port columns different (`port_matrices`); `M` as `closing_inverse` gives it; at most
`2^20` rows. Calls of `CellCalls` used: `accumulate`, `mm`, `hm`,
`ports_times` and `closing_factor_lazy`. -/
theorem _CellFormPart4._row_terms_part_B.contract (M : ArithModel) (S : BallForm n J d) (good : P.Good) :
    (∀ (i : Fin J) (A : PartBOwn P s i) (x : PartBOwnExact A), A.Encloses x →
      (∀ g, Function.Injective (A.group g).colsW) → Function.Injective A.colsU →
      ∀ out : BallForm n J d × Bool, out ∈ _CellFormPart4._row_terms_part_B M S (.own i A) → out.2 = false →
        Adds S out.1 (partBTerm A x) ∧ Herm (partBTerm A x : Form n J d) ∧
        (∀ v y, (partBTerm A x : Form n J d).value v y =
          ∑ g, 2 * (star (v ∘ P.u i) ⬝ᵥ ((x.group g).sum *ᵥ (v ∘ (A.group g).colsW))).re +
          2 * (star (v ∘ P.u i) ⬝ᵥ (((∑ g, x.closing g) * x.rho) *ᵥ (v ∘ A.colsU))).re) ∧
        out.1.Fy = S.Fy ∧ out.1.H = S.H ∧ out.1.touched = S.touched) ∧
    (∀ (A : PartBSource P d s) (x : PartBSourceExact A), A.Encloses x → 0 < A.m →
      ((∀ i j, (A.Mcl i j).hi.IsFin) → x.Mcl.IsHermitian) → A.R ≤ 2 ^ 20 →
      ∀ out : Option A.Entry × Bool, out ∈ _CellFormPart4._row_terms_part_B M S (.other A) → out.2 = false →
        ∃ (E : A.Entry) (Lx : Matrix (Fin A.R) (Fin A.R) ℂ) (Yx : Matrix (Fin A.R) (Fin _) ℂ)
          (Wx : Matrix (Fin A.R) (Fin A.pw) ℂ) (Ux : Matrix (Fin A.R) (Fin A.pu) ℂ),
          out.1 = some E ∧ E.srcs = A.js ∧ E.colsW = A.colsW ∧ E.colsU = A.colsU ∧ E.factorW = -1 ∧ E.factorU = -1 ∧
          EnclosesMat E.Y Yx ∧ EnclosesMat E.portW Wx ∧ EnclosesMat E.portU Ux ∧
          (∀ v y, Yx *ᵥ (joined fun a => modeVec P v y (A.js a)) + (E.factorW : ℂ) • (Wx *ᵥ (v ∘ E.colsW)) +
            (E.factorU : ℂ) • (Ux *ᵥ (v ∘ E.colsU)) = Lx *ᵥ partBVec A x v y) ∧
          (E.eps.IsFin → 0 ≤ E.eps.val) ∧
          (E.eps.IsFin → E.eps.val < 1 → x.Mcl.PosDef ∧ ∀ a, qf x.Mcl⁻¹ a ≤ sq (Lx *ᵥ a) / (1 - E.eps.val))) := by
  refine ⟨fun i A x h hW hU out ran fault => ?_,
    fun A x h sees herm order out ran fault => partBSource_spec h sees herm order ran fault⟩
  obtain ⟨adds, y1, H1, t1⟩ := partBOwn_spec M good h hW hU ran fault
  exact ⟨adds, (Herm.sum _ fun g _ => herm_symTerm _ _ _ _).add (herm_symTerm _ _ _ _), value_partBTerm A x,
    y1, H1, t1⟩

/-- A result without a report exists. -/
theorem _CellFormPart4._row_terms_part_B.exists_result [CellCalls.Total] (M : ArithModel) (S : BallForm n J d) :
    (∀ (i : Fin J) (A : PartBOwn P s i),
      ∃ out : BallForm n J d × Bool, out ∈ _CellFormPart4._row_terms_part_B M S (.own i A) ∧ out.2 = false) ∧
    (∀ A : PartBSource P d s,
      ∃ out : Option A.Entry × Bool, out ∈ _CellFormPart4._row_terms_part_B M S (.other A) ∧ out.2 = false) := by
  constructor
  · intro i A
    obtain ⟨⟨s1, b1⟩, h1, f1⟩ := loop_exists (f := fun S' g => groupStep S' A g) (List.finRange A.G) (fun S' g _ => by
      have cr := fun a => _CellFormPart4.rows_against.exists_result s ((A.group g).seen a).rowW
        ((A.group g).seen a).rowO ((A.group g).seen a).OmV
      choose cross hcross using cr
      obtain ⟨X, hX⟩ := calls.ports_times.exists_result cross (A.group g).w
      obtain ⟨T, hT⟩ := symStep.exists_result S' (P.u i) (A.group g).colsW X 1
      refine ⟨(T, false), Prog.mem_bind.2 ⟨fun a => (cross a, false), hcross, Prog.mem_bind.2 ⟨(X, false), hX,
        Prog.mem_bind.2 ⟨(T, false), hT, ?_⟩⟩⟩, rfl⟩
      simp [anyFlag]) S
    obtain rfl : b1 = false := f1
    have two : ∃ s2, (s2, false) ∈ closedStep M s1 A := by
      unfold closedStep
      split_ifs
      · exact ⟨s1, rfl⟩
      · obtain ⟨X, hX⟩ := calls.mm.exists_result (sumM M A.closing) A.rho
        obtain ⟨T, hT⟩ := symStep.exists_result s1 (P.u i) A.colsU X 1
        exact ⟨T, _, hX, _, hT, rfl⟩
    obtain ⟨s2, h2⟩ := two
    exact ⟨(s2, false), ⟨_, h1, _, h2, rfl⟩, rfl⟩
  · intro A
    by_cases hm : A.m = 0
    · refine ⟨(none, false), ?_, rfl⟩
      change (none, false) ∈ _CellFormPart4._row_terms_part_B.other A
      unfold _CellFormPart4._row_terms_part_B.other
      rw [if_pos hm]
      rfl
    have cr := fun a => _CellFormPart4.rows_against.exists_result s (A.seen a).rowW (A.seen a).rowO (A.seen a).OmV
    choose cross hcross using cr
    obtain ⟨L, eps, hcl⟩ := calls.closing_factor_lazy.exists_result A.Mcl
    obtain ⟨Y, hY⟩ := calls.mm.exists_result L (fun r => joined fun a c => cross a r c)
    obtain ⟨pW, hpW⟩ := calls.ports_times.exists_result (N := fun a => d (A.js a) + P.z (A.js a))
      (fun a r c => Y r (finSigmaFinEquiv ⟨a, c⟩)) A.w
    obtain ⟨Mrho, hMrho⟩ := calls.mm.exists_result A.Mcl A.rho
    obtain ⟨pU, hpU⟩ := calls.mm.exists_result L Mrho
    refine ⟨(some ⟨A.js, Y, A.colsW, pW, -1, A.colsU, pU, -1, eps⟩, false), ?_, rfl⟩
    change _ ∈ _CellFormPart4._row_terms_part_B.other A
    unfold _CellFormPart4._row_terms_part_B.other
    rw [if_neg hm]
    simp only [Prog.mem_bind, Prog.mem_each, Prog.mem_pure]
    refine ⟨fun a => (cross a, false), hcross, (L, eps, false), hcl, (Y, false), hY, (pW, false), hpW,
      (Mrho, false), hMrho, (pU, false), hpU, ?_⟩
    simp [anyFlag]

end rows

/-- The hypotheses of both parts of `_row_terms_part_B.contract` can hold together, with ports: one group with one seen
mode and one near closing matrix in the own row; one seen mode with ports in the row of the other block. -/
example  [CellCalls.Total](M : ArithModel) (s : Sizes) :
    ∃ (P : Places 4 1) (A : PartBOwn P s 0) (x : PartBOwnExact A) (B : PartBSource P (fun _ => 1) s)
      (z : PartBSourceExact B) (S : BallForm 4 1 (fun _ => 1)),
      P.Good ∧ A.Encloses x ∧ (∀ g, Function.Injective (A.group g).colsW) ∧ Function.Injective A.colsU ∧
      0 < A.G ∧ 0 < A.nnear ∧ B.Encloses z ∧ 0 < B.m ∧ 0 < B.pw ∧ 0 < B.pu ∧ z.Mcl.IsHermitian ∧ B.R ≤ 2 ^ 20 ∧
      (∃ out : BallForm 4 1 (fun _ => 1) × Bool,
        out ∈ _CellFormPart4._row_terms_part_B M S (.own 0 A) ∧ out.2 = false) ∧
      ∃ out : Option B.Entry × Bool, out ∈ _CellFormPart4._row_terms_part_B M S (.other B) ∧ out.2 = false := by
  let P : Places 4 1 := ⟨fun _ => 1, fun _ => 1, fun _ _ => 0, fun _ _ => 1⟩
  have good : P.Good := by unfold Places.Good; decide
  let u : ∀ r c : ℕ, BallMat .complex r c := fun _ _ _ _ => .unknown .complex
  let grp : PortGroup 4 s (P.r 0) :=
    ⟨1, fun _ => 1, fun _ => ⟨u _ _, u _ _, u _ _⟩, 1, fun _ => u _ _, fun _ => 2⟩
  let A : PartBOwn P s 0 := ⟨1, fun _ => grp, 1, fun _ => u _ _, 1, u _ _, fun _ => 3⟩
  let x : PartBOwnExact A := ⟨fun _ => ⟨fun _ => ⟨0, 0, 0⟩, fun _ => 0⟩, fun _ => 0, 0⟩
  let B : PartBSource P (fun _ => 1) s :=
    ⟨1, 1, fun _ => 0, fun _ => ⟨u _ _, u _ _, u _ _⟩, u _ _, 1, fun _ => u _ _, fun _ => 2, 1, u _ _, fun _ => 3⟩
  let z : PartBSourceExact B := ⟨fun _ => ⟨0, 0, 0⟩, 0, fun _ => 0, 0⟩
  have ex := _CellFormPart4._row_terms_part_B.exists_result (P := P) (s := s) M (zeroState 4 1 (fun _ => 1))
  have one : ∀ c : Fin 4, Function.Injective (fun _ : Fin 1 => c) := fun _ a b _ => Subsingleton.elim a b
  exact ⟨P, A, x, B, z, zeroState 4 1 (fun _ => 1), good,
    ⟨fun _ => ⟨fun _ => ⟨unknownC_encloses _, unknownC_encloses _, unknownC_encloses _⟩, fun _ => unknownC_encloses _⟩,
      fun _ => unknownC_encloses _, unknownC_encloses _⟩,
    fun _ => one 2, one 3, show 0 < 1 from Nat.one_pos, show 0 < 1 from Nat.one_pos,
    ⟨fun _ => ⟨unknownC_encloses _, unknownC_encloses _, unknownC_encloses _⟩, unknownC_encloses _,
      fun _ => unknownC_encloses _, unknownC_encloses _⟩, Nat.one_pos, show 0 < 1 from Nat.one_pos,
    show 0 < 1 from Nat.one_pos, Matrix.isHermitian_zero,
    show (1 : ℕ) ≤ 2 ^ 20 by norm_num, ex.1 0 A, ex.2 B⟩

end Rows

/-! ## Potentials, port columns, hold columns, tail terms -/

section Potentials

open NSOrbit NSOrbit.KitFloat Common Cells arith.backends

open scoped Matrix

variable {n J m p q : ℕ} {d : Fin J → ℕ} {k k₁ k₂ : Kind}

section own

variable (P : Places n J) (i : Fin J)

/-! ## `_CellFormPart3._own_and_cross_potentials` (lines 505-647) -/

theorem add_pair_H {j : Fin J} {M : ArithModel} {S : BallForm n J d}
    {B : BallMat .complex (d i + P.z i) (d j + P.z j)} {f : ℚ} {yy : Bool} {same : yy = true → d i = d j}
    (hi : Function.Injective (P.x i)) (hj : Function.Injective (P.x j))
    {out : BallForm n J d × Option (BallMat .complex (d i) (d j)) × Bool}
    (h : out ∈ _CellFormPart2.add_pair P i j M S B f yy same) (fault : out.2.2 = false) : out.1.H = S.H := by
  simp only [_CellFormPart2.add_pair, Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨s1, h1, s2, h2, s3, h3, K, -, rfl⟩ := h
  simp only [Bool.or_eq_false_iff] at fault
  obtain ⟨⟨f1, f2⟩, f3⟩ := fault
  change s3.1.H = S.H
  rw [(fyStep_spec hi h3 f3).2.2.1, (fyStep_spec hj h2 f2).2.2.1, (symStep_spec hi hj h1 f1).2.2.1]

/-- Lines 591-593: `-yg` once more into `F`, `F i` and `H`. -/
noncomputable def ygStepAB (M : ArithModel) (S : BallForm n J d) (yg : Option (BallMat .complex (d i + P.z i) (d i + P.z i))) :
    Prog (BallForm n J d × Bool) :=
  match yg with
  | none => pure (S, false)
  | some Yg => do
    let r ← _CellFormPart2.add_pair P i i M S (negM Yg) (1 / 2) true (fun _ => rfl)
    let two ← calls.scale 2 (r.2.1.getD (fun _ _ => .unknown .complex))
    pure ({ r.1 with H := Function.update r.1.H i (addC M (r.1.H i) two) }, r.2.2)

/-- Lines 585-593, part AB. -/
noncomputable def ownStepAB (M : ArithModel) (S : BallForm n J d) (B : OwnBalls (d i) (d i + P.z i))
    (Aom As Av : ℚ) : Prog (BallForm n J d × Bool) := do
  let r1 ← _CellFormPart2.add_pair P i i M S B.energy (1 / 2) true (fun _ => rfl)
  let o1 ← calls.scale Aom B.yyOm
  let o2 ← calls.scale As B.yyS
  let o3 ← calls.scale Av B.yyV
  let H1 := addC M (addC M (addC M (r1.2.1.getD (fun _ _ => .unknown .complex)) (negM o1)) (negM o2)) (negM o3)
  let r2 ← _CellFormPart2.add_pair P i i M { r1.1 with H := Function.update r1.1.H i H1 } B.pot (1 / 2) false
    (fun _ => rfl)
  let s3 ← subOpt r2.1 (P.x i) (Fin.natAdd (d i)) B.xpot
  let s4 ← ygStepAB P i M s3.1 B.yg
  pure (s4.1, r1.2.2 || r2.2.2 || s3.2 || s4.2)

theorem ownStepAB_spec {M : ArithModel} {S : BallForm n J d} {B : OwnBalls (d i) (d i + P.z i)} {Aom As Av : ℚ}
    (hi : Function.Injective (P.x i))
    (zero : S.H i = fun _ _ => BallOf.point (k := .complex) (float64Zero, float64Zero))
    {E : OwnExact (d i) (d i + P.z i)} (hB : B.Encloses E) (herm : E.Herm) {out : BallForm n J d × Bool}
    (h : out ∈ ownStepAB P i M S B Aom As Av) (fault : out.2 = false) :
    Adds S out.1 (ownTerm P i E Aom As Av) ∧ out.1.touched = addList S.touched i (P.xs i) ∧
      ∀ always, S.Clean always → out.1.Clean always := by
  simp only [ownStepAB, Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨r1, h1, o1, k1, o2, k2, o3, k3, r2, h2, s3, h3, s4, h4, rfl⟩ := h
  simp only [Bool.or_eq_false_iff] at fault
  obtain ⟨⟨⟨f1, f2⟩, f3⟩, f4⟩ := fault
  obtain ⟨a1, -, -, ret1, -, t1, c1⟩ :=
    _CellFormPart2.add_pair.contract P i i M S B.energy (1 / 2) true (fun _ => rfl) hi hi h1 f1 hB.energy
  obtain ⟨K, eK, hK⟩ := ret1 rfl
  obtain ⟨a2, -, -, -, -, t2, c2⟩ :=
    _CellFormPart2.add_pair.contract P i i M _ B.pot (1 / 2) false (fun _ => rfl) hi hi h2 f2 hB.pot
  obtain ⟨a3, y3, k3', t3⟩ := subOpt_spec hi h3 f3 hB.xpot hB.no_xpot
  have H1 : r1.1.H i = fun _ _ => BallOf.point (k := .complex) (float64Zero, float64Zero) := by
    rw [add_pair_H P i hi hi h1 f1]; exact zero
  have EK : EnclosesMat (addC M (addC M (addC M (r1.2.1.getD (fun _ _ => .unknown .complex)) (negM o1)) (negM o2))
      (negM o3)) (E.E.submatrix (Fin.castAdd (P.z i)) (Fin.castAdd (P.z i)) + -((Aom : ℂ) • E.Nom) +
      -((As : ℂ) • E.Ns) + -((Av : ℂ) • E.Nv)) := by
    rw [eK, Option.getD_some]
    rw [blockTerm_half i (herm.E.submatrix _)] at hK
    exact addC_encloses M (addC_encloses M (addC_encloses M hK (negM_encloses (k1 _ hB.om)))
      (negM_encloses (k2 _ hB.s))) (negM_encloses (k3 _ hB.v))
  have aH := adds_setH (S := r1.1) (j := i) H1 EK
  have base := ((a1.trans aH).trans a2).trans a3
  have t123 : s3.1.touched = addList S.touched i (P.xs i) := by
    rw [t3, t2]
    change addList (addList r1.1.touched i (P.xs i)) i (P.xs i) = _
    rw [t1]; simp only [addList_twice]
  have c123 : ∀ always, S.Clean always → s3.1.Clean always := by
    intro always hc
    have c' := c2 always (clean_setH (c1 always hc) _)
    refine clean_of c' (fun l => ?_) (fun l c _ _ r => ?_)
    · rw [t3]
    · rw [y3]
  have eqE : (pairTerm P i i (1 / 2) E.E : Form n J d) =
      fTerm (P.x i) (P.x i) 1 (E.E.submatrix (Fin.natAdd (d i)) (Fin.natAdd (d i))) +
      fyTerm i (P.x i) 1 (E.E.submatrix (Fin.castAdd (P.z i)) (Fin.natAdd (d i))) := pairTerm_half P i herm.E
  have eqP : (pairTerm P i i (1 / 2) E.Pt : Form n J d) =
      fTerm (P.x i) (P.x i) 1 (E.Pt.submatrix (Fin.natAdd (d i)) (Fin.natAdd (d i))) +
      fyTerm i (P.x i) 1 (E.Pt.submatrix (Fin.castAdd (P.z i)) (Fin.natAdd (d i))) := pairTerm_half P i herm.Pt
  unfold ygStepAB at h4
  cases hY : B.yg with
  | none =>
    rw [hY] at h4
    have e : s4 = (s3.1, false) := h4
    rw [e]
    refine ⟨?_, t123, c123⟩
    have z := hB.no_yg hY
    have zs : ∀ {a b : ℕ} (r : Fin a → Fin (d i + P.z i)) (c : Fin b → Fin (d i + P.z i)),
        (0 : Matrix (Fin (d i + P.z i)) (Fin (d i + P.z i)) ℂ).submatrix r c = 0 := fun _ _ => rfl
    have eq : ownTerm P i E Aom As Av = pairTerm P i i (1 / 2) E.E +
        onH i (E.E.submatrix (Fin.castAdd (P.z i)) (Fin.castAdd (P.z i)) + -((Aom : ℂ) • E.Nom) +
          -((As : ℂ) • E.Ns) + -((Av : ℂ) • E.Nv)) + pairTerm P i i (1 / 2) E.Pt +
        fTerm (P.x i) (P.x i) (-1) (E.Xp.submatrix (Fin.natAdd (d i)) (Fin.natAdd (d i))) := by
      rw [ownTerm, eqE, eqP, z]
      simp only [zs, smul_zero, neg_zero, add_zero, fTerm_add, fyTerm_add]
      abel
    rw [eq]; exact base
  | some Yg =>
    rw [hY] at h4
    simp only [Prog.mem_bind, Prog.mem_pure] at h4
    obtain ⟨r, hr, two, htwo, rfl⟩ := h4
    have hYn := negM_encloses (hB.yg _ hY)
    obtain ⟨a4, -, -, ret4, -, t4, c4⟩ :=
      _CellFormPart2.add_pair.contract P i i M s3.1 (negM Yg) (1 / 2) true (fun _ => rfl) hi hi hr f4 hYn
    obtain ⟨K4, eK4, hK4⟩ := ret4 rfl
    have sub : (-E.Yg).submatrix (Fin.castAdd (P.z i)) (Fin.castAdd (P.z i)) =
        -(E.Yg.submatrix (Fin.castAdd (P.z i)) (Fin.castAdd (P.z i))) := rfl
    rw [sub, blockTerm_half i (herm.Yg.submatrix _).neg] at hK4
    have T2 : EnclosesMat two (-(((2 : ℚ) : ℂ) • E.Yg.submatrix (Fin.castAdd (P.z i)) (Fin.castAdd (P.z i)))) := by
      rw [← smul_neg]
      refine htwo _ ?_
      rw [eK4, Option.getD_some]; exact hK4
    have a5 := adds_addH M r.1 i T2
    refine ⟨?_, ?_, fun always hc => clean_setH (c4 always (c123 always hc)) _⟩
    · have T := (base.trans a4).trans a5
      have neg : (pairTerm P i i (1 / 2) (-E.Yg) : Form n J d) =
          fTerm (P.x i) (P.x i) 1 (-(E.Yg.submatrix (Fin.natAdd (d i)) (Fin.natAdd (d i)))) +
          fyTerm i (P.x i) 1 (-(E.Yg.submatrix (Fin.castAdd (P.z i)) (Fin.natAdd (d i)))) :=
        pairTerm_half P i herm.Yg.neg
      have eq : ownTerm P i E Aom As Av = pairTerm P i i (1 / 2) E.E +
          onH i (E.E.submatrix (Fin.castAdd (P.z i)) (Fin.castAdd (P.z i)) + -((Aom : ℂ) • E.Nom) +
            -((As : ℂ) • E.Ns) + -((Av : ℂ) • E.Nv)) + pairTerm P i i (1 / 2) E.Pt +
          fTerm (P.x i) (P.x i) (-1) (E.Xp.submatrix (Fin.natAdd (d i)) (Fin.natAdd (d i))) +
          pairTerm P i i (1 / 2) (-E.Yg) +
          onH i (-(((2 : ℚ) : ℂ) • E.Yg.submatrix (Fin.castAdd (P.z i)) (Fin.castAdd (P.z i)))) := by
        rw [ownTerm, eqE, eqP, neg, onH_add]
        simp only [fTerm_add, fyTerm_add]
        abel
      rw [eq]; exact T
    · change r.1.touched = _
      rw [t4, t123]; simp only [addList_twice]

theorem add_pair_exists [CellCalls.Total] {j : Fin J} (M : ArithModel) (S : BallForm n J d)
    (B : BallMat .complex (d i + P.z i) (d j + P.z j)) (f : ℚ) (yy : Bool) (same : yy = true → d i = d j) :
    ∃ out, out ∈ _CellFormPart2.add_pair P i j M S B f yy same ∧ out.2.2 = false :=
  _CellFormPart2.add_pair.exists_result P i j M S B f yy same

theorem ownStepAB.exists_result [CellCalls.Total] (M : ArithModel) (S : BallForm n J d) (B : OwnBalls (d i) (d i + P.z i))
    (Aom As Av : ℚ) : ∃ out, out ∈ ownStepAB P i M S B Aom As Av ∧ out.2 = false := by
  obtain ⟨r1, h1, f1⟩ := add_pair_exists P i M S B.energy (1 / 2) true (fun _ => rfl)
  obtain ⟨o1, k1⟩ := calls.scale.exists_result Aom B.yyOm
  obtain ⟨o2, k2⟩ := calls.scale.exists_result As B.yyS
  obtain ⟨o3, k3⟩ := calls.scale.exists_result Av B.yyV
  obtain ⟨r2, h2, f2⟩ := add_pair_exists P i M { r1.1 with H := (Function.update r1.1.H i
      (addC M (addC M (addC M (r1.2.1.getD (fun _ _ => .unknown .complex)) (negM o1)) (negM o2)) (negM o3))) }
    B.pot (1 / 2) false (fun _ => rfl)
  obtain ⟨s3, h3, f3⟩ := subOpt.exists_result r2.1 (P.x i) (Fin.natAdd (d i)) B.xpot
  have h4 : ∃ s4, s4 ∈ ygStepAB P i M s3.1 B.yg ∧ s4.2 = false := by
    unfold ygStepAB
    cases B.yg with
    | none => exact ⟨(s3.1, false), rfl, rfl⟩
    | some Yg =>
      obtain ⟨r, hr, fr⟩ := add_pair_exists P i M s3.1 (negM Yg) (1 / 2) true (fun _ => rfl)
      obtain ⟨two, ht⟩ := calls.scale.exists_result 2 (r.2.1.getD (fun _ _ => .unknown .complex))
      exact ⟨({ r.1 with H := Function.update r.1.H i (addC M (r.1.H i) two) }, r.2.2),
        Prog.mem_bind.2 ⟨r, hr, Prog.mem_bind.2 ⟨two, ht, rfl⟩⟩, fr⟩
  obtain ⟨s4, h4, f4⟩ := h4
  exact ⟨_, ⟨r1, h1, o1, k1, o2, k2, o3, k3, r2, h2, s3, h3, s4, h4, rfl⟩, by simp [f1, f2, f3, f4]⟩

end own

/-! ### Ports: a neighbour's port matrix and the own port matrix -/

/-- Lines 607-616: a port matrix of a neighbour. -/
noncomputable def neighbourStep (M : ArithModel) (P : Places n J) (S : BallForm n J d) (i : Fin J) {r1 r2 r3 c : ℕ}
    (g : ModeBalls r1 r2 r3 (d i + P.z i)) (N : Nbr n r1 r2 r3 c) (o : Option (PortBalls n (d i + P.z i))) :
    Prog (BallForm n J d × Bool) := do
  let Vw ← calls.mm N.mode.V N.w
  let Ow ← calls.mm N.mode.Om N.w
  let Sw ← calls.mm N.mode.S N.w
  let x ← _CellFormPart2._curl_pairing M N.lg N.sm g.S g.Om g.V Sw.1 Vw.1 Ow.1
  let s1 ← addColStep P S i N.cols x.1
  let s2 ← portPairStep s1.1 o N.cols x.1
  pure (s2.1, Vw.2 || Ow.2 || Sw.2 || x.2 || s1.2 || s2.2)

theorem neighbourStep_spec {M : ArithModel} {P : Places n J} {S : BallForm n J d} {i : Fin J} {r1 r2 r3 c : ℕ}
    {g : ModeBalls r1 r2 r3 (d i + P.z i)} {N : Nbr n r1 r2 r3 c} {o : Option (PortBalls n (d i + P.z i))}
    {G : ModeExact r1 r2 r3 (d i + P.z i)} (hg : g.Encloses G) {E : NbrExact r1 r2 r3 N.e c} (hN : N.Encloses E)
    {Wex : ∀ o : PortBalls n (d i + P.z i), Matrix (Fin (d i + P.z i)) (Fin o.c) ℂ}
    (ho : ∀ o', o = some o' → Function.Injective o'.cols ∧ EnclosesMat o'.w (Wex o'))
    (hi : Function.Injective (P.x i)) (hc : Function.Injective N.cols) {out : BallForm n J d × Bool}
    (h : out ∈ neighbourStep M P S i g N o) (fault : out.2 = false) :
    Adds S out.1 (nbrTerm P i G E N.cols Wex o) ∧ out.1.H = S.H ∧ out.1.touched = S.touched ∧
      ∀ always, (∀ a, N.cols a ∈ always) → S.Clean always → out.1.Clean always := by
  simp only [neighbourStep, Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨Vw, hV, Ow, hO, Sw, hS, x, hx, s1, h1, s2, h2, rfl⟩ := h
  simp only [Bool.or_eq_false_iff] at fault
  obtain ⟨⟨⟨⟨⟨f1, f2⟩, f3⟩, f4⟩, f5⟩, f6⟩ := fault
  have X : EnclosesMat x.1 (E.B G * E.W) := by
    have a := _CellFormPart2._curl_pairing.contract M hx f4 hN.L hN.Sg hg.S hg.Om hg.V
      (hS f3 _ _ hN.mode.S hN.W) (hV f1 _ _ hN.mode.V hN.W) (hO f2 _ _ hN.mode.Om hN.W)
    rwa [curlPair_mul] at a
  obtain ⟨a1, k1, t1, c1⟩ := addColStep_spec hi hc h1 f5 X
  obtain ⟨a2, y2, k2, t2⟩ := portPairStep_spec ho hc h2 f6 X
  refine ⟨a1.trans a2, k2.trans k1, t2.trans t1, fun always cin hcl => ?_⟩
  refine clean_of (c1 always cin hcl) (fun l => ?_) (fun l a _ _ r => ?_)
  · change s1.1.touched l ⊆ s2.1.touched l
    rw [t2]
  · change s2.1.Fy l r a = s1.1.Fy l r a
    rw [y2]

theorem neighbourStep.exists_result [CellCalls.Total] (M : ArithModel) (P : Places n J) (S : BallForm n J d) (i : Fin J)
    {r1 r2 r3 c : ℕ} (g : ModeBalls r1 r2 r3 (d i + P.z i)) (N : Nbr n r1 r2 r3 c)
    (o : Option (PortBalls n (d i + P.z i))) : ∃ out, out ∈ neighbourStep M P S i g N o ∧ out.2 = false := by
  obtain ⟨Vw, hV⟩ := calls.mm.exists_result N.mode.V N.w
  obtain ⟨Ow, hO⟩ := calls.mm.exists_result N.mode.Om N.w
  obtain ⟨Sw, hS⟩ := calls.mm.exists_result N.mode.S N.w
  obtain ⟨x, hx, fx⟩ := _CellFormPart2._curl_pairing.exists_result M N.lg N.sm g.S g.Om g.V Sw Vw Ow
  obtain ⟨s1, h1, f1⟩ := addColStep.exists_result P S i N.cols x.1
  obtain ⟨s2, h2, f2⟩ := portPairStep.exists_result s1.1 o N.cols x.1
  exact ⟨_, ⟨_, hV, _, hO, _, hS, x, hx, s1, h1, s2, h2, rfl⟩, by simp [fx, f1, f2]⟩

/-! ### The coupling between own modes (lines 596-641) -/

/-- Lines 598-599, 621-623, 634, 639 for one ordered pair `(i, j)` of own modes:
`B' = [-Om_i* S_a, S_i* L_a] [Om_j; V_j]`, then `add_pair(i, j, B', .5)`. -/
noncomputable def _CellFormPart3._own_and_cross_potentials.coupling (M : ArithModel) (P : Places n J)
    (S : BallForm n J d) (i j : Fin J) {r1 r2 r3 : ℕ} (lg : BallMat .complex r1 r3) (sm : BallMat .complex r2 r2)
    (Om_i : BallMat .complex r2 (d i + P.z i)) (S_i : BallMat .complex r1 (d i + P.z i))
    (Om_j : BallMat .complex r2 (d j + P.z j)) (V_j : BallMat .complex r3 (d j + P.z j)) :
    Prog (BallForm n J d × Bool) := do
  let t1 ← calls.hm Om_i sm
  let t2 ← calls.hm S_i lg
  let B ← calls.mm (hcat (negM t1.1) t2.1) (vcat Om_j V_j)
  let r ← _CellFormPart2.add_pair P i j M S B.1 (1 / 2) false (fun h => by cases h)
  pure (r.1, t1.2 || t2.2 || B.2 || r.2.2)

theorem _CellFormPart3._own_and_cross_potentials.coupling_exists [CellCalls.Total] (M : ArithModel) (P : Places n J)
    (S : BallForm n J d) (i j : Fin J) {r1 r2 r3 : ℕ} (lg : BallMat .complex r1 r3) (sm : BallMat .complex r2 r2)
    (Om_i : BallMat .complex r2 (d i + P.z i)) (S_i : BallMat .complex r1 (d i + P.z i))
    (Om_j : BallMat .complex r2 (d j + P.z j)) (V_j : BallMat .complex r3 (d j + P.z j)) :
    ∃ out, out ∈ _CellFormPart3._own_and_cross_potentials.coupling M P S i j lg sm Om_i S_i Om_j V_j ∧
      out.2 = false := by
  obtain ⟨t1, h1⟩ := calls.hm.exists_result Om_i sm
  obtain ⟨t2, h2⟩ := calls.hm.exists_result S_i lg
  obtain ⟨B, hB⟩ := calls.mm.exists_result (hcat (negM t1) t2) (vcat Om_j V_j)
  obtain ⟨r, hr, fr⟩ := _CellFormPart2.add_pair.exists_result P i j M S B (1 / 2) false (fun h => by cases h)
  exact ⟨(r.1, false || false || false || r.2.2),
    Prog.mem_bind.2 ⟨(t1, false), h1, Prog.mem_bind.2 ⟨(t2, false), h2, Prog.mem_bind.2 ⟨(B, false), hB,
      Prog.mem_bind.2 ⟨r, hr, rfl⟩⟩⟩⟩, by simp [fr]⟩

theorem _CellFormPart3._own_and_cross_potentials.coupling_pair (M : ArithModel) (P : Places n J)
    (S : BallForm n J d) (i j : Fin J) {r1 r2 r3 : ℕ} {lg : BallMat .complex r1 r3} {sm : BallMat .complex r2 r2}
    {Om_i : BallMat .complex r2 (d i + P.z i)} {S_i : BallMat .complex r1 (d i + P.z i)}
    {Om_j : BallMat .complex r2 (d j + P.z j)} {V_j : BallMat .complex r3 (d j + P.z j)}
    (hi : Function.Injective (P.x i)) (hj : Function.Injective (P.x j)) {L Sg Oi Si Oj Vj}
    (hL : EnclosesMat lg L) (hSg : EnclosesMat sm Sg) (hOi : EnclosesMat Om_i Oi) (hSi : EnclosesMat S_i Si)
    (hOj : EnclosesMat Om_j Oj) (hVj : EnclosesMat V_j Vj) {out : BallForm n J d × Bool}
    (h : out ∈ _CellFormPart3._own_and_cross_potentials.coupling M P S i j lg sm Om_i S_i Om_j V_j)
    (fault : out.2 = false) :
    Adds S out.1 (pairTerm P i j (1 / 2) (shortPair L Sg Si Oi Vj Oj)) ∧
    out.1.touched = addList (addList S.touched i (P.xs j)) j (P.xs i) ∧
    ∀ always, S.Clean always → out.1.Clean always := by
  simp only [_CellFormPart3._own_and_cross_potentials.coupling, Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨t1, h1, t2, h2, B, hB, r, hr, rfl⟩ := h
  simp only [Bool.or_eq_false_iff] at fault
  obtain ⟨⟨⟨f1, f2⟩, f3⟩, f4⟩ := fault
  have X : EnclosesMat B.1 (shortPair L Sg Si Oi Vj Oj) := by
    have a := hB f3 _ _ (hcat_encloses (negM_encloses (h1 f1 _ _ hOi hSg)) (h2 f2 _ _ hSi hL))
      (vcat_encloses hOj hVj)
    have e : hcatM (-(Oiᴴ * Sg)) (Siᴴ * L) * vcatM Oj Vj = shortPair L Sg Si Oi Vj Oj := by
      rw [hcatM_mul_vcatM, shortPair, Matrix.neg_mul]; abel
    rwa [e] at a
  obtain ⟨a, -, -, -, -, t, c⟩ := _CellFormPart2.add_pair.contract P i j M S B.1 (1 / 2) false
    (fun h => by cases h) hi hj hr f4 X
  exact ⟨a, t, c⟩

/-! ### One round of the loop -/

/-- The own form: nothing in part A (line 582); lines 585-593 in part AB; lines 548-561 and then `xk_constant`
(line 562, here the call `xk`) in part B. -/
noncomputable def ownStep (part : Part) (M : ArithModel) (P : Places n J) (S : BallForm n J d) (i : Fin J)
    (own : OwnBalls (d i) (d i + P.z i)) (Aom As Av : ℚ) (xk : BallForm n J d → Prog (BallForm n J d × Bool)) :
    Prog (BallForm n J d × Bool) :=
  match part with
  | .A => pure (S, false)
  | .AB => ownStepAB P i M S own Aom As Av
  | .B => do
    let s ← ownStepB P i M S own Aom As Av
    let t ← xk s.1
    pure (t.1, s.2 || t.2)

/-- `_CellFormPart3._own_and_cross_potentials` for one own mode `i`: the own form; in parts A and AB every neighbour
with ports (606-617) and every own neighbour (596-641, here one pair at a time); the own ports (574-578 or 643-647).
In part B the neighbours are only listed (line 573), `_cross_port_columns` adds them, and there is no coupling of own
modes. `ports` is the own port matrix with its potential (`yg`, or `yg_port`). The call of line 562 is
`xk_constant(i)`: `Q`, `num`, and `Sm`, `Vm` are its data. `Sm`, `Vm` are `S`, `V` of mode `i` after the substitution; the
program passes the same matrices that `g.S`, `g.V` are. The definition leaves them free, so the contract covers that.
Lines 615, 616 and 646 are `calls.add_into` (`symIntoStep`, `intoStep`), as in the program. -/
noncomputable def _CellFormPart3._own_and_cross_potentials (M : ArithModel) (P : Places n J) (S : BallForm n J d)
    (i : Fin J) (part : Part) (own : OwnBalls (d i) (d i + P.z i)) (Aom As Av : ℚ) (Q : ℕ) (num : XkNums)
    (Sm : BallMat .complex (9 * nS Q) (d i + P.z i)) (Vm : BallMat .complex (3 * nV Q) (d i + P.z i)) {r1 r2 r3 : ℕ} (g : ModeBalls r1 r2 r3 (d i + P.z i))
    (nbrs : List (Σ c, Nbr n r1 r2 r3 c)) (owns : List (OwnNbr P d r1 r2 r3))
    (ports : Option (PortBalls n (d i + P.z i) × BallMat .complex (d i + P.z i) (d i + P.z i))) :
    Prog (BallForm n J d × Bool) := do
  let s1 ← ownStep part M P S i own Aom As Av (fun T => _CellFormPart2.xk_constant P T i Q num Sm Vm)
  let s2 ← loopM (fun T N => neighbourStep M P T i g N.2 (ports.map Prod.fst))
    (if part = .B then [] else nbrs) (s1.1, false)
  let s3 ← loopM (fun T c => _CellFormPart3._own_and_cross_potentials.coupling M P T i c.j c.lg c.sm g.Om g.S
    c.Om c.V) (if part = .B then [] else owns) (s2.1, false)
  let s4 ← ownPortsOpt (decide (part = .B)) P s3.1 i ports
  pure (s4.1, s1.2 || s2.2 || s3.2 || s4.2)

section writesH

variable (P : Places n J) (i : Fin J)

/-! ### Which steps write `H` (lines 555, 585, 592)

These lemmas assume nothing and hold with and without a report. -/

theorem add_pair_keeps_H {j : Fin J} {M : ArithModel} {S : BallForm n J d}
    {B : BallMat .complex (d i + P.z i) (d j + P.z j)} {f : ℚ} {yy : Bool} {same : yy = true → d i = d j}
    {out : BallForm n J d × Option (BallMat .complex (d i) (d j)) × Bool}
    (h : out ∈ _CellFormPart2.add_pair P i j M S B f yy same) : out.1.H = S.H := by
  simp only [_CellFormPart2.add_pair, Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨s1, h1, s2, h2, s3, h3, K, -, rfl⟩ := h
  change s3.1.H = S.H
  rw [fyStep_H h3, fyStep_H h2, symStep_H h1]

theorem subOpt_H {S : BallForm n J d} {z b : ℕ} {a : Fin z → Fin n} {sel : Fin z → Fin b}
    {X : Option (BallMat .complex b b)} {out : BallForm n J d × Bool} (h : out ∈ subOpt S a sel X) :
    out.1.H = S.H := by
  cases X with
  | none =>
    have e : out = (S, false) := h
    rw [e]
  | some A => exact fStep_H (show out ∈ fStep S a a (pick A sel sel) (-1) from h)

theorem xk_constant_H {S : BallForm n J d} {Q : ℕ} {num : XkNums} {Sm : BallMat .complex (9 * nS Q) (d i + P.z i)}
    {Vm : BallMat .complex (3 * nV Q) (d i + P.z i)} {out : BallForm n J d × Bool}
    (h : out ∈ _CellFormPart2.xk_constant P S i Q num Sm Vm) : out.1.H = S.H := by
  simp only [_CellFormPart2.xk_constant, Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨gs, -, gv, -, s1, h1, s2, h2, rfl⟩ := h
  change s2.1.H = S.H
  rw [fStep_H h2, fStep_H h1]

theorem ownStepB_H {M : ArithModel} {S : BallForm n J d} {B : OwnBalls (d i) (d i + P.z i)} {Aom As Av : ℚ}
    {out : BallForm n J d × Bool} (h : out ∈ ownStepB P i M S B Aom As Av) {j : Fin J} (ne : j ≠ i) :
    out.1.H j = S.H j := by
  simp only [ownStepB, Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨o1, -, o2, -, o3, -, g, -, s2, h2, s3, h3, s5, h5, rfl⟩ := h
  change s5.1.H j = S.H j
  rw [subOpt_H h5]
  change s3.1.H j = S.H j
  rw [fyStep_H h3, fStep_H h2]
  exact Function.update_of_ne ne _ _

theorem ownStepAB_H {M : ArithModel} {S : BallForm n J d} {B : OwnBalls (d i) (d i + P.z i)} {Aom As Av : ℚ}
    {out : BallForm n J d × Bool} (h : out ∈ ownStepAB P i M S B Aom As Av) {j : Fin J} (ne : j ≠ i) :
    out.1.H j = S.H j := by
  simp only [ownStepAB, Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨r1, h1, o1, -, o2, -, o3, -, r2, h2, s3, h3, s4, h4, rfl⟩ := h
  have a : s3.1.H j = S.H j := by
    rw [subOpt_H h3, add_pair_keeps_H P i h2]
    change Function.update r1.1.H i _ j = S.H j
    rw [Function.update_of_ne ne, add_pair_keeps_H P i h1]
  change s4.1.H j = S.H j
  unfold ygStepAB at h4
  cases hY : B.yg with
  | none =>
    rw [hY] at h4
    have e : s4 = (s3.1, false) := h4
    rw [e]; exact a
  | some Yg =>
    rw [hY] at h4
    simp only [Prog.mem_bind, Prog.mem_pure] at h4
    obtain ⟨r, hr, two, -, rfl⟩ := h4
    change Function.update r.1.H i _ j = S.H j
    rw [Function.update_of_ne ne, add_pair_keeps_H P i hr]
    exact a

theorem addColStep_H {S : BallForm n J d} {c : ℕ} {cols : Fin c → Fin n} {X : BallMat .complex (d i + P.z i) c}
    {out : BallForm n J d × Bool} (h : out ∈ addColStep P S i cols X) : out.1.H = S.H := by
  simp only [addColStep, Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨s1, h1, s2, h2, rfl⟩ := h
  change s2.1.H = S.H
  rw [fyStep_H h2, symStep_H h1]

theorem portPairStep_H {S : BallForm n J d} {b c : ℕ} {o : Option (PortBalls n b)} {cols : Fin c → Fin n}
    {x : BallMat .complex b c} {out : BallForm n J d × Bool} (h : out ∈ portPairStep S o cols x) :
    out.1.H = S.H := by
  cases o with
  | none =>
    have e : out = (S, false) := h
    rw [e]
  | some o =>
    simp only [portPairStep, Prog.mem_bind, Prog.mem_pure] at h
    obtain ⟨g, -, u, -, r, hr, rfl⟩ := h
    have a := symIntoStep_H hr
    exact a

theorem neighbourStep_H {M : ArithModel} {S : BallForm n J d} {r1 r2 r3 c : ℕ}
    {g : ModeBalls r1 r2 r3 (d i + P.z i)} {N : Nbr n r1 r2 r3 c} {o : Option (PortBalls n (d i + P.z i))}
    {out : BallForm n J d × Bool} (h : out ∈ neighbourStep M P S i g N o) : out.1.H = S.H := by
  simp only [neighbourStep, Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨Vw, -, Ow, -, Sw, -, x, -, s1, h1, s2, h2, rfl⟩ := h
  change s2.1.H = S.H
  rw [portPairStep_H h2, addColStep_H P i h1]

theorem coupling_H {M : ArithModel} {S : BallForm n J d} {j : Fin J} {r1 r2 r3 : ℕ} {lg : BallMat .complex r1 r3}
    {sm : BallMat .complex r2 r2} {Om_i : BallMat .complex r2 (d i + P.z i)} {S_i : BallMat .complex r1 (d i + P.z i)}
    {Om_j : BallMat .complex r2 (d j + P.z j)} {V_j : BallMat .complex r3 (d j + P.z j)}
    {out : BallForm n J d × Bool}
    (h : out ∈ _CellFormPart3._own_and_cross_potentials.coupling M P S i j lg sm Om_i S_i Om_j V_j) :
    out.1.H = S.H := by
  simp only [_CellFormPart3._own_and_cross_potentials.coupling, Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨t1, -, t2, -, B, -, r, hr, rfl⟩ := h
  exact add_pair_keeps_H P i hr

theorem ownPortsStep_H {partB : Bool} {S : BallForm n J d} {o : PortBalls n (d i + P.z i)}
    {Mb : BallMat .complex (d i + P.z i) (d i + P.z i)} {out : BallForm n J d × Bool}
    (h : out ∈ ownPortsStep partB P S i o Mb) : out.1.H = S.H := by
  simp only [ownPortsStep, Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨x, -, s1, h1, g, -, s2, h2, rfl⟩ := h
  have two : s2.1.H = s1.1.H := by
    unfold ownPortsF at h2
    cases partB with
    | true => exact fStep_H (show s2 ∈ fStep s1.1 o.cols o.cols g.1 (-1) from h2)
    | false => exact intoStep_H (show s2 ∈ intoStep s1.1 o.cols o.cols (negM g.1) from h2)
  change s2.1.H = S.H
  rw [two, addColStep_H P i h1]

omit [CellCalls] in
theorem loopM_H {α : Type} {g : BallForm n J d → α → Prog (BallForm n J d × Bool)} (j : Fin J) {l : List α}
    {s out : BallForm n J d × Bool} (h : out ∈ loopM g l s)
    (step : ∀ x ∈ l, ∀ S out, out ∈ g S x → out.1.H j = S.H j) : out.1.H j = s.1.H j := by
  induction l generalizing s with
  | nil =>
    have e : out = s := h
    rw [e]
  | cons x l ih =>
    simp only [loopM, List.foldlM_cons, Prog.mem_bind, Prog.mem_pure] at h
    obtain ⟨t, ⟨r, hr, rfl⟩, rest⟩ := h
    rw [ih rest (fun y hy => step y (List.mem_cons_of_mem _ hy))]
    exact step x (by simp) s.1 r hr

/-- **The round of the mode `i` writes no `H j` but `H i`** (lines 555, 585, 592). No assumption, and it holds with and
without a report. -/
theorem _CellFormPart3._own_and_cross_potentials.writes_only_H_i (M : ArithModel) (S : BallForm n J d) (part : Part)
    (own : OwnBalls (d i) (d i + P.z i)) (Aom As Av : ℚ) (Q : ℕ) (num : XkNums)
    (Sm : BallMat .complex (9 * nS Q) (d i + P.z i)) (Vm : BallMat .complex (3 * nV Q) (d i + P.z i)) {r1 r2 r3 : ℕ}
    (g : ModeBalls r1 r2 r3 (d i + P.z i)) (nbrs : List (Σ c, Nbr n r1 r2 r3 c)) (owns : List (OwnNbr P d r1 r2 r3))
    (ports : Option (PortBalls n (d i + P.z i) × BallMat .complex (d i + P.z i) (d i + P.z i)))
    {out : BallForm n J d × Bool}
    (h : out ∈ _CellFormPart3._own_and_cross_potentials M P S i part own Aom As Av Q num Sm Vm g nbrs owns ports) :
    ∀ j, j ≠ i → out.1.H j = S.H j := by
  intro j ne
  simp only [_CellFormPart3._own_and_cross_potentials, Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨s1, h1, s2, h2, s3, h3, s4, h4, rfl⟩ := h
  have one : s1.1.H j = S.H j := by
    unfold ownStep at h1
    cases part with
    | A =>
      have e : s1 = (S, false) := h1
      rw [e]
    | AB => exact ownStepAB_H P i h1 ne
    | B =>
      simp only [Prog.mem_bind, Prog.mem_pure] at h1
      obtain ⟨s, hs, t, ht, rfl⟩ := h1
      change t.1.H j = S.H j
      rw [xk_constant_H P i ht]
      exact ownStepB_H P i hs ne
  have two : s2.1.H j = s1.1.H j := by
    have step := loopM_H j h2
    exact step (fun N _ T o ho => congrFun (neighbourStep_H P i ho) j)
  have three : s3.1.H j = s2.1.H j := by
    have step := loopM_H j h3
    exact step (fun c _ T o ho => congrFun (coupling_H P i ho) j)
  have four : s4.1.H = s3.1.H := by
    unfold ownPortsOpt at h4
    cases ports with
    | none =>
      have e : s4 = (s3.1, false) := h4
      rw [e]
    | some o => exact ownPortsStep_H P i h4
  change s4.1.H j = S.H j
  rw [four, three, two, one]

end writesH

/-- The call of line 562 as `_own_and_cross_potentials` uses it, from `xk_constant.contract`: without a report the value
grows by `xkTerm`, no list `t` changes, and `F j` stays clean. -/
theorem xk_constant_step (P : Places n J) (i : Fin J) (Q : ℕ) (num : XkNums)
    (Sm : BallMat .complex (9 * nS Q) (d i + P.z i)) (Vm : BallMat .complex (3 * nV Q) (d i + P.z i))
    (hi : Function.Injective (P.x i)) {Sx : Matrix (Fin (9 * nS Q)) (Fin (d i + P.z i)) ℂ}
    {Vx : Matrix (Fin (3 * nV Q)) (Fin (d i + P.z i)) ℂ} (hS : EnclosesMat Sm Sx) (hV : EnclosesMat Vm Vx) :
    ∀ (T : BallForm n J d) out, out ∈ _CellFormPart2.xk_constant P T i Q num Sm Vm → out.2 = false →
      Adds T out.1 (xkTerm P i Q num Sx Vx) ∧ out.1.touched = T.touched ∧
        ∀ always, T.Clean always → out.1.Clean always := by
  intro T out h fault
  obtain ⟨a, -, -, y, -, t⟩ := _CellFormPart2.xk_constant.contract P T i Q num Sm Vm hi h fault hS hV
  refine ⟨a, t, fun always hc j c hj ha r => ?_⟩
  rw [y]; exact hc j c (by rwa [t] at hj) ha r

/-- **`_own_and_cross_potentials`**, one own mode, without a report:
1. the balls then enclose `E + Δ`, and `Δ` is Hermitian;
2. its value: (parts AB, B) `ownValue`, item 1 of the page; (part B) the value of what `xk_constant` adds, item 5; (parts
   A, AB) for each neighbour with ports `2 Re T_i* B w_j eta - Re (w_i eta_i)* B w_j eta`, item 3; (parts A, AB) for
   each own neighbour `Re T_i* B' T_j` without the y-y part, with the shorter matrix `B'` of line 599 (item 2 after
   `.coupling_sum`); `2 Re T_i* Y w_i eta - (w_i eta)* Y (w_i eta)`, item 4;
3. `t_i` gets the group of `(ξ_i, x_i)` if there is an own form; each own neighbour `j` is entered in `t_i`, and `i` in
   `t_j`; nothing is taken out of a list; `F j` is written only at listed places and at port columns;
4. `H j` is unchanged for every `j ≠ i`. So after this round the next own mode may again assume exact zeros; a list of
   rounds is chained in `CellFormRounds.lean`.
Assumes: `H i` holds exact zeros before (it is "none"); `_own_terms` and `geometry` give the Hermitian matrices `E`; the
port columns are different (`columns.md`); `Yp` (`yg` or `yg_port`) is Hermitian; `Sm`, `Vm` enclose `Sx`, `Vx`. What
line 562 adds is the term of `xk_constant.contract` (`xkTerm`). Calls of `CellCalls` used: `mm`, `hm`, `scale`,
`accumulate`, `add_into`. -/
theorem _CellFormPart3._own_and_cross_potentials.contract (M : ArithModel) (P : Places n J) (hP : P.Good)
    (S : BallForm n J d) (i : Fin J) (part : Part) (own : OwnBalls (d i) (d i + P.z i)) (Aom As Av : ℚ)
    (Q : ℕ) (num : XkNums) (Sm : BallMat .complex (9 * nS Q) (d i + P.z i))
    (Vm : BallMat .complex (3 * nV Q) (d i + P.z i)) {r1 r2 r3 : ℕ} (g : ModeBalls r1 r2 r3 (d i + P.z i))
    (nbrs : List (Σ c, Nbr n r1 r2 r3 c)) (owns : List (OwnNbr P d r1 r2 r3))
    (ports : Option (PortBalls n (d i + P.z i) × BallMat .complex (d i + P.z i) (d i + P.z i)))
    (zero : S.H i = fun _ _ => BallOf.point (k := .complex) (float64Zero, float64Zero))
    {E : OwnExact (d i) (d i + P.z i)} (hown : own.Encloses E) (herm : E.Herm)
    {Sx : Matrix (Fin (9 * nS Q)) (Fin (d i + P.z i)) ℂ} {Vx : Matrix (Fin (3 * nV Q)) (Fin (d i + P.z i)) ℂ}
    (hS : EnclosesMat Sm Sx) (hV : EnclosesMat Vm Vx)
    {G : ModeExact r1 r2 r3 (d i + P.z i)} (hg : g.Encloses G)
    (ex : ∀ N : Σ c, Nbr n r1 r2 r3 c, NbrExact r1 r2 r3 N.2.e N.1)
    (hn : ∀ N ∈ nbrs, N.2.Encloses (ex N) ∧ Function.Injective N.2.cols)
    (oex : ∀ c : OwnNbr P d r1 r2 r3, OwnNbrExact P d r1 r2 r3 c.j) (ho : ∀ c ∈ owns, c.Encloses (oex c))
    (Wex : ∀ o : PortBalls n (d i + P.z i), Matrix (Fin (d i + P.z i)) (Fin o.c) ℂ)
    (Yp : Matrix (Fin (d i + P.z i)) (Fin (d i + P.z i)) ℂ)
    (hp : ∀ o, ports = some o → Function.Injective o.1.cols ∧ EnclosesMat o.1.w (Wex o.1) ∧ EnclosesMat o.2 Yp ∧
      Yp.IsHermitian)
    {out : BallForm n J d × Bool}
    (h : out ∈ _CellFormPart3._own_and_cross_potentials M P S i part own Aom As Av Q num Sm Vm g nbrs owns ports)
    (fault : out.2 = false) :
    Adds S out.1 (ownAndCrossTerm P i part E Aom As Av (xkTerm P i Q num Sx Vx) G nbrs ex owns oex ports Wex Yp) ∧
    Herm (ownAndCrossTerm P i part E Aom As Av (xkTerm P i Q num Sx Vx) G nbrs ex owns oex ports Wex Yp) ∧
    (∀ v y, (ownAndCrossTerm P i part E Aom As Av (xkTerm P i Q num Sx Vx) G nbrs ex owns oex ports Wex Yp).value v y =
      (if part = .A then 0 else ownValue P i E Aom As Av v y) +
      (if part = .B then (xkTerm P i Q num Sx Vx).value v y else 0) +
      ((if part = .B then [] else nbrs).map fun N =>
        2 * (star (modeVec P v y i) ⬝ᵥ (((ex N).B G * (ex N).W) *ᵥ (v ∘ N.2.cols))).re +
        (ports.map Prod.fst).elim 0 (fun o =>
          -(star (Wex o *ᵥ (v ∘ o.cols)) ⬝ᵥ (((ex N).B G * (ex N).W) *ᵥ (v ∘ N.2.cols))).re)).sum +
      ((if part = .B then [] else owns).map fun c =>
        (star (modeVec P v y i) ⬝ᵥ (shortPair (oex c).L (oex c).Sg G.S G.Om (oex c).V (oex c).Om *ᵥ
          modeVec P v y c.j)).re -
        (star (y i) ⬝ᵥ ((shortPair (oex c).L (oex c).Sg G.S G.Om (oex c).V (oex c).Om).submatrix
          (Fin.castAdd (P.z i)) (Fin.castAdd (P.z c.j)) *ᵥ y c.j)).re).sum +
      ports.elim 0 fun o => 2 * (star (modeVec P v y i) ⬝ᵥ (Yp *ᵥ (Wex o.1 *ᵥ (v ∘ o.1.cols)))).re -
        qf Yp (Wex o.1 *ᵥ (v ∘ o.1.cols))) ∧
    (∀ l, S.touched l ⊆ out.1.touched l) ∧
    (part ≠ .A → P.xs i ⊆ out.1.touched i) ∧
    (part ≠ .B → ∀ c ∈ owns, P.xs c.j ⊆ out.1.touched i ∧ P.xs i ⊆ out.1.touched c.j) ∧
    (∀ j, j ≠ i → out.1.H j = S.H j) ∧
    ∀ always, (∀ N ∈ nbrs, ∀ a, N.2.cols a ∈ always) → (∀ o, ports = some o → ∀ a, o.1.cols a ∈ always) →
      S.Clean always → out.1.Clean always := by
  have hi := hP.x_injective i
  have onlyH := _CellFormPart3._own_and_cross_potentials.writes_only_H_i P i M S part own Aom As Av Q num Sm Vm g nbrs
    owns ports h
  obtain ⟨Δxk, hΔ⟩ : ∃ Δ : Form n J d, Δ = xkTerm P i Q num Sx Vx := ⟨_, rfl⟩
  have hermxk : Herm Δxk := hΔ ▸ herm_xkTerm _ _ _ _ _ _
  have hxk := xk_constant_step P i Q num Sm Vm hi hS hV
  rw [← hΔ] at hxk ⊢
  have hermT : Herm (ownAndCrossTerm P i part E Aom As Av Δxk G nbrs ex owns oex ports Wex Yp) := by
    refine ((((?_ : Herm _).add (?_ : Herm _)).add (herm_list_sum _ fun F hF => ?_)).add
      (herm_list_sum _ fun F hF => ?_)).add ?_
    · split_ifs
      · exact Herm.zero
      · exact herm_ownTerm P i herm _ _ _
    · split_ifs
      · exact hermxk
      · exact Herm.zero
    · obtain ⟨N, -, rfl⟩ := List.mem_map.1 hF
      exact (herm_colTerm _ _ _ _).add (herm_portTerm _ _ _ _)
    · obtain ⟨c, -, rfl⟩ := List.mem_map.1 hF
      exact herm_pairTerm _ _ _ _ _
    · cases ports with
      | none => exact Herm.zero
      | some o => exact herm_ownPortTerm _ _ _ (hp o rfl).2.2.2 _
  have value : ∀ v y, (ownAndCrossTerm P i part E Aom As Av Δxk G nbrs ex owns oex ports Wex Yp).value v y =
      (if part = .A then 0 else ownValue P i E Aom As Av v y) +
      (if part = .B then Δxk.value v y else 0) +
      ((if part = .B then [] else nbrs).map fun N =>
        2 * (star (modeVec P v y i) ⬝ᵥ (((ex N).B G * (ex N).W) *ᵥ (v ∘ N.2.cols))).re +
        (ports.map Prod.fst).elim 0 (fun o =>
          -(star (Wex o *ᵥ (v ∘ o.cols)) ⬝ᵥ (((ex N).B G * (ex N).W) *ᵥ (v ∘ N.2.cols))).re)).sum +
      ((if part = .B then [] else owns).map fun c =>
        (star (modeVec P v y i) ⬝ᵥ (shortPair (oex c).L (oex c).Sg G.S G.Om (oex c).V (oex c).Om *ᵥ
          modeVec P v y c.j)).re -
        (star (y i) ⬝ᵥ ((shortPair (oex c).L (oex c).Sg G.S G.Om (oex c).V (oex c).Om).submatrix
          (Fin.castAdd (P.z i)) (Fin.castAdd (P.z c.j)) *ᵥ y c.j)).re).sum +
      ports.elim 0 fun o => 2 * (star (modeVec P v y i) ⬝ᵥ (Yp *ᵥ (Wex o.1 *ᵥ (v ∘ o.1.cols)))).re -
        qf Yp (Wex o.1 *ᵥ (v ∘ o.1.cols)) := by
    intro v y
    rw [ownAndCrossTerm, value_add, value_add, value_add, value_add, value_list_sum, value_list_sum, List.map_map,
      List.map_map]
    congr 1
    · congr 1
      · congr 1
        · congr 1
          · split_ifs
            · exact Form.value_zero v y
            · exact value_ownTerm P i herm _ _ _ _ _
          · split_ifs
            · rfl
            · exact Form.value_zero v y
        · congr 1
          refine List.map_congr_left fun N _ => ?_
          change (colTerm P i _ _ + portTerm Wex _ _ _ : Form n J d).value v y = _
          rw [value_add, value_colTerm, value_portTerm]
      · congr 1
        refine List.map_congr_left fun c _ => ?_
        change (pairTerm P i c.j (1 / 2) _ : Form n J d).value v y = _
        rw [value_pairTerm]
        push_cast; ring
    · cases ports with
      | none => exact Form.value_zero v y
      | some o => exact (value_ownPortTerm P i _ (hp o rfl).2.2.2 _ v y).1
  simp only [_CellFormPart3._own_and_cross_potentials, Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨s1, h1, s2, h2, s3, h3, s4, h4, rfl⟩ := h
  simp only [Bool.or_eq_false_iff] at fault
  obtain ⟨⟨⟨f1, f2⟩, f3⟩, f4⟩ := fault
  have one : Adds S s1.1 ((if part = .A then 0 else ownTerm P i E Aom As Av) + (if part = .B then Δxk else 0)) ∧
      (∀ l, S.touched l ⊆ s1.1.touched l) ∧ (part ≠ .A → P.xs i ⊆ s1.1.touched i) ∧
      ∀ always, S.Clean always → s1.1.Clean always := by
    have listed : ∀ T : BallForm n J d, T.touched = addList S.touched i (P.xs i) →
        (∀ l, S.touched l ⊆ T.touched l) ∧ P.xs i ⊆ T.touched i := by
      intro T e
      rw [e]
      exact ⟨fun l => subset_addList _ _ _ _, fun z hz => mem_addList_self _ _ hz⟩
    unfold ownStep at h1
    cases part with
    | A =>
      have e : s1 = (S, false) := h1
      rw [e]
      refine ⟨?_, fun _ => subset_rfl, fun c => absurd rfl c, fun _ c => c⟩
      rw [if_pos rfl, if_neg (by decide), add_zero]; exact Adds.refl _
    | AB =>
      obtain ⟨a, t, c⟩ := ownStepAB_spec P i hi zero hown herm h1 f1
      refine ⟨?_, (listed _ t).1, fun _ => (listed _ t).2, c⟩
      rw [if_neg (by decide), if_neg (by decide), add_zero]; exact a
    | B =>
      simp only [Prog.mem_bind, Prog.mem_pure] at h1
      obtain ⟨s, hs, t, ht, rfl⟩ := h1
      simp only [Bool.or_eq_false_iff] at f1
      obtain ⟨a, ts, c⟩ := ownStepB_spec P i hi zero hown hs f1.1
      obtain ⟨a', t', c'⟩ := hxk _ _ ht f1.2
      have e : t.1.touched = addList S.touched i (P.xs i) := t'.trans ts
      refine ⟨?_, (listed _ e).1, fun _ => (listed _ e).2, fun al x => c' al (c al x)⟩
      rw [if_neg (by decide), if_pos rfl]; exact a.trans a'
  obtain ⟨a1, m1, i1, c1⟩ := one
  have two := stepLoop_spec (d := d)
    (fun N : Σ c, Nbr n r1 r2 r3 c => nbrTerm P i G (ex N) N.2.cols Wex (ports.map Prod.fst))
    (fun A B => B.touched = A.touched ∧
      ∀ always, (∀ N ∈ nbrs, ∀ a, N.2.cols a ∈ always) → A.Clean always → B.Clean always)
    (fun _ _ => True) (fun _ => ⟨rfl, fun _ _ c => c⟩)
    (fun _ _ _ a b => ⟨b.1.trans a.1, fun al x c => b.2 al x (a.2 al x c)⟩) (fun _ _ _ _ _ => trivial)
    (if part = .B then [] else nbrs) (fun N hN T o' ho' fo => by
      have mem : N ∈ nbrs := by
        split_ifs at hN
        · simp at hN
        · exact hN
      have hports : ∀ o'', ports.map Prod.fst = some o'' →
          Function.Injective o''.cols ∧ EnclosesMat o''.w (Wex o'') := by
        intro o'' e
        obtain ⟨o, eo, rfl⟩ := Option.map_eq_some_iff.1 e
        exact ⟨(hp o eo).1, (hp o eo).2.1⟩
      obtain ⟨a, -, t, c⟩ := neighbourStep_spec hg (hn N mem).1 hports hi (hn N mem).2 ho' fo
      exact ⟨a, ⟨t, fun al x => c al (x N mem)⟩, trivial⟩) _ s2 h2 f2
  obtain ⟨-, a2, ⟨t2, c2⟩, -⟩ := two
  have three := stepLoop_spec (d := d)
    (fun c : OwnNbr P d r1 r2 r3 =>
      pairTerm P i c.j (1 / 2) (shortPair (oex c).L (oex c).Sg G.S G.Om (oex c).V (oex c).Om))
    (fun A B => (∀ l, A.touched l ⊆ B.touched l) ∧ ∀ always, A.Clean always → B.Clean always)
    (fun c B => P.xs c.j ⊆ B.touched i ∧ P.xs i ⊆ B.touched c.j)
    (fun _ => ⟨fun _ => subset_rfl, fun _ c => c⟩)
    (fun _ _ _ a b => ⟨fun l => (a.1 l).trans (b.1 l), fun al c => b.2 al (a.2 al c)⟩)
    (fun _ _ _ q m => ⟨q.1.trans (m.1 _), q.2.trans (m.1 _)⟩)
    (if part = .B then [] else owns) (fun c hc T o' ho' fo => by
      have mem : c ∈ owns := by
        split_ifs at hc
        · simp at hc
        · exact hc
      have e := ho c mem
      obtain ⟨a, t, cl⟩ := _CellFormPart3._own_and_cross_potentials.coupling_pair M P T i c.j hi
        (hP.x_injective c.j) e.L e.Sg hg.Om hg.S e.Om e.V ho' fo
      refine ⟨a, ⟨fun l => ?_, cl⟩, ?_, ?_⟩
      · rw [t]; exact (subset_addList _ _ _ _).trans (subset_addList _ _ _ _)
      · rw [t]; exact fun z hz => subset_addList _ _ _ _ (mem_addList_self _ _ hz)
      · rw [t]; exact fun z hz => mem_addList_self _ _ hz) _ s3 h3 f3
  obtain ⟨-, a3, ⟨m3, c3⟩, q3⟩ := three
  have four : Adds s3.1 s4.1 (ports.elim 0 fun o => ownPortTerm P i o.1.cols Yp (Wex o.1)) ∧
      s4.1.touched = s3.1.touched ∧
      ∀ always, (∀ o, ports = some o → ∀ a, o.1.cols a ∈ always) → s3.1.Clean always → s4.1.Clean always := by
    unfold ownPortsOpt at h4
    cases ports with
    | none =>
      have e : s4 = (s3.1, false) := h4
      rw [e]; exact ⟨Adds.refl _, rfl, fun _ _ c => c⟩
    | some o =>
      obtain ⟨ic, hw, hy, -⟩ := hp o rfl
      obtain ⟨a, -, t, c⟩ := ownPortsStep_spec hy hw hi ic h4 f4
      exact ⟨a, t, fun al x => c al (x o rfl)⟩
  obtain ⟨a4, t4, c4⟩ := four
  have m : ∀ l, s1.1.touched l ⊆ s3.1.touched l := fun l => by
    refine (?_ : s1.1.touched l ⊆ s2.1.touched l).trans (m3 l)
    rw [t2]
  refine ⟨(((a1.trans a2).trans a3).trans a4), hermT, value, fun l => ?_, fun ne => ?_, fun ne c hc => ?_, onlyH,
    fun always x y hc => c4 always y (c3 always (c2 always x (c1 always hc)))⟩
  · change S.touched l ⊆ s4.1.touched l
    rw [t4]; exact (m1 l).trans (m l)
  · change P.xs i ⊆ s4.1.touched i
    rw [t4]; exact (i1 ne).trans (m i)
  · change _ ⊆ s4.1.touched i ∧ _ ⊆ s4.1.touched c.j
    rw [t4]
    exact q3 c (by rw [if_neg ne]; exact hc)

/-- There is a result without a report. -/
theorem _CellFormPart3._own_and_cross_potentials.exists_result [CellCalls.Total] (M : ArithModel) (P : Places n J)
    (S : BallForm n J d) (i : Fin J) (part : Part) (own : OwnBalls (d i) (d i + P.z i)) (Aom As Av : ℚ)
    (Q : ℕ) (num : XkNums) (Sm : BallMat .complex (9 * nS Q) (d i + P.z i))
    (Vm : BallMat .complex (3 * nV Q) (d i + P.z i)) {r1 r2 r3 : ℕ} (g : ModeBalls r1 r2 r3 (d i + P.z i)) (nbrs : List (Σ c, Nbr n r1 r2 r3 c))
    (owns : List (OwnNbr P d r1 r2 r3))
    (ports : Option (PortBalls n (d i + P.z i) × BallMat .complex (d i + P.z i) (d i + P.z i))) :
    ∃ out, out ∈ _CellFormPart3._own_and_cross_potentials M P S i part own Aom As Av Q num Sm Vm g nbrs owns ports ∧
      out.2 = false := by
  have h1 : ∃ s1, s1 ∈ ownStep part M P S i own Aom As Av
      (fun T => _CellFormPart2.xk_constant P T i Q num Sm Vm) ∧ s1.2 = false := by
    unfold ownStep
    cases part with
    | A => exact ⟨(S, false), rfl, rfl⟩
    | AB => exact ownStepAB.exists_result P i M S own Aom As Av
    | B =>
      obtain ⟨s, hs, fs⟩ := ownStepB.exists_result P i M S own Aom As Av
      obtain ⟨t, ht, ft⟩ := _CellFormPart2.xk_constant.exists_result P s.1 i Q num Sm Vm
      exact ⟨(t.1, s.2 || t.2), Prog.mem_bind.2 ⟨s, hs, Prog.mem_bind.2 ⟨t, ht, rfl⟩⟩, by simp [fs, ft]⟩
  obtain ⟨s1, h1, f1⟩ := h1
  obtain ⟨s2, h2, f2⟩ := loop_exists
    (f := fun T (N : Σ c, Nbr n r1 r2 r3 c) => neighbourStep M P T i g N.2 (ports.map Prod.fst))
    (if part = .B then [] else nbrs) (fun T N _ => neighbourStep.exists_result M P T i g N.2 _) s1.1
  obtain ⟨s3, h3, f3⟩ := loop_exists
    (f := fun T (c : OwnNbr P d r1 r2 r3) =>
      _CellFormPart3._own_and_cross_potentials.coupling M P T i c.j c.lg c.sm g.Om g.S c.Om c.V)
    (if part = .B then [] else owns)
    (fun T c _ => _CellFormPart3._own_and_cross_potentials.coupling_exists M P T i c.j c.lg c.sm g.Om g.S c.Om c.V)
    s2.1
  have h4 : ∃ s4, s4 ∈ ownPortsOpt (decide (part = .B)) P s3.1 i ports ∧ s4.2 = false := by
    unfold ownPortsOpt
    cases ports with
    | none => exact ⟨(s3.1, false), rfl, rfl⟩
    | some o => exact ownPortsStep.exists_result _ P s3.1 i o.1 o.2
  obtain ⟨s4, h4, f4⟩ := h4
  exact ⟨_, ⟨s1, h1, s2, h2, s3, h3, s4, h4, rfl⟩, by simp [f1, f2, f3, f4]⟩

/-- The hypotheses of the contract can hold together: part B, exact matrices 0 in balls of any size, no neighbour, no
port. -/
example  [CellCalls.Total](M : ArithModel) (i : Fin J) (P : Places n J) (Q : ℕ) (num : XkNums) :
    ∃ (own : OwnBalls (d i) (d i + P.z i)) (E : OwnExact (d i) (d i + P.z i))
      (Sm : BallMat .complex (9 * nS Q) (d i + P.z i)) (Vm : BallMat .complex (3 * nV Q) (d i + P.z i))
      (out : BallForm n J d × Bool),
      own.Encloses E ∧ E.Herm ∧ (∀ X, EnclosesMat Sm X) ∧ (∀ X, EnclosesMat Vm X) ∧
      out ∈ _CellFormPart3._own_and_cross_potentials (r1 := 0) (r2 := 0) (r3 := 0) M P (zeroState n J d) i .B own
        0 0 0 Q num Sm Vm ⟨fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩ [] [] none ∧ out.2 = false := by
  let u : ∀ a b : ℕ, BallMat .complex a b := fun _ _ _ _ => .unknown .complex
  have hu : ∀ (a b : ℕ) (X : Matrix (Fin a) (Fin b) ℂ), EnclosesMat (u a b) X := fun _ _ _ _ _ =>
    BallOf.unknown_encloses .complex (fun h => by cases h)
  obtain ⟨out, h, f⟩ := _CellFormPart3._own_and_cross_potentials.exists_result (r1 := 0) (r2 := 0) (r3 := 0) M P
    (zeroState n J d) i .B ⟨u _ _, u _ _, none, none, u _ _, u _ _, u _ _⟩ 0 0 0 Q num (u _ _) (u _ _)
    ⟨fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩ [] [] none
  refine ⟨_, ⟨0, 0, 0, 0, 0, 0, 0⟩, _, _, out, ⟨hu _ _ _, hu _ _ _, ?_, fun _ => rfl, ?_, fun _ => rfl, hu _ _ _,
    hu _ _ _, hu _ _ _⟩, ?_, hu _ _, hu _ _, h, f⟩
  · exact fun A e => by cases e
  · exact fun A e => by cases e
  · exact ⟨Matrix.isHermitian_zero, Matrix.isHermitian_zero, Matrix.isHermitian_zero, Matrix.isHermitian_zero,
      Matrix.isHermitian_zero, Matrix.isHermitian_zero, Matrix.isHermitian_zero⟩

/-- The same with all lists filled, so that the hypotheses on them are used too: part AB, one neighbour with one port
column, the mode itself as own neighbour, own ports, `yg` present. The contract applies. -/
example  [CellCalls.Total](M : ArithModel) (i : Fin J) (P : Places n J) (hP : P.Good) (Q : ℕ) (num : XkNums) (col : Fin n) :
    ∃ (own : OwnBalls (d i) (d i + P.z i)) (g : ModeBalls 1 1 1 (d i + P.z i)) (nbrs : List (Σ c, Nbr n 1 1 1 c))
      (owns : List (OwnNbr P d 1 1 1))
      (ports : Option (PortBalls n (d i + P.z i) × BallMat .complex (d i + P.z i) (d i + P.z i)))
      (Sm : BallMat .complex (9 * nS Q) (d i + P.z i)) (Vm : BallMat .complex (3 * nV Q) (d i + P.z i))
      (out : BallForm n J d × Bool) (Δ : Form n J d),
      nbrs ≠ [] ∧ owns ≠ [] ∧ ports ≠ none ∧
      out ∈ _CellFormPart3._own_and_cross_potentials M P (zeroState n J d) i .AB own 0 0 0 Q num Sm Vm g nbrs owns
        ports ∧ out.2 = false ∧ Adds (zeroState n J d) out.1 Δ ∧ Herm Δ := by
  let u : ∀ a b : ℕ, BallMat .complex a b := fun _ _ _ _ => .unknown .complex
  have hu : ∀ (a b : ℕ) (X : Matrix (Fin a) (Fin b) ℂ), EnclosesMat (u a b) X := fun _ _ _ _ _ =>
    BallOf.unknown_encloses .complex (fun h => by cases h)
  have one : Function.Injective (fun _ : Fin 1 => col) := fun a b _ => Subsingleton.elim a b
  let own : OwnBalls (d i) (d i + P.z i) := ⟨u _ _, u _ _, some (u _ _), none, u _ _, u _ _, u _ _⟩
  let g : ModeBalls 1 1 1 (d i + P.z i) := ⟨u _ _, u _ _, u _ _⟩
  let N : Nbr n 1 1 1 1 := ⟨1, fun _ => col, u _ _, u _ _, ⟨u _ _, u _ _, u _ _⟩, u _ _⟩
  let c : OwnNbr P d 1 1 1 := ⟨i, u _ _, u _ _, u _ _, u _ _⟩
  let o : PortBalls n (d i + P.z i) × BallMat .complex (d i + P.z i) (d i + P.z i) := (⟨1, fun _ => col, u _ _⟩, u _ _)
  obtain ⟨out, ran, fault⟩ := _CellFormPart3._own_and_cross_potentials.exists_result M P (zeroState n J d) i .AB own
    0 0 0 Q num (u _ _) (u _ _) g [⟨1, N⟩] [c] (some o)
  have C := _CellFormPart3._own_and_cross_potentials.contract M P hP (zeroState n J d) i .AB own 0 0 0 Q num
    (u _ _) (u _ _) g [⟨1, N⟩] [c] (some o) rfl (E := ⟨0, 0, 0, 0, 0, 0, 0⟩)
    ⟨hu _ _ _, hu _ _ _, fun _ e => (by cases e; exact hu _ _ _), fun e => (by cases e), fun _ e => (by cases e),
      fun _ => rfl, hu _ _ _, hu _ _ _, hu _ _ _⟩
    ⟨Matrix.isHermitian_zero, Matrix.isHermitian_zero, Matrix.isHermitian_zero, Matrix.isHermitian_zero,
      Matrix.isHermitian_zero, Matrix.isHermitian_zero, Matrix.isHermitian_zero⟩
    (Sx := 0) (Vx := 0) (hu _ _ _) (hu _ _ _) (G := ⟨0, 0, 0⟩) ⟨hu _ _ _, hu _ _ _, hu _ _ _⟩
    (fun _ => ⟨0, 0, ⟨0, 0, 0⟩, 0⟩)
    (fun x hx => by
      obtain rfl := List.mem_singleton.1 hx
      exact ⟨⟨hu _ _ _, hu _ _ _, ⟨hu _ _ _, hu _ _ _, hu _ _ _⟩, hu _ _ _⟩, one⟩)
    (fun _ => ⟨0, 0, 0, 0⟩) (fun x hx => by
      obtain rfl := List.mem_singleton.1 hx
      exact ⟨hu _ _ _, hu _ _ _, hu _ _ _, hu _ _ _⟩) (fun _ => 0) 0
    (fun _ e => (by cases e; exact ⟨one, hu _ _ _, hu _ _ _, Matrix.isHermitian_zero⟩)) ran fault
  exact ⟨own, g, [⟨1, N⟩], [c], some o, _, _, out, _, List.cons_ne_nil _ _, List.cons_ne_nil _ _, Option.some_ne_none _,
    ran, fault, C.1, C.2.1⟩

section cross

variable {r1 r2 r3 b C c K : ℕ}

/-! ## `_CellFormPart3._cross_port_columns` (lines 649-690) -/

/-- Lines 661-685 for one piece of columns `e`: `x` for the pairs `ps`. -/
noncomputable def crossX (M : ArithModel) (g : ModeBalls r1 r2 r3 b) (ps : Fin K → Nbr n r1 r2 r3 C)
    (e : Fin c → Fin C) (way : Way b (∑ k, (ps k).e)) : Prog (BallMat .complex b c × Bool) :=
  match way with
  | .stored B => do
    let x ← calls.mm B (vcatAll fun k => pick (ps k).w id e)
    pure (x.1, x.2)
  | .made => do
    let B ← Prog.each fun k => _CellFormPart2._curl_pairing M (ps k).lg (ps k).sm g.S g.Om g.V (ps k).mode.S
      (ps k).mode.V (ps k).mode.Om
    let x ← calls.mm (hcatAll fun k => (B k).1) (vcatAll fun k => pick (ps k).w id e)
    pure (x.1, decide (∃ k, (B k).2 = true) || x.2)
  | .sums => do
    let Vw ← Prog.each fun k => calls.mm (ps k).mode.V (pick (ps k).w id e)
    let Ow ← Prog.each fun k => calls.mm (ps k).mode.Om (pick (ps k).w id e)
    let Sw ← Prog.each fun k => calls.mm (ps k).mode.S (pick (ps k).w id e)
    let T0 ← calls.mm (hcatAll fun k => (ps k).lg) (vcatAll fun k => (Vw k).1)
    let T1 ← calls.mm (hcatAll fun k => (ps k).sm) (vcatAll fun k => (Ow k).1)
    let T2 ← calls.mm (hcatAll fun k => trM (ps k).lg) (vcatAll fun k => (Sw k).1)
    let u0 ← calls.scale (1 / 2) T0.1
    let h0 ← calls.hm g.S u0
    let h1 ← calls.hm g.Om T1.1
    let u2 ← calls.scale (1 / 2) T2.1
    let h2 ← calls.hm g.V u2
    pure (addC M (addC M h0.1 (negM h1.1)) h2.1,
      decide (∃ k, (Vw k).2 = true) || decide (∃ k, (Ow k).2 = true) || decide (∃ k, (Sw k).2 = true) || T0.2 ||
      T1.2 || T2.2 || h0.2 || h1.2 || h2.2)

theorem crossX_spec {M : ArithModel} {g : ModeBalls r1 r2 r3 b} {ps : Fin K → Nbr n r1 r2 r3 C}
    {e : Fin c → Fin C} {way : Way b (∑ k, (ps k).e)} {G : ModeExact r1 r2 r3 b} (hg : g.Encloses G)
    {ex : ∀ k, NbrExact r1 r2 r3 (ps k).e C} (hp : ∀ k, (ps k).Encloses (ex k))
    (stored : ∀ B, way = .stored B → EnclosesMat B (hcatAllM fun k => (ex k).B G))
    {out : BallMat .complex b c × Bool} (h : out ∈ crossX M g ps e way) (fault : out.2 = false) :
    EnclosesMat out.1 ((crossSum G ps ex).submatrix id e) := by
  have piece : ∀ (A : Matrix (Fin b) (Fin C) ℂ), A = crossSum G ps ex →
      ∑ k, (ex k).B G * (ex k).W.submatrix id e = A.submatrix id e := by
    intro A hA
    rw [hA, crossSum]
    ext i j
    simp only [Matrix.sum_apply, Matrix.submatrix_apply, Matrix.mul_apply, id]
  have W : ∀ k, EnclosesMat (pick (ps k).w id e) ((ex k).W.submatrix id e) := fun k => pick_encloses (hp k).W _ _
  cases way with
  | stored B =>
    simp only [crossX, Prog.mem_bind, Prog.mem_pure] at h
    obtain ⟨x, hx, rfl⟩ := h
    have a := hx fault _ _ (stored B rfl) (vcatAll_encloses W)
    rwa [hcatAll_mul_vcatAll, piece _ rfl] at a
  | made =>
    simp only [crossX, Prog.mem_bind, Prog.mem_pure] at h
    obtain ⟨B, hB, x, hx, rfl⟩ := h
    simp only [Bool.or_eq_false_iff] at fault
    have Bk : ∀ k, EnclosesMat (B k).1 ((ex k).B G) := fun k =>
      _CellFormPart2._curl_pairing.contract M (hB k) (no_mark fault.1 k) (hp k).L (hp k).Sg hg.S hg.Om hg.V
        (hp k).mode.S (hp k).mode.V (hp k).mode.Om
    have a := hx fault.2 _ _ (hcatAll_encloses Bk) (vcatAll_encloses W)
    rwa [hcatAll_mul_vcatAll, piece _ rfl] at a
  | sums =>
    simp only [crossX, Prog.mem_bind, Prog.mem_pure] at h
    obtain ⟨Vw, hV, Ow, hO, Sw, hS, T0, h0', T1, h1', T2, h2', u0, hu0, h0, k0, h1, k1, u2, hu2, h2, k2, rfl⟩ := h
    simp only [Bool.or_eq_false_iff] at fault
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨f1, f2⟩, f3⟩, f4⟩, f5⟩, f6⟩, f7⟩, f8⟩, f9⟩ := fault
    have V := fun k => hV k (no_mark f1 k) _ _ (hp k).mode.V (W k)
    have O := fun k => hO k (no_mark f2 k) _ _ (hp k).mode.Om (W k)
    have S := fun k => hS k (no_mark f3 k) _ _ (hp k).mode.S (W k)
    have t0 := h0' f4 _ _ (hcatAll_encloses fun k => (hp k).L) (vcatAll_encloses V)
    have t1 := h1' f5 _ _ (hcatAll_encloses fun k => (hp k).Sg) (vcatAll_encloses O)
    have t2 := h2' f6 _ _ (hcatAll_encloses fun k => trM_encloses (hp k).L) (vcatAll_encloses S)
    rw [hcatAll_mul_vcatAll] at t0 t1 t2
    have a0 := k0 f7 _ _ hg.S (hu0 _ t0)
    have a1 := k1 f8 _ _ hg.Om t1
    have a2 := k2 f9 _ _ hg.V (hu2 _ t2)
    have total := addC_encloses M (addC_encloses M a0 (negM_encloses a1)) a2
    have half : ((1 / 2 : ℚ) : ℂ) = 1 / 2 := by push_cast; ring
    have eq : G.Sᴴ * (((1 / 2 : ℚ) : ℂ) • ∑ k, (ex k).L * ((ex k).mode.V * (ex k).W.submatrix id e)) +
        -(G.Omᴴ * ∑ k, (ex k).Sg * ((ex k).mode.Om * (ex k).W.submatrix id e)) +
        G.Vᴴ * (((1 / 2 : ℚ) : ℂ) • ∑ k, ((ex k).L)ᵀ * ((ex k).mode.S * (ex k).W.submatrix id e)) =
        ∑ k, (ex k).B G * (ex k).W.submatrix id e := by
      rw [half]
      simp only [NbrExact.B, curlPair, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_sum, Finset.smul_sum, Matrix.mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← sub_eq_add_neg]
    rw [eq, piece _ rfl] at total
    exact total

theorem crossX.exists_result [CellCalls.Total] (M : ArithModel) (g : ModeBalls r1 r2 r3 b) (ps : Fin K → Nbr n r1 r2 r3 C)
    (e : Fin c → Fin C) (way : Way b (∑ k, (ps k).e)) : ∃ out, out ∈ crossX M g ps e way ∧ out.2 = false := by
  have mms : ∀ {a f : Fin K → ℕ} {t : ℕ} (A : ∀ k, BallMat .complex (a k) (f k)) (B : ∀ k, BallMat .complex (f k) t),
      ∃ P : ∀ k, BallMat .complex (a k) t × Bool,
        (∀ k, P k ∈ calls.mm (A k) (B k)) ∧ decide (∃ k, (P k).2 = true) = false := by
    intro a f t A B
    choose P hP using fun k => calls.mm.exists_result (A k) (B k)
    exact ⟨fun k => (P k, false), hP, by simp⟩
  cases way with
  | stored B =>
    obtain ⟨x, hx⟩ := calls.mm.exists_result B (vcatAll fun k => pick (ps k).w id e)
    exact ⟨_, ⟨_, hx, rfl⟩, rfl⟩
  | made =>
    choose B hB fB using fun k => _CellFormPart2._curl_pairing.exists_result M (ps k).lg (ps k).sm g.S g.Om g.V
      (ps k).mode.S (ps k).mode.V (ps k).mode.Om
    obtain ⟨x, hx⟩ := calls.mm.exists_result (hcatAll fun k => (B k).1) (vcatAll fun k => pick (ps k).w id e)
    exact ⟨_, ⟨B, hB, _, hx, rfl⟩, by simp [fB]⟩
  | sums =>
    obtain ⟨Vw, hV, fV⟩ := mms (fun k => (ps k).mode.V) (fun k => pick (ps k).w id e)
    obtain ⟨Ow, hO, fO⟩ := mms (fun k => (ps k).mode.Om) (fun k => pick (ps k).w id e)
    obtain ⟨Sw, hS, fS⟩ := mms (fun k => (ps k).mode.S) (fun k => pick (ps k).w id e)
    obtain ⟨T0, h0'⟩ := calls.mm.exists_result (hcatAll fun k => (ps k).lg) (vcatAll fun k => (Vw k).1)
    obtain ⟨T1, h1'⟩ := calls.mm.exists_result (hcatAll fun k => (ps k).sm) (vcatAll fun k => (Ow k).1)
    obtain ⟨T2, h2'⟩ := calls.mm.exists_result (hcatAll fun k => trM (ps k).lg) (vcatAll fun k => (Sw k).1)
    obtain ⟨u0, hu0⟩ := calls.scale.exists_result (1 / 2) T0
    obtain ⟨h0, k0⟩ := calls.hm.exists_result g.S u0
    obtain ⟨h1, k1⟩ := calls.hm.exists_result g.Om T1
    obtain ⟨u2, hu2⟩ := calls.scale.exists_result (1 / 2) T2
    obtain ⟨h2, k2⟩ := calls.hm.exists_result g.V u2
    exact ⟨_, ⟨Vw, hV, Ow, hO, Sw, hS, _, h0', _, h1', _, h2', u0, hu0, _, k0, _, k1, u2, hu2, _, k2, rfl⟩,
      by simp only [fV, fO, fS, Bool.or_self]⟩

/-- One piece for one mode `i` (lines 661-689): `x`, then `add_col`, then, if `i` has ports, `add_sym` of `w_i* x`
with the factor -1/2. -/
noncomputable def crossPiece (M : ArithModel) (P : Places n J) (S : BallForm n J d) (i : Fin J)
    (g : ModeBalls r1 r2 r3 (d i + P.z i)) (ps : Fin K → Nbr n r1 r2 r3 C) (cols : Fin C → Fin n)
    (e : Fin c → Fin C) (way : Way (d i + P.z i) (∑ k, (ps k).e)) (o : Option (PortBalls n (d i + P.z i))) :
    Prog (BallForm n J d × Bool) := do
  let x ← crossX M g ps e way
  let s1 ← addColStep P S i (cols ∘ e) x.1
  let s2 ← crossPortStep s1.1 o (cols ∘ e) x.1
  pure (s2.1, x.2 || s1.2 || s2.2)

theorem crossPiece_spec {M : ArithModel} {P : Places n J} {S : BallForm n J d} {i : Fin J}
    {g : ModeBalls r1 r2 r3 (d i + P.z i)} {ps : Fin K → Nbr n r1 r2 r3 C} {cols : Fin C → Fin n}
    {e : Fin c → Fin C} {way : Way (d i + P.z i) (∑ k, (ps k).e)} {o : Option (PortBalls n (d i + P.z i))}
    (hi : Function.Injective (P.x i)) (hc : Function.Injective cols) (he : Function.Injective e)
    {G : ModeExact r1 r2 r3 (d i + P.z i)} (hg : g.Encloses G) {ex : ∀ k, NbrExact r1 r2 r3 (ps k).e C}
    (hp : ∀ k, (ps k).Encloses (ex k)) (stored : ∀ B, way = .stored B → EnclosesMat B (hcatAllM fun k => (ex k).B G))
    {Wex : ∀ o : PortBalls n (d i + P.z i), Matrix (Fin (d i + P.z i)) (Fin o.c) ℂ}
    (ho : ∀ o', o = some o' → Function.Injective o'.cols ∧ EnclosesMat o'.w (Wex o'))
    {out : BallForm n J d × Bool} (h : out ∈ crossPiece M P S i g ps cols e way o) (fault : out.2 = false) :
    Adds S out.1 (pieceTerm P i cols e (crossSum G ps ex) o Wex) ∧ out.1.H = S.H ∧ out.1.touched = S.touched ∧
      ∀ always, (∀ a, cols a ∈ always) → S.Clean always → out.1.Clean always := by
  simp only [crossPiece, Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨x, hx, s1, h1, s2, h2, rfl⟩ := h
  simp only [Bool.or_eq_false_iff] at fault
  obtain ⟨⟨f1, f2⟩, f3⟩ := fault
  have X := crossX_spec hg hp stored hx f1
  have inj : Function.Injective (cols ∘ e) := hc.comp he
  obtain ⟨a1, k1, t1, c1⟩ := addColStep_spec hi inj h1 f2 X
  have two : Adds s1.1 s2.1 (portTerm Wex o (cols ∘ e) ((crossSum G ps ex).submatrix id e)) ∧
      s2.1.Fy = s1.1.Fy ∧ s2.1.H = s1.1.H ∧ s2.1.touched = s1.1.touched := by
    unfold crossPortStep at h2
    cases o with
    | none =>
      have e' : s2 = (s1.1, false) := h2
      rw [e']; exact ⟨Adds.refl _, rfl, rfl, rfl⟩
    | some o =>
      simp only [Prog.mem_bind, Prog.mem_pure] at h2
      obtain ⟨w, hw, r, hr, rfl⟩ := h2
      simp only [Bool.or_eq_false_iff] at f3
      obtain ⟨io, hW⟩ := ho o rfl
      obtain ⟨a, y1, k, t⟩ := symStep_spec io inj hr f3.2
      exact ⟨a _ (hw f3.1 _ _ hW X), y1, k, t⟩
  obtain ⟨a2, y2, k2, t2⟩ := two
  refine ⟨a1.trans a2, k2.trans k1, t2.trans t1, fun always cin hcl => ?_⟩
  refine clean_of (c1 always (fun a => cin (e a)) hcl) (fun l => ?_) (fun l a _ _ r => ?_)
  · change s1.1.touched l ⊆ s2.1.touched l
    rw [t2]
  · change s2.1.Fy l r a = s1.1.Fy l r a
    rw [y2]

theorem crossPiece.exists_result [CellCalls.Total] (M : ArithModel) (P : Places n J) (S : BallForm n J d) (i : Fin J)
    (g : ModeBalls r1 r2 r3 (d i + P.z i)) (ps : Fin K → Nbr n r1 r2 r3 C) (cols : Fin C → Fin n)
    (e : Fin c → Fin C) (way : Way (d i + P.z i) (∑ k, (ps k).e)) (o : Option (PortBalls n (d i + P.z i))) :
    ∃ out, out ∈ crossPiece M P S i g ps cols e way o ∧ out.2 = false := by
  obtain ⟨x, hx, fx⟩ := crossX.exists_result M g ps e way
  obtain ⟨s1, h1, f1⟩ := addColStep.exists_result P S i (cols ∘ e) x.1
  have h2 : ∃ s2, s2 ∈ crossPortStep s1.1 o (cols ∘ e) x.1 ∧ s2.2 = false := by
    unfold crossPortStep
    cases o with
    | none => exact ⟨(s1.1, false), rfl, rfl⟩
    | some o =>
      obtain ⟨h, hh⟩ := calls.hm.exists_result o.w x.1
      obtain ⟨r, hr⟩ := symStep.exists_result s1.1 o.cols (cols ∘ e) h (-(1 / 2))
      exact ⟨(r, false || false), Prog.mem_bind.2 ⟨(h, false), hh, Prog.mem_bind.2 ⟨(r, false), hr, rfl⟩⟩, rfl⟩
  obtain ⟨s2, h2, f2⟩ := h2
  exact ⟨_, ⟨x, hx, s1, h1, s2, h2, rfl⟩, by simp [fx, f1, f2]⟩

end cross

/-- The loop over the pieces (lines 657-689), for one mode `i` of one entry of the list: its pairs `ps` (harmonic and
neighbour), the port columns `cols` of their block, the width `step` of a piece, the way chosen for each piece. -/
noncomputable def _CellFormPart3._cross_port_columns (M : ArithModel) (P : Places n J) (S : BallForm n J d)
    (i : Fin J) {r1 r2 r3 C K : ℕ} (g : ModeBalls r1 r2 r3 (d i + P.z i)) (ps : Fin K → Nbr n r1 r2 r3 C)
    (cols : Fin C → Fin n) (step : ℕ) (way : ℕ → Way (d i + P.z i) (∑ k, (ps k).e))
    (o : Option (PortBalls n (d i + P.z i))) : Prog (BallForm n J d × Bool) :=
  loopM (fun T t => crossPiece M P T i g ps cols (stripMap C step (t * step)) (way t) o)
    (List.range ((C + step - 1) / step)) (S, false)

/-- **`_cross_port_columns`**, one mode, without a report:
the balls then enclose `E + Δ`, `F` stays Hermitian, and for every neighbour `k` (`B_k = B_ik` of `_curl_pairing`,
`W_k` its port matrix, `η` the values at its own port columns, all of them) the value grows by
`2 Re T_i* B_k W_k η - Re (W_i η_i)* B_k W_k η`, the second only if `i` has ports. Nothing else of the state changes.
Assumes: all neighbours of the entry have the same port columns (test, lines 1516-1520); the step is positive; a matrix
out of the store encloses the matrices side by side (the key determines them: page, section `CellForm.memoized`, the
key argument). Calls of `CellCalls` used: `mm`, `hm`, `scale`, `accumulate`. -/
theorem _CellFormPart3._cross_port_columns.contract (M : ArithModel) (P : Places n J) (hP : P.Good)
    (S : BallForm n J d) (i : Fin J) {r1 r2 r3 C K : ℕ} (g : ModeBalls r1 r2 r3 (d i + P.z i))
    (ps : Fin K → Nbr n r1 r2 r3 C) (cols : Fin C → Fin n) (step : ℕ)
    (way : ℕ → Way (d i + P.z i) (∑ k, (ps k).e)) (o : Option (PortBalls n (d i + P.z i)))
    (positive : 0 < step) (hc : Function.Injective cols) (same : ∀ k, (ps k).cols = cols)
    {G : ModeExact r1 r2 r3 (d i + P.z i)} (hg : g.Encloses G) (ex : ∀ k, NbrExact r1 r2 r3 (ps k).e C)
    (hp : ∀ k, (ps k).Encloses (ex k))
    (stored : ∀ t B, way t = .stored B → EnclosesMat B (hcatAllM fun k => (ex k).B G))
    (Wex : ∀ o : PortBalls n (d i + P.z i), Matrix (Fin (d i + P.z i)) (Fin o.c) ℂ)
    (ho : ∀ o', o = some o' → Function.Injective o'.cols ∧ EnclosesMat o'.w (Wex o'))
    {out : BallForm n J d × Bool}
    (h : out ∈ _CellFormPart3._cross_port_columns M P S i g ps cols step way o) (fault : out.2 = false) :
    ∃ Δ : Form n J d, Adds S out.1 Δ ∧ Herm Δ ∧
      (∀ v y, Δ.value v y = ∑ k,
        (2 * (star (modeVec P v y i) ⬝ᵥ ((ex k).B G *ᵥ ((ex k).W *ᵥ (v ∘ (ps k).cols)))).re +
          o.elim 0 fun o => -(star (Wex o *ᵥ (v ∘ o.cols)) ⬝ᵥ
            ((ex k).B G *ᵥ ((ex k).W *ᵥ (v ∘ (ps k).cols)))).re)) ∧
      out.1.H = S.H ∧ out.1.touched = S.touched ∧
      ∀ always, (∀ a, cols a ∈ always) → S.Clean always → out.1.Clean always := by
  have hi := hP.x_injective i
  set X := crossSum G ps ex with hX
  set Δ := fun t => pieceTerm P i cols (stripMap C step (t * step)) X o Wex with hΔ
  set count := (C + step - 1) / step with hcount
  have cover : C ≤ count * step := by
    have a := Nat.div_add_mod (C + step - 1) step
    have b := Nat.mod_lt (C + step - 1) positive
    rw [← hcount, Nat.mul_comm] at a
    omega
  have L := stepLoop_spec (d := d) Δ
    (fun A B => B.H = A.H ∧ B.touched = A.touched ∧
      ∀ always, (∀ a, cols a ∈ always) → A.Clean always → B.Clean always)
    (fun _ _ => True) (fun _ => ⟨rfl, rfl, fun _ _ c => c⟩)
    (fun _ _ _ a b => ⟨b.1.trans a.1, b.2.1.trans a.2.1, fun al x c => b.2.2 al x (a.2.2 al x c)⟩)
    (fun _ _ _ _ _ => trivial) (List.range count) (fun t _ T out' h' f' => by
      obtain ⟨a, k, t', c⟩ := crossPiece_spec hi hc (stripMap_injective _ _ _) hg hp (stored t) ho h' f'
      exact ⟨a, ⟨k, t', c⟩, trivial⟩) (S, false) out h fault
  obtain ⟨-, A, ⟨H, T, Cl⟩, -⟩ := L
  refine ⟨_, A, herm_list_sum _ fun F hF => ?_, fun v y => ?_, H, T, Cl⟩
  · obtain ⟨t, -, rfl⟩ := List.mem_map.1 hF
    exact (herm_colTerm _ _ _ _).add (herm_portTerm _ _ _ _)
  · have columns : ∀ a : Fin (d i + P.z i) → ℂ,
        ∑ t ∈ Finset.range count, (star a ⬝ᵥ (X.submatrix id (stripMap C step (t * step)) *ᵥ
          (v ∘ (cols ∘ stripMap C step (t * step))))).re = (star a ⬝ᵥ (X *ᵥ (v ∘ cols))).re := by
      intro a
      have split : ∀ {c : ℕ} (e : Fin c → Fin C), star a ⬝ᵥ (X.submatrix id e *ᵥ (v ∘ (cols ∘ e))) =
          ∑ x, (fun z => (∑ r, star a r * X r z) * v (cols z)) (e x) := by
        intro c e
        rw [Matrix.dotProduct_mulVec]
        rfl
      have whole : star a ⬝ᵥ (X *ᵥ (v ∘ cols)) = ∑ z, (∑ r, star a r * X r z) * v (cols z) := by
        rw [Matrix.dotProduct_mulVec]; rfl
      rw [← Complex.re_sum, whole, Finset.sum_congr rfl fun t _ => split (stripMap C step (t * step))]
      exact congrArg Complex.re
        (sum_strips C step count cover fun z => (∑ r, star a r * X r z) * v (cols z))
    have piece : ∀ t, (Δ t).value v y =
        2 * (star (modeVec P v y i) ⬝ᵥ (X.submatrix id (stripMap C step (t * step)) *ᵥ
          (v ∘ (cols ∘ stripMap C step (t * step))))).re +
        o.elim 0 fun o => -(star (Wex o *ᵥ (v ∘ o.cols)) ⬝ᵥ (X.submatrix id (stripMap C step (t * step)) *ᵥ
          (v ∘ (cols ∘ stripMap C step (t * step))))).re := by
      intro t
      rw [hΔ]
      change (colTerm P i _ _ + portTerm Wex o _ _ : Form n J d).value v y = _
      rw [value_add, value_colTerm, value_portTerm]
    have total : ((List.range count).map Δ).sum.value v y =
        2 * (star (modeVec P v y i) ⬝ᵥ (X *ᵥ (v ∘ cols))).re +
        o.elim 0 fun o => -(star (Wex o *ᵥ (v ∘ o.cols)) ⬝ᵥ (X *ᵥ (v ∘ cols))).re := by
      have ls : ∀ f : ℕ → ℝ, ((List.range count).map f).sum = ∑ t ∈ Finset.range count, f t := fun f => by
        rw [Finset.sum, Finset.range_val, Multiset.range, Multiset.map_coe, Multiset.sum_coe]
      rw [value_list_sum, List.map_map, ls]
      simp only [Function.comp_apply, piece]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, columns]
      congr 1
      cases o with
      | none => simp
      | some o =>
        simp only [Option.elim_some]
        rw [Finset.sum_neg_distrib, columns]
    have expand : ∀ a : Fin (d i + P.z i) → ℂ, (star a ⬝ᵥ (X *ᵥ (v ∘ cols))).re =
        ∑ k, (star a ⬝ᵥ ((ex k).B G *ᵥ ((ex k).W *ᵥ (v ∘ (ps k).cols)))).re := by
      intro a
      rw [hX, crossSum, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [← Matrix.mulVec_mulVec, same k]
    rw [total, expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    cases o with
    | none => simp
    | some o =>
      simp only [Option.elim_some]
      rw [expand, Finset.sum_neg_distrib]

/-- There is a result without a report. -/
theorem _CellFormPart3._cross_port_columns.exists_result [CellCalls.Total] (M : ArithModel) (P : Places n J) (S : BallForm n J d)
    (i : Fin J) {r1 r2 r3 C K : ℕ} (g : ModeBalls r1 r2 r3 (d i + P.z i)) (ps : Fin K → Nbr n r1 r2 r3 C)
    (cols : Fin C → Fin n) (step : ℕ) (way : ℕ → Way (d i + P.z i) (∑ k, (ps k).e))
    (o : Option (PortBalls n (d i + P.z i))) :
    ∃ out, out ∈ _CellFormPart3._cross_port_columns M P S i g ps cols step way o ∧ out.2 = false :=
  loop_exists _ (fun T t _ => crossPiece.exists_result M P T i g ps cols _ (way t) o) S

/-- The hypotheses of the contract can hold together: one neighbour with any exact matrices, one port column,
and own ports. -/
example  [CellCalls.Total](M : ArithModel) (P : Places n J) (S : BallForm n J d) (i : Fin J) (col : Fin n) :
    ∃ (g : ModeBalls 1 1 1 (d i + P.z i)) (ps : Fin 1 → Nbr n 1 1 1 1) (o : PortBalls n (d i + P.z i))
      (out : BallForm n J d × Bool),
      Function.Injective (fun _ : Fin 1 => col) ∧ (∀ k, (ps k).cols = fun _ => col) ∧
      (∀ (G : ModeExact 1 1 1 (d i + P.z i)), g.Encloses G) ∧
      (∀ k (E : NbrExact 1 1 1 (ps k).e 1), (ps k).Encloses E) ∧
      Function.Injective o.cols ∧ (∀ X, EnclosesMat o.w X) ∧
      out ∈ _CellFormPart3._cross_port_columns M P S i g ps (fun _ => col) 256 (fun _ => .sums) (some o) ∧
      out.2 = false := by
  let u : ∀ a b : ℕ, BallMat .complex a b := fun _ _ _ _ => .unknown .complex
  have hu : ∀ (a b : ℕ) (X : Matrix (Fin a) (Fin b) ℂ), EnclosesMat (u a b) X := fun _ _ _ _ _ =>
    BallOf.unknown_encloses .complex (fun h => by cases h)
  obtain ⟨out, h, f⟩ := _CellFormPart3._cross_port_columns.exists_result (r1 := 1) (r2 := 1) (r3 := 1) M P S i
    ⟨u _ _, u _ _, u _ _⟩ (fun _ : Fin 1 => ⟨1, fun _ => col, u _ _, u _ _, ⟨u _ _, u _ _, u _ _⟩, u _ _⟩)
    (fun _ => col) 256 (fun _ => .sums) (some ⟨1, fun _ => col, u _ _⟩)
  exact ⟨_, _, _, out, fun a b _ => Subsingleton.elim a b, fun _ => rfl, fun _ => ⟨hu _ _ _, hu _ _ _, hu _ _ _⟩,
    fun _ _ => ⟨hu _ _ _, hu _ _ _, ⟨hu _ _ _, hu _ _ _, hu _ _ _⟩, hu _ _ _⟩,
    fun a b _ => Subsingleton.elim (α := Fin 1) a b, fun _ => hu _ _ _, h, f⟩

section hold

variable {re δ ze nb nf Q1 : ℕ}

variable {kh : ℕ} (P : Places n J) (j : Fin J) (hold : Fin (kh + kh) → Fin n)

/-! ## `_CellFormPart4._hold_columns` (lines 1037-1103) -/

/-- `_CellFormPart4._hold_columns` for one own mode `j`: the table of `r̂ p_a` (lines 1054-1058), the coefficients
(1071-1076), the pairing and the loss (1085-1097), the multiplier part (1098-1103). `Xvals`: the doubles `½ Xl` and then
`Xh`, if the mode has `X` or `Ξ`; `bvals`: the doubles of `b`, if it has `b`. -/
noncomputable def _CellFormPart4._hold_columns (M : ArithModel) (S : BallForm n J d)
    (table : Fin re → Fin (δ + 1) → Arb) (hre : Q1 ≤ re) (hze : Q1 ≤ ze)
    (Xvals : Option (Fin (kh + kh) → Fin 9 → Fin (δ + 1) → Fin (δ + 1) → ComplexF))
    (bvals : Option (Fin kh → Fin 3 → Fin (δ + 1) → Fin (δ + 1) → ComplexF))
    (gS : BallMat .complex (9 * (Q1 * Q1)) (d j + P.z j)) (phi : BallMat .complex (3 * (Q1 * Q1)) (P.r j)) (γ : ℚ) :
    Prog (BallForm n J d × Bool) := do
  let rhat ← BallBackend.table M table
  let s1 ← holdXOpt P j hold S rhat hre hze Xvals gS γ
  let s2 ← holdBOpt P j hold s1.1 rhat hre hze bvals phi
  pure (s2.1, s1.2 || s2.2)

/-- **`_hold_columns`**, one own mode, without a report:
1. the balls then enclose `E + holdTerm`; `F` and `H` stay Hermitian;
2. its value: with `(κ, ζ) = v[hold]` and `X°`, `Y°` the exact coefficients of `r̂ Z` and `r̂ b` (`coefM`,
   `coefM_mulVec`), `2 Re (X°_low (κ, ζ))* (S_j T_j) - (1/γ) |X°_high (κ, ζ)|²` if the mode has `X` or `Ξ`, plus
   `2 Re (ψ u_j)* (Y°_low κ)` if it has `b`;
3. no list and no `H` changes; `F j` is written only at hold columns.
Assumes: the Arb matrix contains `t` (`triple_table`, `field_products.md`); `gS`, `phi` enclose the strain table and the
test functions (`_prepare_modes`, `geometry`); the hold places are different (`_offsets`); the data are stored as exact
doubles. For `γ > 0` the loss is not positive. Calls of `CellCalls` used: `mm`, `hm`, `scale`, `add_into`. -/
theorem _CellFormPart4._hold_columns.contract (M : ArithModel) (hP : P.Good) (S : BallForm n J d)
    (table : Fin re → Fin (δ + 1) → Arb) (hre : Q1 ≤ re) (hze : Q1 ≤ ze)
    (Xvals : Option (Fin (kh + kh) → Fin 9 → Fin (δ + 1) → Fin (δ + 1) → ComplexF))
    (bvals : Option (Fin kh → Fin 3 → Fin (δ + 1) → Fin (δ + 1) → ComplexF))
    (gS : BallMat .complex (9 * (Q1 * Q1)) (d j + P.z j)) (phi : BallMat .complex (3 * (Q1 * Q1)) (P.r j)) (γ : ℚ)
    (hh : Function.Injective hold) {t : Fin re → Fin (δ + 1) → ℝ} (ht : ∀ i a, (table i a).Contains (t i a))
    {Sj : Matrix (Fin (9 * (Q1 * Q1))) (Fin (d j + P.z j)) ℂ} (hS : EnclosesMat gS Sj)
    {Φ : Matrix (Fin (3 * (Q1 * Q1))) (Fin (P.r j)) ℂ} (hΦ : EnclosesMat phi Φ)
    {out : BallForm n J d × Bool}
    (h : out ∈ _CellFormPart4._hold_columns P j hold M S table hre hze Xvals bvals gS phi γ) (fault : out.2 = false) :
    Adds S out.1 (holdTerm P j hold t hre hze Xvals bvals Sj Φ γ) ∧
    Herm (holdTerm P j hold t hre hze Xvals bvals Sj Φ γ) ∧
    (∀ v y, (holdTerm P j hold t hre hze Xvals bvals Sj Φ γ).value v y =
      (Xvals.elim 0 fun vals =>
        2 * (star ((coefM (ze := ze) t fun f c a l => NumOf.val (k := .complex) (vals f c a l)).submatrix
              (lowRows 9 hre hze) id *ᵥ (v ∘ hold)) ⬝ᵥ (Sj *ᵥ modeVec P v y j)).re -
        (1 / (γ : ℝ)) * sq ((coefM (ze := ze) t fun f c a l => NumOf.val (k := .complex) (vals f c a l)).submatrix
              (hiRows (lowRows 9 hre hze)) id *ᵥ (v ∘ hold))) +
      (bvals.elim 0 fun vals =>
        2 * (star (Φ *ᵥ (v ∘ P.u j)) ⬝ᵥ
          ((coefM (ze := ze) t fun f c a l => NumOf.val (k := .complex) (vals f c a l)).submatrix
              (lowRows 3 hre hze) id *ᵥ (v ∘ (hold ∘ Fin.castAdd kh)))).re)) ∧
    out.1.H = S.H ∧ out.1.touched = S.touched ∧
    ∀ always, (∀ a, hold a ∈ always) → S.Clean always → out.1.Clean always := by
  have herm : Herm (holdTerm P j hold t hre hze Xvals bvals Sj Φ γ) := by
    refine Herm.add ?_ ?_
    · cases Xvals with
      | none => exact Herm.zero
      | some vals => exact herm_holdXTerm _ _ _ _ _ _ _
    · cases bvals with
      | none => exact Herm.zero
      | some vals => exact herm_symTerm _ _ _ _
  have value : ∀ v y, (holdTerm P j hold t hre hze Xvals bvals Sj Φ γ).value v y =
      (Xvals.elim 0 fun vals =>
        2 * (star ((coefM (ze := ze) t fun f c a l => NumOf.val (k := .complex) (vals f c a l)).submatrix
              (lowRows 9 hre hze) id *ᵥ (v ∘ hold)) ⬝ᵥ (Sj *ᵥ modeVec P v y j)).re -
        (1 / (γ : ℝ)) * sq ((coefM (ze := ze) t fun f c a l => NumOf.val (k := .complex) (vals f c a l)).submatrix
              (hiRows (lowRows 9 hre hze)) id *ᵥ (v ∘ hold))) +
      (bvals.elim 0 fun vals =>
        2 * (star (Φ *ᵥ (v ∘ P.u j)) ⬝ᵥ
          ((coefM (ze := ze) t fun f c a l => NumOf.val (k := .complex) (vals f c a l)).submatrix
              (lowRows 3 hre hze) id *ᵥ (v ∘ (hold ∘ Fin.castAdd kh)))).re) := by
    intro v y
    rw [holdTerm, value_add]
    congr 1
    · cases Xvals with
      | none => exact Form.value_zero v y
      | some vals => exact value_holdXTerm _ _ _ _ _ _ _ _ _
    · cases bvals with
      | none => exact Form.value_zero v y
      | some vals => exact value_holdBTerm _ _ _ _ _ _ _ _
  simp only [_CellFormPart4._hold_columns, Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨rhat, hr, s1, h1, s2, h2, rfl⟩ := h
  simp only [Bool.or_eq_false_iff] at fault
  have R : EnclosesMat rhat (Matrix.of fun i a => (t i a : ℂ)) := (BallBackend.table.contract M ht hr).1
  have one : Adds S s1.1 (Xvals.elim 0 fun vals => holdXTerm P j hold
        (coefM (ze := ze) t fun f c a l => NumOf.val (k := .complex) (vals f c a l)) (lowRows 9 hre hze) Sj γ) ∧
      s1.1.H = S.H ∧ s1.1.touched = S.touched ∧
      ∀ always, (∀ a, hold a ∈ always) → S.Clean always → s1.1.Clean always := by
    unfold holdXOpt at h1
    cases Xvals with
    | none =>
      have e : s1 = (S, false) := h1
      rw [e]; exact ⟨Adds.refl _, rfl, rfl, fun _ _ c => c⟩
    | some vals =>
      simp only [Prog.mem_bind, Prog.mem_pure] at h1
      obtain ⟨X, hX, r, hr', rfl⟩ := h1
      have f := fault.1
      simp only [Bool.or_eq_false_iff] at f
      exact holdXStep_spec P j hold (out := r) (hP.x_injective j) hh (rhat_coefficients_encloses R hX f.1) hS hr' f.2
  obtain ⟨a1, k1, t1, c1⟩ := one
  have two : Adds s1.1 s2.1 (bvals.elim 0 fun vals => holdBTerm P j hold
        (coefM (ze := ze) t fun f c a l => NumOf.val (k := .complex) (vals f c a l)) (lowRows 3 hre hze) Φ) ∧
      s2.1.H = s1.1.H ∧ s2.1.touched = s1.1.touched ∧
      ∀ always, s1.1.Clean always → s2.1.Clean always := by
    unfold holdBOpt at h2
    cases bvals with
    | none =>
      have e : s2 = (s1.1, false) := h2
      rw [e]; exact ⟨Adds.refl _, rfl, rfl, fun _ c => c⟩
    | some vals =>
      simp only [Prog.mem_bind, Prog.mem_pure] at h2
      obtain ⟨Y, hY, r, hr', rfl⟩ := h2
      have f := fault.2
      simp only [Bool.or_eq_false_iff] at f
      exact holdBStep_spec P j hold (out := r) (hP.u_injective j) hh (rhat_coefficients_encloses R hY f.1) hΦ hr' f.2
  obtain ⟨a2, k2, t2, c2⟩ := two
  exact ⟨a1.trans a2, herm, value, k2.trans k1, t2.trans t1, fun al x c => c2 al (c1 al x c)⟩

/-- There is a result without a report, if the table passes (all entries exact doubles here). -/
theorem _CellFormPart4._hold_columns.exists_result [CellCalls.Total] (M : ArithModel) (S : BallForm n J d)
    (table : Fin re → Fin (δ + 1) → Arb) (exact_ : ∀ i a, (table i a).rad = 0 ∧ IsFloat64 (table i a).mid)
    (hre : Q1 ≤ re) (hze : Q1 ≤ ze)
    (Xvals : Option (Fin (kh + kh) → Fin 9 → Fin (δ + 1) → Fin (δ + 1) → ComplexF))
    (bvals : Option (Fin kh → Fin 3 → Fin (δ + 1) → Fin (δ + 1) → ComplexF))
    (gS : BallMat .complex (9 * (Q1 * Q1)) (d j + P.z j)) (phi : BallMat .complex (3 * (Q1 * Q1)) (P.r j)) (γ : ℚ) :
    ∃ out, out ∈ _CellFormPart4._hold_columns P j hold M S table hre hze Xvals bvals gS phi γ ∧ out.2 = false := by
  obtain ⟨rhat, hr⟩ := BallBackend.table.exists_result M table exact_
  have h1 : ∃ s1, s1 ∈ holdXOpt P j hold S rhat hre hze Xvals gS γ ∧ s1.2 = false := by
    unfold holdXOpt
    cases Xvals with
    | none => exact ⟨(S, false), rfl, rfl⟩
    | some vals =>
      obtain ⟨X, hX, fX⟩ := rhat_coefficients.exists_result (ze := ze) rhat vals
      obtain ⟨r, hr', fr⟩ := holdXStep.exists_result P j hold S X.1 (lowRows 9 hre hze) gS γ
      exact ⟨(r.1, X.2 || r.2), Prog.mem_bind.2 ⟨X, hX, Prog.mem_bind.2 ⟨r, hr', rfl⟩⟩, by simp [fX, fr]⟩
  obtain ⟨s1, h1, f1⟩ := h1
  have h2 : ∃ s2, s2 ∈ holdBOpt P j hold s1.1 rhat hre hze bvals phi ∧ s2.2 = false := by
    unfold holdBOpt
    cases bvals with
    | none => exact ⟨(s1.1, false), rfl, rfl⟩
    | some vals =>
      obtain ⟨Y, hY, fY⟩ := rhat_coefficients.exists_result (ze := ze) rhat vals
      obtain ⟨r, hr', fr⟩ := holdBStep.exists_result P j hold s1.1 Y.1 (lowRows 3 hre hze) phi
      exact ⟨(r.1, Y.2 || r.2), Prog.mem_bind.2 ⟨Y, hY, Prog.mem_bind.2 ⟨r, hr', rfl⟩⟩, by simp [fY, fr]⟩
  obtain ⟨s2, h2, f2⟩ := h2
  exact ⟨_, ⟨rhat, hr, s1, h1, s2, h2, rfl⟩, by simp [f1, f2]⟩

/-- The hypotheses of `_hold_columns.contract` can hold together: a table of zeros, both kinds of data, any exact
strain table and test functions. -/
example  [CellCalls.Total]{kh Q1 : ℕ} (M : ArithModel) (S : BallForm n J d) (P : Places n J) (j : Fin J) (hold : Fin (kh + kh) → Fin n)
    (hP : P.Good) (hh : Function.Injective hold) (Sj : Matrix (Fin (9 * (Q1 * Q1))) (Fin (d j + P.z j)) ℂ)
    (Φ : Matrix (Fin (3 * (Q1 * Q1))) (Fin (P.r j)) ℂ)
    (Xv : Fin (kh + kh) → Fin 9 → Fin 1 → Fin 1 → ComplexF) (bv : Fin kh → Fin 3 → Fin 1 → Fin 1 → ComplexF) :
    ∃ (table : Fin Q1 → Fin 1 → Arb) (gS : BallMat .complex (9 * (Q1 * Q1)) (d j + P.z j))
      (phi : BallMat .complex (3 * (Q1 * Q1)) (P.r j)) (out : BallForm n J d × Bool),
      P.Good ∧ Function.Injective hold ∧ (∀ i a, (table i a).Contains 0) ∧ EnclosesMat gS Sj ∧ EnclosesMat phi Φ ∧
      out ∈ _CellFormPart4._hold_columns (ze := Q1) P j hold M S table le_rfl le_rfl (some Xv) (some bv) gS phi 1 ∧
      out.2 = false := by
  let u : ∀ a b : ℕ, BallMat .complex a b := fun _ _ _ _ => .unknown .complex
  have hu : ∀ (a b : ℕ) (X : Matrix (Fin a) (Fin b) ℂ), EnclosesMat (u a b) X := fun _ _ _ _ _ =>
    BallOf.unknown_encloses .complex (fun h => by cases h)
  have zero : IsFloat64 (0 : ℝ) := RoundingBallsAux.isFloat64_zero
  obtain ⟨out, h, f⟩ := _CellFormPart4._hold_columns.exists_result (ze := Q1) P j hold M S
    (fun (_ : Fin Q1) (_ : Fin 1) => ⟨0, 0, le_rfl⟩) (fun _ _ => ⟨rfl, zero⟩) le_rfl le_rfl (some Xv) (some bv)
    (u _ _) (u _ _) 1
  exact ⟨_, _, _, out, hP, hh, fun _ _ => by simp [Arb.Contains], hu _ _ _, hu _ _ _, h, f⟩

end hold

/-! ## `_CellFormPart4.tail_terms` (lines 1000-1035) -/

/-! ### The call `need` for the pairs `(i, s)` of the seers (line 1012) -/

/-- `need` (lines 920-948) for the pairs `(i, s)`, one for each seer `a`: here one call of `need` for each pair. The
program puts pairs with the same number of test functions into one batch. Every matrix of a batch has its own product, so
the batches are not modelled. `W a` is `W_rows` at the harmonic of the pair, `phi a` the three matrices `rows['phi']` of
the seer. The result is `row_W`, `row_O` of the pairs and the mark of the fault word. -/
noncomputable def needSeers (M : ArithModel) {nj q1 Q1 : ℕ} {kp : Kind} (hq : q1 ≤ Q1) {g : Fin m → ℕ}
    (W : Fin m → BallMat .complex (2 * (3 * nj)) (q1 * q1))
    (phi : ∀ a, Fin 3 → BallMat kp (Q1 * Q1) (g a)) :
    Prog ((∀ a, BallMat .complex (3 * nj) (g a)) × (∀ a, BallMat .complex (3 * nj) (g a)) × Bool) := do
  let r ← Prog.each fun a =>
    _CellFormPart4.need M (b := 1) (fun _ => W a) none (fun _ => testPhi (phi a) (lowQ hq))
  pure (fun a => (r a).1.W 0, fun a => (r a).1.O 0, anyFlag fun a => (r a).2)

/-- What `need.contract` gives for these calls: without a report `row_W`, `row_O` enclose `needW`, `needO`. -/
theorem needSeers_spec (M : ArithModel) {nj q1 Q1 : ℕ} {kp : Kind} (hq : q1 ≤ Q1) {g : Fin m → ℕ}
    {W : Fin m → BallMat .complex (2 * (3 * nj)) (q1 * q1)} {phi : ∀ a, Fin 3 → BallMat kp (Q1 * Q1) (g a)}
    {out : (∀ a, BallMat .complex (3 * nj) (g a)) × (∀ a, BallMat .complex (3 * nj) (g a)) × Bool}
    (h : out ∈ needSeers M hq W phi) (fault : out.2.2 = false)
    {Wx : Fin m → Matrix (Fin (2 * (3 * nj))) (Fin (q1 * q1)) ℂ} (hW : ∀ a, EnclosesMat (W a) (Wx a))
    {Φ : ∀ a, Fin 3 → Matrix (Fin (Q1 * Q1)) (Fin (g a)) ℂ} (hPhi : ∀ a c, EnclosesMat (phi a c) (Φ a c))
    (a : Fin m) :
    EnclosesMat (out.1 a) (needW hq (Wx a) (Φ a)) ∧ EnclosesMat (out.2.1 a) (needO hq (Wx a) (Φ a)) := by
  simp only [needSeers, Prog.mem_bind, Prog.mem_each, Prog.mem_pure] at h
  obtain ⟨r, hr, rfl⟩ := h
  have f : (r a).2 = false := anyFlag_false.1 fault a
  exact (_CellFormPart4.need.contract M hq (fun _ => W a) none (fun _ => phi a) (hr a) f
    (Wx := fun _ => Wx a) (fun _ => hW a) (Φ := fun _ => Φ a) (fun _ => hPhi a)).1 0

theorem needSeers_exists (M : ArithModel) {nj q1 Q1 : ℕ} {kp : Kind} (hq : q1 ≤ Q1) {g : Fin m → ℕ}
    (W : Fin m → BallMat .complex (2 * (3 * nj)) (q1 * q1)) (phi : ∀ a, Fin 3 → BallMat kp (Q1 * Q1) (g a))
    (depth : q1 * q1 < 2 ^ 20) (cols : ∀ a, 3 * g a ≤ 2097120) :
    ∃ out, out ∈ needSeers M hq W phi ∧ out.2.2 = false := by
  choose r hr fr using fun a => _CellFormPart4.need.exists_result M (b := 1) (fun _ => W a) none
    (fun _ => testPhi (phi a) (lowQ hq)) depth (by norm_num) (cols a)
  exact ⟨_, Prog.mem_bind.2 ⟨r, hr, rfl⟩, anyFlag_false.2 fr⟩

section tail

variable (P : Places n J)

variable {m R rO rV : ℕ}

/-- `_CellFormPart4.tail_terms`. `seers`: the own rows that see `s`; `hasA`: the part has A; `loO`, `loV`: the rows of
low degree of `row_W` and `row_O`; `W a`: `W_rows` at the harmonic of the pair of seer `a`; `phi a`: its test functions
(both go into `need`); `storedW`, `storedO`: the Gram matrices of `leak` out of the store. -/
noncomputable def _CellFormPart4.tail_terms (M : ArithModel) (S : BallForm n J d) (seers : Fin m → Fin J) (hasA : Bool)
    {nj q1 Q1 : ℕ} {kp : Kind} (hq : q1 ≤ Q1) (loO : Fin rO → Fin (3 * nj)) (loV : Fin rV → Fin (3 * nj))
    (W : Fin m → BallMat .complex (2 * (3 * nj)) (q1 * q1))
    (phi : ∀ a, Fin 3 → BallMat kp (Q1 * Q1) (P.r (seers a)))
    (target : Option (TailTarget P d rO rV (∑ a, P.r (seers a))))
    (storedW storedO : Option (BallMat .complex (∑ a, P.r (seers a)) (∑ a, P.r (seers a))))
    (lamS lamV share : ℚ) : Prog (BallForm n J d × Bool) :=
  if m = 0 ∨ hasA = false then pure (S, false) else do
    let rows ← needSeers M hq W phi
    let s1 ← tailLowStep P S seers loO loV rows.1 rows.2.1 target
    let s2 ← _CellFormPart4.leak P s1.1 seers (pick (hcatAll rows.1) (hiRows loO) id) storedW (2 / (lamS * share))
    let s3 ← _CellFormPart4.leak P s2.1 seers (pick (hcatAll rows.2.1) (hiRows loV) id) storedO
      (1 / (lamV * share))
    pure (s3.1, rows.2.2 || s1.2 || s2.2 || s3.2)

/-- **`tail_terms`**, without a report:
1. if no own row sees `s` or the part has no A, nothing changes;
2. else the balls enclose `E + tailTerm`; `F` and `H` stay Hermitian;
3. its value: (`s` own) `Σ_a 2 Re u_a* R_as T_s`, minus `(2/(λ_s α)) |Σ_a (1-P_Q) W_as u_a|²`, minus
   `(1/(λ_v α)) |Σ_a (1-P_(Q-1)) O_as u_a|²`, where `R_as = (P_Q W_as)* Om_s + (P_(Q-1) O_as)* V_s` and `a` runs through
   all the seers;
4. `H` unchanged; `t_s` gets the groups `u_a` (if `s` is own); `Clean` is kept.
Assumes: the seers are distinct own modes; the places are good; `phB a` encloses the exact `W_rows` of the pair of
seer `a`, `phi a` its exact test functions `Φ a`, and `W a`, `O a` are the matrices that `need.contract` gives for them
(`needW`, `needO`; what they mean as functions: `need.meaning`); `OmV` encloses `[Om_s; V_s]`; matrices out of the store
enclose the exact ones (the key determines them: page, section `CellForm.memoized`, the key argument).
Calls of `CellCalls` used: `hm`, `accumulate`. -/
theorem _CellFormPart4.tail_terms.contract (M : ArithModel) (hP : P.Good) (S : BallForm n J d) (seers : Fin m → Fin J)
    (hs : Function.Injective seers) (hasA : Bool) {nj q1 Q1 : ℕ} {kp : Kind} (hq : q1 ≤ Q1)
    (loO : Fin rO → Fin (3 * nj)) (loV : Fin rV → Fin (3 * nj))
    (phB : Fin m → BallMat .complex (2 * (3 * nj)) (q1 * q1))
    (phi : ∀ a, Fin 3 → BallMat kp (Q1 * Q1) (P.r (seers a)))
    (Wx : Fin m → Matrix (Fin (2 * (3 * nj))) (Fin (q1 * q1)) ℂ) (hWx : ∀ a, EnclosesMat (phB a) (Wx a))
    (Φ : ∀ a, Fin 3 → Matrix (Fin (Q1 * Q1)) (Fin (P.r (seers a))) ℂ) (hPhi : ∀ a c, EnclosesMat (phi a c) (Φ a c))
    (W O : ∀ a, Matrix (Fin (3 * nj)) (Fin (P.r (seers a))) ℂ) (hWd : ∀ a, W a = needW hq (Wx a) (Φ a))
    (hOd : ∀ a, O a = needO hq (Wx a) (Φ a))
    (target : Option (TailTarget P d rO rV (∑ a, P.r (seers a))))
    (storedW storedO : Option (BallMat .complex (∑ a, P.r (seers a)) (∑ a, P.r (seers a))))
    (lamS lamV share : ℚ) (Om : ∀ j, Matrix (Fin rO) (Fin (d j + P.z j)) ℂ)
    (V : ∀ j, Matrix (Fin rV) (Fin (d j + P.z j)) ℂ)
    (hOmV : ∀ T, target = some T → EnclosesMat T.OmV (vcatM (Om T.j) (V T.j)))
    (hB : ∀ T B, target = some T → T.stored = some B → EnclosesMat B (tailB P seers loO loV W O (Om T.j) (V T.j)))
    (hW : ∀ G, storedW = some G → EnclosesMat G
      (((hcatAllM W).submatrix (hiRows loO) id)ᴴ * (hcatAllM W).submatrix (hiRows loO) id))
    (hO : ∀ G, storedO = some G → EnclosesMat G
      (((hcatAllM O).submatrix (hiRows loV) id)ᴴ * (hcatAllM O).submatrix (hiRows loV) id))
    {out : BallForm n J d × Bool}
    (h : out ∈ _CellFormPart4.tail_terms P M S seers hasA hq loO loV phB phi target storedW storedO lamS lamV share)
    (fault : out.2 = false) :
    ((m = 0 ∨ hasA = false) → out.1 = S) ∧
    (¬ (m = 0 ∨ hasA = false) →
      Adds S out.1 (tailTerm P seers loO loV W O target Om V lamS lamV share) ∧
      Herm (tailTerm P seers loO loV W O target Om V lamS lamV share) ∧
      (∀ v y, (tailTerm P seers loO loV W O target Om V lamS lamV share).value v y =
        (target.elim 0 fun T => ∑ a, 2 * (star (v ∘ P.u (seers a)) ⬝ᵥ
          (rowR P loO loV (W a) (O a) (Om T.j) (V T.j) *ᵥ modeVec P v y T.j)).re) -
        (2 / ((lamS : ℝ) * share)) * sq (∑ a, (W a).submatrix (hiRows loO) id *ᵥ (v ∘ P.u (seers a))) -
        (1 / ((lamV : ℝ) * share)) * sq (∑ a, (O a).submatrix (hiRows loV) id *ᵥ (v ∘ P.u (seers a)))) ∧
      out.1.H = S.H ∧ (∀ l, S.touched l ⊆ out.1.touched l) ∧
      (∀ T, target = some T → ∀ a, P.us (seers a) ⊆ out.1.touched T.j) ∧
      ∀ always, S.Clean always → out.1.Clean always) := by
  unfold _CellFormPart4.tail_terms at h
  split_ifs at h with none_
  · have e : out = (S, false) := h
    exact ⟨fun _ => by rw [e], fun c => absurd none_ c⟩
  refine ⟨fun c => absurd c none_, fun _ => ?_⟩
  simp only [Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨rows, hrows, s1, h1, s2, h2, s3, h3, rfl⟩ := h
  simp only [Bool.or_eq_false_iff] at fault
  obtain ⟨⟨⟨f0, f1⟩, f2⟩, f3⟩ := fault
  have both := fun a => needSeers_spec M hq hrows f0 hWx hPhi a
  have EW : ∀ a, EnclosesMat (rows.1 a) (W a) := fun a => by rw [hWd a]; exact (both a).1
  have EO : ∀ a, EnclosesMat (rows.2.1 a) (O a) := fun a => by rw [hOd a]; exact (both a).2
  have low : Adds S s1.1 (target.elim 0 fun T =>
        ∑ a, rowPairTerm P (seers a) T.j (rowR P loO loV (W a) (O a) (Om T.j) (V T.j))) ∧
      s1.1.H = S.H ∧ (∀ l, S.touched l ⊆ s1.1.touched l) ∧
      (∀ T, target = some T → ∀ a, P.us (seers a) ⊆ s1.1.touched T.j) ∧
      ∀ always, S.Clean always → s1.1.Clean always := by
    unfold tailLowStep at h1
    cases htar : target with
    | none =>
      rw [htar] at h1
      have e : s1 = (S, false) := h1
      rw [e]
      exact ⟨Adds.refl _, rfl, fun _ => subset_rfl, fun T c => by simp at c, fun _ c => c⟩
    | some T =>
      rw [htar] at h1
      simp only [Prog.mem_bind] at h1
      obtain ⟨B, hBm, hloop⟩ := h1
      have L := fun (ok : B.2 = false → EnclosesMat B.1 (tailB P seers loO loV W O (Om T.j) (V T.j))) =>
        show Adds S s1.1 (∑ a, rowPairTerm P (seers a) T.j (rowR P loO loV (W a) (O a) (Om T.j) (V T.j))) ∧
          s1.1.H = S.H ∧ (∀ l, S.touched l ⊆ s1.1.touched l) ∧ (∀ a, P.us (seers a) ⊆ s1.1.touched T.j) ∧
          ∀ always, S.Clean always → s1.1.Clean always from by
        have mark : B.2 = false := by
          have key : ∀ (l : List (Fin m)) (s : BallForm n J d × Bool) (o : BallForm n J d × Bool),
              o ∈ loopM (fun U a => addRowStep P U (seers a) T.j (pick B.1 (fun x => finSigmaFinEquiv ⟨a, x⟩) id)) l s →
              o.2 = false → s.2 = false := by
            intro l
            induction l with
            | nil => intro s o ho fo; have e : o = s := ho; rwa [e] at fo
            | cons x l ih =>
              intro s o ho fo
              simp only [loopM, List.foldlM_cons, Prog.mem_bind, Prog.mem_pure] at ho
              obtain ⟨t, ⟨r, -, rfl⟩, rest⟩ := ho
              have := ih _ o rest fo
              simp only [Bool.or_eq_false_iff] at this
              exact this.1
          exact key _ _ _ hloop f1
        have R := stepLoop_spec (d := d)
          (fun a => rowPairTerm P (seers a) T.j (rowR P loO loV (W a) (O a) (Om T.j) (V T.j)))
          (fun A C => C.H = A.H ∧ (∀ l, A.touched l ⊆ C.touched l) ∧
            ∀ always, A.Clean always → C.Clean always)
          (fun a C => P.us (seers a) ⊆ C.touched T.j)
          (fun _ => ⟨rfl, fun _ => subset_rfl, fun _ c => c⟩)
          (fun _ _ _ a b => ⟨b.1.trans a.1, fun l => (a.2.1 l).trans (b.2.1 l), fun al c => b.2.2 al (a.2.2 al c)⟩)
          (fun _ _ _ q i => q.trans (i.2.1 _)) (List.finRange m) (fun a _ U o ho fo => by
            have Ea : EnclosesMat (pick B.1 (fun x => finSigmaFinEquiv ⟨a, x⟩) id)
                (rowR P loO loV (W a) (O a) (Om T.j) (V T.j)) := by
              intro r c
              have a' := ok mark (finSigmaFinEquiv ⟨a, r⟩) c
              have e : tailB P seers loO loV W O (Om T.j) (V T.j) (finSigmaFinEquiv ⟨a, r⟩) c =
                  rowR P loO loV (W a) (O a) (Om T.j) (V T.j) r c := by
                change joined (fun k x => rowR P loO loV (W k) (O k) (Om T.j) (V T.j) x c)
                  (finSigmaFinEquiv ⟨a, r⟩) = _
                rw [joined_apply]
              rw [e] at a'
              exact a'
            obtain ⟨A, k, t, c⟩ := addRowStep_spec P (hP.u_injective _) (hP.x_injective _) ho fo Ea
            refine ⟨A, ⟨k, fun l => by rw [t]; exact subset_addList _ _ _ _, c⟩, ?_⟩
            rw [t]
            intro z hz
            exact mem_addList_self _ _ hz) _ s1 hloop f1
        obtain ⟨-, A, ⟨k, t, c⟩, q⟩ := R
        have e : ((List.finRange m).map fun a =>
            (rowPairTerm P (seers a) T.j (rowR P loO loV (W a) (O a) (Om T.j) (V T.j)) : Form n J d)).sum =
            ∑ a, rowPairTerm P (seers a) T.j (rowR P loO loV (W a) (O a) (Om T.j) (V T.j)) :=
          (Fin.sum_univ_def _).symm
        rw [e] at A
        exact ⟨A, k, t, fun a => q a (List.mem_finRange a), c⟩
      have ok : B.2 = false → EnclosesMat B.1 (tailB P seers loO loV W O (Om T.j) (V T.j)) := by
        unfold tailBStep at hBm
        cases hst : T.stored with
        | some B₀ =>
          rw [hst] at hBm
          have e : B = (B₀, false) := hBm
          intro _
          rw [e]; exact hB T B₀ htar hst
        | none =>
          rw [hst] at hBm
          intro fb
          have a := CellCalls.hm_ok _ _ _ hBm fb _ _ (vcat_encloses (pick_encloses (hcatAll_encloses EW) loO id)
            (pick_encloses (hcatAll_encloses EO) loV id)) (hOmV T htar)
          rwa [tailB_eq] at a
      obtain ⟨A, k, t, q, c⟩ := L ok
      refine ⟨A, k, t, fun T' e => ?_, c⟩
      injection e with e
      subst e
      exact q
  obtain ⟨a1, k1, t1, q1, c1⟩ := low
  have different := hP.joined_u_injective hs
  obtain ⟨a2, -, -, -, k2, t2, c2⟩ := _CellFormPart4.leak.contract P s1.1 seers
    (pick (hcatAll rows.1) (hiRows loO) id) storedW (2 / (lamS * share)) different h2 f2
    (Y := (hcatAllM W).submatrix (hiRows loO) id) (pick_encloses (hcatAll_encloses EW) _ _) hW
  obtain ⟨a3, -, -, -, k3, t3, c3⟩ := _CellFormPart4.leak.contract P s2.1 seers
    (pick (hcatAll rows.2.1) (hiRows loV) id) storedO (1 / (lamV * share)) different h3 f3
    (Y := (hcatAllM O).submatrix (hiRows loV) id) (pick_encloses (hcatAll_encloses EO) _ _) hO
  have touched : s3.1.touched = s1.1.touched := by rw [t3, t2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have A := (a1.trans a2).trans a3
    rw [add_assoc] at A
    exact A
  · refine Herm.add ?_ ((herm_gramTerm _ _ _).add (herm_gramTerm _ _ _))
    cases target with
    | none => exact Herm.zero
    | some T => exact Herm.sum _ fun a _ => herm_rowPairTerm _ _ _ _
  · intro v y
    rw [tailTerm, value_add, value_tailLoss]
    have e : (target.elim 0 fun T =>
          ∑ a, rowPairTerm P (seers a) T.j (rowR P loO loV (W a) (O a) (Om T.j) (V T.j)) : Form n J d).value v y =
        target.elim 0 fun T => ∑ a, 2 * (star (v ∘ P.u (seers a)) ⬝ᵥ
          (rowR P loO loV (W a) (O a) (Om T.j) (V T.j) *ᵥ modeVec P v y T.j)).re := by
      cases target with
      | none => exact Form.value_zero v y
      | some T =>
        simp only [Option.elim_some]
        rw [value_sum]
        exact Finset.sum_congr rfl fun a _ => value_rowPairTerm _ _ _ _ _ _
    rw [e]; ring
  · exact k3.trans (k2.trans k1)
  · intro l
    change S.touched l ⊆ s3.1.touched l
    rw [touched]; exact t1 l
  · intro T e a
    change P.us (seers a) ⊆ s3.1.touched T.j
    rw [touched]; exact q1 T e a
  · exact fun always hc => c3 always (c2 always (c1 always hc))

/-- There is a result without a report. -/
theorem _CellFormPart4.tail_terms.exists_result [CellCalls.Total] (M : ArithModel) (S : BallForm n J d) (seers : Fin m → Fin J)
    (hasA : Bool) {nj q1 Q1 : ℕ} {kp : Kind} (hq : q1 ≤ Q1) (loO : Fin rO → Fin (3 * nj))
    (loV : Fin rV → Fin (3 * nj)) (W : Fin m → BallMat .complex (2 * (3 * nj)) (q1 * q1))
    (phi : ∀ a, Fin 3 → BallMat kp (Q1 * Q1) (P.r (seers a)))
    (target : Option (TailTarget P d rO rV (∑ a, P.r (seers a))))
    (storedW storedO : Option (BallMat .complex (∑ a, P.r (seers a)) (∑ a, P.r (seers a))))
    (lamS lamV share : ℚ) (depth : q1 * q1 < 2 ^ 20) (cols : ∀ a, 3 * P.r (seers a) ≤ 2097120) :
    ∃ out, out ∈ _CellFormPart4.tail_terms P M S seers hasA hq loO loV W phi target storedW storedO lamS lamV share ∧
      out.2 = false := by
  unfold _CellFormPart4.tail_terms
  split_ifs
  · exact ⟨(S, false), rfl, rfl⟩
  obtain ⟨rows, hrows, frows⟩ := needSeers_exists M hq W phi depth cols
  have h1 : ∃ s1, s1 ∈ tailLowStep P S seers loO loV rows.1 rows.2.1 target ∧ s1.2 = false := by
    unfold tailLowStep
    cases target with
    | none => exact ⟨(S, false), rfl, rfl⟩
    | some T =>
      have hB : ∃ B, (B, false) ∈ tailBStep T.stored
          (vcat (pick (hcatAll rows.1) loO id) (pick (hcatAll rows.2.1) loV id)) T.OmV := by
        unfold tailBStep
        cases T.stored with
        | some B => exact ⟨B, rfl⟩
        | none =>
          obtain ⟨B, hB⟩ := calls.hm.exists_result
            (vcat (pick (hcatAll rows.1) loO id) (pick (hcatAll rows.2.1) loV id)) T.OmV
          exact ⟨B, hB⟩
      obtain ⟨B, hB⟩ := hB
      obtain ⟨o, ho, fo⟩ := loop_exists
        (f := fun U a => addRowStep P U (seers a) T.j (pick B (fun x => finSigmaFinEquiv ⟨a, x⟩) id))
        (List.finRange m) (fun U a _ => addRowStep.exists_result P U (seers a) T.j _) S
      exact ⟨o, Prog.mem_bind.2 ⟨(B, false), hB, ho⟩, fo⟩
  obtain ⟨s1, h1, f1⟩ := h1
  obtain ⟨s2, h2, f2⟩ := _CellFormPart4.leak.exists_result P s1.1 seers (pick (hcatAll rows.1) (hiRows loO) id)
    storedW (2 / (lamS * share))
  obtain ⟨s3, h3, f3⟩ := _CellFormPart4.leak.exists_result P s2.1 seers (pick (hcatAll rows.2.1) (hiRows loV) id)
    storedO (1 / (lamV * share))
  exact ⟨_, ⟨rows, hrows, s1, h1, s2, h2, s3, h3, rfl⟩, by simp [frows, f1, f2, f3]⟩

/-- The hypotheses of `tail_terms.contract` can hold together: distinct seers, an own target, any exact tables. -/
example  [CellCalls.Total](M : ArithModel) (hP : P.Good) (S : BallForm n J d) (j : Fin J) {nj q1 Q1 : ℕ} (hq : q1 ≤ Q1)
    (loO : Fin rO → Fin (3 * nj)) (loV : Fin rV → Fin (3 * nj)) (depth : q1 * q1 < 2 ^ 20)
    (cols : 3 * P.r j ≤ 2097120) :
    ∃ (phB : Fin 1 → BallMat .complex (2 * (3 * nj)) (q1 * q1))
      (phi : Fin 1 → Fin 3 → BallMat .complex (Q1 * Q1) (P.r j))
      (T : TailTarget P d rO rV (∑ _ : Fin 1, P.r j)) (out : BallForm n J d × Bool),
      P.Good ∧ Function.Injective (fun _ : Fin 1 => j) ∧ (∀ a X, EnclosesMat (phB a) X) ∧
      (∀ a c X, EnclosesMat (phi a c) X) ∧
      (∀ X : Matrix (Fin (rO + rV)) (Fin (d T.j + P.z T.j)) ℂ, EnclosesMat T.OmV X) ∧ T.stored = none ∧
      out ∈ _CellFormPart4.tail_terms P M S (fun _ : Fin 1 => j) true hq loO loV phB phi (some T) none none 1 1 1 ∧
      out.2 = false := by
  obtain ⟨out, h, f⟩ := _CellFormPart4.tail_terms.exists_result P M S (fun _ : Fin 1 => j) true hq loO loV
    (fun _ _ _ => .unknown .complex) (kp := .complex) (fun _ _ _ _ => .unknown .complex)
    (some ⟨j, fun _ _ => .unknown .complex, none⟩) none none 1 1 1 depth (fun _ => cols)
  exact ⟨_, _, _, out, hP, fun a b _ => Subsingleton.elim a b, fun _ _ => unknownC_encloses _,
    fun _ _ _ => unknownC_encloses _,
    fun _ _ _ => BallOf.unknown_encloses .complex (fun h => by cases h), rfl, h, f⟩

end tail

end Potentials

end cells.cell_form

#print axioms cells.cell_form.CellCalls.backend
#print axioms cells.cell_form.CellCalls.anyResult_total
#print axioms cells.cell_form._CellFormPart2.add_pair.contract
#print axioms cells.cell_form._CellFormPart2.add_pair.exists_result
#print axioms cells.cell_form._CellFormPart4.leak.contract
#print axioms cells.cell_form._CellFormPart4.leak.exists_result
#print axioms cells.cell_form._CellFormPart2.subtract_square.contract
#print axioms cells.cell_form._CellFormPart2.subtract_square.exists_result
#print axioms cells.cell_form._CellFormPart2._substitution.contract
#print axioms cells.cell_form._CellFormPart2._substitution.exists_result
#print axioms cells.cell_form._CellFormPart2._curl_pairing.contract
#print axioms cells.cell_form._CellFormPart2._curl_pairing.exists_result
#print axioms cells.cell_form._CellFormPart2.lg_tables.contract
#print axioms cells.cell_form._CellFormPart2.lg_tables.exists_result
#print axioms cells.cell_form._CellFormPart2._prepare_modes.contract
#print axioms cells.cell_form._CellFormPart2._prepare_modes.exists_result
#print axioms cells.cell_form._CellFormPart2._own_terms.contract
#print axioms cells.cell_form._CellFormPart2._own_terms.exists_result
#print axioms cells.cell_form._CellFormPart2.xk_constant.contract
#print axioms cells.cell_form._CellFormPart2.xk_constant.exists_result
#print axioms cells.cell_form._CellFormPart3._xk_diagonal.contract
#print axioms cells.cell_form._CellFormPart3._xk_diagonal.exists_result
#print axioms cells.cell_form._CellFormPart4.need.contract
#print axioms cells.cell_form._CellFormPart4.need.exists_result
#print axioms cells.cell_form._CellFormPart4.rows_against.contract
#print axioms cells.cell_form._CellFormPart4.rows_against.exists_result
#print axioms cells.cell_form._CellFormPart4.row_terms.contract
#print axioms cells.cell_form._CellFormPart4.row_terms.exists_result
#print axioms cells.cell_form._CellFormPart4._row_terms_part_B.contract
#print axioms cells.cell_form._CellFormPart4._row_terms_part_B.exists_result
#print axioms cells.cell_form._CellFormPart3._own_and_cross_potentials.writes_only_H_i
#print axioms cells.cell_form._CellFormPart3._own_and_cross_potentials.contract
#print axioms cells.cell_form._CellFormPart3._own_and_cross_potentials.exists_result
#print axioms cells.cell_form._CellFormPart3._cross_port_columns.contract
#print axioms cells.cell_form._CellFormPart3._cross_port_columns.exists_result
#print axioms cells.cell_form._CellFormPart4._hold_columns.contract
#print axioms cells.cell_form._CellFormPart4._hold_columns.exists_result
#print axioms cells.cell_form._CellFormPart4.tail_terms.contract
#print axioms cells.cell_form._CellFormPart4.tail_terms.exists_result
