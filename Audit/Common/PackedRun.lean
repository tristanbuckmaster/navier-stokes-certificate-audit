import Audit.Common.PackedFront
import NSOrbit.Proofs.OutsideV5WitnessMain

/-!
# The structure `Run` of `Common/PackedFront.lean`: three fields derived, and a run that has all of them

Three fields of `Run` had no full supplier: `pendfin`, `no_underflow`, `stored`.

* `pendfin` follows from the other fields (`RunCore.pendfin`). No bound on the losses or on the number of parts is
  needed: an infinite or undefined `pending` reaches the residual of a pivot, so the test of line 1148 fails, or it
  reaches the complement, so the packing of `elimination/kernels/factor.cu:130` reports.
* `no_underflow` follows from the test `elimination/kernels/factor.cu:202-205` on every loaded diagonal entry
  (`RunTests`). The old field `ExponentsRight` asks that test only of non-zero entries. That is not enough:
  `no_underflow_needed` is an input with all other fields of `Run` where the field is false and `pending` is below
  the exact loss. The program reports on this input, since it tests zero entries too.
* `stored` follows from a bound on `sur` (`stored_finite`). No line tests that bound. It is not proved here but in
  `Audit/Common/PackedStored.lean` (`elimination.packed_stored.sur_bounds`).

`witness` is a run of the model with one pivot, one further row and one part that has all fields of `Run`. It
only shows that the fields do not contradict each other. Every entry of the eliminated matrix is exactly 0, so no
rounding happens in the elimination itself. The part has `diag = rowmax = 0` beside non-zero integers, and the
candidates are 0; the model allows both, the program would not produce them.
-/

open NSOrbit NSOrbit.KitFloat Common Cells
open NSOrbit.Rnd2aDefs
open elimination.packed_front
open scoped Classical

namespace elimination.packed_run

/-! ## 1. Finiteness, read backwards -/

section Back

variable (M : ArithModel) (Lb : ArithLibsV5)

/-- An operation on a vector of sums after which a finite entry was finite before. -/
def Mono (op : (ℕ → Float64Val) → (ℕ → Float64Val)) : Prop := ∀ r x, (op r x).IsFin → (r x).IsFin

lemma mono_foldl {α : Type*} (op : α → (ℕ → Float64Val) → (ℕ → Float64Val)) (l : List α)
    (h : ∀ a ∈ l, Mono (op a)) : Mono (fun r => l.foldl (fun r a => op a r) r) := by
  induction l with
  | nil => intro r x hf; exact hf
  | cons a l ih =>
    intro r x hf
    exact h a List.mem_cons_self r x (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) (op a r) x hf)

lemma mono_row (cx : Bool) (W : Words) (rows : List ℕ) (c0 c1 : ℕ) (lower : Option ℤ) :
    Mono (addRowSums M cx W rows c0 c1 lower) := by
  intro r x h
  unfold addRowSums at h
  cases hp : placeOf rows x with
  | none => simpa only [hp] using h
  | some t =>
    simp only [hp] at h
    unfold absSumsRow at h
    exact (foldl_add_ru_isFin_args M _ _ _ h).1

lemma mono_col (cx : Bool) (W : Words) (rows : List ℕ) (c0 c1 : ℕ) (lower : Option ℤ) :
    Mono (addColSums M cx W rows c0 c1 lower) := by
  intro r x h
  unfold addColSums at h
  split_ifs at h
  · unfold absSumsCol at h
    exact (foldl_add_ru_isFin_args M _ _ _ h).1
  · exact h

lemma mono_panelSame (cx : Bool) (W : Words) (step : ℕ) (rows : List ℕ) (c0 c1 : ℕ) :
    Mono (addPanelSame M cx W step rows c0 c1) := by
  intro r x h
  exact mono_foldl (fun part r => addColSums M cx W part c0 c1 none (addRowSums M cx W part c0 c1 none r))
    (rows.toChunks step) (fun part _ r x h =>
      mono_row M cx W part c0 c1 none r x (mono_col M cx W part c0 c1 none _ x h)) r x h

/-- The column sums of the second pass (`rs.2`). -/
lemma panel_snd (cx : Bool) (W : Words) (step : ℕ) (rows : List ℕ) (c0 c1 : ℕ)
    (rs : (ℕ → Float64Val) × (ℕ → Float64Val)) (x : ℕ)
    (h : ((addPanel M cx W step rows c0 c1 rs).2 x).IsFin) : (rs.2 x).IsFin := by
  unfold addPanel at h
  generalize rows.toChunks step = l at h
  induction l generalizing rs with
  | nil => exact h
  | cons p l ih => exact mono_col M cx W p c0 c1 none rs.2 x (ih _ h)

lemma sumsRows_snd (cx : Bool) (W : Words) (block step lo hi : ℕ) (rows : List ℕ)
    (rs : (ℕ → Float64Val) × (ℕ → Float64Val)) (x : ℕ)
    (h : ((sumsRows M cx W block step lo hi rows rs).2 x).IsFin) : (rs.2 x).IsFin := by
  unfold sumsRows at h
  generalize blocksOf block (hi - lo) lo hi = l at h
  induction l generalizing rs with
  | nil => exact h
  | cons b l ih => exact panel_snd M cx W step rows b.1 b.2 rs x (ih _ h)

/-- One pass over further rows, then `index_add_`. -/
lemma mono_pass (I : PackedInput) (rows : List ℕ) (Js : List ℕ) (r : ℕ → Float64Val) (x : ℕ)
    (h : (PackedInput.addAtRows M rows (Js.foldl (fun rs J => I.addPass M Lb rows J rs) (zeroVec, r)).2
      (Js.foldl (fun rs J => I.addPass M Lb rows J rs) (zeroVec, r)).1 x).IsFin) : (r x).IsFin := by
  have snd : ∀ (Js : List ℕ) (rs : (ℕ → Float64Val) × (ℕ → Float64Val)),
      ((Js.foldl (fun rs J => I.addPass M Lb rows J rs) rs).2 x).IsFin → (rs.2 x).IsFin := by
    intro Js
    induction Js with
    | nil => intro rs h; exact h
    | cons J Js ih =>
      intro rs h
      exact sumsRows_snd M _ _ _ _ _ _ _ rs x (ih _ h)
  unfold PackedInput.addAtRows at h
  refine snd Js (zeroVec, r) ?_
  split_ifs at h
  · exact (add_rn_isFin_args M h).1
  · exact h

lemma crtFinish_back (P : ModuliPlan) (S : ℕ → Float64Val) (bound sc1 sc2 cHi cLo : Float64Val)
    (h : (crtFinish M Lb P S bound sc1 sc2 cHi cLo).outHi.IsFin) : cHi.IsFin := by
  unfold crtFinish at h
  simp only [JoinSec5B.pushTriple, sumExact] at h
  have h1 := (add_rn_isFin_args M h).1
  have h2 := (add_rn_isFin_args M h1).1
  have h3 := (add_rn_isFin_args M h2).1
  exact (add_rn_isFin_args M h3).2

lemma product_back (P : ModuliPlan) (A B : RowInts) (xa xb : ResidueRow) (alpha : Float64Val) (C : PairEntry)
    (c : ℕ) (h : (productOfIntegers M Lb P A B xa xb alpha C c).outHi.IsFin) : (C c).1.IsFin :=
  crtFinish_back M Lb _ _ _ _ _ _ _ h

lemma after_back (E : Elim) (F : PairMat) (i j c : ℕ) (l : List (ℕ × ℕ)) (V : PairEntry)
    (h : ((E.afterPieces M Lb F i j V l) c).1.IsFin) : (V c).1.IsFin := by
  induction l generalizing V with
  | nil => exact h
  | cons pq l ih => exact product_back M Lb _ _ _ _ _ _ _ _ (ih (E.subtractPiece M Lb F i j V pq) h)

lemma chunkStart_back (I : PackedInput) (J i j c : ℕ) (h : ((I.chunkStart M Lb J).hi i j c).IsFin) :
    ((I.V0 M Lb).hi i j c).IsFin := by
  unfold PackedInput.chunkStart at h
  split_ifs at h
  · exact h
  · exact crtFinish_back M Lb _ _ float64Zero _ _ _ _ h

lemma residual_back (I : PackedInput) (J i j c : ℕ) (h : (I.residual M Lb J i j c).IsFin) :
    ((I.V0 M Lb).hi i j c).IsFin := by
  unfold PackedInput.residual Elim.residualWord Elim.residualEntry at h
  have a := product_back M Lb _ _ _ _ _ _ _ _ h
  unfold Elim.beforeEntry at a
  exact chunkStart_back M Lb I J i j c (after_back M Lb _ _ _ _ _ _ _ a)

lemma diagAdd_back (p : Float64Val × Float64Val) (v sgn : Float64Val) (h : (diagAdd M Lb p v sgn).1.IsFin) :
    v.IsFin := by
  unfold diagAdd sumExact at h
  dsimp only at h
  have h1 := (add_rn_isFin_args M h).1
  have h2 := (add_rn_isFin_args M h1).2
  exact (mul_rn_isFin_args M h2).2

/-- A finite diagonal word of `V0` shows that the `pending` taken off there is finite. -/
lemma V0_diag_back (I : PackedInput) (x : ℕ) (hx : x < I.n) (h : ((I.V0 M Lb).hi x x 0).IsFin) :
    if x < I.k then (I.pending1 M x).IsFin else (I.pending M x).IsFin := by
  unfold PackedInput.V0 at h
  dsimp only at h
  split_ifs with c
  · rw [if_pos c] at h
    unfold scaleMat diagAddMat at h
    dsimp only at h
    rw [if_neg (show ¬ (I.k ≤ x ∧ x < I.n ∧ x < I.k) by omega), if_pos ⟨rfl, rfl, c⟩] at h
    have := diagAdd_back M Lb _ _ _ h
    unfold PackedInput.shift at this
    exact (add_rn_isFin_args M this).1
  · rw [if_neg c] at h
    unfold diagAddMat at h
    dsimp only at h
    rw [if_pos ⟨rfl, rfl, by omega, hx⟩] at h
    exact diagAdd_back M Lb _ _ _ h

/-- The packing of line 969 (`pack_rows`, not exact) reports on a high word that is not finite. -/
lemma pack_back (p : Float64Val × Float64Val) (h : PackNoReport M 92 94 false p) : p.1.IsFin := by
  have b : (pow2i 94).IsFin := by rw [pow2i_eq 94 (by norm_num) (by norm_num)]; trivial
  have y : (nearestInt128 M p.1 (pow2i 92)).y.abs.IsFin := by
    have f := h.1
    revert f b
    generalize (nearestInt128 M p.1 (pow2i 92)).y = v
    generalize pow2i 94 = w
    intro f b
    cases w <;> cases v <;> simp_all [NSOrbit.Rnd2aDefs.fLe, Float64Val.abs, Float64Val.IsFin]
  rw [isFin_abs_iff] at y
  change (rintF (M.mul_rn p.1 (pow2i 92))).IsFin at y
  have q : (M.mul_rn p.1 (pow2i 92)).IsFin := by
    revert y
    generalize M.mul_rn p.1 (pow2i 92) = v
    intro y
    cases v <;> trivial
  exact (mul_rn_isFin_args M q).1

end Back

/-! ## 2. `pendfin` -/

/-- The fields of `Run` other than `pendfin`, `no_underflow` and `stored`. Same suppliers as in `Run`. -/
structure RunCore (M : ArithModel) (Lb : ArithLibsV5) (I : PackedInput) (site k m : ℕ) : Prop where
  pivots : I.k = k
  order : I.n = k + m
  libs : OutsideFactsV5 M Lb
  require : I.Require
  reports : I.NoReport M Lb
  exponents : I.ExponentsRight M
  accepted : I.Accepted M Lb site
  bits : I.bits = 90
  forms : I.forms.length ≤ 2 ^ 20
  size : I.n ≤ 2 ^ 21
  deltafin : I.delta.IsFin
  delta0 : 0 ≤ I.delta.val
  delta1 : I.delta.val ≤ 1

lemma sizes {M : ArithModel} {Lb : ArithLibsV5} {I : PackedInput} {site k m : ℕ} (h : RunCore M Lb I site k m) :
    LapRnd123Total.Sizes I ∧ 0 < I.rowsPivot := by
  obtain ⟨h1, h2, -, h4, h5, -, h7, -, h9, -⟩ := h.require
  exact ⟨⟨h1, h2, h4, h7, h9, h.size⟩, lt_of_lt_of_le h2 h5⟩

open NSOrbit.LapRnd123Cards NSOrbit.LapRnd123Sums NSOrbit.LapRnd123Total NSOrbit.LapRnd123Chain in
/-- **A pivot row.** If the loss of the pivot `x` is finite, then the residual on the diagonal of `x` is finite:
it was added into `r x` on card 0. -/
lemma pivot_residual_fin {M : ArithModel} {Lb : ArithLibsV5} {I : PackedInput} {site k m : ℕ}
    (h : RunCore M Lb I site k m) (x : ℕ) (hx : x < I.k) (fin : (I.rAll M Lb site x).IsFin) :
    ∃ J, (I.residual M Lb J x x 0).IsFin := by
  obtain ⟨hS, hrp⟩ := sizes h
  -- card 0
  have c0 : (I.rCard M Lb 0 x).IsFin := by
    unfold PackedInput.rAll at fin
    split_ifs at fin
    · exact fin
    · exact cardSum_fin M Lb h.libs site I.cards _ fin 0 hS.cards
  have piv : (I.rPivot M Lb 0 x).IsFin :=
    mono_foldl (fun rows r => PackedInput.addAtRows M rows
        ((List.range I.nChunks).foldl (fun rs J => I.addPass M Lb rows J rs) (zeroVec, r)).2
        ((List.range I.nChunks).foldl (fun rs J => I.addPass M Lb rows J rs) (zeroVec, r)).1)
      (I.restPasses 0) (fun rows _ r y hy => mono_pass M Lb I rows _ r y hy) (I.rPivot M Lb 0) x c0
  -- the chunk of `x`
  set J0 := x / I.w with hJ0
  have w0 := hS.w0
  have lo : J0 * I.w ≤ x := Nat.div_mul_le_self x I.w
  have up : x < J0 * I.w + I.w := by
    have := Nat.lt_div_mul_add (a := x) w0
    simpa [hJ0] using this
  have J0n : J0 < I.nChunks := by
    unfold PackedInput.nChunks ceilDiv
    rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le w0, add_mul, one_mul]
    omega
  set opJ : ℕ → (ℕ → Float64Val) → (ℕ → Float64Val) := fun J r =>
    (I.pivotPasses 0 J).foldl (fun r pass =>
        let rows := pass.filter fun i => I.hi J ≤ i
        if rows = [] then r
        else let rs := I.addPass M Lb rows J (zeroVec, r); PackedInput.addAtRows M rows rs.2 rs.1)
        (if (0 : ℕ) = 0 then sumsFirst M I.cx (I.residual M Lb J) I.block 16384 (I.lo J) (I.hi J) r else r)
    with hop
  have piv' : ((List.range I.nChunks).foldl (fun r J => opJ J r) zeroVec x).IsFin := piv
  have monoJ : ∀ J, ∀ r y, (opJ J r y).IsFin →
      (sumsFirst M I.cx (I.residual M Lb J) I.block 16384 (I.lo J) (I.hi J) r y).IsFin := by
    intro J r y hy
    refine mono_foldl (fun pass r =>
        let rows := pass.filter fun i => I.hi J ≤ i
        if rows = [] then r
        else let rs := I.addPass M Lb rows J (zeroVec, r); PackedInput.addAtRows M rows rs.2 rs.1)
      (I.pivotPasses 0 J) (fun pass _ r y hy => ?_) _ y hy
    dsimp only at hy
    split_ifs at hy
    · exact hy
    · exact mono_pass M Lb I _ [J] r y hy
  have monoOp : ∀ J, Mono (opJ J) := by
    intro J r y hy
    refine mono_foldl (fun b r => addPanelSame M I.cx (I.residual M Lb J) 16384
      (rowRange b.2 (I.hi J)) b.1 b.2 (addSquare M I.cx (I.residual M Lb J) b.1 b.2 r))
      (blocksOf I.block (I.hi J - I.lo J) (I.lo J) (I.hi J)) (fun b _ r y hy => ?_) r y (monoJ J r y hy)
    exact mono_row M _ _ _ _ _ _ r y (mono_col M _ _ _ _ _ _ _ y (mono_panelSame M _ _ _ _ _ _ _ y hy))
  obtain ⟨pre, post, split⟩ := List.append_of_mem (List.mem_range.2 J0n)
  have inpre : ∀ J ∈ pre, J < I.nChunks := fun J hJ => by
    rw [← List.mem_range, split]; exact List.mem_append_left _ hJ
  rw [split, List.foldl_append, List.foldl_cons] at piv'
  set s := pre.foldl (fun r J => opJ J r) zeroVec with hs
  have at0 : (opJ J0 s x).IsFin :=
    mono_foldl opJ post (fun J _ => monoOp J) (opJ J0 s) x piv'
  have first := monoJ J0 s x at0
  -- the sums before chunk `J0` are not negative
  have nn : (s x).IsFin → 0 ≤ (s x).val := by
    have keep : ∀ (l : List ℕ), (∀ J ∈ l, J < I.nChunks) → ∀ r : ℕ → Float64Val,
        ((r x).IsFin → 0 ≤ (r x).val) →
        ((l.foldl (fun r J => opJ J r) r x).IsFin → 0 ≤ (l.foldl (fun r J => opJ J r) r x).val) := by
      intro l
      induction l with
      | nil => intro _ r hr; exact hr
      | cons J l ih =>
        intro hl r hr
        refine ih (fun J' hJ' => hl J' (List.mem_cons_of_mem _ hJ')) (opJ J r) fun f => ?_
        obtain ⟨a, b, -⟩ := chunk_lg M Lb I hS 0 J (hl J List.mem_cons_self) hrp r x f hr
        refine le_trans (mul_nonneg (pow_nonneg one_sub_nn _) (add_nonneg (hr a) (add_nonneg ?_ ?_))) b
        · rw [if_pos rfl]; exact sqG_nonneg I _ (vW_nonneg M Lb I) _ _
        · exact pivG_nonneg I _ (vW_nonneg M Lb I) _ _ _
    exact keep pre inpre zeroVec (fun _ => le_of_eq rfl)
  -- the block of `x`
  have lohi := lo_hi I hS J0n
  have xlo : I.lo J0 ≤ x := lo
  have xhi : x < I.hi J0 := lt_min hx up
  have hk : I.k ≤ 2 ^ 21 := le_trans hS.kn hS.n
  have hch := LapRnd118G.chain_blocksOf I.block hS.block (I.hi J0 - I.lo J0) (I.lo J0) (I.hi J0) lohi.1.le
  set l := blocksOf I.block (I.hi J0 - I.lo J0) (I.lo J0) (I.hi J0) with hl
  have ex : ∃ b ∈ l, b.1 ≤ x ∧ x < b.2 := by
    by_contra none
    have sum := LapRnd123Sums.chain_ind x 1 l _ _ hch
    rw [if_pos ⟨xlo, xhi⟩] at sum
    have zero : (l.map fun p => if p.1 ≤ x ∧ x < p.2 then (1 : ℝ) else 0).sum = 0 := by
      refine List.sum_eq_zero fun y hy => ?_
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
      exact if_neg fun c => none ⟨p, hp, c⟩
    rw [zero] at sum
    exact zero_ne_one sum
  obtain ⟨b, bl, bx⟩ := ex
  have mem := LapRnd118G.chain_mem hch
  obtain ⟨p2, q2, split2⟩ := List.append_of_mem bl
  set op2 : ℕ × ℕ → (ℕ → Float64Val) → (ℕ → Float64Val) := fun b r =>
    addPanelSame M I.cx (I.residual M Lb J0) 16384 (rowRange b.2 (I.hi J0)) b.1 b.2
      (addSquare M I.cx (I.residual M Lb J0) b.1 b.2 r) with hop2
  have first' : (l.foldl (fun r b => op2 b r) s x).IsFin := first
  rw [split2, List.foldl_append, List.foldl_cons] at first'
  have mono2 : ∀ b, Mono (op2 b) := fun b r y hy =>
    mono_row M _ _ _ _ _ _ r y (mono_col M _ _ _ _ _ _ _ y (mono_panelSame M _ _ _ _ _ _ _ y hy))
  set s2 := p2.foldl (fun r b => op2 b r) s with hs2
  have atb : (op2 b s2 x).IsFin := mono_foldl op2 q2 (fun b _ => mono2 b) (op2 b s2) x first'
  have sq : (addSquare M I.cx (I.residual M Lb J0) b.1 b.2 s2 x).IsFin :=
    mono_panelSame M _ _ _ _ _ _ _ x atb
  have len : ∀ p ∈ l, p.2 < 2 ^ 24 := fun p hp => by
    have := (mem p hp).2.2
    have := lohi.2.1
    omega
  have inl : ∀ p ∈ p2, p ∈ l := fun p hp => by rw [split2]; exact List.mem_append_left _ hp
  have nn2 : (s2 x).IsFin → 0 ≤ (s2 x).val := by
    have keep : ∀ (q : List (ℕ × ℕ)), (∀ p ∈ q, p ∈ l) → ∀ r : ℕ → Float64Val,
        ((r x).IsFin → 0 ≤ (r x).val) →
        ((q.foldl (fun r b => op2 b r) r x).IsFin → 0 ≤ (q.foldl (fun r b => op2 b r) r x).val) := by
      intro q
      induction q with
      | nil => intro _ r hr; exact hr
      | cons p q ih =>
        intro hq r hr
        refine ih (fun p' hp' => hq p' (List.mem_cons_of_mem _ hp')) (op2 p r) fun f => ?_
        have pl := hq p List.mem_cons_self
        have p24 := len p pl
        have g := LapRnd118F.good_comp (LapRnd118F.square_good M I.cx (I.residual M Lb J0) p.1 p.2 p24.le)
          (LapRnd118F.panel_good M I.cx (I.residual M Lb J0) 16384 (by norm_num) (rowRange p.2 (I.hi J0)) p.1 p.2
            (by rw [LapRnd118F.rowRange_length]; have := lohi.2.1; omega) (by omega))
          (fun _ => LapRnd118F.squareG_nonneg _ _ _ _ _)
        obtain ⟨a, b', -⟩ := g r x f hr
        exact le_trans (add_nonneg (hr a) (add_nonneg (LapRnd118F.squareG_nonneg _ _ _ _ _)
          (LapRnd118F.panelG_nonneg _ _ _ _ _ _))) b'
    exact keep p2 inl s nn
  obtain ⟨-, -, Q⟩ := LapRnd118F.square_good M I.cx (I.residual M Lb J0) b.1 b.2 (len b bl).le s2 x sq nn2
  have np : 0 < nParts I.cx := by cases I.cx <;> decide
  exact ⟨J0, (Q bx.1 bx.2 x bx.1 le_rfl 0 np).1⟩

/-- **`pendfin` follows from the other fields.** No bound on losses, exponents or the number of parts is used. -/
theorem RunCore.pendfin {M : ArithModel} {Lb : ArithLibsV5} {I : PackedInput} {site k m : ℕ}
    (h : RunCore M Lb I site k m) : ∀ i < I.n, if i < I.k then (I.pending1 M i).IsFin else (I.pending M i).IsFin := by
  intro i hi
  refine V0_diag_back M Lb I i hi ?_
  by_cases c : i < I.k
  · have sur := h.accepted.2 i hi
    unfold PackedInput.sur at sur
    have a := (mul_rn_isFin_args M sur).1
    have b := (add_rn_isFin_args M a).1
    have r := (mul_rn_isFin_args M b).1
    obtain ⟨J, res⟩ := pivot_residual_fin h i c r
    exact residual_back M Lb I J i i 0 res
  · have np : 0 < nParts I.cx := by cases I.cx <;> decide
    have rep := (h.reports.2.2.2.1 i i (by omega) le_rfl hi 0 np).2
    have a := pack_back M _ rep
    exact crtFinish_back M Lb _ _ float64Zero _ _ _ _ a

/-! ## 3. `no_underflow` and `stored` -/

/-- **`no_underflow` where the diagonal word is not zero** follows from `ExponentsRight`. A row whose diagonal word
is zero needs a bound on its loss: the hypothesis `zero_rows`. No line of the program gives it; the program has
the stronger test of `RunTests.diag` instead. -/
theorem no_underflow_of_exponents {M : ArithModel} {I : PackedInput} (h : I.ExponentsRight M)
    (zero_rows : ∀ S ∈ I.forms, ∀ r < S.m, (∀ c < nParts I.cx, S.N r r c = 0) → (S.sur r).val ≤ 2 ^ (150 : ℤ)) :
    ∀ S ∈ I.forms, ∀ r < S.m, -304 ≤ S.expo r - I.e M (S.place r) ∨ (S.sur r).val ≤ 2 ^ (150 : ℤ) := by
  intro S hS r hr
  by_cases z : ∀ c < nParts I.cx, S.N r r c = 0
  · exact Or.inr (zero_rows S hS r hr z)
  push Not at z
  have t := h S hS r r le_rfl hr z
  dsimp only at t
  have e : (if S.place r < I.k then S.exponent (I.e1 M) r r else S.exponent (I.e M) r r)
      = S.exponent (I.e M) r r := by
    split_ifs with c
    · have e1 : I.e M (S.place r) = I.e1 M (S.place r) := by
        unfold PackedInput.e PackedInput.e2
        rw [if_pos c, add_zero]
      unfold StoredForm.exponent
      rw [e1]
    · rfl
  rw [e] at t
  unfold StoredForm.exponent at t
  exact Or.inl (by omega)

/-- **The stored loss of line 1157 is finite** if the loss is at most `2^1000`. No line tests either number. -/
theorem stored_finite (M : ArithModel) (cx : Bool) {n2 : ℕ} {sur : Float64Val} (small : n2 < 2 ^ 30)
    (fin : sur.IsFin) (bound : |sur.val| ≤ 2 ^ (1000 : ℤ)) :
    (elimination.factor.PackedFront.conclude.stored M cx n2 sur).IsFin := by
  have d2 : cx.toNat + 1 ≤ 2 := by cases cx <;> simp
  set w := n2 * (cx.toNat + 1) with hw
  have w31 : w ≤ 2 ^ 31 := le_trans (Nat.mul_le_mul small.le d2) (by norm_num)
  have gl := elimination.factor.lit_exact M (elimination.factor.dyadic w (-92) (by omega) (by norm_num) (by norm_num))
  have gv : (elimination.stored_forms.grid M cx n2).IsFin ∧
      (elimination.stored_forms.grid M cx n2).val = (w : ℝ) * 2 ^ (-92 : ℤ) := gl
  have g0 : 0 ≤ (elimination.stored_forms.grid M cx n2).val := by rw [gv.2]; positivity
  have g1 : (elimination.stored_forms.grid M cx n2).val ≤ 2 ^ (1000 : ℤ) := by
    rw [gv.2]
    have h : (w : ℝ) ≤ 2 ^ (31 : ℤ) := by exact_mod_cast w31
    refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have big : ∀ e : ℤ, -1074 ≤ e → e ≤ 1023 → ∀ x : ℝ, |x| ≤ 2 ^ e → |M.rn x| ≤ 2 ^ e ∧ |M.rn x| ≤ omegaMax := by
    intro e lo hi x xe
    have u : IsFloat64Unbounded ((2 : ℝ) ^ e) := isFloat64Unbounded_zpow lo
    have a : |M.rn x| ≤ 2 ^ e := by
      rw [abs_le] at xe ⊢
      exact ⟨le_rn_of_le M (isFloat64Unbounded_neg u) xe.1, rn_le_of_le M u xe.2⟩
    exact ⟨a, a.trans ((le_abs_self _).trans (isFloat64_zpow lo hi).2)⟩
  have a1 : |sur.val + (elimination.stored_forms.grid M cx n2).val| ≤ 2 ^ (1001 : ℤ) := by
    have e : (2 : ℝ) ^ (1001 : ℤ) = 2 ^ (1000 : ℤ) + 2 ^ (1000 : ℤ) := by
      rw [show (1001 : ℤ) = 1000 + 1 by norm_num, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add bound ?_)
    rw [abs_of_nonneg g0]; exact g1
  obtain ⟨s1, s2⟩ := big 1001 (by norm_num) (by norm_num) _ a1
  have af : (M.add_rn sur (elimination.stored_forms.grid M cx n2)).IsFin := (add_rn_isFin_iff M).2 ⟨fin, gv.1, s2⟩
  have av := add_rn_val M af
  have v : elimination.stored_forms.SUM_FACTOR.val = 1 + 2 ^ (-30 : ℤ) := rfl
  refine (mul_rn_isFin_iff M).2 ⟨af, trivial, (big 1002 (by norm_num) (by norm_num) _ ?_).2⟩
  have e : (2 : ℝ) ^ (1002 : ℤ) = 2 ^ (1001 : ℤ) * 2 := by
    rw [show (1002 : ℤ) = 1001 + 1 by norm_num, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [e, abs_mul, av, v]
  exact mul_le_mul s1 (by rw [abs_of_nonneg (by positivity)]; norm_num) (abs_nonneg _) (by positivity)

/-- `Run` from what the program tests, and one bound that it does not test. -/
structure RunTests (M : ArithModel) (Lb : ArithLibsV5) (I : PackedInput) (site k m : ℕ) : Prop
    extends RunCore M Lb I site k m where
  /-- The test `elimination/kernels/factor.cu:202-205` on the diagonal of every loaded part, zero entries too.
  Supplier: a run without report. That no report is lost is shown by reading (`Assumptions.md`, section 8, N27 (e)). -/
  diag : ∀ S ∈ I.forms, ∀ r < S.m, -700 ≤ S.exponent (I.e M) r r
  /-- Supplied by `elimination.packed_stored.sur_bounds` (`Audit/Common/PackedStored.lean`), with `2^40`. No line
  tests the size of `sur` on `R`. -/
  sur_le : ∀ i : Fin m, (I.sur M Lb site (k + i)).val ≤ 2 ^ (1000 : ℤ) ∧ 0 ≤ (I.sur M Lb site (k + i)).val

theorem RunTests.toRun {M : ArithModel} {Lb : ArithLibsV5} {I : PackedInput} {site k m : ℕ}
    (h : RunTests M Lb I site k m) : Run M Lb I site k m := by
  have small : m < 2 ^ 30 := by have := h.size; have := h.order; omega
  refine ⟨h.pivots, h.order, h.libs, h.require, h.reports, h.exponents, h.accepted, h.bits, h.forms, h.size,
    h.deltafin, h.delta0, h.delta1, h.toRunCore.pendfin, fun S hS r hr => ?_, fun i => ?_⟩
  · have t := h.diag S hS r hr
    unfold StoredForm.exponent at t
    exact Or.inl (by omega)
  · have inn : k + (i : ℕ) < I.n := by have := i.isLt; have := h.order; omega
    refine stored_finite M I.cx small (h.accepted.2 _ inn) ?_
    rw [abs_of_nonneg (h.sur_le i).2]
    exact (h.sur_le i).1

/-! ## 4. A run that has all fields of `Run`

One pivot, one further row, one real part. The part has the integers `2^92` (pivot, loss 0) and `2^92 + 2^62`
(further row, loss 1). The shift `delta` is 1. So every entry of the matrix that is eliminated is exactly 0: the
candidate, the factor, the residuals and the complement are 0.

`extra = true` adds a second part on the pivot: integer 0, exponent `-600`, loss `2^400`. It changes no word of the
run. It is the example for `no_underflow`. -/

section Values

variable (M : ArithModel) (Lb : ArithLibsV5)

lemma fl {x : ℝ} (m e : ℤ) (h : x = (m : ℝ) * (2 : ℝ) ^ e) (hm : |m| ≤ 2 ^ 53 - 1) (lo : -1074 ≤ e)
    (hi : e ≤ 971) : IsFloat64 x := h ▸ isFloat64_dyadic hm lo hi

lemma f64_fin {x : ℝ} (h : IsFloat64 x) : f64 x = .finite x h := dif_pos h

lemma zero_eq : float64Zero = f64 0 := (f64_fin isFloat64_zero).symm
lemma one_eq : float64One = f64 1 := (f64_fin isFloat64_one).symm

lemma f64_isFin {x : ℝ} (h : IsFloat64 x) : (f64 x).IsFin := by rw [f64_fin h]; trivial
lemma f64_val {x : ℝ} (h : IsFloat64 x) : (f64 x).val = x := by rw [f64_fin h]; rfl

lemma add_ex {x y z : ℝ} (hx : IsFloat64 x) (hy : IsFloat64 y) (hz : IsFloat64 z) (h : x + y = z) :
    M.add_rn (f64 x) (f64 y) = f64 z := by
  subst h; rw [f64_fin hx, f64_fin hy, f64_fin hz]; exact add_rn_of_exact M (a := .finite x hx) (b := .finite y hy) trivial trivial hz

lemma mul_ex {x y z : ℝ} (hx : IsFloat64 x) (hy : IsFloat64 y) (hz : IsFloat64 z) (h : x * y = z) :
    M.mul_rn (f64 x) (f64 y) = f64 z := by
  subst h; rw [f64_fin hx, f64_fin hy, f64_fin hz]; exact mul_rn_of_exact M (a := .finite x hx) (b := .finite y hy) trivial trivial hz

lemma sub_ex {x y z : ℝ} (hx : IsFloat64 x) (hy : IsFloat64 y) (hz : IsFloat64 z) (h : x - y = z) :
    M.sub_rn (f64 x) (f64 y) = f64 z := by
  subst h
  rw [f64_fin hx, f64_fin hy, f64_fin hz, M.sub_rn_eq]
  change roundRNVal M.rn M.rn_mem (x + -y) = _
  rw [← sub_eq_add_neg]
  exact roundRNVal_eq_self M hz

lemma lit_f64 {x : ℝ} (h : IsFloat64 x) : Rnd2aDefs.lit M x = f64 x := by
  rw [f64_fin h]; exact roundRNVal_eq_self M h

/-! ### Zeros -/

lemma mz (b : Float64Val) (h : b.IsFin) : M.mul_rn float64Zero b = float64Zero := mul_rn_zero_left M h
lemma zm (a : Float64Val) (h : a.IsFin) : M.mul_rn a float64Zero = float64Zero := mul_rn_zero_right M h
lemma sz : M.sub_rn float64Zero float64Zero = float64Zero := by
  rw [zero_eq]; exact sub_ex M isFloat64_zero isFloat64_zero isFloat64_zero (by norm_num)
lemma au0 : M.add_ru float64Zero float64Zero = float64Zero := by
  rw [M.add_ru_eq]
  change roundRUVal M.ru M.ru_mem (0 + 0) = _
  rw [add_zero]; exact roundRUVal_eq_self M isFloat64_zero
lemma mu0 (b : Float64Val) (h : b.IsFin) : M.mul_ru float64Zero b = float64Zero := by
  obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin h
  rw [M.mul_ru_eq]
  change roundRUVal M.ru M.ru_mem (0 * v) = _
  rw [zero_mul]; exact roundRUVal_eq_self M isFloat64_zero
lemma fu0 (b : Float64Val) (h : b.IsFin) : M.fma_ru float64Zero b float64Zero = float64Zero := by
  obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin h
  rw [M.fma_ru_eq]
  change roundRUVal M.ru M.ru_mem (0 * v + 0) = _
  rw [zero_mul, add_zero]; exact roundRUVal_eq_self M isFloat64_zero
lemma fn0 (b : Float64Val) (h : b.IsFin) : M.fma_rn float64Zero b float64Zero = float64Zero := by
  obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin h
  rw [M.fma_rn_eq]
  change roundRNVal M.rn M.rn_mem (0 * v + 0) = _
  rw [zero_mul, add_zero]; exact roundRNVal_eq_self M isFloat64_zero
lemma abs0 : float64Zero.abs = float64Zero := by simp [Float64Val.abs, float64Zero]
lemma neg0 : float64Zero.neg = float64Zero := by simp [Float64Val.neg, float64Zero]
lemma rintZ0 : rintZ 0 = 0 := by simp [rintZ]
lemma rint0 : rintF float64Zero = float64Zero := by
  change f64 (rintZ 0 : ℝ) = float64Zero
  rw [rintZ0, Int.cast_zero, ← zero_eq]
lemma nlt0 : ¬ fLt float64Zero float64Zero := by simp [fLt, float64Zero]
lemma pow2i_fin (e : ℤ) (h1 : -1022 ≤ e) (h2 : e ≤ 1023) : (pow2i e).IsFin := by rw [pow2i_eq e h1 h2]; trivial
lemma pow2i_f64 (e : ℤ) (h1 : -1022 ≤ e) (h2 : e ≤ 1023) : pow2i e = f64 ((2 : ℝ) ^ e) := by
  rw [pow2i_eq e h1 h2, f64_fin]

lemma foldl_fix {α β : Type*} (f : β → α → β) (z : β) (l : List α) (h : ∀ a ∈ l, f z a = z) : l.foldl f z = z := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldl_cons, h a List.mem_cons_self]
    exact ih fun b hb => h b (List.mem_cons_of_mem _ hb)

/-! ### `sum_exact`, `extend_add`, `diag_add` -/

section Sums

variable {a : Float64Val} (ha : a.IsFin)
include ha

lemma sub_self_fin : M.sub_rn a a = float64Zero := by
  obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin ha
  rw [← f64_fin hx, zero_eq]; exact sub_ex M hx hx isFloat64_zero (sub_self x)
lemma sub_zero_fin : M.sub_rn a float64Zero = a := by
  obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin ha
  rw [← f64_fin hx, zero_eq]; exact sub_ex M hx isFloat64_zero hx (sub_zero x)
lemma add_zero_fin : M.add_rn a float64Zero = a := by
  obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin ha
  rw [← f64_fin hx, zero_eq]; exact add_ex M hx isFloat64_zero hx (add_zero x)
lemma zero_add_fin : M.add_rn float64Zero a = a := by
  obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin ha
  rw [← f64_fin hx, zero_eq]; exact add_ex M isFloat64_zero hx hx (zero_add x)

lemma sum_right : sumExact M a float64Zero = (a, float64Zero) := by
  unfold sumExact
  simp only [add_zero_fin M ha, sub_self_fin M ha, sub_zero_fin M ha, sz, add_rn_zero_zero]

lemma sum_left : sumExact M float64Zero a = (a, float64Zero) := by
  unfold sumExact
  simp only [zero_add_fin M ha, sub_zero_fin M ha, sub_self_fin M ha, sz, add_rn_zero_zero]

lemma sum_neg : sumExact M a a.neg = (float64Zero, float64Zero) := by
  obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin ha
  have hn := isFloat64_neg hx
  have en : (Float64Val.finite x hx).neg = f64 (-x) := by rw [f64_fin hn]; rfl
  rw [en, ← f64_fin hx]
  have s : M.add_rn (f64 x) (f64 (-x)) = float64Zero := by
    rw [zero_eq]; exact add_ex M hx hn isFloat64_zero (add_neg_cancel x)
  have bv : M.sub_rn float64Zero (f64 x) = f64 (-x) := by
    rw [zero_eq]; exact sub_ex M isFloat64_zero hx hn (zero_sub x)
  have av : M.sub_rn float64Zero (f64 (-x)) = f64 x := by
    rw [zero_eq]; exact sub_ex M isFloat64_zero hn hx (by ring)
  unfold sumExact
  simp only [s, bv, av, sub_self_fin M (f64_isFin hx), sub_self_fin M (f64_isFin hn), add_rn_zero_zero]

lemma ext_left : extendAdd M a float64Zero float64Zero float64Zero = (a, float64Zero) := by
  unfold extendAdd
  simp only [sum_right M ha, sum_right M isFin_float64Zero, add_rn_zero_zero]

lemma ext_right : extendAdd M float64Zero float64Zero a float64Zero = (a, float64Zero) := by
  unfold extendAdd
  simp only [sum_left M ha, sum_right M ha, sum_right M isFin_float64Zero, add_rn_zero_zero]

lemma minus_mul : M.mul_rn minusOne a = a.neg := by
  obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin ha
  have hn := isFloat64_neg hx
  have m1 : IsFloat64 (-1 : ℝ) := isFloat64_neg isFloat64_one
  have e1 : minusOne = f64 (-1) := by rw [f64_fin m1]; rfl
  have en : (Float64Val.finite x hx).neg = f64 (-x) := by rw [f64_fin hn]; rfl
  rw [e1, en, ← f64_fin hx]
  exact mul_ex M m1 hx hn (neg_one_mul x)

lemma diag_cancel (hO : OutsideFactsV5 M Lb) :
    diagAdd M Lb (a, float64Zero) a minusOne = (float64Zero, float64Zero) := by
  have rd : Lb.add_rd float64Zero float64Zero = float64Zero := by
    rw [hO.out1_card.2.1, OutsideFactsV2.addRD, neg0, au0, neg0]
  unfold diagAdd
  dsimp only
  rw [minus_mul M ha, sum_neg M ha]
  simp only [rd, sum_right M isFin_float64Zero]

end Sums

/-! ### A sum that absorbs a very small number -/

lemma rn_absorb (x t : ℝ) (k : ℤ) (hk : x = (k : ℝ) * (2 : ℝ) ^ (-53 : ℤ)) (hx : IsFloat64 x) (x1 : 1 ≤ x)
    (t0 : 0 ≤ t) (t1 : t ≤ (2 : ℝ) ^ (-60 : ℤ)) : M.rn (x + t) = x := by
  have n := M.rn_nearest (x + t) x hx.1
  rw [show x - (x + t) = -t by ring, abs_neg, abs_of_nonneg t0, abs_le] at n
  have small : (2 : ℝ) ^ (-60 : ℤ) ≤ 1 / 2 ^ 59 := by norm_num
  have low : x ≤ M.rn (x + t) + 2 ^ (-60 : ℤ) := by linarith [n.1]
  have high : M.rn (x + t) ≤ x + 2 * 2 ^ (-60 : ℤ) := by linarith [n.2]
  obtain ⟨m, e, hm, -, eq⟩ := M.rn_mem (x + t)
  by_cases c : -53 ≤ e
  · set z : ℤ := m * 2 ^ (e + 53).toNat with hz
    have ez : M.rn (x + t) = (z : ℝ) * 2 ^ (-53 : ℤ) := by
      rw [eq, hz]
      push_cast
      rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 2; omega
    have p : (0 : ℝ) < 2 ^ (-53 : ℤ) := by positivity
    have six : (2 : ℝ) ^ (-60 : ℤ) = 1 / 128 * 2 ^ (-53 : ℤ) := by norm_num
    rw [ez, hk, six] at low high
    rw [ez, hk]
    generalize (2 : ℝ) ^ (-53 : ℤ) = q at low high p ⊢
    have a : (k : ℝ) - 1 < z := by
      have : ((k : ℝ) - 1) * q < (z : ℝ) * q := by linarith
      exact lt_of_mul_lt_mul_right this p.le
    have b : (z : ℝ) < k + 1 := by
      have : (z : ℝ) * q < ((k : ℝ) + 1) * q := by linarith
      exact lt_of_mul_lt_mul_right this p.le
    have a' : k - 1 < z := by exact_mod_cast a
    have b' : z < k + 1 := by exact_mod_cast b
    have zk : z = k := by omega
    rw [zk]
  · exfalso
    have a : (m : ℝ) ≤ 2 ^ 53 - 1 := by exact_mod_cast le_trans (le_abs_self m) hm
    have b : (2 : ℝ) ^ e ≤ 2 ^ (-54 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have d : M.rn (x + t) ≤ (2 ^ 53 - 1) * 2 ^ (-54 : ℤ) := by
      rw [eq]
      exact mul_le_mul a b (by positivity) (by norm_num)
    have f : ((2 : ℝ) ^ 53 - 1) * 2 ^ (-54 : ℤ) ≤ 1 / 2 := by norm_num
    have half := d.trans f
    have s4 : (2 : ℝ) ^ (-60 : ℤ) ≤ 1 / 4 := by norm_num
    generalize (2 : ℝ) ^ (-60 : ℤ) = w at low s4
    linarith

lemma add_absorb (x t : ℝ) (k : ℤ) (hk : x = (k : ℝ) * (2 : ℝ) ^ (-53 : ℤ)) (hx : IsFloat64 x) (x1 : 1 ≤ x)
    (ht : IsFloat64 t) (t0 : 0 ≤ t) (t1 : t ≤ (2 : ℝ) ^ (-60 : ℤ)) : M.add_rn (f64 x) (f64 t) = f64 x := by
  rw [f64_fin hx, f64_fin ht, M.add_rn_eq]
  exact roundRNVal_eq_finite_of_rn_eq M hx (rn_absorb M x t k hk hx x1 t0 t1)

end Values

/-! ### The moduli plan -/

def mods : List ℕ :=
  [256, 255, 253, 251, 247, 241, 239, 233, 229, 227, 223, 217, 211, 199, 197, 193, 191, 181, 179, 173, 167, 163, 157,
    151, 149]

/-- `moduli_plan(180, real)`. -/
def P25 : ModuliPlan := ⟨180, false, mods.map fun p => (p, 0)⟩

lemma plan_eq : moduliPlan (2 * 90) false = some P25 := by
  have h : (chooseModuli 180 false == some (mods.map fun p => (p, 0))) = true := by decide +kernel
  change moduliPlan 180 false = some P25
  simp [moduliPlan, beq_iff_eq.mp h, P25]

lemma plan_ok : P25.Tests ∧ 4 ≤ P25.nDigits ∧ P25.nDigits ≤ 6 ∧ 0 < P25.product := by
  have hfst : (mods.map fun p => (p, 0)).map Prod.fst = mods := by simp [List.map_map, Function.comp_def]
  have hprod : P25.product = mods.prod := by
    unfold ModuliPlan.product P25; rw [hfst]
  have val : mods.prod = 256 * 255 * 253 * 251 * 247 * 241 * 239 * 233 * 229 * 227 * 223 * 217 * 211 *
      199 * 197 * 193 * 191 * 181 * 179 * 173 * 167 * 163 * 157 * 151 * 149 := by simp [mods]
  have hpb : 2 ^ 189 + 2 ^ 169 ≤ mods.prod ∧ 2 ^ 114 ≤ mods.prod ∧ mods.prod < 2 ^ 228 := by
    rw [val]; exact ⟨by norm_num, by norm_num, by norm_num⟩
  have hcop : mods.Pairwise Nat.Coprime := by
    have hd : ∀ (a : ℕ) (l : List ℕ), (l.all fun b => Nat.gcd a b == 1) = true → ∀ b ∈ l, Nat.Coprime a b :=
      fun _ _ h b hb => by simpa [Nat.Coprime] using (List.all_eq_true.mp h) b hb
    unfold mods
    iterate 25 (apply List.Pairwise.cons; · apply hd; decide +kernel)
    exact List.Pairwise.nil
  have hdig : 4 ≤ P25.nDigits ∧ P25.nDigits ≤ 6 := by
    have hlo : 114 < Nat.size mods.prod := by
      by_contra h; push Not at h; exact absurd (Nat.size_le.mp h) (not_lt.mpr hpb.2.1)
    have hhi : Nat.size mods.prod ≤ 228 := Nat.size_le.mpr hpb.2.2
    simp only [ModuliPlan.nDigits, hprod, ceilDiv]; omega
  refine ⟨⟨?_, fun x hx => ?_, by simp [ModuliPlan.nMod, P25, mods], ?_, ?_, le_trans hdig.2 (by norm_num)⟩,
    hdig.1, hdig.2, by rw [hprod]; exact lt_of_lt_of_le (by positivity) hpb.2.1⟩
  · unfold P25; rw [hfst]; exact hcop
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact of_decide_eq_true (List.all_eq_true.mp (by rfl : (mods.all fun p => decide (p ≤ 256)) = true) p hp)
  · rw [hprod]; exact hpb.1
  · simpa [P25, List.map_map, Function.comp_def] using (by norm_num [mods] : mods.sum < 2 ^ 15)

lemma nMod25 : P25.nMod = 25 := by simp [ModuliPlan.nMod, P25, mods]

/-- The residue bytes of the integer 0. -/
lemma emit_zero : ∀ m < 25, emitResidues P25 3 m (offsetWord 3 0) (offsetWord 3 0) = [0] := by decide +kernel

lemma launch_nil : ∀ m < 25, residueLaunch (P25.modulus m) none [] = 0 := by decide +kernel

/-- A sum of residue products in which every product is 0. -/
lemma residue_zero (m : ℕ) (hm : m < 25) (terms : List (ℤ × ℤ)) (h : ∀ t ∈ terms, t.1 * t.2 = 0) :
    residueSum (P25.modulus m) [terms] = 0 := by
  have s : (terms.map fun t => t.1 * t.2).sum = 0 := by
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    exact h t ht
  have e : residueLaunch (P25.modulus m) none terms = residueLaunch (P25.modulus m) none [] := by
    unfold residueLaunch
    rw [s]
    rfl
  change residueLaunch (P25.modulus m) none terms = 0
  rw [e]; exact launch_nil m hm

/-! ### A row of zeros through `to_integers` -/

/-- The row of one real entry with both words 0. -/
noncomputable def zrow : Row := ⟨false, 1, fun _ => float64Zero, some fun _ => float64Zero, none, 1⟩

/-- What `to_integers` gives for it, with 90 bits and the exponent 90. -/
noncomputable def zints : RowInts :=
  ⟨false, 1, 90, 90, float64Zero, float64Zero, float64Zero, float64Zero, fun _ => 0, fun _ t => offsetWord 3 0 t,
    fun _ => float64Zero, fun _ => float64Zero⟩

section Row

variable (M : ArithModel) (Lb : ArithLibsV5)

lemma near_zero (f : Float64Val) (hf : f.IsFin) :
    nearestInt128 M float64Zero f = ⟨0, 0, float64Zero, float64Zero⟩ := by
  have a : IsFloat64 ((2 : ℝ) ^ (-63 : ℤ)) := isFloat64_zpow (by norm_num) (by norm_num)
  have b : IsFloat64 ((2 : ℝ) ^ (63 : ℤ)) := isFloat64_zpow (by norm_num) (by norm_num)
  have q : M.mul_rn float64Zero f = float64Zero := mz M f hf
  have q2 : M.mul_rn float64Zero (f64 ((2 : ℝ) ^ (-63 : ℤ))) = float64Zero := mz M _ (f64_isFin a)
  have y0 : M.fma_rn float64Zero (f64 ((2 : ℝ) ^ (63 : ℤ))) float64Zero = float64Zero := fn0 M _ (f64_isFin b)
  have eq0 : fEq float64Zero float64Zero := by simp [fEq, float64Zero]
  have d : double2ll float64Zero = 0 := by
    change max (-(2 : ℤ) ^ 63) (min ((2 : ℤ) ^ 63 - 1) (rintZ 0)) = 0
    rw [rintZ0]; norm_num
  have u0 : u128 (0 * 2 ^ 63 + 0) = 0 := by simp [u128]
  unfold nearestInt128
  simp only [q, rint0, sz, eq0, not_true_eq_false, and_false, if_false, q2, neg0, y0, d, val_float64Zero, rintZ0, u0]

variable (hO : OutsideFactsV5 M Lb)
include hO

lemma sqrt0 : Lb.sqrt_ru float64Zero = float64Zero := by
  rw [hO.out1_card.1]
  change (if (0 : ℝ) ≤ 0 then roundRUVal M.ru M.ru_mem (Real.sqrt 0) else _) = _
  rw [if_pos le_rfl, Real.sqrt_zero]; exact roundRUVal_eq_self M isFloat64_zero

omit hO in
lemma warp0 (s : ℕ → Float64Val) (h : ∀ k, s k = float64Zero) : warpSumRU M s = fun _ => float64Zero := by
  have step : ∀ st (t : ℕ → Float64Val), (∀ k, t k = float64Zero) → ∀ k, warpStep M st t k = float64Zero := by
    intro st t ht k
    unfold warpStep
    rw [ht, ht, au0]
  funext k
  unfold warpSumRU
  exact step 1 _ (step 2 _ (step 4 _ (step 8 _ (step 16 _ h)))) k

lemma zrow_int (q conj : Bool) : toIntegers M Lb zrow 90 (some 90) q conj = zints := by
  have p90 : (pow2i 90).IsFin := pow2i_fin _ (by norm_num) (by norm_num)
  have pm90 : (pow2i (-90)).IsFin := pow2i_fin _ (by norm_num) (by norm_num)
  have nv : zrow.nVals = 1 := rfl
  have norm : rowNorm M Lb zrow = float64Zero := by
    have each : ∀ lane, rowSquareSum M zrow lane 32 = float64Zero := by
      intro lane
      unfold rowSquareSum
      refine foldl_fix _ _ _ fun a _ => ?_
      have s : rowSize M zrow a = float64Zero := by
        change M.add_ru float64Zero.abs float64Zero.abs = float64Zero
        rw [abs0, au0]
      rw [s, fu0 M _ isFin_float64Zero]
    unfold rowNorm
    rw [if_pos (by rw [nv]; norm_num), warp0 M _ each]
    exact sqrt0 M Lb hO
  have shift : ∀ a, zrow.ex 90 a = 90 := fun a => by simp [Row.ex, Row.shift, zrow]
  have hi : ∀ a, rowNearHi M zrow 90 a = ⟨0, 0, float64Zero, float64Zero⟩ := by
    intro a
    unfold rowNearHi
    rw [shift]
    exact near_zero M _ p90
  have lo : ∀ a, rowNearLo M zrow 90 a = ⟨0, 0, float64Zero, float64Zero⟩ := by
    intro a
    change nearestInt128 M float64Zero (pow2i (zrow.ex 90 a)) = _
    rw [shift]
    exact near_zero M _ p90
  have rest : ∀ a, rowRestEntry M zrow 90 a = float64Zero := by
    intro a
    unfold rowRestEntry
    rw [hi, lo]
    dsimp only
    rw [abs0, au0]
  have part : ∀ blk, rowPartial M zrow 90 blk = float64Zero := by
    intro blk
    unfold rowPartial
    rw [warp0 M]
    intro lane
    refine foldl_fix _ _ _ fun a _ => ?_
    rw [rest, fu0 M _ isFin_float64Zero]
  have rho : rowRho M Lb zrow 90 float64Zero = float64Zero := by
    have S : (List.range (ceilDiv (padded128 zrow.inner) 512)).foldl
        (fun acc k => M.add_ru acc (rowPartial M zrow 90 k)) float64Zero = float64Zero :=
      foldl_fix _ _ _ fun k _ => by rw [part, au0]
    unfold rowRho
    dsimp only
    rw [S, if_neg (by rintro (h | h) <;> exact nlt0 h)]
  have word : ∀ a, rowWordV M zrow 90 conj a = 0 := by
    intro a
    unfold rowWordV
    split_ifs with h1 h2
    · exact absurd h2.1 (by simp [zrow])
    · rw [hi, lo]; simp [u128]
    · rfl
  have s : rowExpOf M 90 float64Zero (some 90) = 90 := rfl
  have w : nWords 90 = 3 := rfl
  have hex : ∀ a, zrow.ex 90 a = 90 := shift
  have m1 : M.mul_ru float64Zero (pow2i 90) = float64Zero := mu0 M _ p90
  have m2 : M.mul_ru float64Zero (pow2i (-90)) = float64Zero := mu0 M _ pm90
  have m3 : M.mul_rn float64Zero (pow2i (-90)) = float64Zero := mz M _ pm90
  have m4 : M.mul_rn float64Zero float64OneAddPow2Neg50 = float64Zero := mz M _ trivial
  unfold toIntegers
  simp only [norm, s, rho, m1, m2, au0, add_rn_zero_zero, m4, ite_self]
  unfold zints
  simp only [RowInts.mk.injEq]
  refine ⟨rfl, rfl, trivial, trivial, trivial, trivial, trivial, trivial, ?_, ?_, ?_, ?_⟩
  · funext a; rw [hi, lo]; rfl
  · funext a t; rw [word, w]
  · funext a
    rw [hi, hex]
    dsimp only
    rw [m3]
    exact ite_self _
  · funext a
    change (if q = true then M.mul_rn (rowNearLo M zrow 90 a).y (pow2i (-zrow.ex 90 a)) else float64Zero) = float64Zero
    rw [lo, hex]
    dsimp only
    rw [m3]
    exact ite_self _

end Row

/-! ### A product of zero rows, and the way back -/

section Back2

variable (M : ArithModel) (Lb : ArithLibsV5) (hO : OutsideFactsV5 M Lb)

lemma push0 : JoinSec5B.pushTriple M float64Zero float64Zero float64Zero float64Zero
    = (float64Zero, float64Zero, float64Zero) := by
  unfold JoinSec5B.pushTriple
  simp only [sum_right M isFin_float64Zero, add_rn_zero_zero]

lemma mz38 (l : ℕ) (hl : l ≤ 5) : M.mul_rn float64Zero (pow2i (38 * (l : ℤ))) = float64Zero := by
  refine mz M _ ?_
  interval_cases l <;> exact pow2i_fin _ (by norm_num) (by norm_num)

include hO

lemma quot_fin (y : ℕ) : (P25.quot Lb y).IsFin := by
  unfold ModuliPlan.quot
  split_ifs with h
  swap
  · trivial
  refine f64_isFin ?_
  have pos : 0 < P25.product := plan_ok.2.2.2
  have d6 := plan_ok.2.2.1
  rw [hO.out5_processor.2.1 _ _ (by exact_mod_cast pos.ne')]
  set x : ℝ := (((2 : ℤ) ^ (38 * (P25.nDigits - 1 - y)) : ℤ) : ℝ) / (((P25.product : ℕ) : ℤ) : ℝ) with hx
  have x0 : 0 ≤ x := by rw [hx]; positivity
  have x1 : x ≤ (2 : ℝ) ^ (190 : ℤ) := by
    rw [hx]
    have p1 : (1 : ℝ) ≤ (((P25.product : ℕ) : ℤ) : ℝ) := by
      rw [Int.cast_natCast]; exact_mod_cast pos
    refine (div_le_self (by positivity) p1).trans ?_
    rw [show (190 : ℤ) = ((190 : ℕ) : ℤ) from rfl, zpow_natCast]
    push_cast
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have u : IsFloat64 ((2 : ℝ) ^ (190 : ℤ)) := isFloat64_zpow (by norm_num) (by norm_num)
  have a : M.rn x ≤ 2 ^ (190 : ℤ) := rn_le_of_le M u.1 x1
  have b : 0 ≤ M.rn x := rn_nonneg M x0
  obtain ⟨m, e, hm, he, eq⟩ := M.rn_mem x
  refine ⟨⟨m, e, hm, he, eq⟩, ?_⟩
  rw [abs_of_nonneg b]
  exact a.trans ((le_abs_self _).trans u.2)

attribute [local irreducible] pow2i in
lemma crt_zero (bound sc1 sc2 : Float64Val) (hb : bound.IsFin) (hb0 : 0 ≤ bound.val) (h1 : sc1.IsFin)
    (h2 : sc2.IsFin) :
    let o := crtFinish M Lb P25 (fun _ => float64Zero) bound sc1 sc2 float64Zero float64Zero
    o.outHi = float64Zero ∧ o.outLo = float64Zero ∧ ¬ o.fail := by
  have d6 := plan_ok.2.2.1
  have prod : ∀ l, (P25.prodDigit l).IsFin := fun l => by
    refine f64_isFin (isFloat64_natCast ?_)
    have : digit38 P25.product l < 2 ^ 38 := Nat.mod_lt _ (by norm_num)
    omega
  have below : (if 2 < P25.nDigits then M.mul_rn float64Zero (P25.quot Lb 2) else float64Zero) = float64Zero := by
    split_ifs
    exacts [mz M _ (quot_fin M Lb hO 2), rfl]
  have q : rintF (M.fma_rn float64Zero (P25.quot Lb 0) (M.fma_rn float64Zero (P25.quot Lb 1) float64Zero))
      = float64Zero := by
    rw [fn0 M _ (quot_fin M Lb hO 1), fn0 M _ (quot_fin M Lb hO 0), rint0]
  have a0 : ∀ l, M.fma_rn float64Zero.neg (P25.prodDigit l) float64Zero = float64Zero := fun l => by
    rw [neg0, fn0 M _ (prod l)]
  have sc : M.mul_rn (M.mul_rn float64Zero sc1) sc2 = float64Zero := by rw [mz M _ h1, mz M _ h2]
  have f1 : fLt float64Zero.abs (f64 32768) := by
    rw [abs0, f64_fin (show IsFloat64 (32768 : ℝ) by exact_mod_cast isFloat64_natCast (n := 32768) (by norm_num))]
    change (0 : ℝ) < 32768
    norm_num
  have f2 : fLe float64Zero.abs bound := by
    rw [abs0]
    obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin hb
    exact hb0
  unfold crtFinish
  dsimp only
  rw [below, q]
  simp only [a0]
  have le5 : P25.nDigits - 1 ≤ 5 := Nat.sub_le_sub_right d6 1
  generalize P25.nDigits - 1 = n at le5 ⊢
  rw [foldl_fix _ (fun _ : ℕ => float64Zero) (List.range n) ?carries]
  case carries =>
    intro l _
    have c : rintF (M.mul_rn float64Zero (f64 ((2 : ℝ) ^ (-38 : ℤ)))) = float64Zero := by
      rw [mz M _ (f64_isFin (isFloat64_zpow (by norm_num) (by norm_num))), rint0]
    have f : M.fma_rn float64Zero (f64 ((2 : ℝ) ^ (38 : ℤ))) float64Zero = float64Zero :=
      fn0 M _ (f64_isFin (isFloat64_zpow (by norm_num) (by norm_num)))
    have up : Function.update (fun _ : ℕ => float64Zero) l float64Zero = fun _ => float64Zero :=
      Function.update_eq_self l (fun _ : ℕ => float64Zero)
    have up' : Function.update (fun _ : ℕ => float64Zero) (l + 1) float64Zero = fun _ => float64Zero :=
      Function.update_eq_self (l + 1) (fun _ : ℕ => float64Zero)
    simp only [c, neg0, f, up, add_rn_zero_zero, up']
  simp only [mz38 M n le5]
  rw [foldl_fix _ ((float64Zero, float64Zero, float64Zero) : Float64Val × Float64Val × Float64Val)
    (List.range n).reverse ?hmr]
  case hmr =>
    intro l hl
    rw [List.mem_reverse, List.mem_range] at hl
    rw [mz38 M l (by omega)]
    exact push0 M
  simp only [sc, push0, sum_right M isFin_float64Zero]
  refine ⟨trivial, trivial, ?_⟩
  rintro (h | h)
  exacts [h f1, h f2]

omit hO in
lemma acc_zero (res : ℕ → ℕ → ℕ) (h : ∀ m < 25, res m 0 = 0) (im : Bool) :
    accumulateDigits M P25 res im = fun _ => float64Zero := by
  funext l
  unfold accumulateDigits
  rw [nMod25]
  refine foldl_fix _ _ _ fun m hm => ?_
  rw [List.mem_range] at hm
  have c : channelFactor P25 res m im = 0 := by
    exact h m hm
  have u : u32ToDouble M 0 = float64Zero := by
    have f : IsFloat64 ((2 : ℝ) ^ (52 : ℕ)) := by
      simpa using isFloat64_zpow (e := 52) (by norm_num) (by norm_num)
    unfold u32ToDouble
    rw [Nat.cast_zero, add_zero]
    exact sub_self_fin M (f64_isFin f)
  have d : (P25.crtDigit m im l).IsFin := by
    refine f64_isFin (isFloat64_natCast ?_)
    have : digit38 (P25.crtWeight m im) l < 2 ^ 38 := Nat.mod_lt _ (by norm_num)
    omega
  rw [c, u, fn0 M _ d]

lemma product_zero (neg : List ℕ) (p : ℕ) (C : PairEntry) (c : ℕ) (hC : C c = (float64Zero, float64Zero)) :
    let o := productOfIntegers M Lb P25 zints zints (zints.residues P25)
      (negateColumns neg p zints.inner (zints.residues P25)) minusOne C c
    o.outHi = float64Zero ∧ o.outLo = float64Zero ∧ ¬ o.fail := by
  have res : ∀ m < 25, ∀ k, zints.residues P25 m k = [0] := fun m hm _ => emit_zero m hm
  have g : ∀ t : ℕ, ([0] : List ℤ).getD t 0 = 0 := fun t => by cases t <;> simp
  have tile : ∀ y : ResidueRow, ∀ m < 25,
      modularTile P25 (padded128 zints.inner) (zints.residues P25) y m 0 = 0 := by
    intro y m hm
    have one : ceilDiv (padded128 zints.inner) launchStep = 1 := by decide
    unfold modularTile modularLaunches
    rw [one, List.range_one, List.map_cons, List.map_nil]
    refine residue_zero m hm _ fun t ht => ?_
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 ht
    dsimp only
    rw [res m hm, g, zero_mul]
  have pm90 : (pow2i (-90)).IsFin := pow2i_fin _ (by norm_num) (by norm_num)
  have bound : M.mul_ru (M.mul_ru zints.intNorm zints.intNorm) (f64 (1 + (2 : ℝ) ^ (-40 : ℤ))) = float64Zero := by
    have f : IsFloat64 (1 + (2 : ℝ) ^ (-40 : ℤ)) :=
      fl (2 ^ 40 + 1) (-40) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    change M.mul_ru (M.mul_ru float64Zero float64Zero) _ = _
    rw [mu0 M _ isFin_float64Zero, mu0 M _ (f64_isFin f)]
  have sc1 : (M.mul_rn minusOne (pow2i (-90))).IsFin := by
    rw [minus_mul M pm90, isFin_neg_iff]; exact pm90
  unfold productOfIntegers
  rw [acc_zero M _ (tile _), hC, bound]
  exact crt_zero M Lb hO _ _ _ isFin_float64Zero (le_of_eq rfl) sc1 pm90

end Back2

/-! ### Sums of zero words -/

section Zeros

variable (M : ArithModel)

/-- The words that are all 0. -/
noncomputable def zw : Words := fun _ _ _ => float64Zero

lemma absE (lower : Option ℤ) (ncol i j : ℕ) : absEntry M false zw none lower ncol i j = float64Zero := by
  unfold absEntry
  by_cases h : absStored lower ncol i j
  · rw [if_pos h]; exact abs0
  · rw [if_neg h]

lemma sumsRow0 (ncol : ℕ) (lower : Option ℤ) (i : ℕ) :
    absSumsRow M false zw none ncol none lower float64Zero i = float64Zero := by
  unfold absSumsRow
  refine foldl_fix _ _ _ fun bx _ => ?_
  have p : absPartRow M false zw none ncol none lower bx i = float64Zero := by
    unfold absPartRow
    split_ifs
    · rfl
    refine foldl_fix _ _ _ fun w _ => ?_
    rw [warp0 M]
    · exact au0 M
    intro lane
    dsimp only
    rw [absE]
    refine mu0 M _ ?_
    split_ifs <;> trivial
  rw [p, au0]

lemma sumsCol0 (nrow ncol : ℕ) (lower : Option ℤ) (j : ℕ) :
    absSumsCol M false zw none nrow ncol none lower float64Zero j = float64Zero := by
  unfold absSumsCol
  refine foldl_fix _ _ _ fun b _ => ?_
  have p : absPartCol M false zw none nrow ncol none lower b j = float64Zero := by
    unfold absPartCol
    split_ifs
    · rfl
    refine foldl_fix _ _ _ fun t _ => ?_
    dsimp only
    rw [absE, fu0 M _ (show (weightOr1 none (b * 64 + t)).IsFin from trivial)]
    exact ite_self _
  rw [p, au0]

lemma row0 (rows : List ℕ) (c0 c1 : ℕ) (lower : Option ℤ) :
    addRowSums M false zw rows c0 c1 lower zeroVec = zeroVec := by
  funext x
  unfold addRowSums
  cases placeOf rows x with
  | none => rfl
  | some t => exact sumsRow0 M _ _ _

lemma col0 (rows : List ℕ) (c0 c1 : ℕ) (lower : Option ℤ) :
    addColSums M false zw rows c0 c1 lower zeroVec = zeroVec := by
  funext x
  unfold addColSums
  split_ifs
  · exact sumsCol0 M _ _ _ _
  · rfl

lemma first0 (block step lo hi : ℕ) : sumsFirst M false zw block step lo hi zeroVec = zeroVec := by
  unfold sumsFirst
  refine foldl_fix _ _ _ fun b _ => ?_
  have sq : addSquare M false zw b.1 b.2 zeroVec = zeroVec := by
    unfold addSquare
    rw [row0, col0]
  rw [sq]
  unfold addPanelSame
  refine foldl_fix _ _ _ fun part _ => ?_
  rw [row0, col0]

lemma rows0 (block step lo hi : ℕ) (rows : List ℕ) :
    sumsRows M false zw block step lo hi rows (zeroVec, zeroVec) = (zeroVec, zeroVec) := by
  unfold sumsRows
  refine foldl_fix _ _ _ fun b _ => ?_
  unfold addPanel
  refine foldl_fix _ _ _ fun part _ => ?_
  simp only [row0, col0]

lemma at0 (rows : List ℕ) : PackedInput.addAtRows M rows zeroVec zeroVec = zeroVec := by
  funext x
  unfold PackedInput.addAtRows
  split_ifs
  · exact add_rn_zero_zero M
  · rfl

end Zeros

/-! ### The input -/

/-- The integers of the first part: `2^92` at `(0, 0)` and `2^92 + 2^62` at `(1, 1)`. -/
def Nw (r s c : ℕ) : ℤ := if c = 0 ∧ r = s then (if r = 0 then 2 ^ 92 else 2 ^ 92 + 2 ^ 62) else 0

/-- Two rows, exponents 0, losses 0 and 1. The model does not tie `diag` and `rowmax` to the integers. -/
noncomputable def Sform : StoredForm :=
  ⟨2, id, Nw, fun _ => 0, fun r => if r = 0 then float64Zero else float64One, fun _ => float64Zero,
    fun _ => float64Zero⟩

/-- One row on the pivot: integer 0, exponent `-600`, loss `2^400`. -/
noncomputable def Tform : StoredForm :=
  ⟨1, id, fun _ _ _ => 0, fun _ => -600, fun _ => f64 ((2 : ℝ) ^ (400 : ℤ)), fun _ => float64Zero,
    fun _ => float64Zero⟩

noncomputable def forms (extra : Bool) : List StoredForm := if extra then [Sform, Tform] else [Sform]

noncomputable def Z : PairMat := ⟨zw, zw⟩

/-- One pivot, one further row, one card, 90 bits, `delta = 1`, blocks and chunks of 256 columns. -/
noncomputable def input (extra : Bool) : PackedInput :=
  ⟨false, 2, 1, forms extra, id, 1, 90, float64One, 256, 256, 256, 256, 0, 0, fun _ => False, P25, Z, fun _ => 0,
    fun _ => float64Zero⟩

lemma mem_forms {extra : Bool} {S : StoredForm} (h : S ∈ forms extra) : S = Sform ∨ S = Tform := by
  cases extra <;> simp [forms] at h <;> tauto

lemma f400 : IsFloat64 ((2 : ℝ) ^ (400 : ℤ)) := isFloat64_zpow (by norm_num) (by norm_num)
lemma f900 : IsFloat64 ((2 : ℝ) ^ (-900 : ℤ)) := isFloat64_zpow (by norm_num) (by norm_num)
lemma f30 : IsFloat64 (1 + (2 : ℝ) ^ (-30 : ℤ)) :=
  fl (2 ^ 30 + 1) (-30) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ### Exponents and `pending` -/

section Expo

variable (M : ArithModel) (extra : Bool)

lemma exp0 : exactPow2 0 = f64 1 := by
  unfold exactPow2
  rw [if_neg (by norm_num), if_pos (by norm_num), zpow_zero]

lemma top0 (i : ℕ) : (input extra).top M i = 0 := by
  have z : (forms extra).foldl (fun t S => match (List.range S.m).find? fun r => S.place r = i with
      | none => t
      | some r => max t (if fLt float64Zero (S.rowmax r) then
          S.expo r + (pow2Exponent (M.mul_rn (S.rowmax r) (f64 (1 + (2 : ℝ) ^ (-9 : ℤ)))) + 1) / 2
        else -10 ^ 6)) (-10 ^ 6 : ℤ) = -10 ^ 6 := by
    refine foldl_fix _ _ _ fun S hS => ?_
    have rm : ∀ r, S.rowmax r = float64Zero := fun r => by rcases mem_forms hS with rfl | rfl <;> rfl
    split
    · rfl
    · rw [rm, if_neg (nlt0), max_self]
  unfold PackedInput.top
  have f : (input extra).forms = forms extra := rfl
  simp only [f]
  refine if_neg (not_lt.2 (le_of_eq ?_))
  exact z

lemma diag0 : (input extra).diagSum M 0 = float64Zero := by
  unfold PackedInput.diagSum
  refine foldl_fix _ _ _ fun S hS => ?_
  rcases mem_forms hS with rfl | rfl
  · have f : (List.range Sform.m).find? (fun r => Sform.place r = 0) = some 0 := rfl
    simp only [f, top0]
    change M.add_rn float64Zero (M.mul_rn (M.sub_rn float64Zero float64Zero) (exactPow2 0)) = float64Zero
    rw [sz, exp0, mz M _ (f64_isFin isFloat64_one), add_rn_zero_zero]
  · have f : (List.range Tform.m).find? (fun r => Tform.place r = 0) = some 0 := rfl
    simp only [f, top0]
    have x : exactPow2 (2 * (Tform.expo 0 - 0)) = float64Zero := by
      change exactPow2 (-1200) = _
      unfold exactPow2
      rw [if_neg (by norm_num), if_neg (by norm_num)]
    have s : (M.sub_rn float64Zero (f64 ((2 : ℝ) ^ (400 : ℤ)))).IsFin := by
      rw [zero_eq, sub_ex M isFloat64_zero f400 (isFloat64_neg f400) (zero_sub _)]
      exact f64_isFin (isFloat64_neg f400)
    change M.add_rn float64Zero (M.mul_rn (M.sub_rn float64Zero (f64 ((2 : ℝ) ^ (400 : ℤ))))
      (exactPow2 (2 * (Tform.expo 0 - 0)))) = float64Zero
    rw [x, zm M _ s, add_rn_zero_zero]

lemma pe0 : pow2Exponent float64Zero = 0 := by
  change (if (2 : ℝ) ^ (-150 : ℤ) < 0 then _ else (0 : ℤ)) = 0
  rw [if_neg (not_lt.2 (by positivity))]

lemma e1_0 : (input extra).e1 M = fun _ => 0 := by
  funext i
  unfold PackedInput.e1
  split_ifs with h h'
  · exact h'.elim
  · have i0 : i = 0 := by change i < 1 at h; omega
    subst i0
    have s : M.sqrt_rn float64Zero = float64Zero := by
      rw [M.sqrt_rn_eq]
      change (if (0 : ℝ) ≤ 0 then roundRNVal M.rn M.rn_mem (Real.sqrt 0) else _) = _
      rw [if_pos le_rfl, Real.sqrt_zero]; exact roundRNVal_eq_self M isFloat64_zero
    have f : IsFloat64 (1 + (2 : ℝ) ^ (-9 : ℤ)) :=
      fl (2 ^ 9 + 1) (-9) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    dsimp only
    rw [top0, diag0, abs0, s, mz M _ (f64_isFin f), pe0]
    rfl
  · exact top0 M extra i

lemma e2_0 (i : ℕ) : (input extra).e2 i = 0 := by
  unfold PackedInput.e2
  split_ifs
  · rfl
  · change max (pow2Exponent float64Zero + 0) 0 = 0
    rw [pe0]; rfl

lemma e_0 : (input extra).e M = fun _ => 0 := by
  funext i
  unfold PackedInput.e
  rw [e1_0, e2_0]; rfl

lemma pend (i : ℕ) (hi : i < 2) : pendingSurplus M (forms extra) (fun _ => 0) i
    = f64 (if i = 0 then (2 : ℝ) ^ (-900 : ℤ) else 1 + (2 : ℝ) ^ (-30 : ℤ)) := by
  set f : Float64Val → StoredForm → Float64Val := fun p S =>
    match (List.range S.m).find? fun r => S.place r = i with
    | none => p
    | some r => M.add_rn p (M.mul_rn (S.sur r) (exactPow2 (2 * (S.expo r - (fun _ : ℕ => (0 : ℤ)) i)))) with hf
  have first : f float64Zero Sform = f64 (if i = 0 then 0 else 1) := by
    have g : (List.range Sform.m).find? (fun r => Sform.place r = i) = some i := by
      interval_cases i <;> rfl
    have x : exactPow2 (2 * (Sform.expo i - 0)) = f64 1 := exp0
    simp only [hf, g]
    rw [x]
    interval_cases i
    · change M.add_rn float64Zero (M.mul_rn float64Zero (f64 1)) = f64 0
      rw [mz M _ (f64_isFin isFloat64_one), add_rn_zero_zero, zero_eq]
    · change M.add_rn float64Zero (M.mul_rn float64One (f64 1)) = f64 1
      rw [one_eq, mul_ex M isFloat64_one isFloat64_one isFloat64_one (one_mul _),
        zero_add_fin M (f64_isFin isFloat64_one)]
  have second : ∀ q : Float64Val, q.IsFin → f q Tform = q := by
    intro q hq
    simp only [hf]
    split
    · rfl
    · rename_i r _
      have x : exactPow2 (2 * (Tform.expo r - 0)) = float64Zero := by
        change exactPow2 (-1200) = _
        unfold exactPow2
        rw [if_neg (by norm_num), if_neg (by norm_num)]
      have t : (Tform.sur r).IsFin := f64_isFin f400
      rw [x, zm M _ t, add_zero_fin M hq]
  have val : (forms extra).foldl f float64Zero = f64 (if i = 0 then 0 else 1) := by
    cases extra
    · exact first
    · change f (f float64Zero Sform) Tform = _
      rw [first]
      refine second _ ?_
      split_ifs
      exacts [f64_isFin isFloat64_zero, f64_isFin isFloat64_one]
  unfold pendingSurplus
  dsimp only
  change M.add_rn (M.mul_rn ((forms extra).foldl f float64Zero) sumFactor) (f64 ((2 : ℝ) ^ (-900 : ℤ))) = _
  rw [val]
  unfold sumFactor
  split_ifs
  · rw [← zero_eq, mz M _ (f64_isFin f30), zero_add_fin M (f64_isFin f900)]
  · rw [mul_ex M isFloat64_one f30 f30 (one_mul _)]
    refine add_absorb M _ _ (2 ^ 53 + 2 ^ 23) (by norm_num) f30 ?_ f900 (by positivity) ?_
    · exact le_add_of_nonneg_right (by positivity)
    · exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

end Expo

/-! ### The assembled matrix -/

/-- The diagonal of the first part. -/
noncomputable def dv (i j c : ℕ) : ℝ :=
  if i = j ∧ c = 0 ∧ i < 2 then (if i = 0 then 1 else 1 + (2 : ℝ) ^ (-30 : ℤ)) else 0

lemma dv_float (i j c : ℕ) : IsFloat64 (dv i j c) := by
  unfold dv
  split_ifs
  exacts [isFloat64_one, f30, isFloat64_zero]

lemma dv_range (i j c : ℕ) : 0 ≤ dv i j c ∧ dv i j c ≤ 2 := by
  have a : (2 : ℝ) ^ (-30 : ℤ) ≤ 1 := by
    simpa using zpow_le_zpow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (show (-30 : ℤ) ≤ 0 by norm_num)
  have b : (0 : ℝ) ≤ 2 ^ (-30 : ℤ) := by positivity
  unfold dv
  split_ifs <;> constructor <;> linarith

/-- A number that the program holds, between 0 and 2. -/
def Small (v : Float64Val) : Prop := ∃ x : ℝ, IsFloat64 x ∧ 0 ≤ x ∧ x ≤ 2 ∧ v = f64 x

lemma small0 : Small float64Zero := ⟨0, isFloat64_zero, le_rfl, by norm_num, zero_eq⟩

section Asm

variable (M : ArithModel)

lemma wp0 : wordsToPair M 0 = (float64Zero, float64Zero) := by
  unfold wordsToPair
  have a : ((0 : ℤ) / 2 ^ 32 / 2 ^ 11) = 0 := by norm_num
  have b : ((0 : ℤ) / 2 ^ 32 % 2 ^ 11) * 2 ^ 32 + 0 % 2 ^ 32 = 0 := by norm_num
  have p : (pow2i 43).IsFin := pow2i_fin _ (by norm_num) (by norm_num)
  dsimp only
  rw [a, b, Int.cast_zero, ← zero_eq, mz M _ p]
  exact sum_right M isFin_float64Zero

lemma wp (N H : ℤ) (x : ℝ) (a : N / 2 ^ 32 / 2 ^ 11 = H) (b : (N / 2 ^ 32 % 2 ^ 11) * 2 ^ 32 + N % 2 ^ 32 = 0)
    (hH : |H| ≤ 2 ^ 53 - 1) (hx : IsFloat64 x) (e : (H : ℝ) * 2 ^ (43 : ℤ) = x) :
    wordsToPair M N = (f64 x, float64Zero) := by
  unfold wordsToPair
  have p : IsFloat64 ((2 : ℝ) ^ (43 : ℤ)) := isFloat64_zpow (by norm_num) (by norm_num)
  dsimp only
  rw [a, b, Int.cast_zero, ← zero_eq, pow2i_f64 43 (by norm_num) (by norm_num), mul_ex M (isFloat64_int hH) p hx e]
  exact sum_right M (f64_isFin hx)

lemma pairS (i j c : ℕ) (hi : i < 2) (hj : j ≤ i) :
    Sform.pair M (fun _ => 0) i j c = (f64 (dv i j c), float64Zero) := by
  have pm : (pow2i (-92)).IsFin := pow2i_fin _ (by norm_num) (by norm_num)
  have E : Sform.exponent (fun _ => 0) i j = -92 := by
    change (0 - 0) - 92 + (0 - 0) = (-92 : ℤ)
    norm_num
  have f : IsFloat64 ((2 : ℝ) ^ (-92 : ℤ)) := isFloat64_zpow (by norm_num) (by norm_num)
  unfold StoredForm.pair
  dsimp only
  rw [E, if_neg (by norm_num)]
  change (M.mul_rn (wordsToPair M (Nw i j c)).1 (pow2i (-92)), M.mul_rn (wordsToPair M (Nw i j c)).2 (pow2i (-92)))
    = _
  by_cases d : c = 0 ∧ i = j
  swap
  · have n : Nw i j c = 0 := if_neg d
    have z : dv i j c = 0 := if_neg (fun h => d ⟨h.2.1, h.1⟩)
    rw [n, z, wp0, ← zero_eq]
    dsimp only
    rw [mz M _ pm]
  obtain ⟨rfl, rfl⟩ := d
  have big : ∀ (N H : ℤ) (x y : ℝ), N / 2 ^ 32 / 2 ^ 11 = H →
      (N / 2 ^ 32 % 2 ^ 11) * 2 ^ 32 + N % 2 ^ 32 = 0 → |H| ≤ 2 ^ 53 - 1 → IsFloat64 x →
      (H : ℝ) * 2 ^ (43 : ℤ) = x → IsFloat64 y → x * 2 ^ (-92 : ℤ) = y →
      (M.mul_rn (wordsToPair M N).1 (pow2i (-92)), M.mul_rn (wordsToPair M N).2 (pow2i (-92)))
        = (f64 y, float64Zero) := by
    intro N H x y a b hH hx e hy ey
    rw [wp M N H x a b hH hx e]
    dsimp only
    rw [mz M _ pm, pow2i_f64 (-92) (by norm_num) (by norm_num), mul_ex M hx f hy ey]
  interval_cases i
  · have n : Nw 0 0 0 = 2 ^ 92 := by simp [Nw]
    have z : dv 0 0 0 = 1 := by simp [dv]
    rw [n, z]
    exact big _ (2 ^ 49) ((2 : ℝ) ^ (92 : ℤ)) 1 (by norm_num) (by norm_num) (by norm_num)
      (isFloat64_zpow (by norm_num) (by norm_num)) (by norm_num) isFloat64_one (by norm_num)
  · have n : Nw 1 1 0 = 2 ^ 92 + 2 ^ 62 := by simp [Nw]
    have z : dv 1 1 0 = 1 + (2 : ℝ) ^ (-30 : ℤ) := by simp [dv]
    rw [n, z]
    exact big _ (2 ^ 49 + 2 ^ 19) ((2 : ℝ) ^ (92 : ℤ) + 2 ^ (62 : ℤ)) _ (by norm_num) (by norm_num) (by norm_num)
      (fl (2 ^ 30 + 1) 62 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) f30 (by norm_num)

lemma pairT (c : ℕ) : Tform.pair M (fun _ => 0) 0 0 c = (float64Zero, float64Zero) := by
  have E : Tform.exponent (fun _ => 0) 0 0 = -1292 := by
    change (-600 - 0) - 92 + (-600 - 0) = (-1292 : ℤ)
    norm_num
  have p : (pow2i 0).IsFin := pow2i_fin _ (by norm_num) (by norm_num)
  unfold StoredForm.pair
  dsimp only
  rw [E, if_pos (by norm_num)]
  change (M.mul_rn (wordsToPair M 0).1 (pow2i 0), M.mul_rn (wordsToPair M 0).2 (pow2i 0)) = _
  rw [wp0]
  dsimp only
  rw [mz M _ p]

lemma termsS (i j : ℕ) : FrontPart.terms M (.form Sform) (fun _ => 0) i j
    = if i < 2 ∧ j ≤ i then [fun c => (f64 (dv i j c), float64Zero)] else [] := by
  have l : (((List.range Sform.m).flatMap fun r => (List.range (r + 1)).map fun s => (r, s)).filter
      fun rs => Sform.place rs.1 = i ∧ Sform.place rs.2 = j) = if i < 2 ∧ j ≤ i then [(i, j)] else [] := by
    have e : ((List.range Sform.m).flatMap fun r => (List.range (r + 1)).map fun s => (r, s))
        = [(0, 0), (1, 0), (1, 1)] := rfl
    rw [e]
    change [(0, 0), (1, 0), (1, 1)].filter (fun rs : ℕ × ℕ => decide (rs.1 = i ∧ rs.2 = j)) = _
    rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp
  unfold FrontPart.terms
  dsimp only
  rw [l]
  split_ifs with h
  · simp only [List.map_cons, List.map_nil]
    congr 1
    funext c
    exact pairS M i j c h.1 h.2
  · rfl

lemma termsT (i j : ℕ) : FrontPart.terms M (.form Tform) (fun _ => 0) i j
    = if i = 0 ∧ j = 0 then [fun _ => (float64Zero, float64Zero)] else [] := by
  have l : (((List.range Tform.m).flatMap fun r => (List.range (r + 1)).map fun s => (r, s)).filter
      fun rs => Tform.place rs.1 = i ∧ Tform.place rs.2 = j) = if i = 0 ∧ j = 0 then [(0, 0)] else [] := by
    have e : ((List.range Tform.m).flatMap fun r => (List.range (r + 1)).map fun s => (r, s)) = [(0, 0)] := rfl
    rw [e]
    change [(0, 0)].filter (fun rs : ℕ × ℕ => decide (rs.1 = i ∧ rs.2 = j)) = _
    rcases i with _ | i <;> rcases j with _ | j <;> simp
  unfold FrontPart.terms
  dsimp only
  rw [l]
  split_ifs with h
  · simp only [List.map_cons, List.map_nil]
    congr 1
    funext c
    exact pairT M c
  · rfl

lemma add_ru_ex {x y z : ℝ} (hx : IsFloat64 x) (hy : IsFloat64 y) (hz : IsFloat64 z) (h : x + y = z) :
    M.add_ru (f64 x) (f64 y) = f64 z := by
  subst h
  rw [f64_fin hx, f64_fin hy, f64_fin hz, M.add_ru_eq]
  exact roundRUVal_eq_self M hz

lemma abs_f64 {x : ℝ} (hx : IsFloat64 x) (h : 0 ≤ x) : (f64 x).abs = f64 x := by
  rw [f64_fin hx]
  simp only [Float64Val.abs]
  congr 1
  exact abs_of_nonneg h

lemma asm (extra : Bool) (i j : ℕ) :
    (∀ c, (assembleEntry M false ((forms extra).map FrontPart.form) (fun _ => 0) i j).1 c
      = (f64 (dv i j c), float64Zero)) ∧
    ∀ v ∈ (assembleEntry M false ((forms extra).map FrontPart.form) (fun _ => 0) i j).2, Small v := by
  set t : PairEntry := fun c => (f64 (dv i j c), float64Zero) with ht
  set z : PairEntry := fun _ => (float64Zero, float64Zero) with hz
  have list : (((forms extra).map FrontPart.form).flatMap fun p => p.terms M (fun _ => 0) i j)
      = (if i < 2 ∧ j ≤ i then [t] else []) ++ (if extra = true ∧ i = 0 ∧ j = 0 then [z] else []) := by
    cases extra
    · simp [forms, termsS, ht]
    · simp [forms, termsS, termsT, ht, hz]
  have d0 := dv_float i j 0
  have r0 := dv_range i j 0
  have small : Small (f64 (dv i j 0)) := ⟨_, d0, r0.1, r0.2, rfl⟩
  have one : (addTerm M false zeroEntry t) = (t, f64 (dv i j 0)) := by
    unfold addTerm
    refine Prod.ext (funext fun c => ?_) ?_
    · exact ext_right M (f64_isFin (dv_float i j c))
    · change M.add_ru float64Zero (M.add_ru float64Zero.abs (f64 (dv i j 0)).abs) = _
      rw [abs0, abs_f64 d0 r0.1, zero_eq, add_ru_ex M isFloat64_zero d0 d0 (zero_add _),
        add_ru_ex M isFloat64_zero d0 d0 (zero_add _)]
  have two : (addTerm M false t z) = (t, f64 (dv i j 0)) := by
    unfold addTerm
    refine Prod.ext (funext fun c => ?_) ?_
    · exact ext_left M (f64_isFin (dv_float i j c))
    · change M.add_ru float64Zero (M.add_ru (f64 (dv i j 0)).abs float64Zero.abs) = _
      rw [abs0, abs_f64 d0 r0.1, zero_eq, add_ru_ex M d0 isFloat64_zero d0 (add_zero _),
        add_ru_ex M isFloat64_zero d0 d0 (zero_add _)]
  unfold assembleEntry
  rw [list]
  by_cases h : i < 2 ∧ j ≤ i
  swap
  · have h' : ¬ (extra = true ∧ i = 0 ∧ j = 0) := fun c => h (by omega)
    rw [if_neg h, if_neg h']
    refine ⟨fun c => ?_, by simp⟩
    have n : dv i j c = 0 := if_neg (fun d => h ⟨d.2.2, by omega⟩)
    rw [n, ← zero_eq]
    rfl
  rw [if_pos h]
  by_cases h' : extra = true ∧ i = 0 ∧ j = 0
  · rw [if_pos h']
    simp only [List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil, one, two]
    refine ⟨fun c => rfl, fun v hv => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hv
    exact hv ▸ small
  · rw [if_neg h']
    simp only [List.append_nil, List.foldl_cons, List.foldl_nil, one]
    refine ⟨fun c => rfl, fun v hv => ?_⟩
    simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    exact hv ▸ small

lemma asm_hi (extra : Bool) (i j c : ℕ) :
    (assembled M false ((forms extra).map FrontPart.form) (fun _ => 0)).hi i j c = f64 (dv i j c) :=
  congrArg Prod.fst ((asm M extra i j).1 c)

lemma asm_lo (extra : Bool) (i j c : ℕ) :
    (assembled M false ((forms extra).map FrontPart.form) (fun _ => 0)).lo i j c = float64Zero :=
  congrArg Prod.snd ((asm M extra i j).1 c)

lemma asm_max (extra : Bool) (c0 c1 i : ℕ) (old : Float64Val) (h : Small old) :
    Small (assembleMax M false ((forms extra).map FrontPart.form) (fun _ => 0) c0 c1 i old) := by
  unfold assembleMax
  have all : ∀ v ∈ (((List.range (i + 1)).filter fun j => c0 ≤ j ∧ j < c1).flatMap fun j =>
      (assembleEntry M false ((forms extra).map FrontPart.form) (fun _ => 0) i j).2), Small v := by
    intro v hv
    obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 hv
    exact (asm M extra i j).2 v hj
  revert all
  generalize (((List.range (i + 1)).filter fun j => c0 ≤ j ∧ j < c1).flatMap fun j =>
      (assembleEntry M false ((forms extra).map FrontPart.form) (fun _ => 0) i j).2) = l
  induction l generalizing old with
  | nil => intro _; exact h
  | cons v l ih =>
    intro all
    refine ih (raiseMax old v) ?_ (fun w hw => all w (List.mem_cons_of_mem _ hw))
    unfold raiseMax
    split_ifs
    exacts [all v List.mem_cons_self, h]

end Asm

/-! ### The run -/

section Run

variable (M : ArithModel) (Lb : ArithLibsV5) (hO : OutsideFactsV5 M Lb) (extra : Bool)
include hO

lemma V0_zero : (input extra).V0 M Lb = Z := by
  have pe : ∀ i < 2, pendingSurplus M (forms extra) (fun _ => 0) i
      = f64 (if i = 0 then (2 : ℝ) ^ (-900 : ℤ) else 1 + (2 : ℝ) ^ (-30 : ℤ)) := pend M extra
  have shift : (input extra).shift M 0 = f64 1 := by
    unfold PackedInput.shift PackedInput.pending1
    rw [e1_0]
    change M.add_rn (pendingSurplus M (forms extra) (fun _ => 0) 0) float64One = _
    rw [pe 0 (by norm_num), if_pos rfl, one_eq, f64_fin f900, f64_fin isFloat64_one, M.add_rn_eq]
    exact roundRNVal_eq_finite_of_rn_eq M isFloat64_one (by
      rw [add_comm]
      exact rn_absorb M 1 _ (2 ^ 53) (by norm_num) isFloat64_one le_rfl (by positivity)
        (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have pending : (input extra).pending M 1 = f64 (1 + (2 : ℝ) ^ (-30 : ℤ)) := by
    unfold PackedInput.pending
    rw [e_0]
    change pendingSurplus M (forms extra) (fun _ => 0) 1 = _
    rw [pe 1 (by norm_num), if_neg one_ne_zero]
  have d00 : dv 0 0 0 = 1 := by simp [dv]
  have d11 : dv 1 1 0 = 1 + (2 : ℝ) ^ (-30 : ℤ) := by simp [dv]
  have dz : ∀ i j c, ¬ (i = j ∧ c = 0 ∧ i < 2) → f64 (dv i j c) = float64Zero := fun i j c h => by
    have : dv i j c = 0 := if_neg h
    rw [this, ← zero_eq]
  have p0 : ∀ E : ℤ, E = 0 → scalePow2 M E float64Zero = float64Zero := fun E hE => by
    subst hE
    unfold scalePow2
    rw [if_neg (by norm_num)]
    exact mz M _ (pow2i_fin _ (by norm_num) (by norm_num))
  have P : ∀ i j c, j < 1 →
      (diagAddMat M Lb (fun i => i < 1) ((input extra).shift M) minusOne
        (assembled M false ((forms extra).map FrontPart.form) (fun _ => 0))).hi i j c = float64Zero ∧
      (diagAddMat M Lb (fun i => i < 1) ((input extra).shift M) minusOne
        (assembled M false ((forms extra).map FrontPart.form) (fun _ => 0))).lo i j c = float64Zero := by
    intro i j c hj
    have j0 : j = 0 := by omega
    subst j0
    unfold diagAddMat
    dsimp only
    rw [asm_hi, asm_lo]
    by_cases h : i = 0 ∧ c = 0 ∧ i < 1
    · rw [if_pos h, if_pos h]
      obtain ⟨rfl, rfl, -⟩ := h
      rw [shift, d00, diag_cancel M Lb (f64_isFin isFloat64_one) hO]
      exact ⟨rfl, rfl⟩
    · rw [if_neg h, if_neg h]
      exact ⟨dz i 0 c (fun d => h ⟨d.1, d.2.1, by omega⟩), rfl⟩
  have Q : ∀ i j c, ¬ j < 1 →
      (diagAddMat M Lb (fun i => 1 ≤ i ∧ i < 2) ((input extra).pending M) minusOne
        (assembled M false ((forms extra).map FrontPart.form) (fun _ => 0))).hi i j c = float64Zero ∧
      (diagAddMat M Lb (fun i => 1 ≤ i ∧ i < 2) ((input extra).pending M) minusOne
        (assembled M false ((forms extra).map FrontPart.form) (fun _ => 0))).lo i j c = float64Zero := by
    intro i j c hj
    unfold diagAddMat
    dsimp only
    rw [asm_hi, asm_lo]
    by_cases h : i = j ∧ c = 0 ∧ 1 ≤ i ∧ i < 2
    · rw [if_pos h, if_pos h]
      obtain ⟨rfl, rfl, a, b⟩ := h
      have i1 : i = 1 := by omega
      subst i1
      rw [pending, d11, diag_cancel M Lb (f64_isFin f30) hO]
      exact ⟨rfl, rfl⟩
    · rw [if_neg h, if_neg h]
      exact ⟨dz i j c (fun d => h ⟨d.1, d.2.1, by omega, d.2.2⟩), rfl⟩
  unfold PackedInput.V0 Z
  dsimp only
  rw [e1_0, e_0]
  congr 1
  · funext i j c
    change (if j < 1 then (scaleMat M (fun i j => 1 ≤ i ∧ i < 2 ∧ j < 1) (fun i _ => -(input extra).e2 i)
      (diagAddMat M Lb (fun i => i < 1) ((input extra).shift M) minusOne
        (assembled M false ((forms extra).map FrontPart.form) (fun _ => 0)))).hi i j c
      else (diagAddMat M Lb (fun i => 1 ≤ i ∧ i < 2) ((input extra).pending M) minusOne
        (assembled M false ((forms extra).map FrontPart.form) (fun _ => 0))).hi i j c) = float64Zero
    split_ifs with hj
    · unfold scaleMat
      dsimp only
      rw [(P i j c hj).1, p0 _ (by rw [e2_0, neg_zero])]
      exact ite_self _
    · exact (Q i j c hj).1
  · funext i j c
    change (if j < 1 then (scaleMat M (fun i j => 1 ≤ i ∧ i < 2 ∧ j < 1) (fun i _ => -(input extra).e2 i)
      (diagAddMat M Lb (fun i => i < 1) ((input extra).shift M) minusOne
        (assembled M false ((forms extra).map FrontPart.form) (fun _ => 0)))).lo i j c
      else (diagAddMat M Lb (fun i => 1 ≤ i ∧ i < 2) ((input extra).pending M) minusOne
        (assembled M false ((forms extra).map FrontPart.form) (fun _ => 0))).lo i j c) = float64Zero
    split_ifs with hj
    · unfold scaleMat
      dsimp only
      rw [(P i j c hj).2, p0 _ (by rw [e2_0, neg_zero])]
      exact ite_self _
    · exact (Q i j c hj).2

omit hO in
lemma nch : (input extra).nChunks = 1 := by
  show ceilDiv 1 256 = 1
  rfl

omit hO in
lemma lo0 : (input extra).lo 0 = 0 := Nat.zero_mul _

omit hO in
lemma hi0 : (input extra).hi 0 = 1 := by
  show min 1 (0 * 256 + 256) = 1
  rfl

omit hO in
lemma bo (j : ℕ) : (input extra).elim.blockOf 0 1 j = (0, 1) := by
  show (piecesOf cutFC 256 (1 - 0) 0 1 j).getLast?.getD (0, 1) = (0, 1)
  rfl

lemma cand0 (i : ℕ) : (input extra).elim.candInts M Lb i 0 1 = zints := zrow_int M Lb hO true false

lemma read0 (i : ℕ) (conj : Bool) : (input extra).elim.readInts M Lb Z i 0 1 conj = zints :=
  zrow_int M Lb hO false conj

lemma factor0 : (input extra).elim.factorWords M Lb 0 1 = Z := by
  unfold Elim.factorWords Z
  congr 1
  · funext i j c
    change (if i < 0 then float64Zero else ((input extra).elim.candInts M Lb i 0 1).outHi ((j - 0) * 1 + c))
      = float64Zero
    rw [if_neg (Nat.not_lt_zero i), cand0 M Lb hO]
    rfl
  · funext i j c
    change (if i < 0 then float64Zero else ((input extra).elim.candInts M Lb i 0 1).outLo ((j - 0) * 1 + c))
      = float64Zero
    rw [if_neg (Nat.not_lt_zero i), cand0 M Lb hO]
    rfl

lemma F0 (i c : ℕ) : ((input extra).F M Lb).entry i 0 c = (float64Zero, float64Zero) := by
  have d : (0 : ℕ) / (input extra).w = 0 := Nat.zero_div _
  unfold PackedInput.F PairMat.entry
  dsimp only
  rw [d, lo0, hi0, factor0 M Lb hO]
  rfl

lemma resEntry0 (V : ℕ → ℕ → PairEntry) (hV : ∀ i j c, V i j c = (float64Zero, float64Zero)) (i j c : ℕ) :
    let o := (input extra).elim.residualEntry M Lb V 0 1 i j c
    o.outHi = float64Zero ∧ o.outLo = float64Zero ∧ ¬ o.fail := by
  unfold Elim.residualEntry
  simp only [bo]
  have n : ¬ ((input extra).elim.leftAgain = true ∧ (input extra).elim.cx = false) := fun h =>
    Bool.false_ne_true h.1
  rw [if_neg n, factor0 M Lb hO, cand0 M Lb hO, read0 M Lb hO]
  unfold Elim.rightResidues
  exact product_zero M Lb hO _ _ _ _ (hV i j c)

lemma start0 : (input extra).chunkStart M Lb 0 = Z := by
  unfold PackedInput.chunkStart
  rw [if_pos rfl, V0_zero M Lb hO]

omit hO in
lemma before0 (i j : ℕ) : (input extra).elim.beforeEntry M Lb Z 0 1 i j = Z.entry i j := rfl

lemma residual0 : (input extra).residual M Lb 0 = zw := by
  funext i j c
  unfold PackedInput.residual Elim.residualWord
  rw [start0 M Lb hO]
  exact (resEntry0 M Lb hO extra _ (fun i j c => rfl) i j c).1

lemma pass0 (rows : List ℕ) : (input extra).addPass M Lb rows 0 (zeroVec, zeroVec) = (zeroVec, zeroVec) := by
  unfold PackedInput.addPass
  rw [residual0 M Lb hO]
  exact rows0 M _ _ _ _ rows

lemma rPivot0 : (input extra).rPivot M Lb 0 = zeroVec := by
  unfold PackedInput.rPivot
  refine foldl_fix _ _ _ fun J hJ => ?_
  have J0 : J = 0 := by
    rw [nch] at hJ
    simpa using hJ
  subst J0
  have f : sumsFirst M (input extra).cx ((input extra).residual M Lb 0) (input extra).block 16384
      ((input extra).lo 0) ((input extra).hi 0) zeroVec = zeroVec := by
    rw [residual0 M Lb hO]
    exact first0 M _ _ _ _
  dsimp only
  rw [if_pos rfl, f]
  refine foldl_fix _ _ _ fun pass _ => ?_
  split_ifs
  · rfl
  · rw [pass0 M Lb hO]
    exact at0 M _

lemma rAll0 (site i : ℕ) : (input extra).rAll M Lb site i = float64Zero := by
  have card : (input extra).rCard M Lb 0 = zeroVec := by
    unfold PackedInput.rCard
    rw [rPivot0 M Lb hO]
    refine foldl_fix _ _ _ fun rows _ => ?_
    rw [nch, List.range_one, List.foldl_cons, List.foldl_nil, pass0 M Lb hO]
    exact at0 M _
  unfold PackedInput.rAll
  rw [if_pos (show (input extra).cards = 1 from rfl), card]
  rfl

lemma q0 (i : ℕ) : (input extra).q M Lb i = float64Zero := by
  have nq : (input extra).normSq M Lb i (0, 1) = float64Zero := by
    unfold PackedInput.normSq
    rw [cand0 M Lb hO]
    exact mz M _ isFin_float64Zero
  have bs : blocksOf (input extra).block ((input extra).hi 0 - (input extra).lo 0) ((input extra).lo 0)
      ((input extra).hi 0) = [(0, 1)] := by
    rw [lo0, hi0]
    show blocksOf 256 (1 - 0) 0 1 = [(0, 1)]
    rfl
  unfold PackedInput.q
  rw [nch, List.range_one, List.foldl_cons, List.foldl_nil]
  dsimp only
  rw [bs]
  split_ifs
  · rfl
  · have f : [((0 : ℕ), (1 : ℕ))].filter (fun b => decide (b.1 ≤ i)) = [(0, 1)] := by simp
    simp only [f, List.foldl_cons, List.foldl_nil, nq, add_rn_zero_zero]
  · simp only [List.foldl_cons, List.foldl_nil, nq, add_rn_zero_zero]

lemma recon0 (i j c : ℕ) :
    ((input extra).reconstructed M Lb i j 1 c).outHi = float64Zero ∧
    ((input extra).reconstructed M Lb i j 1 c).outLo = float64Zero ∧
    ¬ ((input extra).reconstructed M Lb i j 1 c).fail := by
  have pm : ∀ E : ℤ, -1022 ≤ E → E ≤ 1023 → (pow2i E).IsFin := pow2i_fin
  have packed : ∀ i (conj : Bool), ∀ m < 25, ∀ k,
      packedResidues M P25 90 ((input extra).F M Lb) i 0 1 conj m k = [0] := by
    intro i conj m hm k
    have word : ∀ c : ℕ, (fun t => if k < 1 then
        let u := ∑ t' ∈ Finset.range 3,
          offsetWord 3 (packV M (90 : ℕ) (((input extra).F M Lb).entry i (0 + k) c)) t' * 2 ^ (32 * t')
        (if P25.cplx ∧ c = 1 ∧ conj then negateWords u else u) / 2 ^ (32 * t) % 2 ^ 32
        else offsetWord 3 0 t) = fun t => offsetWord 3 0 t := by
      intro c
      funext t
      split_ifs with h h'
      · exact absurd h'.1 (by simp [P25])
      swap
      · rfl
      have k0 : k = 0 := by omega
      subst k0
      have p : packV M (90 : ℕ) (((input extra).F M Lb).entry i (0 + 0) c) = 0 := by
        rw [show (0 + 0 : ℕ) = 0 from rfl, F0 M Lb hO]
        unfold packV
        rw [near_zero M _ (pm _ (by norm_num) (by norm_num))]
        simp [u128]
      have u : ∑ t' ∈ Finset.range 3, offsetWord 3 0 t' * 2 ^ (32 * t') = 2 ^ 95 := by decide
      rw [p]
      dsimp only
      rw [u]
      match t with
      | 0 => decide
      | 1 => decide
      | 2 => decide
      | t + 3 =>
        have a : 2 ^ 95 / 2 ^ (32 * (t + 3)) = 0 :=
          Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
        have b : offsetWord 3 0 (t + 3) = 0 := by
          have z : u128 (0 + (2 : ℤ) ^ (32 * 3 - 1)) = 2 ^ 95 := by decide
          have d : (2 : ℤ) ^ 95 / 2 ^ (32 * (t + 3)) = 0 :=
            Int.ediv_eq_zero_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) (by omega))
          unfold offsetWord
          rw [z, d]
          rfl
        rw [a, b, Nat.zero_mod]
    unfold packedResidues
    dsimp only
    rw [word 0, word 1]
    exact emit_zero m hm
  have acc : ∀ m < 25, (input extra).accumulated M Lb i j 1 m 0 = 0 := by
    intro m hm
    have g : ∀ t : ℕ, ([0] : List ℤ).getD t 0 = 0 := fun t => by cases t <;> simp
    have left : ∀ k, (input extra).leftResidues M Lb i 1 0 m k = [0] := by
      intro k
      unfold PackedInput.leftResidues
      have n : ¬ ((input extra).k ≤ i ∧ 1 < (input extra).nChunks) := fun h => by
        rw [nch] at h
        exact lt_irrefl 1 h.2
      rw [if_neg n, lo0, hi0, Nat.sub_zero]
      exact packed i false m hm k
    unfold PackedInput.accumulated
    rw [List.range_one, List.map_cons, List.map_nil]
    refine residue_zero m hm _ fun t ht => ?_
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 ht
    dsimp only
    rw [left, g, zero_mul]
  have pm90 := pm (-90) (by norm_num) (by norm_num)
  have bound : M.mul_ru (pow2i (2 * ((90 : ℕ) : ℤ))) (f64 (1 + (2 : ℝ) ^ (-40 : ℤ)))
      = f64 ((2 : ℝ) ^ (180 : ℤ) + 2 ^ (140 : ℤ)) := by
    have a : IsFloat64 ((2 : ℝ) ^ (180 : ℤ)) := isFloat64_zpow (by norm_num) (by norm_num)
    have b : IsFloat64 (1 + (2 : ℝ) ^ (-40 : ℤ)) :=
      fl (2 ^ 40 + 1) (-40) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have c : IsFloat64 ((2 : ℝ) ^ (180 : ℤ) + 2 ^ (140 : ℤ)) :=
      fl (2 ^ 40 + 1) 140 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [show (2 * ((90 : ℕ) : ℤ)) = 180 by norm_num, pow2i_f64 180 (by norm_num) (by norm_num),
      f64_fin a, f64_fin b, f64_fin c, M.mul_ru_eq]
    change roundRUVal M.ru M.ru_mem (2 ^ (180 : ℤ) * (1 + 2 ^ (-40 : ℤ))) = _
    have e : (2 : ℝ) ^ (180 : ℤ) * (1 + 2 ^ (-40 : ℤ)) = 2 ^ (180 : ℤ) + 2 ^ (140 : ℤ) := by norm_num
    rw [e]
    exact roundRUVal_eq_self M c
  have c180 : IsFloat64 ((2 : ℝ) ^ (180 : ℤ) + 2 ^ (140 : ℤ)) :=
    fl (2 ^ 40 + 1) 140 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have sc1 : (M.mul_rn minusOne (pow2i (-((90 : ℕ) : ℤ)))).IsFin := by
    change (M.mul_rn minusOne (pow2i (-90))).IsFin
    rw [minus_mul M pm90, isFin_neg_iff]; exact pm90
  have V : (((input extra).V0 M Lb).entry i j) c = (float64Zero, float64Zero) := by
    rw [V0_zero M Lb hO]
    rfl
  have e : (input extra).reconstructed M Lb i j 1 c
      = crtFinish M Lb P25 (accumulateDigits M P25 ((input extra).accumulated M Lb i j 1) (decide (c = 1)))
        (M.mul_ru (pow2i (2 * ((90 : ℕ) : ℤ))) (f64 (1 + (2 : ℝ) ^ (-40 : ℤ))))
        (M.mul_rn minusOne (pow2i (-((90 : ℕ) : ℤ)))) (pow2i (-((90 : ℕ) : ℤ)))
        ((((input extra).V0 M Lb).entry i j) c).1 ((((input extra).V0 M Lb).entry i j) c).2 := rfl
  rw [e, acc_zero M _ acc, V, bound]
  refine crt_zero M Lb hO _ _ _ (f64_isFin c180) ?_ sc1 pm90
  rw [f64_val c180]
  positivity

lemma sur0 (site i : ℕ) : ∃ x : ℝ, IsFloat64 x ∧ 0 ≤ x ∧ x < 1 ∧ (input extra).sur M Lb site i = f64 x := by
  obtain ⟨len, l1, l2⟩ : ∃ len : ℕ, (input extra).forms.length = len ∧ len ≤ 2 := by
    refine ⟨_, rfl, ?_⟩
    change (forms extra).length ≤ 2
    cases extra <;> simp [forms]
  set N : ℕ := 20 * (len + 3) with hN
  have N100 : N ≤ 100 := by omega
  have r : (input extra).rounds = 2 := by
    unfold PackedInput.rounds
    rw [nch, List.range_one, List.foldl_cons, List.foldl_nil, lo0, hi0]
    show max 1 (1 + roundsOf cutFC 256 (1 - 0) 0 1) = 2
    rfl
  have nat : ∀ n : ℕ, n ≤ 2 ^ 53 - 1 → Rnd2aDefs.lit M (n : ℝ) = f64 (n : ℝ) := fun n hn => lit_f64 M (isFloat64_natCast hn)
  have d104 : ∀ n : ℕ, n ≤ 200 → IsFloat64 ((n : ℝ) * 2 ^ (-104 : ℤ)) := fun n hn => by
    have := KitFloat.isFloat64_dyadic (m := (n : ℤ)) (e := -104) (by rw [Nat.abs_cast]; omega) (by norm_num) (by norm_num)
    simpa using this
  have a : (input extra).apriori M = f64 ((N : ℝ) * 2 ^ (-104 : ℤ)) := by
    have t10 : IsFloat64 (10 : ℝ) := by exact_mod_cast isFloat64_natCast (n := 10) (by norm_num)
    have u : IsFloat64 ((2 : ℝ) ^ (-104 : ℤ)) := isFloat64_zpow (by norm_num) (by norm_num)
    have np : (nParts (input extra).cx : ℝ) = 1 := by
      change ((1 : ℕ) : ℝ) = 1
      norm_num
    have nn : (input extra).n = 2 := rfl
    have two : IsFloat64 ((2 : ℕ) : ℝ) := isFloat64_natCast (by norm_num)
    unfold PackedInput.apriori
    rw [r, l1, nn, np, nat (2 + len + 1) (by omega), nat 2 (by norm_num)]
    have s1 : M.mul_rn (f64 ((2 : ℝ) ^ (-104 : ℤ))) (f64 ((2 + len + 1 : ℕ) : ℝ))
        = f64 (((len + 3 : ℕ) : ℝ) * 2 ^ (-104 : ℤ)) :=
      mul_ex M u (isFloat64_natCast (by omega)) (d104 _ (by omega)) (by push_cast; ring)
    have s2 : M.mul_rn (f64 (((len + 3 : ℕ) : ℝ) * 2 ^ (-104 : ℤ))) (f64 10)
        = f64 (((10 * (len + 3) : ℕ) : ℝ) * 2 ^ (-104 : ℤ)) :=
      mul_ex M (d104 _ (by omega)) t10 (d104 _ (by omega)) (by push_cast; ring)
    have s3 : M.mul_rn (f64 (((10 * (len + 3) : ℕ) : ℝ) * 2 ^ (-104 : ℤ))) (f64 1)
        = f64 (((10 * (len + 3) : ℕ) : ℝ) * 2 ^ (-104 : ℤ)) :=
      mul_ex M (d104 _ (by omega)) isFloat64_one (d104 _ (by omega)) (mul_one _)
    have s4 : M.mul_rn (f64 (((10 * (len + 3) : ℕ) : ℝ) * 2 ^ (-104 : ℤ))) (f64 ((2 : ℕ) : ℝ))
        = f64 ((N : ℝ) * 2 ^ (-104 : ℤ)) :=
      mul_ex M (d104 _ (by omega)) two (d104 _ (by omega)) (by rw [hN]; push_cast; ring)
    rw [s1, s2, s3, s4]
  set x : ℝ := (N : ℝ) * 2 ^ (-104 : ℤ) * (1 + 2 ^ (-30 : ℤ)) with hx
  have xf : IsFloat64 x := by
    have := KitFloat.isFloat64_dyadic (m := (N : ℤ) * (2 ^ 30 + 1)) (e := -134)
      (by rw [abs_of_nonneg (by positivity)]; omega) (by norm_num) (by norm_num)
    have e : (((N : ℤ) * (2 ^ 30 + 1) : ℤ) : ℝ) * 2 ^ (-134 : ℤ) = x := by
      have z : (2 : ℝ) ^ (-134 : ℤ) = 2 ^ (-104 : ℤ) * 2 ^ (-30 : ℤ) := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
      have w : (2 : ℝ) ^ 30 * 2 ^ (-30 : ℤ) = 1 := by norm_num
      rw [hx, z]
      push_cast
      linear_combination (N : ℝ) * 2 ^ (-104 : ℤ) * w
    rwa [e] at this
  refine ⟨x, xf, by positivity, ?_, ?_⟩
  · have n : (N : ℝ) ≤ 100 := by exact_mod_cast N100
    have b : (2 : ℝ) ^ (-30 : ℤ) ≤ 1 := by
      simpa using zpow_le_zpow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (show (-30 : ℤ) ≤ 0 by norm_num)
    have c : (2 : ℝ) ^ (-104 : ℤ) ≤ 1 / 1024 := by
      refine (zpow_le_zpow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (show (-104 : ℤ) ≤ -10 by norm_num)).trans ?_
      norm_num
    calc x ≤ 100 * (1 / 1024) * 2 := by
          rw [hx]
          have p : (0 : ℝ) ≤ 2 ^ (-30 : ℤ) := by positivity
          exact mul_le_mul (mul_le_mul n c (by positivity) (by norm_num)) (by linarith) (by positivity) (by norm_num)
      _ < 1 := by norm_num
  · have f51 : IsFloat64 (1 + (2 : ℝ) ^ (-51 : ℤ)) :=
      fl (2 ^ 51 + 1) (-51) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    unfold PackedInput.sur
    rw [rAll0 M Lb hO, mz M _ (f64_isFin f51), a, zero_add_fin M (f64_isFin (d104 N (by omega)))]
    exact mul_ex M (d104 N (by omega)) f30 xf rfl

omit hO in
lemma ten_le (n : ℕ) (h : 4 * n ≤ 1000) : (10 : ℝ) ^ n ≤ 2 ^ (1000 : ℕ) := by
  have a : (10 : ℝ) ^ n ≤ 16 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have b : (16 : ℝ) ^ n = 2 ^ (4 * n) := by rw [pow_mul]; norm_num
  exact a.trans (b.le.trans (pow_le_pow_right₀ (by norm_num) h))

omit hO in
lemma zero_lt_lit (n : ℕ) (hn : (10 : ℝ) ^ n ≤ 2 ^ (1000 : ℕ)) :
    fLt float64Zero (Rnd2aDefs.lit M ((10 : ℝ) ^ n)) := by
  have h1 : (1 : ℝ) ≤ 10 ^ n := one_le_pow₀ (by norm_num)
  have h2 : (10 : ℝ) ^ n ≤ 2 ^ (1000 : ℤ) := by exact_mod_cast hn
  have u : IsFloat64 ((2 : ℝ) ^ (1000 : ℤ)) := isFloat64_zpow (by norm_num) (by norm_num)
  have a : 1 ≤ M.rn (10 ^ n) := le_rn_of_le M isFloat64_one.1 h1
  have b : M.rn (10 ^ n) ≤ 2 ^ (1000 : ℤ) := rn_le_of_le M u.1 h2
  have c : |M.rn (10 ^ n)| ≤ omegaMax := by
    rw [abs_of_nonneg (zero_le_one.trans a)]
    exact b.trans ((le_abs_self _).trans u.2)
  unfold Rnd2aDefs.lit
  rw [roundRNVal_eq_finite_of_le M c]
  change (0 : ℝ) < M.rn (10 ^ n)
  linarith

lemma toInts0 : ToIntegersNoReport M Lb zrow 90 (some 90) := by
  have p90 : (pow2i 90).IsFin := pow2i_fin _ (by norm_num) (by norm_num)
  have h := zrow_int M Lb hO false false
  have norm : rowNorm M Lb zrow = float64Zero := congrArg RowInts.norm h
  have intNorm : M.add_ru (M.mul_ru (rowNorm M Lb zrow) (pow2i 90)) (rowRho M Lb zrow 90 (rowNorm M Lb zrow))
      = float64Zero := congrArg RowInts.intNorm h
  have le : fLe float64Zero (pow2i 90) := by
    rw [pow2i_eq 90 (by norm_num) (by norm_num)]
    change (0 : ℝ) ≤ 2 ^ (90 : ℤ)
    positivity
  unfold ToIntegersNoReport
  have s480 : (90 : ℤ) ≤ 480 := by norm_num
  have s480' : (-480 : ℤ) ≤ 90 := by norm_num
  refine ⟨by norm_num, by norm_num, trivial, ?_, s480, s480', ?_⟩
  · unfold NormModerate
    rw [norm]
    exact zero_lt_lit M 105 (ten_le 105 (by norm_num))
  · change fLe (M.add_ru (M.mul_ru (rowNorm M Lb zrow) (pow2i 90))
      (rowRho M Lb zrow 90 (rowNorm M Lb zrow))) (pow2i 90)
    rw [intNorm]
    exact le

omit hO in
lemma pack0 (s bits : ℤ) (ne : Bool) (hs : -1022 ≤ s ∧ s ≤ 1023) (hb : -1021 ≤ bits ∧ bits ≤ 1023) :
    PackNoReport M s bits ne (float64Zero, float64Zero) := by
  have z := near_zero M _ (pow2i_fin s hs.1 hs.2)
  have a : IsFloat64 ((2 : ℝ) ^ bits) := isFloat64_zpow (by omega) hb.2
  have h : IsFloat64 (1 / 2 : ℝ) := by
    have := isFloat64_zpow (e := -1) (by norm_num) (by norm_num)
    simpa using this
  have a' : IsFloat64 ((2 : ℝ) ^ (bits - 1)) := isFloat64_zpow (by omega) (by omega)
  have half : M.mul_rn (pow2i bits) (f64 (1 / 2)) = f64 ((2 : ℝ) ^ (bits - 1)) := by
    rw [pow2i_f64 bits (by omega) hb.2]
    refine mul_ex M a h a' ?_
    rw [zpow_sub_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  have le : ∀ e : ℤ, IsFloat64 ((2 : ℝ) ^ e) → fLe float64Zero.abs (f64 ((2 : ℝ) ^ e)) := fun e he => by
    rw [abs0, f64_fin he]
    change (0 : ℝ) ≤ 2 ^ e
    positivity
  have eq0 : fEq float64Zero float64Zero := by simp [fEq, float64Zero]
  unfold PackNoReport
  dsimp only
  rw [z, half, pow2i_f64 bits (by omega) hb.2]
  exact ⟨le _ a, le _ a', fun _ => ⟨eq0, eq0⟩⟩

lemma reports0 : (input extra).NoReport M Lb := by
  have asm1 : assembled M (input extra).cx ((input extra).forms.map FrontPart.form) ((input extra).e1 M)
      = assembled M false ((forms extra).map FrontPart.form) (fun _ => 0) := by rw [e1_0]; rfl
  have n1 : (input extra).nChunks = 1 := nch extra
  unfold PackedInput.NoReport
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j st c _
    have st' : 1 ≤ i ∧ i < 2 ∧ j < 1 := st
    have ne : dv i j c = 0 := if_neg (by omega)
    have p0 : (pow2i 0).IsFin := pow2i_fin _ (by norm_num) (by norm_num)
    have no : ∀ high : Bool, ScaleNoReport M false high 0 float64Zero := by
      intro high
      have y : M.mul_rn float64Zero (pow2i 0) = float64Zero := mz M _ p0
      have y' : M.mul_rn float64Zero (pow2i (-0)) = float64Zero := by rw [neg_zero]; exact y
      refine ⟨by norm_num, by norm_num, ?_, fun _ => ?_⟩
      · intro h
        unfold ScaleLost at h
        dsimp only at h
        rw [y, y'] at h
        exact h.1 (by simp [fEq, float64Zero])
      · rw [y, abs0]
        refine zero_lt_lit M 300 ?_
        have a : (10 : ℝ) ^ 3 ≤ 2 ^ 10 := by norm_num
        calc (10 : ℝ) ^ 300 = (10 ^ 3) ^ 100 := by rw [← pow_mul]
          _ ≤ (2 ^ 10) ^ 100 := pow_le_pow_left₀ (by positivity) a 100
          _ = 2 ^ 1000 := by rw [← pow_mul]
    have E : -(input extra).e2 i = 0 := by rw [e2_0, neg_zero]
    dsimp only
    rw [asm1, asm_hi, asm_lo, E, ne, ← zero_eq]
    exact ⟨no true, no false⟩
  · intro i j hj _ _
    have j0 : j = 0 := by change j < 1 at hj; omega
    subst j0
    have d : (0 : ℕ) / (input extra).w = 0 := Nat.zero_div _
    rw [d, lo0, hi0]
    refine ⟨fun _ => ⟨fun c _ h => absurd h (lt_irrefl 0), ?_⟩, fun c _ => ?_⟩
    swap
    · rw [F0 M Lb hO]
      exact pack0 M _ _ _ ⟨by change -1022 ≤ (90 : ℤ); norm_num, by change (90 : ℤ) ≤ 1023; norm_num⟩
        ⟨by change -1021 ≤ (90 : ℤ); norm_num, by change (90 : ℤ) ≤ 1023; norm_num⟩
    rw [start0 M Lb hO]
    have dl : (piecesOf (input extra).elim.cut (input extra).elim.block (1 - 0) 0 1 0).dropLast = [] := by
      show (piecesOf cutFC 256 (1 - 0) 0 1 0).dropLast = []
      rfl
    unfold Elim.EntryNoReport Elim.EntryNoReportAt
    dsimp only
    rw [dl, bo, factor0 M Lb hO]
    refine ⟨trivial, toInts0 M Lb hO, toInts0 M Lb hO, ?_, fun c _ => ?_⟩
    · rw [read0 M Lb hO]
      simp [zints, fEq, float64Zero]
    · exact (resEntry0 M Lb hO extra _ (fun i j c => rfl) i 0 c).2.2
  · intro i J _ _ h
    rw [n1] at h
    omega
  · intro i j _ _ _ c _
    rw [n1]
    have r := recon0 M Lb hO extra i j c
    refine ⟨r.2.2, ?_⟩
    have C : ((input extra).C M Lb).entry i j c = (float64Zero, float64Zero) := by
      change (((input extra).reconstructed M Lb i j (input extra).nChunks c).outHi,
        ((input extra).reconstructed M Lb i j (input extra).nChunks c).outLo) = _
      rw [n1, r.1, r.2.1]
    rw [C]
    exact pack0 M _ _ _ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  · intro i _
    constructor
    · have s : IsFloat64 ((4 : ℝ) ^ (input extra).bits) := by
        have e : (4 : ℝ) ^ (input extra).bits = 2 ^ (180 : ℤ) := by
          change (4 : ℝ) ^ 90 = _
          norm_num
        rw [e]
        exact isFloat64_zpow (by norm_num) (by norm_num)
      rw [q0 M Lb hO]
      unfold sumFactor
      rw [mz M _ (f64_isFin f30), f64_fin s]
      change (0 : ℝ) ≤ 4 ^ (input extra).bits
      positivity
    · have small : Small ((input extra).amax M i) := by
        have a1 : Small (assembleMax M (input extra).cx ((input extra).forms.map FrontPart.form)
            ((input extra).e1 M) 0 (input extra).k i float64Zero) := by
          rw [e1_0]
          exact asm_max M extra _ _ _ _ small0
        have a2 : Small (assembleMax M (input extra).cx ((input extra).forms.map FrontPart.form)
            ((input extra).e M) (input extra).k (input extra).n i float64Zero) := by
          rw [e_0]
          exact asm_max M extra _ _ _ _ small0
        unfold PackedInput.amax
        dsimp only
        split_ifs
        · exact a1
        obtain ⟨x, hx, x0, x2, ex⟩ := a1
        have s : M.mul_rn (f64 x) (exactPow2 (-(input extra).e2 i)) = f64 x := by
          rw [e2_0, neg_zero, exp0]
          exact mul_ex M hx isFloat64_one hx (mul_one x)
        rw [ex, s]
        unfold raiseMax
        split_ifs
        exacts [a2, ⟨x, hx, x0, x2, rfl⟩]
      obtain ⟨x, hx, -, x2, ex⟩ := small
      have e8 : (8 * (nParts (input extra).cx : ℝ)) = 8 := by
        change 8 * ((1 : ℕ) : ℝ) = 8
        norm_num
      have f8 : IsFloat64 (8 : ℝ) := by exact_mod_cast isFloat64_natCast (n := 8) (by norm_num)
      rw [ex, e8, f64_fin hx, f64_fin f8]
      change x ≤ 8
      linarith

/-- All fields of `Run` other than the three of section 2 and 3. -/
theorem core : RunCore M Lb (input extra) 0 1 1 := by
  have parts : PartsOK false 2 ((forms extra).map FrontPart.form) := by
    intro p hp
    obtain ⟨S, hS, rfl⟩ := List.mem_map.1 hp
    rcases mem_forms hS with rfl | rfl
    · refine ⟨fun r hr => hr, fun r _ s hs => hs, fun r _ s _ c _ => ?_, fun r _ => by change Nw r r 1 = 0; simp [Nw], ?_⟩
      · change |Nw r s c| ≤ 2 ^ 95
        unfold Nw
        split_ifs <;> norm_num
      · intro r _
        change ∃ x hx, (if r = 0 then float64Zero else float64One) = .finite x hx ∧ 0 ≤ x
        split_ifs
        exacts [⟨0, isFloat64_zero, rfl, le_rfl⟩, ⟨1, isFloat64_one, rfl, zero_le_one⟩]
    · refine ⟨fun r hr => ?_, fun r _ s hs => hs, fun r _ s _ c _ => ?_, fun r _ => rfl, fun r _ => ?_⟩
      · change r < 1 at hr
        change r < 2
        omega
      · change |(0 : ℤ)| ≤ 2 ^ 95
        norm_num
      · exact ⟨_, f400, f64_fin f400, by positivity⟩
  have req : (input extra).Require := by
    unfold PackedInput.Require
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, plan_eq, plan_ok.1, plan_ok.2.1, plan_ok.2.2.1, parts⟩
    all_goals simp [input]
  refine ⟨rfl, rfl, hO, req, reports0 M Lb hO extra, ?_, ?_, rfl, ?_, ?_, trivial, ?_, ?_⟩
  · intro S hS r s _ _ nz
    rcases mem_forms hS with rfl | rfl
    swap
    · obtain ⟨c, -, hc⟩ := nz
      exact absurd rfl hc
    dsimp only
    have E : ∀ e : ℕ → ℤ, (∀ i, e i = 0) → Sform.exponent e r s = -92 := fun e he => by
      unfold StoredForm.exponent
      rw [he, he]
      change (0 - 0) - 92 + (0 - 0) = (-92 : ℤ)
      norm_num
    rw [E _ (fun i => congrFun (e1_0 M extra) i), E _ (fun i => congrFun (e_0 M extra) i), ite_self]
    norm_num
  · refine ⟨fun i _ => ?_, fun i _ => ?_⟩
    · obtain ⟨x, hx, -, x1, ex⟩ := sur0 M Lb hO extra 0 i
      rw [ex, f64_fin hx]
      exact x1
    · obtain ⟨x, hx, -, -, ex⟩ := sur0 M Lb hO extra 0 i
      rw [ex]
      exact f64_isFin hx
  · change (forms extra).length ≤ 2 ^ 20
    cases extra <;> simp [forms]
  · change 2 ≤ 2 ^ 21
    norm_num
  · change (0 : ℝ) ≤ 1
    norm_num
  · exact le_of_eq rfl

end Run

/-! ### The results -/

/-- **A run with all fields of `Run`.** -/
theorem witness (M : ArithModel) (Lb : ArithLibsV5) (hO : OutsideFactsV5 M Lb) : Run M Lb (input false) 0 1 1 := by
  refine RunTests.toRun ⟨core M Lb hO false, fun S hS r _ => ?_, fun i => ?_⟩
  · have S' : S = Sform := by simpa [input, forms] using hS
    subst S'
    unfold StoredForm.exponent
    rw [e_0]
    change -700 ≤ (0 - 0) - 92 + (0 - 0 : ℤ)
    norm_num
  · obtain ⟨x, hx, x0, x1, ex⟩ := sur0 M Lb hO false 0 (1 + i)
    rw [ex, f64_val hx]
    refine ⟨x1.le.trans ?_, x0⟩
    exact one_le_zpow₀ (by norm_num) (by norm_num)

/-- `Run` is not empty. -/
theorem run_not_empty : ∃ (M : ArithModel) (Lb : ArithLibsV5) (I : PackedInput) (site k m : ℕ),
    Run M Lb I site k m := by
  obtain ⟨M, Lb, hO⟩ := NSOrbit.outside_v5_witness
  exact ⟨M, Lb, input false, 0, 1, 1, witness M Lb hO⟩

/-- **The field `no_underflow` does not follow from the others.** With the second part, `RunCore` holds (hence
`pendfin`), the stored losses are finite, but `pending` on the pivot is `2^-900` and the exact loss is `2^-800`.
The last line: the program's test on this entry fails, so the program reports and gives no result. -/
theorem no_underflow_needed (M : ArithModel) (Lb : ArithLibsV5) (hO : OutsideFactsV5 M Lb) :
    RunCore M Lb (input true) 0 1 1 ∧
    (∀ i : Fin 1, (elimination.factor.PackedFront.conclude.stored M false 1
      ((input true).sur M Lb 0 (1 + i))).IsFin) ∧
    ((input true).pending M 0).val < pendingExact ((input true).forms.map FrontPart.form) ((input true).e M) 0 ∧
    ¬ (∀ S ∈ (input true).forms, ∀ r < S.m,
        -304 ≤ S.expo r - (input true).e M (S.place r) ∨ (S.sur r).val ≤ 2 ^ (150 : ℤ)) ∧
    ¬ (-700 ≤ Tform.exponent ((input true).e M) 0 0) := by
  refine ⟨core M Lb hO true, fun i => ?_, ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨x, hx, x0, x1, ex⟩ := sur0 M Lb hO true 0 (1 + i)
    rw [ex]
    refine stored_finite M false (by norm_num) (f64_isFin hx) ?_
    rw [f64_val hx, abs_of_nonneg x0]
    exact x1.le.trans (one_le_zpow₀ (by norm_num) (by norm_num))
  · have p : (input true).pending M 0 = f64 ((2 : ℝ) ^ (-900 : ℤ)) := by
      unfold PackedInput.pending
      rw [e_0]
      change pendingSurplus M (forms true) (fun _ => 0) 0 = _
      rw [pend M true 0 (by norm_num), if_pos rfl]
    have q : pendingExact ((input true).forms.map FrontPart.form) ((input true).e M) 0 = (2 : ℝ) ^ (-800 : ℤ) := by
      have z : (2 : ℝ) ^ (400 : ℤ) * (4 : ℝ) ^ (-600 : ℤ) = 2 ^ (-800 : ℤ) := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num, ← zpow_mul, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        norm_num
      rw [e_0]
      simp [input, forms, pendingExact, FrontPart.size, FrontPart.place, FrontPart.loss, FrontPart.expo, Sform,
        Tform, val_float64Zero]
      have w : (f64 ((2 : ℝ) ^ 400)).val = 2 ^ 400 := f64_val (by exact_mod_cast f400)
      rw [w]
      simpa using z
    rw [p, q, f64_val f900]
    exact zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
  · have t := h Tform (by simp [input, forms]) 0 (by change 0 < 1; norm_num)
    rw [e_0] at t
    have v : (Tform.sur 0).val = 2 ^ (400 : ℤ) := f64_val f400
    rcases t with t | t
    · change -304 ≤ (-600 : ℤ) - 0 at t
      omega
    · rw [v] at t
      exact absurd t (not_le.2 (zpow_lt_zpow_right₀ (by norm_num) (by norm_num)))
  · unfold StoredForm.exponent at h
    rw [e_0] at h
    change -700 ≤ (-600 - 0) - 92 + (-600 - 0 : ℤ) at h
    omega

end elimination.packed_run

/-! ## Axioms -/

#print axioms elimination.packed_run.RunCore.pendfin
#print axioms elimination.packed_run.stored_finite
#print axioms elimination.packed_run.witness
#print axioms elimination.packed_run.no_underflow_needed
#print axioms elimination.packed_run.run_not_empty
#print axioms elimination.packed_run.RunTests.toRun
#print axioms elimination.packed_run.no_underflow_of_exponents
