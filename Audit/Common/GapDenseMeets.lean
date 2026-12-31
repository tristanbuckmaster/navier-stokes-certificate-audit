import Audit.elimination.numeric
import Audit.Common.GapDenseSums
import Audit.Common.GapDenseScale
import Audit.Common.GapDenseShift

/-!
# The calls of a dense front with pivots, filled with the kernels

`eliminate_fronts.Calls` (`numeric.lean`) has eight called functions. `calls M sub quant block nChan` fills the six that
are kernels of `arith/kernels/front_kernels.lean` with the models of their wrappers: `abs_sums` with low words
(`GapDenseSums.lean`) and without (`SweepLinkAbs.lean`), `scale_pow2` (`GapDenseScale.lean`), `add_to_diagonal`
(`GapDenseShift.lean`). `sub` (`crt_tile`) and `quant` (`to_integers`) are parameters: their contracts `OneSub`,
`OneSubReal`, `Quantised` are not proved here.

Proved:
* `meets_of_kernels`: `Meets` for `calls`, real and complex;
* `turn_dense_kernels`: one turn of the loop with these calls, with `eliminate_fronts.Supplied` in place of the
  premise on the diagonal (`assemble_imzero`);
* `contract_kernels`: the theorem of the loop over the fronts in which each dense front calls the kernels.

The kernel models assume: no report is lost (`Assumptions.md`, section 8, N27 (e); `scale`), N2 (`abs_sums`), the memory layout, sizes and
exponents that are C ints. The example at the end shows only that the hypotheses of `meets_of_kernels` can hold
together, with data that are 0; the examples with other data are in the files of the kernels (none for `absRectP`, and
none for the theorem of the loop).
-/

open NSOrbit NSOrbit.KitFloat Common
open elimination.factor elimination.numeric
open elimination.kernels.factor (extend_add)

namespace Common.GapDense

/-- The calls of a dense front with the kernels of the program. -/
noncomputable def calls (M : ArithModel) {κ : Kind} (sub : ℂ → PairOf κ → Prog (PairOf κ))
    (quant : ℕ → ℕ → ℕ → ℕ → Prog ((ℕ → ℕ → ℂ) × (ℕ → Float64Val))) (block nChan : ℕ) :
    eliminate_fronts.Calls κ :=
  { sub := sub
    absSameP := absSameP M
    absRectP := absRectP M
    absSame := Common.SweepLink.absSame M
    absRect := Common.SweepLink.absRect M
    quant := quant
    scale := scale M
    shift := shift M
    block := block
    nChan := nChan }

/-- **All fields of `Calls.Meets`** from the theorems about the kernels. `good0`, `hsub`, `hreal`, `hq` are the facts
about `crt_tile` and `to_integers`; `block_pos`: the program's `block` is 512. -/
theorem meets_of_kernels (M : ArithModel) {κ : Kind} (sub : ℂ → PairOf κ → Prog (PairOf κ))
    (quant : ℕ → ℕ → ℕ → ℕ → Prog ((ℕ → ℕ → ℂ) × (ℕ → Float64Val))) (block nChan : ℕ) (good : ℂ → Prop)
    (good0 : good 0) (hsub : OneSub sub) (hreal : OneSubReal sub) (hq : Quantised good quant) (block_pos : 0 < block) :
    (calls M sub quant block nChan).Meets good :=
  { good0 := good0
    hsub := hsub
    hreal := hreal
    hq := hq
    hsameP := absSameP_spec M κ
    hrectP := absRectP_spec M κ
    habs := Common.SweepLink.absSame_spec M κ
    habr := Common.SweepLink.absRect_spec M κ
    hscale := scales M κ
    hshift := shift_shifts M κ
    block_pos := block_pos }

/-- The diagonal of an assembled front has imaginary words 0, if every number added there has (`Supplied.real_diag`).
It does not need the diagonal to be finite. -/
theorem assemble_imzero (M : ArithModel) {κ : Kind} (n : ℕ) (g : eliminate_fronts.Gathered κ)
    (real_diag : ∀ i, ∀ x ∈ g.adds i i, ∀ c : Fin (eliminate_fronts.parts κ), (c : ℕ) ≠ 0 →
      x c = (float64Zero, float64Zero))
    (T : ℕ → ℕ → Fin (eliminate_fronts.parts κ) → Float64Val × Float64Val)
    (out : T ∈ eliminate_fronts.assemble M n g.adds g.forms g.p) (i : ℕ) :
    ImZero (eliminate_fronts.word (T i i)) := by
  have step : extend_add M float64Zero float64Zero float64Zero float64Zero = (float64Zero, float64Zero) := by
    obtain ⟨h', l', e⟩ : ∃ h' l', extend_add M float64Zero float64Zero float64Zero float64Zero = (h', l') :=
      ⟨_, _, rfl⟩
    have z : elimination.kernels.factor.OnGrid (-1074) float64Zero.val := ⟨0, by simp [val_float64Zero]⟩
    have low : |float64Zero.val| ≤ u * |float64Zero.val| := by
      rw [val_float64Zero, abs_zero, mul_zero]
    have low' : |float64Zero.val| ≤ u * |float64Zero.val| + (2 : ℝ) ^ (-1074 : ℤ) :=
      low.trans (le_add_of_nonneg_right (by positivity))
    have c := (elimination.kernels.factor.extend_add.contract M e le_rfl (fun _ => z) (fun _ => z) (fun _ => z)
      (fun _ => z) (fun _ _ => low) (fun _ _ => low')).2.2.2.2.2 rfl rfl rfl rfl
    rw [e, c.1, c.2]
  have sum : ∀ c : Fin (eliminate_fronts.parts κ), (c : ℕ) ≠ 0 →
      entry_sum M (g.adds i i) c = (float64Zero, float64Zero) := by
    intro c c0
    unfold entry_sum
    have all : ∀ (L : List (Fin (eliminate_fronts.parts κ) → Float64Val × Float64Val))
        (T0 : Fin (eliminate_fronts.parts κ) → Float64Val × Float64Val), T0 c = (float64Zero, float64Zero) →
        (∀ x ∈ L, x c = (float64Zero, float64Zero)) → (L.foldl (add_step M) T0) c = (float64Zero, float64Zero) := by
      intro L
      induction L with
      | nil => exact fun _ h _ => h
      | cons x L ih =>
        intro T0 h0 hL
        refine ih _ ?_ fun y hy => hL y (List.mem_cons_of_mem _ hy)
        unfold add_step
        rw [h0, hL x List.mem_cons_self]
        exact step
    exact all _ _ rfl fun x hx => real_diag i x hx c c0
  have entry : ∀ c : Fin (eliminate_fronts.parts κ), (c : ℕ) ≠ 0 → T i i c = (float64Zero, float64Zero) := by
    intro c c0
    unfold eliminate_fronts.assemble at out
    dsimp only at out
    by_cases empty : g.forms = []
    · rw [if_pos empty] at out
      have e := Prog.mem_pure.1 out
      rw [e]
      dsimp only
      rw [if_pos (le_refl i)]
      exact sum c c0
    · rw [if_neg empty] at out
      obtain ⟨after, -, e⟩ := out
      have e' := Prog.mem_pure.1 e
      rw [e']
      dsimp only
      rw [if_neg (fun q => c0 q.2.2), if_pos (le_refl i)]
      exact sum c c0
  cases κ with
  | real => trivial
  | complex =>
    have h1 := entry ⟨1, Nat.one_lt_two⟩ one_ne_zero
    have a : (T i i ⟨1, Nat.one_lt_two⟩).1 = float64Zero := by rw [h1]
    have b : (T i i ⟨1, Nat.one_lt_two⟩).2 = float64Zero := by rw [h1]
    exact ⟨a, b⟩

/-- **`turn_dense.spec` for the calls with the kernels**, real and complex. -/
theorem turn_dense_kernels (M : ArithModel) (cx : Bool) {κ : Kind} (cx_eq : cx = true ↔ κ = .complex)
    (sub : ℂ → PairOf κ → Prog (PairOf κ))
    (quant : ℕ → ℕ → ℕ → ℕ → Prog ((ℕ → ℕ → ℂ) × (ℕ → Float64Val))) (block nChan : ℕ) (good : ℂ → Prop)
    (good0 : good 0) (hsub : OneSub sub) (hreal : OneSubReal sub) (hq : Quantised good quant) (block_pos : 0 < block)
    (k m : ℕ) (kpos : 0 < k) (k16 : k ≤ 65536) (n22 : k + m < 2 ^ 22)
    (rescale : PairMat κ m m → Prog ((Fin m → ℤ) × PairMat κ m m)) (rescales : eliminate_fronts.Rescales rescale)
    (ids : Fin (k + m) → ℕ) (δ : Float64Val) (δfin : δ.IsFin) (g : eliminate_fronts.Gathered κ)
    (sup : eliminate_fronts.Supplied M (k + m) g) (s : eliminate_fronts.Left)
    (out : s ∈ eliminate_fronts.turn_dense M cx (calls M sub quant block nChan) k m rescale ids δ g) :
    s.Good ∧ ∀ x : ℕ → ℂ, s.piv x + s.value x ≤ Cells.qf (g.matrix (k + m)) (x ∘ ids) + s.neg x :=
  eliminate_fronts.turn_dense.spec M cx cx_eq (calls M sub quant block nChan) good
    (meets_of_kernels M sub quant block nChan good good0 hsub hreal hq block_pos) k m kpos k16 n22 rescale rescales ids
    δ δfin g sup s out

/-- `Task.Facts` with the dense fronts calling the kernels: in place of `C.Meets`, that the six kernel fields of `C`
are the models and that `sub` and `quant` meet their contracts. -/
def KernelFacts (M : ArithModel) (cx : Bool) {κ : Kind} :
    eliminate_fronts.Task κ → List eliminate_fronts.Left → Prop
  | .dense k m C rescale _ δ gather, kids =>
    0 < k ∧ k ≤ 65536 ∧ k + m < 2 ^ 22 ∧ δ.IsFin ∧ C = calls M C.sub C.quant C.block C.nChan ∧
      (∃ good : ℂ → Prop, good 0 ∧ OneSub C.sub ∧ OneSubReal C.sub ∧ Quantised good C.quant) ∧ 0 < C.block ∧
      eliminate_fronts.Rescales rescale ∧ eliminate_fronts.Supplied M (k + m) (gather kids)
  | t@(.none ..), kids => t.Facts M cx kids
  | t@(.packed ..), kids => t.Facts M cx kids

/-- One turn under `KernelFacts`. -/
theorem turn_kernels (M : ArithModel) (cx : Bool) {κ : Kind} (cx_eq : cx = true ↔ κ = .complex)
    (t : eliminate_fronts.Task κ) (kids : List eliminate_fronts.Left) (facts : KernelFacts M cx t kids)
    (s : eliminate_fronts.Left) (out : s ∈ eliminate_fronts.turn M cx t kids) :
    s.Good ∧ ∀ x : ℕ → ℂ, s.piv x + s.value x ≤ t.energy kids x + s.neg x := by
  cases t with
  | none n rescale ids gather =>
    exact eliminate_fronts.turn.spec M cx cx_eq (.none n rescale ids gather) kids facts s out
  | packed k m ids δ gather =>
    exact eliminate_fronts.turn.spec M cx cx_eq (.packed k m ids δ gather) kids facts s out
  | dense k m C rescale ids δ gather =>
    obtain ⟨kpos, k16, n22, δfin, eC, ⟨good, good0, hsub, hreal, hq⟩, bpos, res, sup⟩ := facts
    have out' : s ∈ eliminate_fronts.turn_dense M cx (calls M C.sub C.quant C.block C.nChan) k m rescale ids δ
        (gather kids) := by
      rw [← eC]; exact out
    exact turn_dense_kernels M cx cx_eq C.sub C.quant C.block C.nChan good good0 hsub hreal hq bpos k m kpos k16 n22
      rescale res ids δ δfin (gather kids) sup s out'

/-- **`eliminate_fronts.contract` with the kernels**: the statement of the theorem of the loop with `KernelFacts` in
place of `Task.Facts`. -/
theorem contract_kernels (M : ArithModel) (cx : Bool) {κ : Kind} (cx_eq : cx = true ↔ κ = .complex)
    (nF : ℕ) (children : ℕ → List ℕ) (task : ℕ → eliminate_fronts.Task κ) (some_front : 0 < nF)
    (earlier : ∀ f < nF, ∀ g ∈ children f, g < f)
    (once : ((List.range nF).flatMap children).Perm (List.range (nF - 1)))
    (x : ℕ → ℂ) (leaf : ℕ → ℝ) (done : ℕ → eliminate_fronts.Left)
    (out : done ∈ eliminate_fronts nF children (fun f kids => eliminate_fronts.turn M cx (task f) kids)
      eliminate_fronts.Left.empty)
    (facts : ∀ f < nF, KernelFacts M cx (task f) ((children f).map done))
    (represents : ∀ f < nF, (task f).energy ((children f).map done) x
      = leaf f + ((children f).map fun g => (done g).value x).sum) :
    (∀ f < nF, (done f).Good) ∧
    (∑ f ∈ Finset.range nF, (done f).piv x) + (done (nF - 1)).value x
      ≤ (∑ f ∈ Finset.range nF, leaf f) + ∑ f ∈ Finset.range nF, (done f).neg x := by
  have each := eliminate_fronts.each_turn nF children _ _ earlier done out
  have turns := fun f h => turn_kernels M cx cx_eq (task f) _ (facts f h) (done f) (each f h)
  refine ⟨fun f h => (turns f h).1, ?_⟩
  refine eliminate_fronts.telescope nF children leaf (fun s => s.value x) (fun s => s.neg x) (fun s => s.piv x)
    some_front once done fun f h => ?_
  rw [← represents f h]
  exact (turns f h).2 x

/-- The hypotheses of `meets_of_kernels` hold together for some `sub` and `quant`: a subtraction that is only defined
at `0 - 0`, and a candidate factor 0. (`crt_tile` and `to_integers` themselves are not used here.) -/
example (M : ArithModel) : ∃ (sub : ℂ → PairOf .real → Prog (PairOf .real))
    (quant : ℕ → ℕ → ℕ → ℕ → Prog ((ℕ → ℕ → ℂ) × (ℕ → Float64Val))),
    (calls M sub quant 512 1).Meets fun z => z = 0 := by
  set zp : PairOf .real := ⟨float64Zero, float64Zero⟩ with hzp
  refine ⟨fun Z V => Prog.any fun W => Z = 0 ∧ V = zp ∧ W = zp,
    fun _ _ _ _ => Prog.any fun q => q = (fun _ _ => 0, fun _ => float64Zero),
    meets_of_kernels M _ _ 512 1 _ rfl ?_ (fun _ _ _ _ _ _ => trivial) ?_ (by norm_num)⟩
  · intro Z V _ W hW
    obtain ⟨rfl, rfl, rfl⟩ := hW
    have zpv : zp.val = 0 := by
      change ((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) = 0
      simp
    refine ⟨fun _ => ⟨trivial, by
      change |(0 : ℝ)| ≤ u * |(0 : ℝ)|
      simp⟩, fun _ => ⟨⟨trivial, trivial⟩, ?_⟩⟩
    rw [zpv, sub_zero, sub_zero]
    have h0 : abs1 (0 : ℂ) = 0 := by simp [abs1]
    rw [h0]
    have a : (0 : ℝ) ≤ NumOf.size zp.hi := NumOf.size_nonneg _
    have b : (0 : ℝ) ≤ NumOf.size zp.lo := NumOf.size_nonneg _
    have p : (0 : ℝ) ≤ 2 ^ (-151 : ℤ) := zpow_nonneg zero_le_two _
    exact add_nonneg (mul_nonneg (by positivity) a) (mul_nonneg p (add_nonneg (add_nonneg (by simp) a) b))
  · intro _ _ _ _ q hq i _
    obtain rfl := hq
    exact ⟨fun _ _ => rfl, by simp, trivial, val_float64Zero.symm.le, by simp [val_float64Zero]⟩

end Common.GapDense

#print axioms Common.GapDense.meets_of_kernels
#print axioms Common.GapDense.assemble_imzero
#print axioms Common.GapDense.turn_dense_kernels
#print axioms Common.GapDense.contract_kernels
