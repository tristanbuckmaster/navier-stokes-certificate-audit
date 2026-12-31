import Audit.Common.GapDenseMeets
import Audit.Common.GapQuantGrid

/-!
# The dense front with all calls given: kernels, `crt_tile`, `to_integers`

`GapDenseMeets.lean` fills the six kernel fields of `Calls` and keeps `sub` (`crt_tile`) and `quant` (`to_integers`)
as parameters with their contracts. Here they are filled in too: `calls90` is `calls` with `sub := crtSub`
(`GapSubEntry.lean`: what one entry of a `crt_tile` run without report leaves) and `quant := quantRun`
(`GapQuantGrid.lean`), for the plan of the program (`choose_moduli(180, cx)`).
* `meets90`: `Meets` with the grid `2^-90`. **No contract of a called function is assumed.**
* `turn_dense90`: one turn of a dense front with `calls90`.

Not proved here: that `calls90` is what the program calls; in particular that `diagonal`, `panel`, `update` and
`_dense_schur` hand to `crt_tile` and `to_integers` the slices the model means (`residual_entries`, `update_front`
give the statements per call, with the layout as hypotheses).
-/

open NSOrbit NSOrbit.KitFloat Common
open elimination.factor elimination.numeric
open arith.residue_product
open Common.GapSub (crtSub quantRun OnGrid)

namespace Common.GapDense

/-- The kind of the run and the flag `cx` of the program. -/
def cxFlag : Kind → Bool
  | .real => false
  | .complex => true

/-- The calls of a dense front, all of them given. -/
noncomputable def calls90 (M : ArithModel) (κ : Kind) (r : List (ℕ × ℕ)) (nChan : ℕ) : eliminate_fronts.Calls κ :=
  calls M (crtSub M κ) (quantRun M (cxFlag κ) r) 512 nChan

lemma onGrid_zero : OnGrid 0 := ⟨0, 0, by simp, by simp⟩

/-- **`Calls.Meets` with every function given.** -/
theorem meets90 (M : ArithModel) (κ : Kind) {r : List (ℕ × ℕ)} (run : r ∈ choose_moduli 180 (cxFlag κ))
    (nChan : ℕ) :
    (calls90 M κ r nChan).Meets OnGrid :=
  meets_of_kernels M (crtSub M κ) (quantRun M (cxFlag κ) r) 512 nChan OnGrid onGrid_zero
    (Common.GapSub.crtSub_oneSub M κ) (Common.GapSub.crtSub_real M κ)
    (Common.GapSub.quantRun_quantised M run) (by norm_num)

/-- **One turn of a dense front with the calls of the program.** `sup`: what is gathered
(`gap_gather.supplied`). `rescales`: `gap_gather.rescales`. The other hypotheses are facts of the call. -/
theorem turn_dense90 (M : ArithModel) (cx : Bool) {κ : Kind} (cx_eq : cx = true ↔ κ = .complex)
    {r : List (ℕ × ℕ)} (run : r ∈ choose_moduli 180 (cxFlag κ)) (nChan : ℕ)
    (k m : ℕ) (kpos : 0 < k) (k16 : k ≤ 65536) (n22 : k + m < 2 ^ 22)
    (rescale : PairMat κ m m → Prog ((Fin m → ℤ) × PairMat κ m m)) (rescales : eliminate_fronts.Rescales rescale)
    (ids : Fin (k + m) → ℕ) (δ : Float64Val) (δfin : δ.IsFin) (g : eliminate_fronts.Gathered κ)
    (sup : eliminate_fronts.Supplied M (k + m) g) (s : eliminate_fronts.Left)
    (out : s ∈ eliminate_fronts.turn_dense M cx (calls90 M κ r nChan) k m rescale ids δ g) :
    s.Good ∧ ∀ x : ℕ → ℂ, s.piv x + s.value x ≤ Cells.qf (g.matrix (k + m)) (x ∘ ids) + s.neg x :=
  turn_dense_kernels M cx cx_eq (crtSub M κ) (quantRun M (cxFlag κ) r) 512 nChan OnGrid onGrid_zero
    (Common.GapSub.crtSub_oneSub M κ) (Common.GapSub.crtSub_real M κ)
    (Common.GapSub.quantRun_quantised M run) (by norm_num) k m kpos k16 n22 rescale rescales ids δ δfin g sup s out

end Common.GapDense

#print axioms Common.GapDense.meets90
#print axioms Common.GapDense.turn_dense90
