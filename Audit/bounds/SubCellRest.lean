import Audit.bounds.SubCellAngle

/-!
# `_sub_cell_suprema`: definition of the other arrays (lines 275-280, 639-723)

Definitions only: the single-case minimum of `field_bound`, `lam`, `strain_opnorm`, `V_plus`, `V_minus`,
`gradomega_unscaled`, `ok`. The maxima over the samples (`at_node`, `at_dev`, `at_centre`, `at_a2`) are arguments.
Defined elsewhere: `fac_fine` and `err_ctr` (`fineCount`, `errCtr` in `SubCellFull.lean`), `w2` (`SubCellSpeedRound.lean`),
the sums `r1`, `r2` of the cut errors (`SpeedCut` in `SubCellSpeed.lean`).
No theorem of this file.
-/

open NSOrbit NSOrbit.KitFloat Common Assume

namespace bounds.second_model_suprema.SubCell

open bounds.second_model_suprema

variable (M : ArithModel) {nh nct ncx : ℕ} (D : Data nh nct ncx)

/-- A number `1 + x` of Python. -/
noncomputable def onePlus (x : ℝ) : Float64Val := M.add_rn float64One (lit M x)

/-- `ehlich_zeller(fac1 * v, 0., e1, e2)`. -/
noncomputable def ezF (zt zx fac1 v e1 e2 : Float64Val) : Float64Val :=
  ez M zt zx (M.mul_rn fac1 v) float64Zero e1 e2

/-- `centred_bound` (lines 639-640). `ctr` is `err_ctr`. -/
noncomputable def centredBound (zt zx fac1 fine atC atD e0 ctr e1 e2 : Float64Val) : Float64Val :=
  M.add_rn (M.mul_rn fine (M.add_rn (M.mul_rn atC (onePlus M (1 / 10 ^ 11))) ctr))
    (ezF M zt zx fac1 (M.add_rn (M.add_rn (M.mul_rn atD (onePlus M (1 / 10 ^ 11))) e0) ctr) e1 e2)

/-- `field_bound` when `single` is true (lines 635-643). -/
noncomputable def fieldSingle (zt zx fac1 fac2 an a2 fine atC atD e0 ctr e1 e2 out : Float64Val) :
    Prog Float64Val := do
  let m ← tmin ![ez M zt zx (sampledArg M fac1 fac2 an a2 e0) float64Zero e1 e2,
    centredBound M zt zx fac1 fine atC atD e0 ctr e1 e2]
  pure (M.add_rn m out)

/-- `lam_bound` (lines 653-656). -/
noncomputable def lamBound (la mu : Float64Val) (form : Float64Val → Float64Val) (extra : Float64Val) :
    Prog Float64Val := do
  let spread := M.mul_rn (lit M (2 / 10 ^ 7)) (M.add_rn la.abs mu.abs)
  let c ← Assume.torch.maximum (M.add_rn la mu) float64Zero
  pure (M.add_rn (M.add_rn (tdivN M (M.sub_rn la mu) (lit M 2)) spread)
    (form (M.add_rn (M.add_rn (M.mul_rn (tdivN M c (lit M 2)) (onePlus M (1 / 10 ^ 11))) spread) extra)))

/-- What `lam` and `strain_opnorm` read. `la`, `mu` are `at_node['lam_max']`, `at_node['lam_min']`.
Here `a2` is `a_gw`, the entry `gradW` of `err_a2` (line 651), not `at_a2`; `e0`, `e1`, `e2` are `e_gw`. -/
structure LamIn where
  zt : Float64Val
  zx : Float64Val
  fac1 : Float64Val
  la : Float64Val
  mu : Float64Val
  e0 : Float64Val
  e1 : Float64Val
  e2 : Float64Val
  a2 : Float64Val
  out : Float64Val

/-- Lines 658-663: `(lam, strain_opnorm)` before the single case. -/
noncomputable def lamStrain (x : LamIn) : Prog (Float64Val × Float64Val) := do
  let lb ← lamBound M x.la x.mu (fun v => ezF M x.zt x.zx x.fac1 v x.e1 x.e2) (M.add_rn x.e0 x.a2)
  let lam ← Assume.torch.maximum (M.add_rn lb x.out) float64Zero
  let top ← Assume.torch.maximum x.la x.mu
  let op := M.add_rn (M.mul_rn (M.add_rn top x.a2) (onePlus M (4 / 10 ^ 7))) x.e0
  let strain := M.add_rn (ezF M x.zt x.zx x.fac1 op x.e1 x.e2) x.out
  let lam' ← tmin ![lam, strain]
  pure (lam', strain)

/-- Lines 664-669, the single case. -/
noncomputable def lamStrainSingle (x : LamIn) (fine lac muc dev ctr : Float64Val) (first : Float64Val × Float64Val) :
    Prog (Float64Val × Float64Val) := do
  let devS := ezF M x.zt x.zx x.fac1
    (M.add_rn (M.add_rn (M.mul_rn dev (onePlus M (4 / 10 ^ 7))) x.e0) ctr) x.e1 x.e2
  let lamC ← lamBound M lac muc (fun v => M.mul_rn fine v) ctr
  let second ← Assume.torch.maximum (M.add_rn (M.add_rn lamC devS) x.out) float64Zero
  let lam ← tmin ![first.1, second]
  let top ← Assume.torch.maximum lac muc
  let opC := M.add_rn (M.mul_rn top (onePlus M (4 / 10 ^ 7))) ctr
  let strain ← tmin ![first.2, M.add_rn (M.add_rn (M.mul_rn fine opC) devS) x.out]
  pure (lam, strain)

/-! ## `V_plus`, `V_minus` (lines 680-701) -/

/-- `tail_w1` of one label, lines 681-683. `g` is `geo(n_t)`. -/
noncomputable def tailW1 (T : Tables) (maj : Fin 24 → Maj) (g : Fin 7 → Float64Val) : Prog Float64Val := do
  let ts2 := fun j => M.mul_rn (T.et j).t_up (M.mul_rn (T.et j).s_up (T.et j).s_up)
  let m ← Prog.each fun i : Fin 3 => minTail M (fun j => M.mul_rn ((maj (comp 0 i)).t j) (ts2 j)) g
  rss M fun i => M.mul_rn (m i) (maj (comp 0 i)).fqSeg

/-- `tail_y1`, line 685. -/
noncomputable def tailY1 (T : Tables) (g : Fin 7 → Float64Val) : Prog Float64Val := do
  let m ← tmin fun j => M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn (lit M 2) D.L0) (T.et j).t_up) (cFrame M D)) (g j)
  pure (M.mul_rn m (ru1 M))

/-- `tail_y2`, lines 686-688. -/
noncomputable def tailY2 (T : Tables) (g : Fin 7 → Float64Val) : Prog Float64Val := do
  let q ← Prog.each fun j => Assume.torch.maximum (T.ex j).q_up (T.ex j).x_up
  let m ← tmin fun j => M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn (lit M 2) D.L0) (cFrame M D)) (q j)) (g j)
  pure (M.mul_rn (M.mul_rn (M.mul_rn m D.tb) (ru1 M)) (lit M (14143 / 10000)))

/-- `bound_v` of lines 693-694. `errA` is `err_a2['W']`, `r1`, `r2` the two cut errors. -/
noncomputable def vBound (zt zx fac1 an errA e0 w2 r1 r2 : Float64Val) : Float64Val :=
  ezF M zt zx fac1
    (M.add_rn (M.add_rn (M.mul_rn (M.add_rn an (M.mul_rn errA w2)) (onePlus M (1 / 10 ^ 11))) (M.mul_rn e0 w2))
      (M.mul_rn (lit M (1 / 10 ^ 12)) D.L0)) r1 r2

/-- `centred` of lines 696-698. -/
noncomputable def vCentred (zt zx fac1 fine atC atD e0 ctr w2 r1 r2 : Float64Val) : Float64Val :=
  let pay := M.mul_rn (lit M (1 / 10 ^ 12)) D.L0
  M.add_rn (M.mul_rn fine
      (M.add_rn (M.add_rn (M.mul_rn atC (onePlus M (1 / 10 ^ 11))) (M.mul_rn ctr w2)) pay))
    (ezF M zt zx fac1 (M.add_rn (M.add_rn (M.mul_rn atD (onePlus M (1 / 10 ^ 11)))
      (M.mul_rn (M.add_rn e0 ctr) w2)) pay) r1 r2)

/-- Lines 700-701: the smaller of the two ways. `bv` is `bound_v` (after the single case the smaller with `centred`). -/
noncomputable def vSpeed (bv outW w2 wsup : Float64Val) : Prog Float64Val :=
  tmin ![M.add_rn bv (M.mul_rn outW w2),
    M.add_rn (M.mul_rn (M.sub_rn float64One D.ta) wsup) (frameSpeed M D)]

/-! ## `gradomega_unscaled` (lines 704-720) -/

/-- `(1 - t) ** 3 / (L0 * L0 * t)` at one node (line 715). -/
noncomputable def unscFactor (t : Float64Val) : Prog Float64Val := do
  let c ← powc (M.sub_rn float64One t) (lit M 3)
  pure (M.div_rn c (M.mul_rn (M.mul_rn D.L0 D.L0) t))

/-- The four numbers `(node_u, rnd_u, gt, gx)` of one label. `un` are the majorants without the powers of `SCALING`.
`A` are the amplitudes of `∇ω` from the second call of `amplitudes` (line 714), which takes all nodes in `θ` at once;
its rounded numbers need not be those of the first call. `eval_err` is that of the first. -/
noncomputable def unscaledParts {m n : ℕ} (tn : Fin m → Float64Val) (L : Label m n)
    (A : Fin 9 → Amp m n) (un : Fin 24 → Maj) : Prog (Float64Val × Float64Val × Float64Val × Float64Val) := do
  let gt ← do
    let mt ← Prog.each fun i : Fin 9 => minTail M (un (comp 3 i)).t L.gT
    let r ← rss M fun i => M.mul_rn (mt i) (un (comp 3 i)).fqSeg
    pure (M.mul_rn r (ru1 M))
  let gx ← do
    let mx ← Prog.each fun i : Fin 9 => minTail M (un (comp 3 i)).x L.gX
    let r ← rss M fun i => M.mul_rn (mx i) (un (comp 3 i)).ftSeg
    pure (M.mul_rn r (ru1 M))
  let unsc ← Prog.each fun p => unscFactor M D (tn p)
  let md ← Prog.each fun i : Fin 9 => Prog.each fun k : Fin (m * n) =>
    let pr := finProdFinEquiv.symm k
    cmod (cscale M ((A i).amp pr.1 pr.2) (unsc pr.1))
  let nodeR ← Prog.each fun k : Fin (m * n) => rss M fun i => md i k
  let nodeU ← Assume.torch.max nodeR
  let ftu ← Prog.each fun i : Fin 9 => Assume.torch.max fun p => M.mul_rn ((A i).ft p) (unsc p)
  let fqm ← Prog.each fun i : Fin 9 => Assume.torch.max (A i).fq
  let rndU ← rss M fun i => M.mul_rn (M.mul_rn (L.evalErr (comp 3 i)) (ftu i)) (fqm i)
  pure (nodeU, rndU, gt, gx)

/-- The number of one label before the sum with `weight`. -/
noncomputable def unscaledLabel (zt zx : Float64Val) {m n : ℕ} (tn : Fin m → Float64Val) (L : Label m n)
    (A : Fin 9 → Amp m n) (un : Fin 24 → Maj) : Prog Float64Val := do
  let x ← unscaledParts M D tn L A un
  pure (ez M zt zx x.1 x.2.1 x.2.2.1 x.2.2.2)

/-- `gradomega_unscaled`: zero if `t0 ≠ 0`. -/
noncomputable def unscaled (perLabel : Fin nh → Float64Val) : Prog Float64Val :=
  open Classical in
  if D.t0.IsFin ∧ D.t0.val = 0 then weighted M D Finset.univ perLabel else pure float64Zero

/-! ## The result -/

/-- The ten arrays, for one sub-cell. -/
structure Pot where
  omega_sup : Float64Val
  gradomega_sup : Float64Val
  gradomega_nonmean_sup : Float64Val
  g0 : Float64Val
  lam : Float64Val
  strain_opnorm : Float64Val
  W_sup : Float64Val
  V_plus : Float64Val
  V_minus : Float64Val
  gradomega_unscaled : Float64Val

/-- `ok` (lines 722-723): seven of the ten are finite. -/
def Ok (q : Pot) : Prop :=
  q.lam.IsFin ∧ q.omega_sup.IsFin ∧ q.gradomega_sup.IsFin ∧ q.gradomega_nonmean_sup.IsFin ∧ q.g0.IsFin ∧
    q.V_plus.IsFin ∧ q.V_minus.IsFin

/-- The branch without labels (lines 275-280). -/
noncomputable def noLabel : Pot :=
  ⟨float64Zero, float64Zero, float64Zero, float64Zero, float64Zero, float64Zero, float64Zero, frameSpeed M D,
    frameSpeed M D, float64Zero⟩

end bounds.second_model_suprema.SubCell
