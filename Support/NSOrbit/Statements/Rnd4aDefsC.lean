import NSOrbit.Statements.Rnd4aDefsA
import NSOrbit.Statements.Rnd4aDefsB

open scoped BigOperators Classical

namespace NSOrbit

namespace Rnd4a

variable (M : ArithModel) (Lb : ArithLibsV5)

noncomputable def cfn1 (ex hl : ℂ → ℂ) (a : CNum) : CNum :=
  let args : Fin 2 → FExpr := ![a.re, a.im]
  ⟨.fn (n := 2) (fun v => (ex ⟨v 0, v 1⟩).re) (fun v => (hl ⟨v 0, v 1⟩).re) args,
   .fn (n := 2) (fun v => (ex ⟨v 0, v 1⟩).im) (fun v => (hl ⟨v 0, v 1⟩).im) args⟩

noncomputable def cfn2 (ex hl : ℂ → ℂ → ℂ) (a b : CNum) : CNum :=
  let args : Fin 4 → FExpr := ![a.re, a.im, b.re, b.im]
  ⟨.fn (n := 4) (fun v => (ex ⟨v 0, v 1⟩ ⟨v 2, v 3⟩).re) (fun v => (hl ⟨v 0, v 1⟩ ⟨v 2, v 3⟩).re) args,
   .fn (n := 4) (fun v => (ex ⟨v 0, v 1⟩ ⟨v 2, v 3⟩).im) (fun v => (hl ⟨v 0, v 1⟩ ⟨v 2, v 3⟩).im) args⟩

def cadd (a b : CNum) : CNum := ⟨a.re + b.re, a.im + b.im⟩
def csub (a b : CNum) : CNum := ⟨a.re - b.re, a.im - b.im⟩
def cscaleL (s : FExpr) (a : CNum) : CNum := ⟨s * a.re, s * a.im⟩
def cscaleR (a : CNum) (s : FExpr) : CNum := ⟨a.re * s, a.im * s⟩
def cscaleDiv (a : CNum) (s : FExpr) : CNum := ⟨a.re / s, a.im / s⟩
def cscaleDivTwo (a : CNum) (s : FExpr) : CNum := ⟨FExpr.divTwo a.re s, FExpr.divTwo a.im s⟩
def cOfReal (x : FExpr) : CNum := ⟨x, 0⟩
def cOfImag (y : FExpr) : CNum := ⟨0, y⟩
noncomputable def csinE (site : ℕ) (a : CNum) : CNum := cfn1 Complex.sin (Lb.csin site) a
noncomputable def ccosE (site : ℕ) (a : CNum) : CNum := cfn1 Complex.cos (Lb.ccos site) a
noncomputable def cexpE (site : ℕ) (a : CNum) : CNum := cfn1 Complex.exp (Lb.cexp site) a
noncomputable def cmulLib (site : ℕ) (a b : CNum) : CNum := cfn2 (· * ·) (Lb.cmul site) a b
noncomputable def cdivLib (site : ℕ) (a b : CNum) : CNum := cfn2 (· / ·) (Lb.cdiv site) a b
noncomputable def cangleE (site : ℕ) (a : CNum) : FExpr :=
  FExpr.fn2 (fun x y => Complex.arg ⟨x, y⟩) (fun x y => Lb.cangle site ⟨x, y⟩) a.re a.im

noncomputable def PROJ_TOL : FExpr := FExpr.lit (1 / 10 ^ 12)
def twiceOffMean (j l : ℤ) : ℕ := if j = 0 ∧ l = 0 then 1 else 2

noncomputable def upperAny (b : RealBall) : FExpr := (b.hi + FExpr.abs b.lo + b.rad) * ROUND_UP
def upperAnyNonneg (b : RealBall) : Prop := leF float64Zero ((upperAny b).eval M)

structure DegTuple where
  (nt pt ps pd nx py pv : ℤ)
  deriving DecidableEq

namespace DegTuple
def zero : DegTuple := ⟨0, 0, 0, 0, 0, 0, 0⟩
def add (a b : DegTuple) : DegTuple :=
  ⟨a.nt + b.nt, a.pt + b.pt, a.ps + b.ps, a.pd + b.pd, a.nx + b.nx, a.py + b.py, a.pv + b.pv⟩
def neg (a : DegTuple) : DegTuple := ⟨-a.nt, -a.pt, -a.ps, -a.pd, -a.nx, -a.py, -a.pv⟩

def join (a b : DegTuple) : DegTuple :=
  let (pt, ps, py, pv, pd) := (min a.pt b.pt, min a.ps b.ps, min a.py b.py, min a.pv b.pv, max a.pd b.pd)
  let nt := max (a.nt + (a.pt - pt) + (a.ps - ps) + 2 * (pd - a.pd))
                (b.nt + (b.pt - pt) + (b.ps - ps) + 2 * (pd - b.pd))
  let nx := max (a.nx + (a.py - py) + (a.pv - pv)) (b.nx + (b.py - py) + (b.pv - pv))
  ⟨nt, pt, ps, pd, nx, py, pv⟩

def joinOpt : Option DegTuple → Option DegTuple → Option DegTuple
  | none, b => b | a, none => a | some a, some b => some (join a b)

def T (e : DegTuple) : ℤ := e.nt + e.pt + e.ps - 2 * e.pd
def Tx (e : DegTuple) : ℤ := e.nx + e.py + e.pv
end DegTuple

inductive LeafSym where
  | x | q | r | K | K1 | K2 | Z0 | w | kk | ki | co | bb
  deriving DecidableEq

def leafDeg : LeafSym → DegTuple
  | .x => ⟨0, 0, 0, 0, 1, 0, 0⟩
  | .q => ⟨0, 0, 0, 0, 0, 1, 1⟩
  | .r => ⟨0, 1, -1, 0, 0, 0, 0⟩
  | .K => ⟨0, 2, 0, 1, 0, 0, 0⟩
  | .K1 => ⟨0, 2, 2, 2, 0, 0, 0⟩
  | .K2 => ⟨2, 2, 2, 3, 0, 0, 0⟩
  | .Z0 => ⟨0, 0, 2, 1, 0, 0, 0⟩
  | _ => DegTuple.zero

def chiDeg (d : ℤ) (idx : Fin 4) : DegTuple :=
  ⟨d + (match idx with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 0), 0, 0, 0, 0, 0, 0⟩

def jetDeg (atLeftEnd : Bool) (degT degX vanish e0 e1 powX powQ : ℤ) (a : Fin 7) (b : ℤ) :
    DegTuple :=
  let v := min (if atLeftEnd then vanish else 0) degT
  let gain : ℤ := if ((a = 4 ∨ a = 5) ∧ e1 = 1) ∨ (a = 6 ∧ e1 = 2) then 1 else 0
  let da : ℤ := match a with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 1 | 5 => 2 | 6 => 1
  let (nt, pt, ps) := (degT + da - gain - v, e0 + v, e1 + gain)
  if powQ < b then ⟨nt, pt, ps, 0, max (degX + powX + 2 * powQ - b) 0, 0, 0⟩
  else ⟨nt, pt, ps, 0, degX + powX + b, powQ - b, powQ - b⟩

inductive DegExpr (α : Type) where
  | symbol (s : α) | const | add (a b : DegExpr α) | mul (a b : DegExpr α) | inv (a : DegExpr α)

def countDegree {α : Type} (leaf : α → DegTuple) : DegExpr α → DegTuple
  | .symbol s => leaf s
  | .const => DegTuple.zero
  | .add a b => DegTuple.join (countDegree leaf a) (countDegree leaf b)
  | .mul a b => DegTuple.add (countDegree leaf a) (countDegree leaf b)
  | .inv a => DegTuple.neg (countDegree leaf a)

def weightRule (deg : DegTuple) (nw : ℤ) : (ℤ × ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) :=
  let (pt, ps) := (deg.pt + 2, deg.ps - 4)
  let mt := (max (-pt) 0, max (-ps) 0, deg.pd)
  let mx := (max (-deg.py) 0, max (-deg.pv) 0)
  let needT := deg.nt + max pt 0 + max ps 0 + (if mt.1 ≠ 0 ∨ mt.2.1 ≠ 0 ∨ mt.2.2 ≠ 0 then nw else 0)
  let needX := deg.nx + max deg.py 0 + max deg.pv 0 + (if mx.1 ≠ 0 ∨ mx.2 ≠ 0 then nw else 0)
  (mt, mx, (needT, needX))

def WeightRuleValid (atLeftEnd atRightEnd atLastX : Bool) (deg : DegTuple) (nw Nt Nx : ℤ) : Prop :=
  let (mt, mx, need) := weightRule deg nw
  0 ≤ deg.pd ∧ ¬ (mt.1 ≠ 0 ∧ atLeftEnd) ∧ ¬ (mt.2.1 ≠ 0 ∧ atRightEnd) ∧
    ¬ (mx.1 ≠ 0 ∧ atLastX) ∧ need.1 ≤ 2 * Nt - 1 ∧ need.2 ≤ 2 * Nx - 1

def roundedRule (nq need : ℤ) : ℤ := Int.fdiv (Int.fdiv need 2 + nq) nq * nq

def RangesNormsCellNodesTest (N : ℕ) : Prop := N * N ≤ 10 ^ 4

def RangesFieldLimits (deg e0 e1 kx kq : ℤ) : Prop :=
  deg ≤ 48 ∧ 0 ≤ e0 ∧ e0 ≤ 4 ∧ 0 ≤ e1 ∧ e1 ≤ 4 ∧ 0 ≤ kx ∧ kx ≤ 2 ∧ 0 ≤ kq ∧ kq ≤ 2

def gradFourthDeg (slot : Fin 16 → DegTuple) : DegTuple :=
  let sq (a : DegTuple) := a.add a
  let (x, q, rInv) := (leafDeg .x, leafDeg .q, (leafDeg .r).neg)
  let inner := (((sq ((slot 2).join (slot 3))).join (sq ((slot 15).join (slot 6)))).join
    ((sq (slot 4)).join (sq (slot 7))))
  let gs := ((((sq (slot 1)).join (q.add inner)).join
    (sq (((x.add (slot 3)).join (slot 0)).join (q.add (slot 5))))).join
    (sq ((x.add (slot 6)).join (q.add (slot 8))))).join
    ((sq ((slot 10).join (x.add (slot 6)))).join
      (sq (((slot 11).join (slot 0)).join (x.add (slot 3)))))
  let gradT := (rInv.add rInv).add gs
  gradT.add gradT

noncomputable def legendreExact (z : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => z
  | k + 2 => (((2 * (k + 1) + 1 : ℕ) : ℝ) * z * legendreExact z (k + 1)
      - ((k + 1 : ℕ) : ℝ) * legendreExact z k) / ((k + 2 : ℕ) : ℝ)

noncomputable def legendreStep (z : Float64Val) (k : ℕ) (pkm1 pk : Float64Val) : Float64Val :=
  M.mul_rn
    (M.sub_rn (M.mul_rn (M.mul_rn (heldReal ((2 * k + 1 : ℕ) : ℝ)) z) pk)
      (M.mul_rn (heldReal (k : ℝ)) pkm1))
    (M.div_rn OutsideFactsV2.oneFloat64 (heldReal ((k + 1 : ℕ) : ℝ)))

noncomputable def legendrePair (z : Float64Val) : ℕ → Float64Val × Float64Val
  | 0 => (float64One, z)
  | k + 1 => let prev := legendrePair z k; (prev.2, legendreStep M z (k + 1) prev.1 prev.2)

noncomputable def legendreVal (z : Float64Val) (n : ℕ) : Float64Val := (legendrePair M z n).1

def IsGaussOnCard {N : ℕ} (xExact wExact : Fin N → ℝ) (xHeld wHeld : Fin N → Float64Val) : Prop :=
  ∀ i, (xHeld i).IsFin ∧ (wHeld i).IsFin ∧ -1 ≤ xExact i ∧ xExact i ≤ 1 ∧ 0 ≤ wExact i ∧
    |(xHeld i).val - xExact i| ≤ 2 * u * |xExact i| ∧
    |(wHeld i).val - wExact i| ≤ 2 * u * |wExact i|

structure PieceSide where
  kind : Fin 3
  val : Float64Val

structure PolarPiece where
  (ring j K : ℕ)
  (th0 th1 : Float64Val)
  (lo hi : PieceSide)

noncomputable def edgeExact (s : PieceSide) (th : ℝ) : ℝ :=
  match s.kind with | 0 => s.val.val | 1 => s.val.val / Real.sin th | 2 => s.val.val / Real.cos th

noncomputable def edgeHeld (siteSin siteCos : ℕ) (s : PieceSide) (th : Float64Val) : Float64Val :=
  match s.kind with
  | 0 => s.val
  | 1 =>
      let sn := (FExpr.fn1 Real.sin (Lb.sin siteSin) (.leaf th)).eval M
      if ltF float64Zero sn then M.div_rn s.val sn else .posInf
  | 2 =>
      let cs := (FExpr.fn1 Real.cos (Lb.cos siteCos) (.leaf th)).eval M
      if ltF (roundRNVal M.rn M.rn_mem (1 / 10 ^ 15)) cs then M.div_rn s.val cs else .posInf

noncomputable def ringNear (siteHyp : ℕ) (rho0 z0 : Float64Val) : FExpr :=
  FExpr.fn2 (fun x y => Real.sqrt (x ^ 2 + y ^ 2)) (Lb.hypotHost siteHyp) (.leaf rho0) (.leaf z0)

noncomputable def ringFar (siteHyp : ℕ) (rho1 z1 : Float64Val) : FExpr :=
  FExpr.fn2 (fun x y => Real.sqrt (x ^ 2 + y ^ 2)) (Lb.hypotHost siteHyp) (.leaf rho1) (.leaf z1)

noncomputable def ringAngle (siteAtan2 : ℕ) (rho z : Float64Val) : FExpr :=
  FExpr.fn2 (fun y x => Complex.arg ⟨x, y⟩) (Lb.atan2 siteAtan2) (.leaf rho) (.leaf z)

noncomputable def ringHitTest (near far firstA lastA inner outer loC hiC : Float64Val) : Prop :=
  leF near ((.leaf outer * factorUp (1 / 10 ^ 12) : FExpr).eval M) ∧
  leF ((.leaf inner * factorDown (1 / 10 ^ 12) : FExpr).eval M) far ∧
  leF firstA ((.leaf hiC + PROJ_TOL : FExpr).eval M) ∧
  leF ((.leaf loC - PROJ_TOL : FExpr).eval M) lastA

noncomputable def pieceBelow (inner rho0 z0 : Float64Val) : List PieceSide :=
  [⟨0, inner⟩] ++ (if ltF float64Zero rho0 then [⟨1, rho0⟩] else []) ++
    (if ltF float64Zero z0 then [⟨2, z0⟩] else [])

noncomputable def pieceAbove (outer rho1 z1 : Float64Val) : List PieceSide :=
  (if ltF outer .posInf then [⟨0, outer⟩] else []) ++ [⟨1, rho1⟩, ⟨2, z1⟩]

noncomputable def pieceEmptyMiddleTest (siteSin siteCos : ℕ) (p : PolarPiece) (far : Float64Val) : Prop :=
  let centre := ((.leaf p.th0 + .leaf p.th1) / 2 : FExpr).eval M
  let margin := (PROJ_TOL * .leaf far : FExpr).eval M
  leF (edgeHeld M Lb siteSin siteCos p.hi centre) (edgeHeld M Lb siteSin siteCos p.lo centre) ∧
  (∀ e ∈ [p.th0, p.th1],
    leF (edgeHeld M Lb siteSin siteCos p.hi e)
        (M.add_rn (edgeHeld M Lb siteSin siteCos p.lo e) margin))

noncomputable def pieceDropTerm (siteSin siteCos siteTan0 siteTan1 : ℕ)
    (p : PolarPiece) (inner outer rho0 rho1 z0 z1 far : Float64Val) : FExpr :=
  let d0 := .leaf (edgeHeld M Lb siteSin siteCos p.hi p.th0) - .leaf (edgeHeld M Lb siteSin siteCos p.lo p.th0)
  let d1 := .leaf (edgeHeld M Lb siteSin siteCos p.hi p.th1) - .leaf (edgeHeld M Lb siteSin siteCos p.lo p.th1)
  let gap := FExpr.max (FExpr.max d0 d1) 0
  let t1 := 1 + (if p.lo.kind = 2 ∨ p.hi.kind = 2
    then FExpr.abs (FExpr.fn1 Real.tan (Lb.tan siteTan1) (.leaf p.th1)) else 0)
  let tilt := t1 + (if p.lo.kind = 1 ∨ p.hi.kind = 1
    then 1 / FExpr.abs (FExpr.fn1 Real.tan (Lb.tan siteTan0) (.leaf p.th0)) else 0)
  let span := FExpr.min (.leaf outer - .leaf inner)
    (2 * FExpr.max (.leaf rho1 - .leaf rho0) (.leaf z1 - .leaf z0))
  ((gap + ((64 * FExpr.cst ((2 : ℝ) ^ (-53 : ℤ))) * .leaf far) * tilt)
    * (.leaf p.th1 - .leaf p.th0)) / span

noncomputable def pieceExtremalTest (siteSin siteCos : ℕ)
    (p : PolarPiece) (inner outer rho0 rho1 z0 z1 far : Float64Val) : Prop :=
  let margin := (PROJ_TOL * .leaf far : FExpr).eval M
  let ends := [p.th0, p.th1]
  (∀ s ∈ pieceBelow inner rho0 z0, ∀ e ∈ ends,
    leF (M.sub_rn (edgeHeld M Lb siteSin siteCos s e) margin) (edgeHeld M Lb siteSin siteCos p.lo e)) ∧
  (∀ s ∈ pieceAbove outer rho1 z1, ∀ e ∈ ends,
    leF (edgeHeld M Lb siteSin siteCos p.hi e) (M.add_rn (edgeHeld M Lb siteSin siteCos s e) margin)) ∧
  (∀ e ∈ ends,
    leF (M.sub_rn (edgeHeld M Lb siteSin siteCos p.lo e) margin) (edgeHeld M Lb siteSin siteCos p.hi e))

noncomputable def cellPiecesRadius (L0 t : Float64Val) : Float64Val :=
  if ltF t float64One then ((.leaf L0 * .leaf t) / (1 - .leaf t) : FExpr).eval M else .posInf

noncomputable def cellPiecesCut (sitePow : ℕ) (rIn rOut reach : Float64Val) (k count : ℕ) : FExpr :=
  .leaf rIn * powHostE Lb sitePow (FExpr.min (.leaf rOut) (.leaf reach) / .leaf rIn)
    (FExpr.lit ((k : ℝ) / (count : ℝ)))

def CutsOrderedTest (cuts : List Float64Val) : Prop := cuts.Pairwise ltF

noncomputable def radialLength (siteHyp : ℕ) (rIn rOut rho0 rho1 z0 z1 : Float64Val) : FExpr :=
  let diag := FExpr.fn2 (fun a b => Real.sqrt (a ^ 2 + b ^ 2)) (Lb.hypotHost siteHyp)
    (.leaf ((.leaf rho1 - .leaf rho0 : FExpr).eval M)) (.leaf ((.leaf z1 - .leaf z0 : FExpr).eval M))
  FExpr.min (.leaf rOut - .leaf rIn) diag * UP

noncomputable def pieceDensity (L0 : Float64Val) (q : ℕ) (rho0 rho1 z0 z1 : Float64Val) : FExpr :=
  FExpr.divTwo ((.leaf L0 * .leaf L0) * FExpr.cst ((2 * q + 1 : ℕ) : ℝ))
    (FExpr.sqrt ((.leaf rho1 - .leaf rho0) * (.leaf z1 - .leaf z0)))

noncomputable def sliverAllowance (density radLen drop : FExpr) (splits : ℕ) : FExpr :=
  ((density * radLen) * (FExpr.lit (5 / 10 ^ 13) + 17 * drop)) * FExpr.cst (splits : ℝ)

noncomputable def centreHalf (lo hi : FExpr) : FExpr × FExpr :=
  (FExpr.divTwo (lo + hi) 2, FExpr.divTwo (hi - lo) 2)

noncomputable def discReciprocal (siteCabs siteDiv : ℕ) (z : CNum) (r : FExpr) :
    CNum × FExpr × Prop :=
  let az := cabs Lb siteCabs z
  let room := az - r
  (cdivLib Lb siteDiv (cOfReal 1) z, r / (az * room), leF (room.eval M) float64Zero)

noncomputable def bernsteinLog (siteCabs1 siteCabs2 siteLog : ℕ) (z : CNum) (e : FExpr) : FExpr :=
  let axis0 := FExpr.divTwo
    (cabs Lb siteCabs1 (csub z (cOfReal 1)) + cabs Lb siteCabs2 (cadd z (cOfReal 1))) 2 + e
  let axis := FExpr.max axis0 1
  FExpr.fn1 Real.log (Lb.log siteLog) (axis + FExpr.sqrt (axis * axis - 1))

noncomputable def discProduct (siteMul siteAx siteAy : ℕ) (x : CNum) (ex : FExpr)
    (y : CNum) (ey : FExpr) : CNum × FExpr :=
  (cmulLib Lb siteMul x y, (cabs Lb siteAx x * ey + cabs Lb siteAy y * ex) + ex * ey)

structure MajorantSites where
  (cosh csin ccos cabs cdiv cmul cangle log : ℕ)

structure PolarGeo where
  (tMid tHalf xMid xHalf rhoMid rhoHalf zMid zHalf degT degX : Float64Val)

noncomputable def logMajorantDisc (S : MajorantSites) (p : PolarPiece) (g : PolarGeo)
    (a : CNum) (ar : FExpr) (l : CNum) (lr : FExpr)
    (phaseCap : Float64Val) (q : ℕ) (L0 rc beta : Float64Val) : FExpr × Prop :=
  let spread := ar * FExpr.fn1 Real.cosh (Lb.cosh S.cosh) (FExpr.abs a.im + ar)
  let (sn, cs) := (csinE Lb S.csin a, ccosE Lb S.ccos a)
  let side (sd : PieceSide) : CNum × FExpr × Prop :=
    let (inv, invE, pole) := discReciprocal M Lb S.cabs S.cdiv (if sd.kind = 1 then sn else cs) spread
    if sd.kind = 0 then (cOfReal (.leaf sd.val), 0, False)
    else (cscaleL (.leaf sd.val) inv, .leaf sd.val * invE, pole)
  let (low, lowE, lowPole) := side p.lo
  let (high, highE, highPole) := side p.hi
  let (width, widthE) := (csub high low, lowE + highE)
  let r := cadd low (cmulLib Lb S.cmul width l)
  let rE := (lowE + widthE * (cabs Lb S.cabs l + lr)) + cabs Lb S.cabs width * lr
  let leftHalf := ¬ ltF (roundRNVal M.rn M.rn_mem (-(L0.val / 2))) ((r.re - rE).eval M)
  let offStrip := ¬ (ltF ((FExpr.abs r.im + rE).eval M) ((.leaf rc * FExpr.lit (9 / 10) : FExpr).eval M) ∨
    ltF float64Zero ((r.re - rE).eval M))
  let irc := cOfImag (.leaf rc)
  let (dm, dp) := (cabs Lb S.cabs (csub r irc), cabs Lb S.cabs (cadd r irc))
  let atPole := ¬ (ltF (rE.eval M) (dm.eval M) ∧ ltF (rE.eval M) (dp.eval M))
  let (invS, invSE, shiftPole) := discReciprocal M Lb S.cabs S.cdiv (cadd r (cOfReal (.leaf L0))) rE
  let (t, tE) := (csub (cOfReal 1) (cscaleL (.leaf L0) invS), .leaf L0 * invSE)
  let (rho, rhoE) := discProduct Lb S.cmul S.cabs S.cabs r rE sn spread
  let (z, zE) := discProduct Lb S.cmul S.cabs S.cabs r rE cs spread
  let irOverRc := cscaleDivTwo ⟨r.im.neg, r.re⟩ (.leaf rc)
  let turn0 := FExpr.divTwo (FExpr.abs (cangleE Lb S.cangle (cadd (cOfReal 1) irOverRc)
    + cangleE Lb S.cangle (csub (cOfReal 1) irOverRc)) * .leaf beta) 2
  let turn := turn0 + ((rE * .leaf beta) * (cabs Lb S.cabs r + rE)) / ((dm - rE) * (dp - rE))
  let trig := FExpr.max (FExpr.max (cabs Lb S.cabs sn + spread) (cabs Lb S.cabs cs + spread)) 1
  let bLog (u : CNum) (mid half : Float64Val) (err : FExpr) :=
    bernsteinLog Lb S.cabs S.cabs S.log (cscaleDiv (csub u (cOfReal (.leaf mid))) (.leaf half)) (err / .leaf half)
  let size := FExpr.divTwo ((((((cabs Lb S.cabs t + tE) * 2) * trig) * trig)
    * (cabs Lb S.cabs sn + spread)) * (cabs Lb S.cabs width + widthE)) 2
  let total := (((((.leaf g.degT * bLog t g.tMid g.tHalf tE)
    + (.leaf g.degX * bLog cs g.xMid g.xHalf spread))
    + (FExpr.cst (q : ℝ) * (bLog rho g.rhoMid g.rhoHalf rhoE + bLog z g.zMid g.zHalf zE)))
    + .leaf phaseCap * turn) + FExpr.fn1 Real.log (Lb.log S.log) size) + FExpr.lit (1 / 10 ^ 6)
  (total, lowPole ∨ highPole ∨ leftHalf ∨ offStrip ∨ atPole ∨ shiftPole ∨ ¬ (total.eval M).IsFin)

def rhoRuleList : List ℝ := [1.3, 1.6, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48]

noncomputable def pieceRuleError (siteLog siteExp : ℕ) (Mval logTarget : FExpr) (rho : ℝ) :
    FExpr × FExpr :=
  let r := FExpr.lit rho
  let M' := Mval + FExpr.fn1 Real.log (Lb.log siteLog) (FExpr.lit (128 / 15) / (r * r - 1))
  let need := FExpr.max (FExpr.min (FExpr.divTwo (M' - logTarget)
    (2 * FExpr.fn1 Real.log (Lb.log siteLog) r) + 1) (FExpr.lit (10 ^ 8))) 4
  let count := FExpr.cst ((8 * (⌈(need.eval M).val / 8⌉).toNat : ℕ) : ℝ)
  let err := FExpr.fn1 Real.exp (Lb.expCard siteExp)
    (M' - (2 * (count - 1)) * FExpr.fn1 Real.log (Lb.log siteLog) r) * UP
  (count, err)

noncomputable def pieceRuleAngleGuard (p : PolarPiece) (mid half : FExpr) (rho : ℝ) : Prop :=
  let semi := FExpr.divTwo (FExpr.lit rho + 1 / FExpr.lit rho) 2
  let (reachLo, reachHi) := (mid - (half * semi) * UP, mid + (half * semi) * UP)
  ((p.lo.kind = 1 ∨ p.hi.kind = 1) →
    ltF float64Zero (reachLo.eval M) ∧ ltF (reachHi.eval M) (roundRNVal M.rn M.rn_mem 3)) ∧
  ((p.lo.kind = 2 ∨ p.hi.kind = 2) →
    ltF (reachHi.eval M) ((FExpr.lit (Real.pi / 2) * factorDown (1 / 10 ^ 12) : FExpr).eval M) ∧
    ltF (roundRNVal M.rn M.rn_mem (-3 / 2)) (reachLo.eval M))

noncomputable def roundingPerBound (siteHyp siteTan0 siteTan1 siteLog1p : ℕ)
    (p : PolarPiece) (g : PolarGeo) (Rb L0 rc beta wK : Float64Val) (q Nu Nv : ℕ) :
    FExpr × FExpr × FExpr :=
  let Uf := FExpr.cst ((2 : ℝ) ^ (-53 : ℤ))
  let rFar := FExpr.fn2 (fun a b => Real.sqrt (a ^ 2 + b ^ 2)) (Lb.hypot siteHyp)
    (.leaf g.rhoMid + .leaf g.rhoHalf) (.leaf g.zMid + .leaf g.zHalf)
  let t1 := 1 + FExpr.divTwo (if p.lo.kind = 2 ∨ p.hi.kind = 2
    then FExpr.abs (FExpr.fn1 Real.tan (Lb.tan siteTan1) (.leaf p.th1)) else 0) 4
  let cot0 := 1 / FExpr.max (FExpr.abs (FExpr.fn1 Real.tan (Lb.tan siteTan0) (.leaf p.th0)))
    (FExpr.lit (1 / 10 ^ 300))
  let tilt := t1 + FExpr.divTwo (if p.lo.kind = 1 ∨ p.hi.kind = 1 then cot0 else 0) 4
  let rInner := FExpr.fn2 (fun a b => Real.sqrt (a ^ 2 + b ^ 2)) (Lb.hypot siteHyp)
    (.leaf g.rhoMid - .leaf g.rhoHalf) (.leaf g.zMid - .leaf g.zHalf)
  let rNear := FExpr.max (.leaf Rb) rInner * factorDown (1 / 10 ^ 9)
  let muT := (rFar * .leaf L0) / ((rNear + .leaf L0) * (rNear + .leaf L0))
  let nu := FExpr.min (rFar / FExpr.max rNear (FExpr.lit (1 / 10 ^ 30))) (FExpr.divTwo rFar (2 * .leaf rc))
  let radialMap := (((((tilt * .leaf g.degT) * (.leaf g.degT + 1)) * 64) * Uf) * (muT + FExpr.lit (1 / 10))) / .leaf g.tHalf
  let angularMap := ((FExpr.square (.leaf g.degX) * 16) * Uf) / .leaf g.xHalf
  let boxMap := (((((tilt * FExpr.cst (q : ℝ)) * FExpr.cst ((q + 1 : ℕ) : ℝ)) * 66) * Uf) * rFar)
    / FExpr.min (.leaf g.rhoHalf) (.leaf g.zHalf)
  let phases := (((((tilt * .leaf wK) * FExpr.abs (.leaf beta)) * 64) * Uf)
    * ((nu + 1) + FExpr.fn1 (fun x => Real.log (1 + x)) (Lb.log1pCard siteLog1p) (FExpr.divTwo rFar (.leaf rc))))
  let sums := (((FExpr.cst ((Nu * Nv : ℕ) : ℝ) + 4 * (FExpr.square (.leaf g.degT) + FExpr.square (.leaf g.degX))) + 400) * 4) * Uf
  ((((radialMap + angularMap) + boxMap) + phases) + sums, rFar, tilt)

def AllowanceConditionsTest (kappa tilt deg piecesPerCell q : ℝ) : Prop :=
  kappa ≤ 5 / 10 ^ 3 ∧ kappa ≤ 4 / 10 ^ 8 ∧ tilt ≤ 10 ^ 3 ∧ deg ≤ 10 ^ 3 ∧
  piecesPerCell ≤ 4500 ∧ piecesPerCell ≤ 2300 ∧ q ≤ 10

def UnderflowConditionsTest (L0 yMax hMin deg numMin numMax : ℝ) : Prop :=
  L0 ≤ 100 ∧ yMax ≤ 6 * 10 ^ 4 ∧ (5 : ℝ) / 8 ≤ hMin ∧ deg ≤ 60 ∧
  1 / 10 ^ 12 ≤ numMin ∧ numMax ≤ 10 ^ 12

def FewNodesTest (nodesPerCellMax : ℝ) : Prop := nodesPerCellMax ≤ 10 ^ 9
def PieceAngleWidthTest (th0 th1 : Float64Val) : Prop :=
  leF (roundRNVal M.rn M.rn_mem (4 / 10 ^ 13)) (M.sub_rn th1 th0)

noncomputable def pieceCf (L0 : Float64Val) (q : ℕ) (rhoHalf zHalf : Float64Val) : FExpr :=
  FExpr.divTwo (FExpr.divTwo ((.leaf L0 * .leaf L0) * FExpr.cst ((2 * q + 1 : ℕ) : ℝ)) 2)
    (FExpr.sqrt (.leaf rhoHalf * .leaf zHalf))

noncomputable def pieceEqBound (cf E tMid tHalf th0 th1 radLen kappa tilt rFar : FExpr) : FExpr :=
  let strip := radLen * kappa + (4 * PROJ_TOL + (64 * FExpr.cst ((2 : ℝ) ^ (-53 : ℤ))) * tilt) * rFar
  (cf * (E + ((2 * (tMid + tHalf)) * (th1 - th0)) * strip)) * UP

structure PieceNodeCoords where
  (th sn cs lo hi r xiT xiX xiRho xiZ phi : FExpr)

noncomputable def pieceNodeCoords (siteSin siteCos siteLog1p : ℕ)
    (p : PolarPiece) (g : PolarGeo) (xu xv L0 rc beta : Float64Val) : PieceNodeCoords :=
  let halfA := FExpr.divTwo (.leaf p.th1 - .leaf p.th0) 2
  let th := FExpr.divTwo (.leaf p.th0 + .leaf p.th1) 2 + halfA * .leaf xv
  let sn := FExpr.fn1 Real.sin (Lb.sinCard siteSin) th
  let cs := FExpr.fn1 Real.cos (Lb.cosCard siteCos) th
  let side (sd : PieceSide) :=
    if sd.kind = 0 then .leaf sd.val + 0 * sn else .leaf sd.val / (if sd.kind = 1 then sn else cs)
  let (lo, hi) := (side p.lo, side p.hi)
  let r := lo + FExpr.divTwo ((hi - lo) * (1 + .leaf xu)) 2
  let t := r / (r + .leaf L0)
  let phi := (.leaf beta / 2)
    * FExpr.fn1 (fun x => Real.log (1 + x)) (Lb.log1pCard siteLog1p) (FExpr.square (FExpr.divTwo r (.leaf rc)))
  ⟨th, sn, cs, lo, hi, r,
    (t - .leaf g.tMid) / .leaf g.tHalf, (cs - .leaf g.xMid) / .leaf g.xHalf,
    (r * sn - .leaf g.rhoMid) / .leaf g.rhoHalf, (r * cs - .leaf g.zMid) / .leaf g.zHalf, phi⟩

structure PieceNodeExact where
  (th r xiT xiX xiRho xiZ phi : ℝ)

noncomputable def pieceNodeExact (p : PolarPiece) (g : PolarGeo) (xu xv L0 rc beta : ℝ) :
    PieceNodeExact :=
  let th := (p.th0.val + p.th1.val) / 2 + ((p.th1.val - p.th0.val) / 2) * xv
  let (lo, hi) := (edgeExact p.lo th, edgeExact p.hi th)
  let r := lo + (hi - lo) * (1 + xu) / 2
  ⟨th, r, (r / (r + L0) - g.tMid.val) / g.tHalf.val, (Real.cos th - g.xMid.val) / g.xHalf.val,
    (r * Real.sin th - g.rhoMid.val) / g.rhoHalf.val,
    (r * Real.cos th - g.zMid.val) / g.zHalf.val,
    (beta / 2) * Real.log (1 + (r / rc) ^ 2)⟩

noncomputable def pieceFitEntry (siteDt siteDx : ℕ) {Dt Dx : ℕ}
    (pt : Fin (Dt + 1) → FExpr) (px : Fin (Dx + 1) → FExpr)
    (cReal : Fin (Dt + 1) → Fin (Dx + 1) → FExpr) : FExpr :=
  dotOf Lb siteDt pt fun a => dotOf Lb siteDx px fun b => cReal a b

noncomputable def pieceJac (siteSin siteCos siteLog1p : ℕ)
    (p : PolarPiece) (g : PolarGeo) (xu xv wu wv L0 rc beta : Float64Val) : FExpr :=
  let c := pieceNodeCoords Lb siteSin siteCos siteLog1p p g xu xv L0 rc beta
  let halfA := FExpr.divTwo (.leaf p.th1 - .leaf p.th0) 2
  let angular := (FExpr.divTwo (c.sn * (c.hi - c.lo)) 2 * halfA) * .leaf wv
  let scale := 2 * FExpr.sqrt (.leaf g.rhoHalf * .leaf g.zHalf)
  (((((.leaf L0 * .leaf L0) * (c.r / (c.r + .leaf L0))) * angular) * .leaf wu) / scale)

noncomputable def pieceMomentEntry (siteDot siteCexp : ℕ) {Nu Nv : ℕ}
    (tests : Fin Nu × Fin Nv → FExpr) (a0 a1 a2 : Fin Nu × Fin Nv → CNum)
    (sn cs phi : Fin Nu × Fin Nv → FExpr) (wRow : Float64Val) (comp : Fin 3) (isIm : Bool) : FExpr :=
  let val (uv : Fin Nu × Fin Nv) : FExpr :=
    let ph := cexpE Lb siteCexp (cOfImag (phi uv * .leaf wRow))
    let f : CNum := match comp with
      | 0 => cscaleL (sn uv) (cadd (a0 uv) (cscaleL (cs uv) (a1 uv)))
      | 1 => cscaleL (sn uv) (a2 uv)
      | 2 => csub (cscaleL (cs uv) (a0 uv)) (cscaleL (sn uv * sn uv) (a1 uv))
    let res : CNum := ⟨f.re * ph.re - f.im * ph.im, f.re * ph.im + f.im * ph.re⟩
    if isIm then res.im else res.re
  dotOf Lb siteDot tests val

noncomputable def emWithFloor (em maxAbsM : FExpr) : FExpr := em + FExpr.lit (1 / 10 ^ 12) * maxAbsM

noncomputable def centreHarmonicV (hi : CNum) (nSamples : ℕ) : CNum :=
  cscaleDivTwo hi (FExpr.cst (nSamples : ℝ))

noncomputable def centreHarmonicRd (siteCabs : ℕ) (hi : CNum) (loRe loIm rad : FExpr)
    (nSamples : ℕ) : FExpr :=
  let rads := FExpr.divTwo ((FExpr.abs loRe + rad) + (FExpr.abs loIm + rad)) (FExpr.cst (nSamples : ℝ))
  rads + (4 * FExpr.cst ((2 : ℝ) ^ (-53 : ℤ))) * cabs Lb siteCabs (centreHarmonicV hi nSamples)

noncomputable def IsRefitEntry (siteD1 siteD2 : ℕ) {Dt Dx : ℕ}
    (pt : Fin (Dt + 1) → FExpr) (px : Fin (Dx + 1) → FExpr)
    (C : Fin (Dt + 1) → Fin (Dx + 1) → FExpr) (prefactor : FExpr) (out : Float64Val) : Prop :=
  let ord1 := dotOf Lb siteD1 pt fun a => dotOf Lb siteD2 (fun b => C a b) px
  let ord2 := dotOf Lb siteD2 px fun b => dotOf Lb siteD1 pt (fun a => C a b)
  out = (ord1 * prefactor).eval M ∨ out = (ord2 * prefactor).eval M

noncomputable def fitSumC (siteSum siteCabs : ℕ) {Dt Dx : ℕ}
    (C : Fin (Dt + 1) → Fin (Dx + 1) → CNum) : FExpr :=
  sumOf Lb siteSum (fun ab : Fin (Dt + 1) × Fin (Dx + 1) => cabs Lb siteCabs (C ab.1 ab.2)) * UP

noncomputable def fitResidualNode (siteCabs : ℕ) (V refit : CNum) (Rd prefactor sumC shift : FExpr)
    (Dt Dx : ℕ) : FExpr :=
  let ops := FExpr.cst ((8 * (Dt * Dt + Dx * Dx) + 100 : ℕ) : ℝ)
  let perNode := (prefactor * sumC) * (shift + ops * FExpr.cst ((2 : ℝ) ^ (-53 : ℤ)))
  (cabs Lb siteCabs (csub V refit) * ROUND_UP + Rd) + perNode

noncomputable def residualPartSum (siteSum : ℕ) {n : ℕ} (terms : Fin n → FExpr) : FExpr :=
  sumOf Lb siteSum terms * UP

noncomputable def residualTotalParts (parts : List Float64Val) : FExpr := FExpr.foldSum (parts.map FExpr.leaf)

def elimStep {n : ℕ} (k : ℕ) (mat : Fin n → Fin n → ℚ) : Option (Fin n → Fin n → ℚ) :=
  if hk : k < n then
    let p := mat ⟨k, hk⟩ ⟨k, hk⟩
    if p < 0 then none
    else if p = 0 then
      if ∀ j : Fin n, k + 1 ≤ j.val → mat ⟨k, hk⟩ j = 0 then some mat else none
    else
      some fun i j =>
        if k + 1 ≤ i.val ∧ k + 1 ≤ j.val then mat i j - mat i ⟨k, hk⟩ * mat ⟨k, hk⟩ j / p else mat i j
  else some mat

def normBoundHolds {n : ℕ} (L : Fin n → Fin n → ℚ) (size : ℚ) : Prop :=
  let m0 : Fin n → Fin n → ℚ := fun i j =>
    (if i = j then size ^ 2 else 0) - ∑ k : Fin n, L i k * L j k
  ((List.range n).foldlM (fun mat k => elimStep k mat) m0).isSome

noncomputable def gramEntryExact {n : ℕ} (r0 r1 : ℝ) (i j : Fin n) : ℝ :=
  if i = j then (r0 + r1) / 2
  else if i.val + 1 = j.val ∨ j.val + 1 = i.val then
    let k : ℕ := min i.val j.val + 1
    (r1 - r0) / 2 * (k : ℝ) / Real.sqrt ((4 * k ^ 2 - 1 : ℕ) : ℝ)
  else 0

def DefectBoundHolds {n : ℕ} (L : Fin n → Fin n → ℝ) (r0 r1 defect : ℝ) : Prop :=
  ∃ F : ℝ × ℝ,
    ArbHas F (∑ i : Fin n, ∑ j : Fin n,
      ((if i = j then (1 : ℝ) else 0) -
        ∑ a : Fin n, ∑ b : Fin n, L i a * gramEntryExact r0 r1 a b * L j b) ^ 2) ∧
    F.1 + F.2 ≤ defect ^ 2

noncomputable def constraintE0 (size em : Float64Val) (ne : ℕ) : FExpr :=
  (.leaf size * .leaf em) * FExpr.sqrt (FExpr.cst (ne : ℝ))

noncomputable def constraintPlain (siteNorm : ℕ) {ne : ℕ}
    (v : Fin ne → FExpr) (e0 : FExpr) (defect : Float64Val) : FExpr :=
  FExpr.square (normOf Lb siteNorm v * UP + e0) / (1 - .leaf defect)

noncomputable def constraintKept (siteNormRes siteNormY : ℕ) {ne ny : ℕ}
    (vAy : Fin ne → FExpr) (y : Fin ny → FExpr) (plain e0 : FExpr)
    (size cNorm defect : Float64Val) : FExpr :=
  let red := (normOf Lb siteNormRes vAy * UP + e0)
    + ((FExpr.lit (1 / 10 ^ 12) * .leaf size) * .leaf cNorm) * normOf Lb siteNormY y
  FExpr.min plain (FExpr.square red / (1 - .leaf defect))

noncomputable def projectedRowWeight (tableVal wk : Float64Val) (j l nk : ℤ) : FExpr :=
  if j + l ≤ nk then ((.leaf tableVal * .leaf wk) * FExpr.cst (twiceOffMean j l : ℝ)) else 0

noncomputable def projectedBound (siteSum siteHyp : ℕ) {nCells nRows : ℕ}
    (kept weight : Fin nCells × Fin nRows → FExpr)
    (fitRes2 other2 unfitted2 torusErr2 : FExpr) : FExpr :=
  let fourPi := (4 * FExpr.lit Real.pi) * UP
  let fitted := FExpr.sqrt (fourPi * sumOf Lb siteSum (fun p => kept p * weight p))
  let (res, other, unf, te) := (FExpr.sqrt (fourPi * fitRes2), FExpr.sqrt (fourPi * other2),
    FExpr.sqrt (fourPi * unfitted2), FExpr.sqrt (fourPi * torusErr2))
  FExpr.fn2 (fun a b => Real.sqrt (a ^ 2 + b ^ 2)) (Lb.hypotHost siteHyp)
    (FExpr.min ((fitted + res) + te) (unf + te)) (other + te) * UP

noncomputable def projectedXPi (xN : Float64Val) : ℝ :=
  Lb.fmt17e ((.leaf xN * factorUp (1 / 10 ^ 15) : FExpr).eval M).val

def IsReprRat (x : ℝ) (q : ℚ) : Prop := M.rn (q : ℝ) = x
noncomputable def projectedTau (tl fac : List ℝ) : ℝ := tl.foldl max 0 * fac.foldl max 0

def FinalTauPiTest (tauPi : ℚ) (tauRowsPi tauRows : List ℚ) (tau tauMargin : ℚ) : Prop :=
  tauPi / tauRowsPi.foldl max 0 * tauRows.foldl max 0 ≤ tau * (1 + tauMargin)

example :
    (DegTuple.join (leafDeg .K) (leafDeg .K1)).T = 0 ∧
    (gradFourthDeg fun s => if s = 1 then chiDeg 10 0 else DegTuple.zero).T = 40 ∧
    (gradFourthDeg fun s => if s = 15 then chiDeg 10 0 else DegTuple.zero).T = 40 ∧
    weightRule (chiDeg 10 0) 8 = ((0, 4, 0), (0, 0), (20, 0)) ∧
    roundedRule 4 670 = 336 ∧
    RangesNormsCellNodesTest 100 ∧
    RangesFieldLimits 48 4 4 2 2 ∧
    AllowanceConditionsTest (1 / 10 ^ 8) 10 60 2000 10 ∧
    UnderflowConditionsTest 50 60000 1 60 (1 / 10 ^ 10) (10 ^ 10) ∧
    FewNodesTest (10 ^ 8) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by norm_num [RangesNormsCellNodesTest],
    by norm_num [RangesFieldLimits], by norm_num [AllowanceConditionsTest],
    by norm_num [UnderflowConditionsTest], by norm_num [FewNodesTest]⟩

example : normBoundHolds (fun i j : Fin 2 => if i = j then (1 : ℚ) else 0) 1 := by
  have hzero : (fun i j : Fin 2 => (if i = j then (1 : ℚ) ^ 2 else 0) -
      ∑ k : Fin 2, (if i = k then (1 : ℚ) else 0) * (if j = k then (1 : ℚ) else 0)) =
      fun _ _ => (0 : ℚ) := by
    funext i j; fin_cases i <;> fin_cases j <;> simp
  have h0 : elimStep 0 (fun _ _ : Fin 2 => (0 : ℚ)) = some (fun _ _ : Fin 2 => (0 : ℚ)) := by
    simp [elimStep]
  have h1 : elimStep 1 (fun _ _ : Fin 2 => (0 : ℚ)) = some (fun _ _ : Fin 2 => (0 : ℚ)) := by
    simp [elimStep]
  simp [normBoundHolds, List.range_succ, h0, h1]

example : DefectBoundHolds (n := 2) (fun i j => if i = j then (1 / 2 : ℝ) else 0) 2 2 1 := by
  refine ⟨(1 / 2, 0), ⟨le_rfl, ?_⟩, by norm_num⟩
  have h : (∑ i : Fin 2, ∑ j : Fin 2,
      ((if i = j then (1 : ℝ) else 0) -
        ∑ a : Fin 2, ∑ b : Fin 2, (if i = a then (1 / 2 : ℝ) else 0) * gramEntryExact 2 2 a b *
          (if j = b then (1 / 2 : ℝ) else 0)) ^ 2) = 1 / 2 := by
    simp [Fin.sum_univ_two, gramEntryExact]; norm_num
  rw [h]; norm_num

example :
    (ringAngle Lb 0 float64One float64Zero).exact = Real.pi / 2 := by
  simp [ringAngle, FExpr.fn2, FExpr.exact, float64One, float64Zero, Float64Val.val]
  exact Complex.arg_I

end Rnd4a

end NSOrbit
