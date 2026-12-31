import NSOrbit.Statements.Rnd4aDefsA
import NSOrbit.Statements.Rnd4aDefsB
import NSOrbit.Statements.Rnd4aDefsC

open scoped BigOperators Classical

namespace NSOrbit

open NSOrbit.Rnd4a

namespace Rnd4aC

noncomputable def legendreStepExpr (z : Float64Val) (k : ℕ) (pkm1 pk : Float64Val) : FExpr :=
  FExpr.divTwo
    ((FExpr.cst ((2 * k + 1 : ℕ) : ℝ) * .leaf z) * .leaf pk - FExpr.cst (k : ℝ) * .leaf pkm1)
    (FExpr.cst ((k + 1 : ℕ) : ℝ))

def sideValid (s : PieceSide) (th : ℝ) : Prop :=
  s.kind = 0 ∨ (s.kind = 1 ∧ 0 < Real.sin th) ∨ (s.kind = 2 ∧ 0 < Real.cos th)

noncomputable def tiltExact (p : PolarPiece) : ℝ :=
  1 + (if p.lo.kind = 2 ∨ p.hi.kind = 2 then |Real.tan p.th1.val| else 0) / 4
    + (if p.lo.kind = 1 ∨ p.hi.kind = 1 then 1 / |Real.tan p.th0.val| else 0) / 4

def pieceExactSet (inner outer rho0 rho1 z0 z1 : Float64Val) (th0 th1 : ℝ) : Set (ℝ × ℝ) :=
  {q | th0 ≤ q.2 ∧ q.2 ≤ th1 ∧
    (∀ s ∈ pieceBelow inner rho0 z0, sideValid s q.2 → edgeExact s q.2 ≤ q.1) ∧
    (∀ s ∈ pieceAbove outer rho1 z1, sideValid s q.2 → q.1 ≤ edgeExact s q.2)}

noncomputable def pieceNodeCoordsAt (Lb : ArithLibsV5) (siteSin siteCos siteLog1p : ℕ)
    (p : PolarPiece) (g : PolarGeo) (xu L0 rc beta thHat : Float64Val) : PieceNodeCoords :=
  let sn := FExpr.fn1 Real.sin (Lb.sinCard siteSin) (.leaf thHat)
  let cs := FExpr.fn1 Real.cos (Lb.cosCard siteCos) (.leaf thHat)
  let side (sd : PieceSide) :=
    if sd.kind = 0 then .leaf sd.val + 0 * sn else .leaf sd.val / (if sd.kind = 1 then sn else cs)
  let (lo, hi) := (side p.lo, side p.hi)
  let r := lo + FExpr.divTwo ((hi - lo) * (1 + .leaf xu)) 2
  let t := r / (r + .leaf L0)
  let phi := (.leaf beta / 2) * FExpr.fn1 (fun x => Real.log (1 + x)) (Lb.log1pCard siteLog1p)
    (FExpr.square (FExpr.divTwo r (.leaf rc)))
  ⟨.leaf thHat, sn, cs, lo, hi, r, (t - .leaf g.tMid) / .leaf g.tHalf,
    (cs - .leaf g.xMid) / .leaf g.xHalf, (r * sn - .leaf g.rhoMid) / .leaf g.rhoHalf,
    (r * cs - .leaf g.zMid) / .leaf g.zHalf, phi⟩

def CoordsGood (M : ArithModel) (c : PieceNodeCoords) : Prop :=
  c.th.Good M ∧ c.sn.Good M ∧ c.cs.Good M ∧ c.lo.Good M ∧ c.hi.Good M ∧ c.r.Good M ∧
  c.xiT.Good M ∧ c.xiX.Good M ∧ c.xiRho.Good M ∧ c.xiZ.Good M ∧ c.phi.Good M

noncomputable def pieceFitExact {Dt Dx : ℕ} (xiT xiX : ℝ)
    (C : Fin (Dt + 1) → Fin (Dx + 1) → ℂ) : ℂ :=
  ∑ a : Fin (Dt + 1), ∑ b : Fin (Dx + 1), ((legendreExact xiT a.val * legendreExact xiX b.val : ℝ) : ℂ) * C a b

noncomputable def pieceIntegrandExact {Dt Dx : ℕ} (p : PolarPiece) (g : PolarGeo)
    (L0 rc beta w : ℝ) (C : Fin 3 → Fin (Dt + 1) → Fin (Dx + 1) → ℂ)
    (comp : Fin 3) (j l : ℕ) (xu xv : ℝ) : ℂ :=
  let e := pieceNodeExact p g xu xv L0 rc beta
  let (sn, cs) := (Real.sin e.th, Real.cos e.th)
  let (lo, hi) := (edgeExact p.lo e.th, edgeExact p.hi e.th)
  let a (i : Fin 3) : ℂ := pieceFitExact e.xiT e.xiX (C i)
  let ph : ℂ := Complex.exp (Complex.I * ((w * e.phi : ℝ) : ℂ))
  let f : ℂ := match comp with
    | 0 => (sn : ℂ) * (a 0 + (cs : ℂ) * a 1)
    | 1 => (sn : ℂ) * a 2
    | 2 => (cs : ℂ) * a 0 - ((sn ^ 2 : ℝ) : ℂ) * a 1
  let pj := legendreExact e.xiRho j * Real.sqrt ((2 * j + 1 : ℕ) : ℝ)
  let pl := legendreExact e.xiZ l * Real.sqrt ((2 * l + 1 : ℕ) : ℝ)
  let jac := (L0 ^ 2 * (e.r / (e.r + L0)) * (sn * (hi - lo) / 2 * ((p.th1.val - p.th0.val) / 2)))
    / (2 * Real.sqrt (g.rhoHalf.val * g.zHalf.val))
  ((jac * pj * pl : ℝ) : ℂ) * (f * ph)

noncomputable def pieceLogTarget (Lb : ArithLibsV5) (siteLog sitePow : ℕ)
    (p : PolarPiece) (g : PolarGeo) (L0 cf : FExpr) : FExpr :=
  let area := FExpr.sqrt ((.leaf g.tHalf * .leaf g.xHalf) * .leaf g.rhoMid)
  let arc := FExpr.divTwo (.leaf p.th1 - .leaf p.th0) 2
  FExpr.fn1 Real.log (Lb.log siteLog)
    ((((FExpr.lit (1 / 10 ^ 9) * powHostE Lb sitePow L0 (.lit (3 / 2))) * area) / cf) / arc)

noncomputable def discStripRight (M : ArithModel) (Lb : ArithLibsV5) (S : MajorantSites)
    (p : PolarPiece) (a : CNum) (ar : FExpr) (l : CNum) (lr : FExpr) (rc : Float64Val) : Prop × Prop :=
  let spread := ar * FExpr.fn1 Real.cosh (Lb.cosh S.cosh) (FExpr.abs a.im + ar)
  let (sn, cs) := (csinE Lb S.csin a, ccosE Lb S.ccos a)
  let side (sd : PieceSide) : CNum × FExpr :=
    let (inv, invE, _) := discReciprocal M Lb S.cabs S.cdiv (if sd.kind = 1 then sn else cs) spread
    if sd.kind = 0 then (cOfReal (.leaf sd.val), 0)
    else (cscaleL (.leaf sd.val) inv, .leaf sd.val * invE)
  let ((low, lowE), (high, highE)) := (side p.lo, side p.hi)
  let (width, widthE) := (csub high low, lowE + highE)
  let r := cadd low (cmulLib Lb S.cmul width l)
  let rE := (lowE + widthE * (cabs Lb S.cabs l + lr)) + cabs Lb S.cabs width * lr
  (ltF ((FExpr.abs r.im + rE).eval M) ((.leaf rc * FExpr.lit (9 / 10) : FExpr).eval M),
   ltF float64Zero ((r.re - rE).eval M))

noncomputable def ruleDisc (Lb : ArithLibsV5) (siteCexp : ℕ)
    (p : PolarPiece) (rho : ℝ) (isV : Bool) (k : Fin 24) (j : Fin 8) : CNum × FExpr × CNum × FExpr :=
  let (mid, half) := centreHalf (.leaf p.th0) (.leaf p.th1)
  let r := FExpr.lit rho
  let semi := FExpr.divTwo (r + FExpr.divTwo 1 r) 2
  let arc := FExpr.divTwo ((FExpr.lit ((k.val : ℝ) + 1 / 2)) * FExpr.lit Real.pi) 24
  let expP := cexpE Lb siteCexp (cOfImag arc)
  let expM := cexpE Lb siteCexp (cOfImag arc.neg)
  let ring := cscaleDivTwo (cadd (cscaleL r expP) (cscaleDivTwo expM r)) 2
  let ringR := FExpr.divTwo (semi * FExpr.lit Real.pi) 48 * UP
  let realC := cOfReal (FExpr.divTwo (FExpr.lit ((2 * j.val + 1 : ℕ) : ℝ)) 8 - 1)
  let realR := FExpr.divTwo UP 8
  if isV then
    (cadd (cOfReal mid) (cscaleL half ring), half * ringR,
     cscaleDivTwo (cadd (cOfReal 1) realC) 2, FExpr.divTwo realR 2)
  else
    (cadd (cOfReal mid) (cscaleL half realC), half * realR,
     cscaleDivTwo (cadd (cOfReal 1) ring) 2, FExpr.divTwo ringR 2)

def CardFun4u (Lb : ArithLibsV5) (siteSin siteCos siteLog1p : ℕ) : Prop :=
  (∀ x : ℝ, OutsideFactsV2.RelErrBound 4 (Real.sin x) (Lb.sinCard siteSin x)) ∧
  (∀ x : ℝ, OutsideFactsV2.RelErrBound 4 (Real.cos x) (Lb.cosCard siteCos x)) ∧
  (∀ x : ℝ, -1 < x → OutsideFactsV2.RelErrBound 4 (Real.log (1 + x)) (Lb.log1pCard siteLog1p x))

def HypotInRange (x y : ℝ) : Prop :=
  NormalOrZero (Real.sqrt (x ^ 2 + y ^ 2)) ∧ Real.sqrt (x ^ 2 + y ^ 2) ≤ omegaMax

def matQToR {m n : ℕ} (L : Fin m → Fin n → ℚ) : Fin m → Fin n → ℝ := fun i j => (L i j : ℝ)

def sumTreeAllFin (M : ArithModel) : OutsideFactsV2.SumTree → Prop
  | .leaf a => a.IsFin
  | .add t₁ t₂ => sumTreeAllFin M t₁ ∧ sumTreeAllFin M t₂ ∧
      (M.add_rn (t₁.evalRN M) (t₂.evalRN M)).IsFin

def BoxLimits (rho0 rho1 z0 z1 : Float64Val) : Prop :=
  rho0.IsFin ∧ rho1.IsFin ∧ z0.IsFin ∧ z1.IsFin ∧ 0 ≤ rho0.val ∧ rho0.val < rho1.val ∧ rho1.val ≤ 6 * 10 ^ 4 ∧
  0 ≤ z0.val ∧ z0.val < z1.val ∧ z1.val ≤ 6 * 10 ^ 4 ∧
  (5 : ℝ) / 8 ≤ (rho1.val - rho0.val) / 2 ∧ (5 : ℝ) / 8 ≤ (z1.val - z0.val) / 2

def PieceAngleLimits (M : ArithModel) (p : PolarPiece) : Prop :=
  p.th0.IsFin ∧ p.th1.IsFin ∧ 0 ≤ p.th0.val ∧ p.th0.val < p.th1.val ∧ p.th1.val ≤ M.rn (Real.pi / 2)

def GeoBoxMatch (M : ArithModel) (g : PolarGeo) (rho0 rho1 z0 z1 : Float64Val) (Dt Dx : ℕ) : Prop :=
  g.tMid.IsFin ∧ g.tHalf.IsFin ∧ g.xMid.IsFin ∧ g.xHalf.IsFin ∧
  g.rhoMid.IsFin ∧ g.rhoHalf.IsFin ∧ g.zMid.IsFin ∧ g.zHalf.IsFin ∧
  g.degT.IsFin ∧ g.degX.IsFin ∧ g.degT.val = (Dt : ℝ) ∧ g.degX.val = (Dx : ℝ) ∧
  g.rhoMid = (centreHalf (.leaf rho0) (.leaf rho1)).1.eval M ∧
  g.rhoHalf = (centreHalf (.leaf rho0) (.leaf rho1)).2.eval M ∧
  g.zMid = (centreHalf (.leaf z0) (.leaf z1)).1.eval M ∧
  g.zHalf = (centreHalf (.leaf z0) (.leaf z1)).2.eval M ∧
  0 ≤ g.tMid.val - g.tHalf.val ∧ g.tMid.val + g.tHalf.val ≤ 1 ∧
  0 < g.tHalf.val ∧ |g.xMid.val| ≤ 1 ∧ 0 < g.xHalf.val ∧ g.xHalf.val ≤ 1 / 2

def PieceSidesBound (p : PolarPiece) (rFar lLen : ℝ) : Prop :=
  ∀ th ∈ Set.Icc p.th0.val p.th1.val,
    sideValid p.lo th ∧ sideValid p.hi th ∧ 0 ≤ edgeExact p.lo th ∧ 0 ≤ edgeExact p.hi th ∧
    edgeExact p.lo th ≤ rFar * (1 + (11 / 10 : ℝ) * (1 / 10 ^ 12)) ∧
    edgeExact p.hi th ≤ rFar * (1 + (11 / 10 : ℝ) * (1 / 10 ^ 12)) ∧
    edgeExact p.lo th - edgeExact p.hi th ≤ (1 / 10 ^ 12 + 12 * u) * rFar * (1 + 2 / 10 ^ 12) ∧
    edgeExact p.hi th - edgeExact p.lo th ≤ lLen + 2 * ((101 / 100 : ℝ) * (1 / 10 ^ 12) * rFar)

inductive SlotLeaf where
  | sym (s : LeafSym) | chi (i : Fin 4) | jet (idx : ℕ) (a : Fin 7) (b : ℤ)

def slotLeafDeg (atLeft : Bool) (d : ℤ)
    (fam : ℕ → ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) : SlotLeaf → DegTuple
  | .sym s => leafDeg s
  | .chi i => chiDeg d i
  | .jet n a b =>
      let (degT, degX, vanish, e0, e1, powX, powQ) := fam n
      jetDeg atLeft degT degX vanish e0 e1 powX powQ a b

inductive VelFamily where
  | ur | psi | utheta | omega | swirl

def velFamilySlot : VelFamily → Fin 16
  | .ur | .psi => 1 | .utheta => 4 | .omega | .swirl => 7

def SlotExprValid : DegExpr SlotLeaf → Prop
  | .symbol _ | .const => True
  | .add a b | .mul a b => SlotExprValid a ∧ SlotExprValid b
  | .inv (.symbol (.sym .q)) | .inv (.symbol (.sym .r)) => True
  | .inv _ => False

def exprHasAddTerm (p : DegExpr SlotLeaf → Prop) : DegExpr SlotLeaf → Prop
  | .add a b => p (.add a b) ∨ exprHasAddTerm p a ∨ exprHasAddTerm p b
  | e => p e

def onlyBallLeaves (n : ℕ) (b : ℤ) : DegExpr SlotLeaf → Prop
  | .symbol (.sym _) | .symbol (.chi 0) | .const => True
  | .symbol (.jet n' 0 b') => n' = n ∧ b' = b
  | .mul a c => onlyBallLeaves n b a ∧ onlyBallLeaves n b c
  | _ => False

def usesLeaf (p : SlotLeaf → Prop) : DegExpr SlotLeaf → Prop
  | .symbol s => p s
  | .mul a c => usesLeaf p a ∨ usesLeaf p c
  | _ => False

def isPassQPhaseFactor (d : ℕ) (s : DegTuple) : Prop :=
  s = DegTuple.zero ∨ s = leafDeg .K ∨ s = chiDeg d 0 ∨
  s = leafDeg .K1 ∨ s = chiDeg d 1 ∨
  s = (leafDeg .K).add (leafDeg .K) ∨ s = (leafDeg .K).add (chiDeg d 0) ∨
  s = (chiDeg d 0).add (chiDeg d 0)

def isPassQSlotMono (atLeft : Bool) (d : ℕ) (e : DegTuple) : Prop :=
  ∃ (degT degX vanish e0 e1 kx kq b0 : ℤ) (a : Fin 7) (s : DegTuple)
    (hasR hasQInv : Bool) (nDx : Fin 3) (d1 d2 : Fin 3),
    RangesFieldLimits degT e0 e1 kx kq ∧ RangesFieldLimits degX e0 e1 kx kq ∧
    0 ≤ degT ∧ 0 ≤ degX ∧ 0 ≤ vanish ∧ a.val ≤ 2 ∧
    0 ≤ b0 ∧ isPassQPhaseFactor d s ∧
    let drop1 := if 1 ≤ nDx.val then d1.val else 0
    let drop2 := if 2 ≤ nDx.val then d2.val else 0
    b0 + (drop1 : ℤ) + (drop2 : ℤ) ≤ 3 ∧
    let dxMult (k : Fin 3) : DegTuple := match k with
      | 0 => leafDeg .q | 1 => leafDeg .x | 2 => DegTuple.zero
    let dxDeg := (if 1 ≤ nDx.val then dxMult d1 else DegTuple.zero).add
      (if 2 ≤ nDx.val then dxMult d2 else DegTuple.zero)
    e = (((jetDeg atLeft degT degX vanish e0 e1 kx kq a b0).add s).add
      ((if hasR then leafDeg .r else DegTuple.zero).add
       (if hasQInv then (leafDeg .q).neg else DegTuple.zero))).add dxDeg

inductive IsPassQSlot (atLeft : Bool) (d : ℕ) : DegTuple → Prop where
  | mono {e} : isPassQSlotMono atLeft d e → IsPassQSlot atLeft d e
  | join {a b} : IsPassQSlot atLeft d a → IsPassQSlot atLeft d b → IsPassQSlot atLeft d (a.join b)

def qOwDeg (c0 c1 c2 u0 u1 u2 : DegTuple) : DegTuple :=
  let q := leafDeg .q
  let rInv2 := (leafDeg .r).neg.add (leafDeg .r).neg
  let sq (x : DegTuple) := x.add x
  let curlSq := (sq c0).join (q.add ((sq c1).join (sq c2)))
  let velSq := (sq u0).join (q.add ((sq u1).join (sq u2)))
  rInv2.add (curlSq.add velSq)

def qFieldsDeg (c0 c1 c2 u0 u1 u2 : DegTuple) : DegTuple :=
  let q := leafDeg .q
  let rInv2 := (leafDeg .r).neg.add (leafDeg .r).neg
  let sq (x : DegTuple) := x.add x
  let f0 := sq (q.add ((c1.add u2).join (c2.add u1)))
  let f1 := sq ((c2.add u0).join (c0.add u2))
  let f2 := sq ((c0.add u1).join (c1.add u0))
  rInv2.add (f0.join (q.add (f1.join f2)))

def qZDeg (c0 c1 c2 u0 u1 u2 adj : DegTuple) : DegTuple :=
  let q := leafDeg .q
  let x2 := (leafDeg .x).add (leafDeg .x)
  let rInv := (leafDeg .r).neg
  let f0 := q.add ((c1.add u2).join (c2.add u1))
  let f1 := (c2.add u0).join (c0.add u2)
  let f2 := (c0.add u1).join (c1.add u0)
  let test := f0.join (f1.join f2)
  rInv.add (test.add (adj.add (x2.add q)))

abbrev DivIdx (q : ℕ) : Type :=
  (Fin (q + 1) × Fin q) ⊕ (Fin (q + 1) × Fin (q + 1)) ⊕ (Fin q × Fin (q + 1))

noncomputable def derivMatLocal (n : ℕ) (j' j : Fin n) : ℝ :=
  if j'.val < j.val ∧ (j.val - j'.val) % 2 = 1 then
    Real.sqrt ((2 * (j.val : ℝ) + 1) * (2 * (j'.val : ℝ) + 1))
  else 0

noncomputable def divMatRLocal (r0 r1 : ℝ) (q : ℕ)
    (col : Fin (q + 1) × Fin (q + 1)) (row : Fin (q + 1) × Fin q) : ℝ :=
  if col.2.val = row.2.val then
    (2 / (r1 - r0)) * ∑ k : Fin (q + 2),
      derivMatLocal (q + 2) col.1.castSucc k * gramEntryExact r0 r1 k row.1.castSucc
  else 0

noncomputable def divMatZLocal (r0 r1 z0 z1 : ℝ) (q : ℕ)
    (col : Fin (q + 1) × Fin (q + 1)) (row : Fin q × Fin (q + 1)) : ℝ :=
  gramEntryExact r0 r1 col.1.castSucc row.1.castSucc.castSucc *
    ((2 / (z1 - z0)) * derivMatLocal (q + 1) col.2 row.2)

noncomputable def stackedVecExact (q : ℕ)
    (L1 : Fin (q + 1) → Fin (q + 1) → ℝ) (L2 : Fin q → Fin q → ℝ)
    (mu : DivIdx q → ℂ) : DivIdx q → ℂ
  | .inl (j, l) => ∑ j' : Fin (q + 1), (L1 j j' : ℂ) * mu (.inl (j', l))
  | .inr (.inl (j, l)) => ∑ j' : Fin (q + 1), (L1 j j' : ℂ) * mu (.inr (.inl (j', l)))
  | .inr (.inr (j, l)) => ∑ j' : Fin q, (L2 j j' : ℂ) * mu (.inr (.inr (j', l)))

noncomputable def stackedConstraintExact (r0 r1 z0 z1 : ℝ) (q : ℕ) (hAz : ℤ)
    (L1 : Fin (q + 1) → Fin (q + 1) → ℝ) (L2 : Fin q → Fin q → ℝ)
    (row : DivIdx q) (col : Fin (q + 1) × Fin (q + 1)) : ℂ :=
  match row with
  | .inl (j, l) => ∑ j' : Fin (q + 1), (L1 j j' : ℂ) * (divMatRLocal r0 r1 q col (j', l) : ℂ)
  | .inr (.inl (j, l)) => ∑ j' : Fin (q + 1),
      (L1 j j' : ℂ) * (if col = (j', l) then -(Complex.I * (hAz : ℂ)) else 0)
  | .inr (.inr (j, l)) => ∑ j' : Fin q, (L2 j j' : ℂ) * (divMatZLocal r0 r1 z0 z1 q col (j', l) : ℂ)

noncomputable def orthoLegLocal (a b : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (((2 * j + 1 : ℕ) : ℝ) / (b - a)) * legendreExact ((2 * x - (a + b)) / (b - a)) j

noncomputable def cellMomentLocal (r0 r1 z0 z1 : ℝ) (q : ℕ) (G : ℝ × ℝ → Fin 3 → ℂ) :
    DivIdx q → ℂ
  | .inl (j, l) => ∫ p in Set.Icc r0 r1 ×ˢ Set.Icc z0 z1,
      (p.1 : ℂ) * G p 0 * ((orthoLegLocal r0 r1 j.val p.1 * orthoLegLocal z0 z1 l.val p.2 : ℝ) : ℂ)
  | .inr (.inl (j, l)) => ∫ p in Set.Icc r0 r1 ×ˢ Set.Icc z0 z1,
      (p.1 : ℂ) * G p 1 * ((orthoLegLocal r0 r1 j.val p.1 * orthoLegLocal z0 z1 l.val p.2 : ℝ) : ℂ)
  | .inr (.inr (j, l)) => ∫ p in Set.Icc r0 r1 ×ˢ Set.Icc z0 z1,
      (p.1 : ℂ) * G p 2 * ((orthoLegLocal r0 r1 j.val p.1 * orthoLegLocal z0 z1 l.val p.2 : ℝ) : ℂ)

def isSolenoidalPolyLocal (r0 r1 z0 z1 : ℝ) (q : ℕ) (hAz : ℤ) (φ : Fin 3 → ℝ × ℝ → ℂ) : Prop :=
  ∃ (cr : Fin (q + 1) × Fin q → ℂ) (cph : Fin (q + 1) × Fin (q + 1) → ℂ)
    (cz : Fin q × Fin (q + 1) → ℂ),
    (∀ p, φ 0 p = ∑ idx : Fin (q + 1) × Fin q,
      cr idx * ((orthoLegLocal r0 r1 idx.1.val p.1 * orthoLegLocal z0 z1 idx.2.val p.2 : ℝ) : ℂ)) ∧
    (∀ p, φ 1 p = ∑ idx : Fin (q + 1) × Fin (q + 1),
      cph idx * ((orthoLegLocal r0 r1 idx.1.val p.1 * orthoLegLocal z0 z1 idx.2.val p.2 : ℝ) : ℂ)) ∧
    (∀ p, φ 2 p = ∑ idx : Fin q × Fin (q + 1),
      cz idx * ((orthoLegLocal r0 r1 idx.1.val p.1 * orthoLegLocal z0 z1 idx.2.val p.2 : ℝ) : ℂ)) ∧
    (r0 = 0 → ∀ z : ℝ, φ 0 (0, z) = 0 ∧ φ 1 (0, z) = 0) ∧
    ∀ p : ℝ × ℝ,
      (p.1 : ℂ) * deriv (fun r => φ 0 (r, p.2)) p.1 + φ 0 p +
        Complex.I * (hAz : ℂ) * φ 1 p +
        (p.1 : ℂ) * deriv (fun z => φ 2 (p.1, z)) p.2 = 0

noncomputable def projNormSqLocal (r0 r1 z0 z1 : ℝ) (q : ℕ) (hAz : ℤ)
    (G : ℝ × ℝ → Fin 3 → ℂ) : ℝ :=
  let rect := Set.Icc r0 r1 ×ˢ Set.Icc z0 z1
  sSup {val : ℝ | ∃ φ : Fin 3 → ℝ × ℝ → ℂ, isSolenoidalPolyLocal r0 r1 z0 z1 q hAz φ ∧
    let den := ∫ p in rect, p.1 * ∑ c : Fin 3, ‖φ c p‖ ^ 2
    den ≠ 0 ∧
    val = ‖∫ p in rect, (p.1 : ℂ) * ∑ c : Fin 3, G p c * starRingEnd ℂ (φ c p)‖ ^ 2 / den}

def IsDotReal (M : ArithModel) {n : ℕ} (xs ys : Fin n → Float64Val) (out : Float64Val) : Prop :=
  (n = 0 ∧ out = float64Zero) ∨
  ∃ t : DotTree, (OutsideFactsV2.leafPairs t).Perm (List.ofFn fun k => (xs k, ys k)) ∧
    DotNoUF M t ∧ (t.evalRN M).IsFin ∧ out = t.evalRN M

def RuleDiscsOK (M : ArithModel) (Lb : ArithLibsV5) (S : MajorantSites) (siteCexp : ℕ)
    (p : PolarPiece) (g : PolarGeo) (wK : Float64Val) (q : ℕ) (L0 rc beta : Float64Val)
    (rho : ℝ) (isV : Bool) (Mval : FExpr) : Prop :=
  (∀ k : Fin 24, ∀ j' : Fin 8,
    let (a, ar, ld, lr) := ruleDisc Lb siteCexp p rho isV k j'
    let res := logMajorantDisc M Lb S p g a ar ld lr wK q L0 rc beta
    ¬ res.2 ∧ res.1.Good M ∧ (res.1.eval M).val ≤ (Mval.eval M).val) ∧
  ((∀ k : Fin 24, ∀ j' : Fin 8,
      let (a, ar, ld, lr) := ruleDisc Lb siteCexp p rho isV k j'
      (discStripRight M Lb S p a ar ld lr rc).1) ∨
   (∀ k : Fin 24, ∀ j' : Fin 8,
      let (a, ar, ld, lr) := ruleDisc Lb siteCexp p rho isV k j'
      (discStripRight M Lb S p a ar ld lr rc).2))

end Rnd4aC

def RND_304 : Prop :=
  (∀ a b : DegTuple, (a.add b).T = a.T + b.T ∧ (a.neg).T = -a.T ∧ (a.join b).T = max a.T b.T) ∧
  (∀ s : LeafSym, (leafDeg s).T = 0) ∧ (∀ (d : ℤ) (idx : Fin 4), d ≤ (chiDeg d idx).T) ∧
  (∀ (atLeft : Bool) (degT degX vanish e0 e1 powX powQ b : ℤ),
    (jetDeg atLeft degT degX vanish e0 e1 powX powQ 0 b).T = degT + e0 + e1) ∧
  (∀ (d N : ℕ) (atLeft atRight atLastX : Bool) (nw Nt Nx : ℤ)
    (knotsChi breaksC breaksN : List ℝ) (a b : ℝ)
    (famType : Rnd4aC.VelFamily) (famIdx : ℕ) (bJet : ℤ)
    (fam : ℕ → ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ)
    (slotExpr : Fin 16 → DegExpr Rnd4aC.SlotLeaf),
    0 ≤ nw → a < b → a ∈ breaksC → b ∈ breaksC →
    (∀ k ∈ knotsChi, k ∈ breaksC) → (∀ x ∈ breaksC, x ∈ breaksN) → breaksN.Pairwise (· < ·) →
    (∃ k0 k1 : ℝ, k0 ≤ a ∧ b ≤ k1 ∧ ∀ k ∈ knotsChi, k ≤ k0 ∨ k1 ≤ k) →
    (∀ n, 0 ≤ (fam n).1 ∧ 0 ≤ (fam n).2.2.2.1 ∧ 0 ≤ (fam n).2.2.2.2.1) →
    (∀ i : Fin 16, Rnd4aC.SlotExprValid (slotExpr i)) →
    Rnd4aC.exprHasAddTerm (fun e => Rnd4aC.onlyBallLeaves famIdx bJet e ∧
      Rnd4aC.usesLeaf (· = .chi 0) e ∧ Rnd4aC.usesLeaf (· = .jet famIdx 0 bJet) e)
      (slotExpr (Rnd4aC.velFamilySlot famType)) →
    let leaf := Rnd4aC.slotLeafDeg atLeft (d : ℤ) fam
    WeightRuleValid atLeft atRight atLastX (gradFourthDeg fun i => countDegree leaf (slotExpr i)) nw Nt Nx →
    Nt ≤ (N : ℤ) → RangesNormsCellNodesTest N → d ≤ 50)

def RND_305 : Prop :=
  (∀ a b : DegTuple, (a.add b).Tx = a.Tx + b.Tx ∧ (a.join b).Tx = max a.Tx b.Tx) ∧
  (∀ (atLeft : Bool) (degT degX vanish e0 e1 kx kq b : ℤ) (a : Fin 7),
    RangesFieldLimits degT e0 e1 kx kq → RangesFieldLimits degX e0 e1 kx kq →
    0 ≤ degT → 0 ≤ vanish → a.val ≤ 2 → 0 ≤ b → b ≤ 3 → (jetDeg atLeft degT degX vanish e0 e1 kx kq a b).T ≤ 58 ∧
    (jetDeg atLeft degT degX vanish e0 e1 kx kq a b).pd = 0 ∧ (jetDeg atLeft degT degX vanish e0 e1 kx kq a b).Tx ≤ 54) ∧
  (∀ (d : ℕ) (atLeft : Bool) (nwT nwX : ℤ) (c0 c1 c2 u0 u1 u2 adj : DegTuple),
    d ≤ 50 → (nwT = 8 ∨ nwT = 16) → nwX = 8 →
    Rnd4aC.IsPassQSlot atLeft d c0 → Rnd4aC.IsPassQSlot atLeft d c1 → Rnd4aC.IsPassQSlot atLeft d c2 →
    Rnd4aC.IsPassQSlot atLeft d u0 → Rnd4aC.IsPassQSlot atLeft d u1 → Rnd4aC.IsPassQSlot atLeft d u2 →
    Rnd4aC.IsPassQSlot atLeft 0 adj →
    (∀ deg ∈ [Rnd4aC.qOwDeg c0 c1 c2 u0 u1 u2,
              Rnd4aC.qFieldsDeg c0 c1 c2 u0 u1 u2,
              Rnd4aC.qZDeg c0 c1 c2 u0 u1 u2 adj],
      roundedRule 4 (weightRule deg nwT).2.2.1 ≤ 340 ∧ roundedRule 4 (weightRule deg nwX).2.2.2 ≤ 132))

def RND_330 : Prop :=
  ∀ (M : ArithModel) (n : ℕ) (z : Float64Val) (del : ℝ), n ≤ 60 → z.IsFin → 0 ≤ del → |z.val| ≤ 1 + del →
    (n : ℝ) * (del + Real.sqrt (2 * del + del ^ 2)) ≤ 1 / 150 → (∀ k : ℕ, 1 ≤ k → k < n →
      let prev := legendrePair M z (k - 1)
      (Rnd4aC.legendreStepExpr z k prev.1 prev.2).Good M) →
    |(legendreVal M z n).val - legendreExact z.val n| ≤
      (57 / 10 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) * u ∧
    |legendreExact z.val n| ≤ 10067 / 10000

def RND_331 : Prop :=
  ∀ (M : ArithModel) (Lb : ArithLibsV5), OutsideFactsV5 M Lb → ∀ (siteHyp siteAtan2 siteSin siteCos : ℕ)
    (p : PolarPiece) (inner outer rho0 rho1 z0 z1 loC hiC : Float64Val) (T1 : ℝ),
    let near := (ringNear Lb siteHyp rho0 z0).eval M
    let far := (ringFar Lb siteHyp rho1 z1).eval M
    let firstA := (ringAngle Lb siteAtan2 rho0 z1).eval M
    let lastA := (ringAngle Lb siteAtan2 rho1 z0).eval M
    let centre := ((.leaf p.th0 + .leaf p.th1) / 2 : FExpr).eval M
    let e := (1 / 10 ^ 12 + 12 * u) * far.val * (1 + 2 / 10 ^ 12)
    inner.IsFin → 0 ≤ inner.val → (outer = .posInf ∨ (outer.IsFin ∧ inner.val < outer.val)) →
    Rnd4aC.BoxLimits rho0 rho1 z0 z1 → (rho0.val = 0 ∨ 1 / 10 ^ 12 ≤ rho0.val) → (z0.val = 0 ∨ 1 / 10 ^ 12 ≤ z0.val) →
    Rnd4aC.PieceAngleLimits M p → (p.th0.val = 0 ∨ 1 / 10 ^ 12 ≤ p.th0.val) →
    (M.rn (Real.pi / 2) - p.th1.val = 0 ∨ 1 / 10 ^ 12 ≤ M.rn (Real.pi / 2) - p.th1.val) →
    Rnd4aC.tiltExact p ≤ T1 → T1 ≤ 10 ^ 3 → ringHitTest M near far firstA lastA inner outer loC hiC →
    firstA.IsFin → lastA.IsFin → firstA.val ≤ p.th0.val → p.th1.val ≤ lastA.val →
    p.lo ∈ pieceBelow inner rho0 z0 → p.hi ∈ pieceAbove outer rho1 z1 →
    ltF (edgeHeld M Lb siteSin siteCos p.lo centre) (edgeHeld M Lb siteSin siteCos p.hi centre) →
    pieceExtremalTest M Lb siteSin siteCos p inner outer rho0 rho1 z0 z1 far → ∀ th ∈ Set.Icc p.th0.val p.th1.val,
      Rnd4aC.sideValid p.lo th ∧ Rnd4aC.sideValid p.hi th ∧ (∀ s ∈ pieceBelow inner rho0 z0, Rnd4aC.sideValid s th →
        edgeExact s th - e ≤ edgeExact p.lo th) ∧
      (∀ s ∈ pieceAbove outer rho1 z1, Rnd4aC.sideValid s th →
        edgeExact p.hi th ≤ edgeExact s th + e) ∧
      edgeExact p.lo th - edgeExact p.hi th ≤ e ∧ edgeExact p.lo th ≤ far.val * (1 + (11 / 10 : ℝ) * (1 / 10 ^ 12)) ∧
      edgeExact p.hi th ≤ far.val * (1 + (11 / 10 : ℝ) * (1 / 10 ^ 12))

def RND_332 : Prop :=
  ∀ (M : ArithModel) (Lb : ArithLibsV5), OutsideFactsV5 M Lb →
  ∀ (siteHyp siteAtan2 siteAcos siteSin siteCos siteTan0 siteTan1 : ℕ)
    (q nSub : ℕ) (L0 t0 t1 x0 x1 rho0 rho1 z0 z1 drop : Float64Val)
    (cuts : List Float64Val) (subIntervals : Fin nSub → List (Float64Val × Float64Val))
    (subFound : Fin nSub → List PolarPiece) (g : ℝ × ℝ → ℝ) (tMax S : ℝ),
    let (rIn, rOut) := (cellPiecesRadius M L0 t0, cellPiecesRadius M L0 t1)
    let (rInEx, rOutEx) := (L0.val * t0.val / (1 - t0.val), L0.val * t1.val / (1 - t1.val))
    let (thLoEx, thHiEx) := (Real.arccos x1.val, Real.arccos x0.val)
    let loC := (FExpr.fn1 Real.arccos (Lb.acos siteAcos) (.leaf x1)).eval M
    let hiC := (FExpr.fn1 Real.arccos (Lb.acos siteAcos) (.leaf x0)).eval M
    let near := (ringNear Lb siteHyp rho0 z0).eval M
    let far := (ringFar Lb siteHyp rho1 z1).eval M
    let firstA := (ringAngle Lb siteAtan2 rho0 z1).eval M
    let lastA := (ringAngle Lb siteAtan2 rho1 z0).eval M
    let (start, stop) := (pyMax loC firstA, pyMin hiC lastA)
    let density := L0.val ^ 2 * ((2 * q + 1 : ℕ) : ℝ) /
      Real.sqrt ((rho1.val - rho0.val) * (z1.val - z0.val))
    let diag := Real.sqrt ((rho1.val - rho0.val) ^ 2 + (z1.val - z0.val) ^ 2)
    let l := min (if t1.val < 1 then rOut.val - rIn.val else diag) diag
    let exactCell : Set (ℝ × ℝ) := {pt |
      rInEx ≤ pt.1 ∧ (t1.val < 1 → pt.1 ≤ rOutEx) ∧ thLoEx ≤ pt.2 ∧ pt.2 ≤ thHiEx ∧
      rho0.val ≤ pt.1 * Real.sin pt.2 ∧ pt.1 * Real.sin pt.2 ≤ rho1.val ∧
      z0.val ≤ pt.1 * Real.cos pt.2 ∧ pt.1 * Real.cos pt.2 ≤ z1.val}
    L0.IsFin → 10 ≤ L0.val → L0.val ≤ 100 →
    t0.IsFin → t1.IsFin → 0 ≤ t0.val → t0.val < t1.val → t1.val ≤ 1 → 1 / 10 ^ 7 ≤ t1.val - t0.val →
    (t0.val = 0 ∨ 1 / 10 ^ 12 ≤ t0.val) → (t1.val = 1 ∨ 1 / 10 ^ 12 ≤ 1 - t1.val) →
    x0.IsFin → x1.IsFin → 0 ≤ x0.val → x0.val < x1.val → x1.val ≤ 1 → Rnd4aC.BoxLimits rho0 rho1 z0 z1 →
    (rho0.val = 0 ∨ 1 / 10 ^ 12 ≤ rho0.val) → (z0.val = 0 ∨ 1 / 10 ^ 12 ≤ z0.val) →
    drop.IsFin → 0 ≤ drop.val → 0 ≤ tMax → tMax ≤ 1 → 0 ≤ S → MeasureTheory.AEStronglyMeasurable g MeasureTheory.volume →
    (∀ pt : ℝ × ℝ, |g pt| ≤ density * tMax * (1186 / 1000) * S) →
    1 ≤ nSub → ∀ (hcuts : cuts.length = nSub + 1), CutsOrderedTest cuts →
    cuts.head? = some rIn → cuts.getLast? = some rOut → (∀ k : Fin nSub, (cuts.get ⟨k.val, by omega⟩).IsFin) →
    (¬ ringHitTest M near far firstA lastA rIn rOut loC hiC →
      (∫ pt in exactCell, g pt) = 0) ∧
    (ringHitTest M near far firstA lastA rIn rOut loC hiC →
      (∀ k : Fin nSub,
        let cIn := cuts.get ⟨k.val, by omega⟩
        let cOut := cuts.get ⟨k.val + 1, by omega⟩
        let ivs := subIntervals k
        ivs.length ≤ 11 ∧ ivs.Pairwise (fun x y => x.2.val ≤ y.1.val) ∧
        (∀ iv ∈ ivs, iv.1.IsFin ∧ iv.2.IsFin ∧ iv.1.val < iv.2.val) ∧ (ltF start stop → ∃ hne : ivs ≠ [],
          (ivs.head hne).1 = start ∧ (ivs.getLast hne).2 = stop ∧
          ∀ i (hi : i + 1 < ivs.length), (ivs[i]'(by omega)).2 = (ivs[i + 1]'hi).1) ∧
        (subFound k).Nodup ∧ (∀ p ∈ subFound k, (p.th0, p.th1) ∈ ivs) ∧
        (¬ ltF start stop → ivs = []) ∧
        (∀ iv ∈ ivs,
          (ltF ((.leaf iv.2 - .leaf iv.1 : FExpr).eval M)
              (roundRNVal M.rn M.rn_mem (1 / 10 ^ 14)) ∧
            ∀ p ∈ subFound k, (p.th0, p.th1) ≠ iv) ∨
          (¬ ltF ((.leaf iv.2 - .leaf iv.1 : FExpr).eval M)
              (roundRNVal M.rn M.rn_mem (1 / 10 ^ 14)) ∧
            ((∃! p, p ∈ subFound k ∧ p.th0 = iv.1 ∧ p.th1 = iv.2 ∧
              let centre := ((.leaf p.th0 + .leaf p.th1) / 2 : FExpr).eval M
              p.lo ∈ pieceBelow cIn rho0 z0 ∧ p.hi ∈ pieceAbove cOut rho1 z1 ∧
              p.th1.val ≤ M.rn (Real.pi / 2) ∧ (p.th0.val = 0 ∨ 1 / 10 ^ 12 ≤ p.th0.val) ∧
              (M.rn (Real.pi / 2) - p.th1.val = 0 ∨ 1 / 10 ^ 12 ≤ M.rn (Real.pi / 2) - p.th1.val) ∧
              Rnd4aC.tiltExact p ≤ 10 ^ 3 ∧
              (∀ s ∈ pieceBelow cIn rho0 z0, leF (edgeHeld M Lb siteSin siteCos s centre)
                    (edgeHeld M Lb siteSin siteCos p.lo centre)) ∧
              (∀ s ∈ pieceAbove cOut rho1 z1, leF (edgeHeld M Lb siteSin siteCos p.hi centre)
                    (edgeHeld M Lb siteSin siteCos s centre)) ∧
              ltF (edgeHeld M Lb siteSin siteCos p.lo centre)
                  (edgeHeld M Lb siteSin siteCos p.hi centre) ∧
              ¬ pieceEmptyMiddleTest M Lb siteSin siteCos p far ∧
              pieceExtremalTest M Lb siteSin siteCos p cIn cOut rho0 rho1 z0 z1 far) ∨
             ((∀ p ∈ subFound k, (p.th0, p.th1) ≠ iv) ∧
              ∃ lo hi : PieceSide,
                let pp : PolarPiece := ⟨0, 0, 0, iv.1, iv.2, lo, hi⟩
                let centre := ((.leaf iv.1 + .leaf iv.2) / 2 : FExpr).eval M
                let dropExpr := pieceDropTerm M Lb siteSin siteCos siteTan0 siteTan1 pp
                  cIn cOut rho0 rho1 z0 z1 far
                lo ∈ pieceBelow cIn rho0 z0 ∧ hi ∈ pieceAbove cOut rho1 z1 ∧
                (∀ s ∈ pieceBelow cIn rho0 z0,
                  leF (edgeHeld M Lb siteSin siteCos s centre)
                      (edgeHeld M Lb siteSin siteCos lo centre)) ∧
                (∀ s ∈ pieceAbove cOut rho1 z1,
                  leF (edgeHeld M Lb siteSin siteCos hi centre)
                      (edgeHeld M Lb siteSin siteCos s centre)) ∧
                pieceEmptyMiddleTest M Lb siteSin siteCos pp far ∧ iv.2.val ≤ M.rn (Real.pi / 2) ∧
                (cOut.IsFin → (edgeHeld M Lb siteSin siteCos lo iv.1).IsFin →
                  (edgeHeld M Lb siteSin siteCos lo iv.2).IsFin →
                  (edgeHeld M Lb siteSin siteCos hi iv.1).IsFin →
                  (edgeHeld M Lb siteSin siteCos hi iv.2).IsFin → dropExpr.Good M) ∧
                (dropExpr.eval M).IsFin ∧
                leF (dropExpr.eval M) drop))))) →
      |(∫ pt in exactCell, g pt) -
        ∑ k : Fin nSub, ((subFound k).map fun p =>
          ∫ pt in Rnd4aC.pieceExactSet (cuts.get ⟨k.val, by omega⟩)
            (cuts.get ⟨k.val + 1, by omega⟩) rho0 rho1 z0 z1 p.th0.val p.th1.val, g pt).sum| ≤
      (nSub : ℝ) * density * l * ((14 / 10 ^ 14 : ℝ) + (134 / 10 : ℝ) * drop.val) * S +
      ∑ k : Fin nSub, ((subFound k).map fun p =>
        density * tMax * (1186 / 1000) * S * (p.th1.val - p.th0.val) * ((61 / 10 : ℝ) * u * far.val)).sum)

def RND_333 : Prop :=
  ∀ (M : ArithModel) (Lb : ArithLibsV5), OutsideFactsV5 M Lb →
  ∀ (siteSin siteCos siteLog1p : ℕ), Rnd4aC.CardFun4u Lb siteSin siteCos siteLog1p →
  ∀ (p : PolarPiece) (g : PolarGeo) (xu xv L0 rc beta far thHat : Float64Val)
    (xuEx xvEx D1 T1 rNear : ℝ),
    let a := D1 / u
    let G := 4 * a * (T1 - 1) + 15
    let mu := far.val * L0.val / (rNear + L0.val) ^ 2
    let nu := min (far.val / max rNear (1 / 10 ^ 30)) (far.val / (2 * rc.val))
    let ex := pieceNodeExact p g xuEx xvEx L0.val rc.val beta.val
    let c0 := pieceNodeCoords Lb siteSin siteCos siteLog1p p g xu xv L0 rc beta
    let c := Rnd4aC.pieceNodeCoordsAt Lb siteSin siteCos siteLog1p p g xu L0 rc beta thHat
    let (rho0, rho1) := (g.rhoMid.val - g.rhoHalf.val, g.rhoMid.val + g.rhoHalf.val)
    let (z0, z1) := (g.zMid.val - g.zHalf.val, g.zMid.val + g.zHalf.val)
    let tol := (1 : ℝ) / 10 ^ 12
    let eSide := (tol + 12 * u) * far.val * (1 + 2 * tol)
    Rnd4aC.PieceAngleLimits M p → L0.IsFin → 10 ≤ L0.val → L0.val ≤ 100 → rc.IsFin → 10 ≤ rc.val →
    beta.IsFin → 0 ≤ beta.val → beta.val ≤ 40 → far.IsFin → 0 < far.val → far.val ≤ 85000 →
    0 ≤ rNear → Rnd4aC.tiltExact p ≤ T1 → T1 ≤ 10 ^ 3 → g.tMid.IsFin → g.tHalf.IsFin → g.xMid.IsFin → g.xHalf.IsFin →
    g.rhoMid.IsFin → g.rhoHalf.IsFin → g.zMid.IsFin → g.zHalf.IsFin →
    |g.tMid.val| ≤ 1 → 0 < g.tHalf.val → g.tHalf.val ≤ 1 / 2 →
    |g.xMid.val| ≤ 1 → 0 < g.xHalf.val → g.xHalf.val ≤ 1 / 2 →
    0 ≤ rho0 → rho1 ≤ 6 * 10 ^ 4 → (5 : ℝ) / 8 ≤ g.rhoHalf.val → 0 ≤ z0 → z1 ≤ 6 * 10 ^ 4 → (5 : ℝ) / 8 ≤ g.zHalf.val →
    far.val ≥ Real.sqrt (rho1 ^ 2 + z1 ^ 2) * (1 - 8 * u) → (rNear ≤ max 0 (Real.sqrt (rho0 ^ 2 + z0 ^ 2)) ∨
      ∀ th ∈ Set.Icc p.th0.val p.th1.val, rNear - eSide ≤ edgeExact p.lo th) →
    (∀ th ∈ Set.Icc p.th0.val p.th1.val,
      Rnd4aC.sideValid p.lo th ∧ Rnd4aC.sideValid p.hi th ∧ 0 ≤ edgeExact p.lo th ∧ 0 ≤ edgeExact p.hi th ∧
      edgeExact p.lo th ≤ far.val * (1 + (11 / 10 : ℝ) * tol) ∧
      edgeExact p.hi th ≤ far.val * (1 + (11 / 10 : ℝ) * tol) ∧
      edgeExact p.lo th - edgeExact p.hi th ≤ eSide ∧
      rNear - eSide ≤ edgeExact p.lo th) →
    xu.IsFin → xv.IsFin → -1 ≤ xuEx → xuEx ≤ 1 → -1 ≤ xvEx → xvEx ≤ 1 →
    |xu.val - xuEx| ≤ 2 * u * |xuEx| → |xv.val - xvEx| ≤ 2 * u * |xvEx| →
    |ex.xiT| ≤ 1001 / 1000 → |ex.xiX| ≤ 1001 / 1000 → |ex.xiRho| ≤ 1001 / 1000 → |ex.xiZ| ≤ 1001 / 1000 →
    6 * u ≤ D1 → D1 ≤ 100 * u → thHat.IsFin → |thHat.val - ex.th| ≤ D1 →
    c0.th.Good M → Rnd4aC.CoordsGood M c → |(c0.th.eval M).val - ex.th| ≤ 6 * u ∧
    |(c.cs.eval M).val - Real.cos ex.th| ≤ (a + 4) * u ∧
    |(c.sn.eval M).val - Real.sin ex.th| ≤ (a + 4) * u ∧ |(c.r.eval M).val - ex.r| ≤ G * u * far.val ∧
    |(c.hi.eval M).val - edgeExact p.hi ex.th| ≤ (4 * a * (T1 - 1) + 6) * u * far.val ∧
    |(c.lo.eval M).val - edgeExact p.lo ex.th| ≤ (4 * a * (T1 - 1) + 6) * u * far.val ∧
    |(c.xiX.eval M).val - ex.xiX| ≤ (a + 66 / 10) * u / g.xHalf.val ∧
    |(c.xiT.eval M).val - ex.xiT| ≤ ((101 / 100 : ℝ) * G * mu + 46 / 10) * u / g.tHalf.val ∧
    |(c.xiRho.eval M).val - ex.xiRho| ≤
      (G + a + 10) * u * far.val / min g.rhoHalf.val g.zHalf.val ∧
    |(c.xiZ.eval M).val - ex.xiZ| ≤
      (G + a + 10) * u * far.val / min g.rhoHalf.val g.zHalf.val ∧
    |(c.phi.eval M).val - ex.phi| ≤
      beta.val * u * ((101 / 100 : ℝ) * G * nu + 11 * Real.log (1 + far.val / rc.val))

def RND_334 : Prop :=
  ∀ (M : ArithModel) (Lb : ArithLibsV5), OutsideFactsV5 M Lb →
  ∀ (siteHyp siteTan0 siteTan1 siteSin siteCos siteLog1p siteDt siteDx siteDot siteCexp : ℕ),
    Rnd4aC.CardFun4u Lb siteSin siteCos siteLog1p →
  ∀ (p : PolarPiece) (g : PolarGeo) (Rb L0 rc beta wK wRow rIn rOut rho0 rho1 z0 z1 : Float64Val)
    (q Dt Dx Nu Nv : ℕ) (comp : Fin 3) (isIm : Bool) (j l : ℕ) (normJ normL : Float64Val)
    (xu wu : Fin Nu → Float64Val) (xuEx wuEx : Fin Nu → ℝ)
    (xv wv : Fin Nv → Float64Val) (xvEx wvEx : Fin Nv → ℝ)
    (C : Fin 3 → Fin (Dt + 1) → Fin (Dx + 1) → Float64Val × Float64Val)
    (T1 piecesPerCell numMin numMax : ℝ),
    let (kappa, rFar, tilt) :=
      roundingPerBound Lb siteHyp siteTan0 siteTan1 siteLog1p p g Rb L0 rc beta wK q Nu Nv
    let C_c (i : Fin 3) (a : Fin (Dt + 1)) (b : Fin (Dx + 1)) : ℂ := ⟨(C i a b).1.val, (C i a b).2.val⟩
    let S : ℝ := (Finset.univ.image fun i : Fin 3 =>
      ∑ a : Fin (Dt + 1), ∑ b : Fin (Dx + 1), ‖C_c i a b‖).max'
      ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
    let cfEx := (L0.val ^ 2 * ((2 * q + 1 : ℕ) : ℝ) / 2) / Real.sqrt (g.rhoHalf.val * g.zHalf.val)
    let diag := Real.sqrt ((rho1.val - rho0.val) ^ 2 + (z1.val - z0.val) ^ 2)
    let lLen := min (if rOut.IsFin then rOut.val - rIn.val else diag) diag
    let B := 2 * cfEx * (g.tMid.val + g.tHalf.val) * S * (p.th1.val - p.th0.val) * lLen
    let mStarC : ℂ := ∑ u : Fin Nu, ∑ v : Fin Nv, ((wuEx u * wvEx v : ℝ) : ℂ) *
      Rnd4aC.pieceIntegrandExact p g L0.val rc.val beta.val wRow.val C_c comp j l (xuEx u) (xvEx v)
    let mStar : ℝ := if isIm then mStarC.im else mStarC.re
    let coords (uv : Fin Nu × Fin Nv) :=
      pieceNodeCoords Lb siteSin siteCos siteLog1p p g (xu uv.1) (xv uv.2) L0 rc beta
    let fit (i : Fin 3) (uv : Fin Nu × Fin Nv) : CNum :=
      let pt (a : Fin (Dt + 1)) : FExpr := .leaf (legendreVal M ((coords uv).xiT.eval M) a.val)
      let px (b : Fin (Dx + 1)) : FExpr := .leaf (legendreVal M ((coords uv).xiX.eval M) b.val)
      ⟨pieceFitEntry Lb siteDt siteDx pt px (fun a b => .leaf (C i a b).1),
       pieceFitEntry Lb siteDt siteDx pt px (fun a b => .leaf (C i a b).2)⟩
    let tests (uv : Fin Nu × Fin Nv) : FExpr :=
      ((.leaf (legendreVal M ((coords uv).xiRho.eval M) j) * .leaf normJ) *
       (.leaf (legendreVal M ((coords uv).xiZ.eval M) l) * .leaf normL)) *
      pieceJac Lb siteSin siteCos siteLog1p p g (xu uv.1) (xv uv.2) (wu uv.1) (wv uv.2) L0 rc beta
    let mHat := pieceMomentEntry Lb siteDot siteCexp tests (fit 0) (fit 1) (fit 2)
      (fun uv => (coords uv).sn) (fun uv => (coords uv).cs) (fun uv => (coords uv).phi) wRow comp isIm
    0 < Nu → 0 < Nv → 1 ≤ Dt → 1 ≤ Dx → j ≤ q → l ≤ q → normJ.IsFin → normL.IsFin →
    |normJ.val - Real.sqrt ((2 * j + 1 : ℕ) : ℝ)| ≤ 2 * u * Real.sqrt ((2 * j + 1 : ℕ) : ℝ) →
    |normL.val - Real.sqrt ((2 * l + 1 : ℕ) : ℝ)| ≤ 2 * u * Real.sqrt ((2 * l + 1 : ℕ) : ℝ) →
    IsGaussOnCard xuEx wuEx xu wu → IsGaussOnCard xvEx wvEx xv wv →
    (∑ u : Fin Nu, wuEx u) = 2 → (∑ v : Fin Nv, wvEx v) = 2 → (∀ i a b, (C i a b).1.IsFin ∧ (C i a b).2.IsFin) →
    wRow.IsFin → wK.IsFin → 0 ≤ wK.val → |wRow.val| ≤ wK.val → L0.IsFin → 10 ≤ L0.val → rc.IsFin → 10 ≤ rc.val →
    beta.IsFin → 0 ≤ beta.val → beta.val ≤ 40 → Rb.IsFin → 0 ≤ Rb.val →
    rIn.IsFin → 0 ≤ rIn.val → (rOut = .posInf ∨ (rOut.IsFin ∧ rIn.val < rOut.val)) →
    Rnd4aC.BoxLimits rho0 rho1 z0 z1 → Rnd4aC.GeoBoxMatch M g rho0 rho1 z0 z1 Dt Dx →
    Rnd4aC.PieceAngleLimits M p → PieceAngleWidthTest M p.th0 p.th1 → Rnd4aC.tiltExact p ≤ T1 →
    AllowanceConditionsTest (kappa.eval M).val T1 (max Dt Dx) piecesPerCell q →
    UnderflowConditionsTest L0.val 60000 (min g.rhoHalf.val g.zHalf.val) (max Dt Dx) numMin numMax →
    (∀ v ∈ [rho0.val, rho1.val, z0.val, z1.val, p.th0.val, M.rn (Real.pi / 2) - p.th1.val],
      v = 0 ∨ (numMin ≤ v ∧ v ≤ numMax)) →
    Rnd4aC.PieceSidesBound p (rFar.eval M).val lLen → (∀ th ∈ Set.Icc p.th0.val p.th1.val,
      max Rb.val (Real.sqrt (rho0.val ^ 2 + z0.val ^ 2)) * (1 - 1 / 10 ^ 9) -
        (1 / 10 ^ 12 + 12 * u) * (rFar.eval M).val * (1 + 2 / 10 ^ 12) ≤ edgeExact p.lo th) →
    (∀ uu vv : ℝ, -1 ≤ uu → uu ≤ 1 → -1 ≤ vv → vv ≤ 1 →
      let e := pieceNodeExact p g uu vv L0.val rc.val beta.val
      let rN := max Rb.val (Real.sqrt (rho0.val ^ 2 + z0.val ^ 2)) * (1 - 1 / 10 ^ 9)
      |e.xiX| ≤ 1 + 19 * u / g.xHalf.val ∧ |e.xiT| ≤ 1 + (11 / 10 : ℝ) * (1 / 10 ^ 12) *
        ((rFar.eval M).val * L0.val / (rN + L0.val) ^ 2) / g.tHalf.val ∧
      |e.xiRho| ≤ 1 + (11 / 10 : ℝ) * (1 / 10 ^ 12) * (rFar.eval M).val / g.rhoHalf.val ∧
      |e.xiZ| ≤ 1 + (11 / 10 : ℝ) * (1 / 10 ^ 12) * (rFar.eval M).val / g.zHalf.val) →
    (∀ uv, Rnd4aC.CoordsGood M (coords uv)) → (∀ uv, ∀ a : Fin (Dt + 1), ∀ k : ℕ, 1 ≤ k → k < a.val →
      let prev := legendrePair M ((coords uv).xiT.eval M) (k - 1)
      (Rnd4aC.legendreStepExpr ((coords uv).xiT.eval M) k prev.1 prev.2).Good M) →
    (∀ uv, ∀ b : Fin (Dx + 1), ∀ k : ℕ, 1 ≤ k → k < b.val →
      let prev := legendrePair M ((coords uv).xiX.eval M) (k - 1)
      (Rnd4aC.legendreStepExpr ((coords uv).xiX.eval M) k prev.1 prev.2).Good M) →
    (∀ uv, ∀ k : ℕ, 1 ≤ k → k < j →
      let prev := legendrePair M ((coords uv).xiRho.eval M) (k - 1)
      (Rnd4aC.legendreStepExpr ((coords uv).xiRho.eval M) k prev.1 prev.2).Good M) →
    (∀ uv, ∀ k : ℕ, 1 ≤ k → k < l →
      let prev := legendrePair M ((coords uv).xiZ.eval M) (k - 1)
      (Rnd4aC.legendreStepExpr ((coords uv).xiZ.eval M) k prev.1 prev.2).Good M) →
    kappa.Good M → rFar.Good M → tilt.Good M → mHat.Good M → |(mHat.eval M).val - mStar| ≤
      B * ((64 / 100 : ℝ) * (kappa.eval M).val + 31 * u * T1 * (rFar.eval M).val / lLen)

def RND_335 : Prop :=
  ∀ (M : ArithModel) (Lb : ArithLibsV5), OutsideFactsV5 M Lb →
  ∀ (S : MajorantSites) (siteCexp siteExp sitePowT siteHyp siteTan0 siteTan1 siteSin siteCos siteLog1p : ℕ),
    Rnd4aC.CardFun4u Lb siteSin siteCos siteLog1p →
  ∀ (p : PolarPiece) (g : PolarGeo) (Rb L0 rc beta wK wRow rIn rOut rho0 rho1 z0 z1 : Float64Val)
    (q Dt Dx Nu Nv : ℕ) (comp : Fin 3) (j l : ℕ) (rhoU rhoV : ℝ) (MvalU MvalV : FExpr)
    (xuEx wuEx : Fin Nu → ℝ) (xvEx wvEx : Fin Nv → ℝ)
    (C : Fin 3 → Fin (Dt + 1) → Fin (Dx + 1) → ℂ) (T1 piecesPerCell numMin numMax : ℝ),
    let (kappa, rFar, tilt) :=
      roundingPerBound Lb siteHyp siteTan0 siteTan1 siteLog1p p g Rb L0 rc beta wK q Nu Nv
    let cfExpr := pieceCf L0 q g.rhoHalf g.zHalf
    let logTarget := Rnd4aC.pieceLogTarget Lb S.log sitePowT p g (.leaf L0) cfExpr
    let (nuExpr, euExpr) := pieceRuleError M Lb S.log siteExp MvalU logTarget rhoU
    let (nvExpr, evExpr) := pieceRuleError M Lb S.log siteExp MvalV logTarget rhoV
    let (_, half) := centreHalf (.leaf p.th0) (.leaf p.th1)
    let E := (euExpr + evExpr) * half
    let Smax : ℝ := (Finset.univ.image fun i : Fin 3 =>
      ∑ a : Fin (Dt + 1), ∑ b : Fin (Dx + 1), ‖C i a b‖).max'
      ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
    let cfEx := (L0.val ^ 2 * ((2 * q + 1 : ℕ) : ℝ) / 2) / Real.sqrt (g.rhoHalf.val * g.zHalf.val)
    let diag := Real.sqrt ((rho1.val - rho0.val) ^ 2 + (z1.val - z0.val) ^ 2)
    let lLen := min (if rOut.IsFin then rOut.val - rIn.val else diag) diag
    let B := 2 * cfEx * (g.tMid.val + g.tHalf.val) * Smax * (p.th1.val - p.th0.val) * lLen
    let f (xu xv : ℝ) : ℂ :=
      Rnd4aC.pieceIntegrandExact p g L0.val rc.val beta.val wRow.val C comp j l xu xv
    let I : ℂ := ∫ xv in (-1 : ℝ)..1, ∫ xu in (-1 : ℝ)..1, f xu xv
    let mStar : ℂ := ∑ u : Fin Nu, ∑ v : Fin Nv, ((wuEx u * wvEx v : ℝ) : ℂ) * f (xuEx u) (xvEx v)
    rhoU ∈ rhoRuleList → rhoV ∈ rhoRuleList → Rnd4aC.RuleDiscsOK M Lb S siteCexp p g wK q L0 rc beta rhoU false MvalU →
    pieceRuleAngleGuard M p (centreHalf (.leaf p.th0) (.leaf p.th1)).1 half rhoV →
    Rnd4aC.RuleDiscsOK M Lb S siteCexp p g wK q L0 rc beta rhoV true MvalV →
    (nuExpr.eval M).val = (Nu : ℝ) → (nvExpr.eval M).val = (Nv : ℝ) → Nu ≤ 200 → Nv ≤ 200 →
    1 ≤ Dt → 1 ≤ Dx → j ≤ q → l ≤ q →
    (∀ u, -1 ≤ xuEx u ∧ xuEx u ≤ 1) → (∀ v, -1 ≤ xvEx v ∧ xvEx v ≤ 1) →
    (∀ k : ℕ, k ≤ 2 * Nu - 1 → (∫ x in (-1 : ℝ)..1, x ^ k) = ∑ u : Fin Nu, wuEx u * (xuEx u) ^ k) →
    (∀ k : ℕ, k ≤ 2 * Nv - 1 → (∫ x in (-1 : ℝ)..1, x ^ k) = ∑ v : Fin Nv, wvEx v * (xvEx v) ^ k) →
    (∀ u, 0 < wuEx u) → (∀ v, 0 < wvEx v) → wRow.IsFin → wK.IsFin → 0 ≤ wK.val → |wRow.val| ≤ wK.val →
    L0.IsFin → 10 ≤ L0.val → rc.IsFin → 10 ≤ rc.val → beta.IsFin → 0 ≤ beta.val → beta.val ≤ 40 → Rb.IsFin → 0 ≤ Rb.val →
    rIn.IsFin → 0 ≤ rIn.val → (rOut = .posInf ∨ (rOut.IsFin ∧ rIn.val < rOut.val)) →
    Rnd4aC.BoxLimits rho0 rho1 z0 z1 → Rnd4aC.GeoBoxMatch M g rho0 rho1 z0 z1 Dt Dx →
    Rnd4aC.PieceAngleLimits M p → PieceAngleWidthTest M p.th0 p.th1 → Rnd4aC.tiltExact p ≤ T1 →
    AllowanceConditionsTest (kappa.eval M).val T1 (max Dt Dx) piecesPerCell q →
    UnderflowConditionsTest L0.val 60000 (min g.rhoHalf.val g.zHalf.val) (max Dt Dx) numMin numMax →
    (∀ v ∈ [rho0.val, rho1.val, z0.val, z1.val, p.th0.val, M.rn (Real.pi / 2) - p.th1.val],
      v = 0 ∨ (numMin ≤ v ∧ v ≤ numMax)) →
    Rnd4aC.PieceSidesBound p (rFar.eval M).val lLen →
    (∀ th ∈ Set.Icc p.th0.val p.th1.val,
      max Rb.val (Real.sqrt (rho0.val ^ 2 + z0.val ^ 2)) * (1 - 1 / 10 ^ 9) -
        (1 / 10 ^ 12 + 12 * u) * (rFar.eval M).val * (1 + 2 / 10 ^ 12) ≤ edgeExact p.lo th) →
    (∀ uu vv : ℝ, -1 ≤ uu → uu ≤ 1 → -1 ≤ vv → vv ≤ 1 →
      let e := pieceNodeExact p g uu vv L0.val rc.val beta.val
      let rN := max Rb.val (Real.sqrt (rho0.val ^ 2 + z0.val ^ 2)) * (1 - 1 / 10 ^ 9)
      |e.xiX| ≤ 1 + 19 * u / g.xHalf.val ∧ |e.xiT| ≤ 1 + (11 / 10 : ℝ) * (1 / 10 ^ 12) *
        ((rFar.eval M).val * L0.val / (rN + L0.val) ^ 2) / g.tHalf.val ∧
      |e.xiRho| ≤ 1 + (11 / 10 : ℝ) * (1 / 10 ^ 12) * (rFar.eval M).val / g.rhoHalf.val ∧
      |e.xiZ| ≤ 1 + (11 / 10 : ℝ) * (1 / 10 ^ 12) * (rFar.eval M).val / g.zHalf.val) →
    MvalU.Good M → MvalV.Good M → logTarget.Good M → cfExpr.Good M →
    nuExpr.Good M → nvExpr.Good M → euExpr.Good M → evExpr.Good M →
    kappa.Good M → rFar.Good M → tilt.Good M → E.Good M → ‖I - mStar‖ ≤
      cfEx * Smax * (E.eval M).val + (21 / 100 : ℝ) * (kappa.eval M).val * B + 17 * T1 * u * (rFar.eval M).val / lLen * B

def RND_336 : Prop :=
  ∀ (M : ArithModel) (Lb : ArithLibsV5), OutsideFactsV5 M Lb →
  ∀ (nPieces nPolar : ℕ) (mu mHatEx : ℂ) (mHatRe mHatIm emPre maxAbsM : Float64Val)
    (pieceI pieceLoHi pieceMStar pieceMHat : Fin nPieces → ℂ)
    (polarEx polarFound : Fin nPolar → ℂ)
    (siteHyp siteSumS siteCabsS : Fin nPieces → Fin 3 → ℕ)
    (pA : Fin nPieces → PolarPiece) (gA : Fin nPieces → PolarGeo)
    (L0A rInA rOutA rho0A rho1A z0A z1A EHeld kappaHeld tiltHeld rFarHeld : Fin nPieces → Float64Val)
    (qA DtA DxA : Fin nPieces → ℕ)
    (CA : ∀ a : Fin nPieces, Fin 3 → Fin (DtA a + 1) → Fin (DxA a + 1) → Float64Val × Float64Val)
    (siteHypP : Fin nPolar → ℕ)
    (L0P rInP rOutP rho0P rho1P z0P z1P dropP : Fin nPolar → Float64Val)
    (qP nSubP : Fin nPolar → ℕ)
    (mReTerms mImTerms : Fin nPieces → Float64Val), nPieces ≤ 2300 → nPolar ≤ 134000 →
    let pieceRadLen (a : Fin nPieces) : FExpr :=
      radialLength M Lb (siteHyp a 0) (rInA a) (rOutA a) (rho0A a) (rho1A a) (z0A a) (z1A a)
    let pieceCfE (a : Fin nPieces) : FExpr :=
      pieceCf (L0A a) (qA a) (gA a).rhoHalf (gA a).zHalf
    let pieceEq (a : Fin nPieces) : FExpr :=
      pieceEqBound (pieceCfE a) (.leaf (EHeld a)) (.leaf (gA a).tMid) (.leaf (gA a).tHalf)
        (.leaf (pA a).th0) (.leaf (pA a).th1) (pieceRadLen a)
        (.leaf (kappaHeld a)) (.leaf (tiltHeld a)) (.leaf (rFarHeld a))
    let pieceSC (a : Fin nPieces) (i : Fin 3) : FExpr :=
      fitSumC Lb (siteSumS a i) (siteCabsS a i)
        (fun j k => ⟨.leaf (CA a i j k).1, .leaf (CA a i j k).2⟩)
    let pieceS (a : Fin nPieces) : Float64Val :=
      listMax (List.ofFn fun i : Fin 3 => (pieceSC a i).eval M)
    let polarRadLen (c : Fin nPolar) : FExpr :=
      radialLength M Lb (siteHypP c) (rInP c) (rOutP c) (rho0P c) (rho1P c) (z0P c) (z1P c)
    let polarSliver (c : Fin nPolar) : FExpr :=
      sliverAllowance (pieceDensity (L0P c) (qP c) (rho0P c) (rho1P c) (z0P c) (z1P c))
        (polarRadLen c) (.leaf (dropP c)) (nSubP c)
    (∀ a : Fin nPieces,
      let C_c (i : Fin 3) (j : Fin (DtA a + 1)) (k : Fin (DxA a + 1)) : ℂ :=
        ⟨(CA a i j k).1.val, (CA a i j k).2.val⟩
      let SEx : ℝ := (Finset.univ.image fun i : Fin 3 =>
        ∑ j : Fin (DtA a + 1), ∑ k : Fin (DxA a + 1), ‖C_c i j k‖).max'
        ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
      let cfEx := ((L0A a).val ^ 2 * ((2 * qA a + 1 : ℕ) : ℝ) / 2) /
        Real.sqrt ((gA a).rhoHalf.val * (gA a).zHalf.val)
      let diag := Real.sqrt (((rho1A a).val - (rho0A a).val) ^ 2 + ((z1A a).val - (z0A a).val) ^ 2)
      let lEx := min (if (rOutA a).IsFin then (rOutA a).val - (rInA a).val else diag) diag
      let tMaxEx := (gA a).tMid.val + (gA a).tHalf.val
      let th0Ex := (pA a).th0.val
      let th1Ex := (pA a).th1.val
      let kappaEx := (kappaHeld a).val
      let farEx := (rFarHeld a).val
      let T1Ex := (tiltHeld a).val
      let tol : ℝ := 1 / 10 ^ 12
      let eSide := (tol + 12 * u) * farEx * (1 + 2 * tol)
      let B := 2 * cfEx * tMaxEx * SEx * (th1Ex - th0Ex) * lEx
      let diagE : FExpr := FExpr.fn2 (fun x y => Real.sqrt (x ^ 2 + y ^ 2)) (Lb.hypotHost (siteHyp a 0))
        (.leaf ((.leaf (rho1A a) - .leaf (rho0A a) : FExpr).eval M))
        (.leaf ((.leaf (z1A a) - .leaf (z0A a) : FExpr).eval M))
      (L0A a).IsFin ∧ 10 ≤ (L0A a).val ∧ (L0A a).val ≤ 100 ∧ qA a ≤ 10 ∧
      1 ≤ DtA a ∧ DtA a ≤ 60 ∧ 1 ≤ DxA a ∧ DxA a ≤ 60 ∧
      (rInA a).IsFin ∧ 0 ≤ (rInA a).val ∧ ((rOutA a) = .posInf ∨ ((rOutA a).IsFin ∧ (rInA a).val < (rOutA a).val)) ∧
      Rnd4aC.BoxLimits (rho0A a) (rho1A a) (z0A a) (z1A a) ∧
      Rnd4aC.GeoBoxMatch M (gA a) (rho0A a) (rho1A a) (z0A a) (z1A a) (DtA a) (DxA a) ∧
      Rnd4aC.PieceAngleLimits M (pA a) ∧
      (EHeld a).IsFin ∧ 0 ≤ (EHeld a).val ∧ (kappaHeld a).IsFin ∧ 0 ≤ kappaEx ∧ kappaEx ≤ 4 / 10 ^ 8 ∧
      (tiltHeld a).IsFin ∧ 1 ≤ T1Ex ∧ T1Ex ≤ 10 ^ 3 ∧
      (rFarHeld a).IsFin ∧ 0 < lEx ∧ lEx ≤ farEx ∧ farEx ≤ 85000 ∧
      (∀ i j k, (CA a i j k).1.IsFin ∧ (CA a i j k).2.IsFin ∧
        Rnd4aC.HypotInRange (CA a i j k).1.val (CA a i j k).2.val) ∧
      (∀ i, (pieceSC a i).Good M) ∧
      (pieceCfE a).Good M ∧ diagE.Good M ∧ ((rOutA a).IsFin → (pieceRadLen a).Good M) ∧
      ((pieceRadLen a).eval M).IsFin ∧
      (((rOutA a).IsFin → (pieceEq a).Good M) ∧ ((pieceEq a).eval M).IsFin) ∧
      (((rOutA a).IsFin → ((pieceEq a * .leaf (pieceS a) : FExpr)).Good M) ∧
        (((pieceEq a * .leaf (pieceS a) : FExpr)).eval M).IsFin) ∧
      ‖pieceI a - pieceLoHi a‖ ≤ B * ((178 / 100 : ℝ) * eSide / lEx) + (37 / 10 : ℝ) * u * (farEx / lEx) * B ∧
      ‖pieceI a - pieceMStar a‖ ≤ cfEx * SEx * (EHeld a).val + (21 / 100 : ℝ) * kappaEx * B +
        17 * T1Ex * u * (farEx / lEx) * B ∧
      ‖pieceMHat a - pieceMStar a‖ ≤ B * ((64 / 100 : ℝ) * kappaEx + 31 * u * T1Ex * farEx / lEx) ∧
      ‖pieceMStar a‖ ≤ (61 / 100 : ℝ) * B * (1 + 2 * ((101 / 100 : ℝ) * tol * farEx) / lEx) ∧
      (mReTerms a).val = (pieceMHat a).re ∧ (mImTerms a).val = (pieceMHat a).im ∧
      (mReTerms a).IsFin ∧ (mImTerms a).IsFin) →
    (∀ c : Fin nPolar,
      let densEx := (L0P c).val ^ 2 * ((2 * qP c + 1 : ℕ) : ℝ) /
        Real.sqrt (((rho1P c).val - (rho0P c).val) * ((z1P c).val - (z0P c).val))
      let diag := Real.sqrt (((rho1P c).val - (rho0P c).val) ^ 2 + ((z1P c).val - (z0P c).val) ^ 2)
      let lEx := min (if (rOutP c).IsFin then (rOutP c).val - (rInP c).val else diag) diag
      let diagE : FExpr := FExpr.fn2 (fun x y => Real.sqrt (x ^ 2 + y ^ 2)) (Lb.hypotHost (siteHypP c))
        (.leaf ((.leaf (rho1P c) - .leaf (rho0P c) : FExpr).eval M))
        (.leaf ((.leaf (z1P c) - .leaf (z0P c) : FExpr).eval M))
      (L0P c).IsFin ∧ 10 ≤ (L0P c).val ∧ (L0P c).val ≤ 100 ∧ qP c ≤ 10 ∧
      (rInP c).IsFin ∧ 0 ≤ (rInP c).val ∧ ((rOutP c) = .posInf ∨ ((rOutP c).IsFin ∧ (rInP c).val < (rOutP c).val)) ∧
      Rnd4aC.BoxLimits (rho0P c) (rho1P c) (z0P c) (z1P c) ∧
      (dropP c).IsFin ∧ 0 ≤ (dropP c).val ∧
      diagE.Good M ∧ ((rOutP c).IsFin → (polarRadLen c).Good M) ∧ ((polarRadLen c).eval M).IsFin ∧
      (pieceDensity (L0P c) (qP c) (rho0P c) (rho1P c) (z0P c) (z1P c)).Good M ∧
      ((rOutP c).IsFin → (polarSliver c).Good M) ∧ ((polarSliver c).eval M).IsFin ∧
      ‖polarEx c - polarFound c‖ ≤ (nSubP c : ℝ) * densEx * lEx *
        ((14 / 10 ^ 14 : ℝ) + (134 / 10 : ℝ) * (dropP c).val)) →
    mu = ∑ c : Fin nPolar, polarEx c → (∑ c : Fin nPolar, polarFound c) = ∑ a : Fin nPieces, pieceLoHi a →
    mHatEx = ⟨mHatRe.val, mHatIm.val⟩ → mHatRe.IsFin → mHatIm.IsFin → (∃ (tRe tIm : OutsideFactsV2.SumTree),
      tRe.leafVals.Perm (List.ofFn mReTerms ++ List.replicate 8 float64Zero) ∧
      tIm.leafVals.Perm (List.ofFn mImTerms ++ List.replicate 8 float64Zero) ∧
      Rnd4aC.sumTreeAllFin M tRe ∧ Rnd4aC.sumTreeAllFin M tIm ∧ mHatRe = tRe.evalRN M ∧ mHatIm = tIm.evalRN M) →
    ((nPieces = 0 ∧ nPolar = 0 ∧ emPre = float64Zero) ∨
      ∃ (tEm : OutsideFactsV2.SumTree), tEm.leafVals.Perm
          (List.ofFn (fun a => ((pieceEq a * .leaf (pieceS a) : FExpr)).eval M) ++
           List.ofFn (fun c => (polarSliver c).eval M)) ∧
        Rnd4aC.sumTreeAllFin M tEm ∧ emPre = tEm.evalRN M) →
    emPre.IsFin → 0 ≤ emPre.val → maxAbsM.IsFin → 0 ≤ maxAbsM.val →
    (emWithFloor (.leaf emPre) (.leaf maxAbsM)).Good M → ‖mu - mHatEx‖ + (99 / 10 ^ 14 : ℝ) * maxAbsM.val ≤
      ((emWithFloor (.leaf emPre) (.leaf maxAbsM)).eval M).val

def RND_337 : Prop :=
  ∀ (M : ArithModel) (Lb : ArithLibsV5), OutsideFactsV5 M Lb →
  ∀ (siteCabsRd siteCabsC siteSumC siteD1 siteD2 siteCabsR nSamples Dt Dx : ℕ)
    (F : ℂ) (hi : Float64Val × Float64Val) (loRe loIm rad : Float64Val)
    (xiT xiX tHat tMin : Float64Val) (xiTEx xiXEx tEx : ℝ)
    (C : Fin (Dt + 1) → Fin (Dx + 1) → Float64Val × Float64Val) (refitRe refitIm : Float64Val),
    let hiC : CNum := ⟨.leaf hi.1, .leaf hi.2⟩
    let V := centreHarmonicV hiC nSamples
    let Rd := centreHarmonicRd Lb siteCabsRd hiC (.leaf loRe) (.leaf loIm) (.leaf rad) nSamples
    let pt (a : Fin (Dt + 1)) : FExpr := .leaf (legendreVal M xiT a.val)
    let px (b : Fin (Dx + 1)) : FExpr := .leaf (legendreVal M xiX b.val)
    let prefactor : FExpr := FExpr.square (1 - .leaf tHat) / .leaf tHat
    let shift : FExpr := (32 * FExpr.cst u) / .leaf tMin
    let Cexpr (a : Fin (Dt + 1)) (b : Fin (Dx + 1)) : CNum := ⟨.leaf (C a b).1, .leaf (C a b).2⟩
    let C_c (a : Fin (Dt + 1)) (b : Fin (Dx + 1)) : ℂ := ⟨(C a b).1.val, (C a b).2.val⟩
    let sumC := fitSumC Lb siteSumC siteCabsC Cexpr
    let refit : CNum := ⟨.leaf refitRe, .leaf refitIm⟩
    let G : ℂ := ((((1 - tEx) ^ 2 / tEx) : ℝ) : ℂ) * Rnd4aC.pieceFitExact xiTEx xiXEx C_c
    let rHat := fitResidualNode Lb siteCabsR V refit Rd prefactor sumC shift Dt Dx
    0 < nSamples → 1 ≤ Dt → Dt ≤ 60 → 1 ≤ Dx → Dx ≤ 60 →
    hi.1.IsFin → hi.2.IsFin → loRe.IsFin → loIm.IsFin → rad.IsFin → 0 ≤ rad.val →
    |(nSamples : ℝ) * F.re - hi.1.val| ≤ |loRe.val| + rad.val →
    |(nSamples : ℝ) * F.im - hi.2.val| ≤ |loIm.val| + rad.val →
    xiT.IsFin → xiX.IsFin → -1 ≤ xiTEx → xiTEx ≤ 1 → -1 ≤ xiXEx → xiXEx ≤ 1 →
    |xiT.val - xiTEx| ≤ 2 * u * |xiTEx| → |xiX.val - xiXEx| ≤ 2 * u * |xiXEx| →
    tHat.IsFin → 0 < tEx → tEx < 1 → 1 / 10 ^ 10 ≤ tEx * (1 - tEx) → |tHat.val - tEx| ≤ 4 * u →
    tMin.IsFin → 1 / 10 ^ 10 ≤ tMin.val → tMin.val ≤ tEx * (1 - tEx) →
    (∀ a b, (C a b).1.IsFin ∧ (C a b).2.IsFin ∧ Rnd4aC.HypotInRange (C a b).1.val (C a b).2.val) →
    Rnd4aC.HypotInRange (V.re.eval M).val (V.im.eval M).val →
    Rnd4aC.HypotInRange (M.sub_rn (V.re.eval M) refitRe).val (M.sub_rn (V.im.eval M) refitIm).val →
    (∀ a : Fin (Dt + 1), ∀ k : ℕ, 1 ≤ k → k < a.val →
      let prev := legendrePair M xiT (k - 1)
      (Rnd4aC.legendreStepExpr xiT k prev.1 prev.2).Good M) →
    (∀ b : Fin (Dx + 1), ∀ k : ℕ, 1 ≤ k → k < b.val →
      let prev := legendrePair M xiX (k - 1)
      (Rnd4aC.legendreStepExpr xiX k prev.1 prev.2).Good M) →
    IsRefitEntry M Lb siteD1 siteD2 pt px (fun a b => .leaf (C a b).1) prefactor refitRe →
    IsRefitEntry M Lb siteD1 siteD2 pt px (fun a b => .leaf (C a b).2) prefactor refitIm →
    V.re.Good M → V.im.Good M → Rd.Good M → prefactor.Good M → shift.Good M →
    sumC.Good M → refitRe.IsFin → refitIm.IsFin → rHat.Good M → ‖F - G‖ ≤ (rHat.eval M).val * (1 + 40 * u)

def RND_338 : Prop :=
  ∀ (M : ArithModel) (Lb : ArithLibsV5), OutsideFactsV5 M Lb →
  ∀ (nParts : ℕ) (nTerms : Fin nParts → ℕ) (siteSum : Fin nParts → ℕ)
    (errEx wEx thEx : ∀ p, Fin (nTerms p) → ℝ)
    (errExpr wExpr thExpr : ∀ p, Fin (nTerms p) → FExpr), nParts ≤ 8 → (∀ p, nTerms p ≤ 330000) → (∀ p k,
      0 ≤ errEx p k ∧ 0 ≤ wEx p k ∧ 0 ≤ thEx p k ∧ (errExpr p k).Good M ∧ (wExpr p k).Good M ∧ (thExpr p k).Good M ∧
      0 ≤ ((errExpr p k).eval M).val ∧ 0 ≤ ((wExpr p k).eval M).val ∧ 0 ≤ ((thExpr p k).eval M).val ∧
      errEx p k ≤ (1 + 40 * u) * ((errExpr p k).eval M).val ∧ (1 + 4 * u) * wEx p k ≤ ((wExpr p k).eval M).val ∧
      thEx p k ≤ (1 + 4 * u) * ((thExpr p k).eval M).val ∧ ((FExpr.square (errExpr p k) * wExpr p k) * thExpr p k).Good M) →
    let partExpr (p : Fin nParts) : FExpr :=
      residualPartSum Lb (siteSum p) fun k => (FExpr.square (errExpr p k) * wExpr p k) * thExpr p k
    let total := residualTotalParts (List.ofFn fun p => (partExpr p).eval M)
    (∀ p, (partExpr p).Good M) → total.Good M →
    (∑ p : Fin nParts, ∑ k : Fin (nTerms p), (errEx p k) ^ 2 * wEx p k * thEx p k) ≤ (total.eval M).val

def RND_388 : Prop :=
  ∀ (M : ArithModel) (Lb : ArithLibsV5), OutsideFactsV5 M Lb → (∀ (v : ℝ × ℝ) (b : RealBall) (X : ℝ),
    0 < X → ArbHas v X → IsArbToBall M Lb v b → BallAccepted M b →
    b.hi.IsFin → b.lo.IsFin → b.rad.IsFin → (upperAny b).Good M → (1 + 4 * u) * X ≤ ((upperAny b).eval M).val) ∧
  (∀ (v1 v2 : ℝ × ℝ) (b1 b2 : RealBall) (X1 X2 : ℝ),
    0 < X1 → 0 < X2 → ArbHas v1 X1 → IsArbToBall M Lb v1 b1 → BallAccepted M b1 →
    b1.hi.IsFin → b1.lo.IsFin → b1.rad.IsFin → ArbHas v2 X2 → IsArbToBall M Lb v2 b2 → BallAccepted M b2 →
    b2.hi.IsFin → b2.lo.IsFin → b2.rad.IsFin →
    let b := ballMulRR M b1 b2
    b.hi.IsFin → b.lo.IsFin → b.rad.IsFin → (upperAny b).Good M → (1 + 4 * u) * (X1 * X2) ≤ ((upperAny b).eval M).val)

def RND_339 : Prop :=
  ∀ (M : ArithModel) (Lb : ArithLibsV5), OutsideFactsV5 M Lb →
  ∀ (q : ℕ) (hAz : ℤ) (G_ι : ℝ × ℝ → Fin 3 → ℂ)
    (L1_q : Fin (q + 1) → Fin (q + 1) → ℚ) (L2_q : Fin q → Fin q → ℚ)
    (L1_f : Fin (q + 1) → Fin (q + 1) → Float64Val) (L2_f : Fin q → Fin q → Float64Val)
    (size_q : ℚ) (size defect cNorm em : Float64Val) (r0 r1 z0 z1 : ℝ)
    (mHatF : Rnd4aC.DivIdx q → Float64Val × Float64Val)
    (cHatR : Fin (q + 1) × Fin (q + 1) → Fin (q + 1) × Fin q → Float64Val)
    (cHatZ : Fin (q + 1) × Fin (q + 1) → Fin q × Fin (q + 1) → Float64Val)
    (vHatF vAyF ayF : Rnd4aC.DivIdx q → Float64Val × Float64Val)
    (AhatF : Rnd4aC.DivIdx q → Fin (q + 1) × Fin (q + 1) → Float64Val × Float64Val)
    (yF : Fin (q + 1) × Fin (q + 1) → Float64Val × Float64Val)
    (eIdx : Fin ((q + 1) * q + (q + 1) * (q + 1) + q * (q + 1)) ≃ Rnd4aC.DivIdx q)
    (eY : Fin ((q + 1) * (q + 1)) ≃ Fin (q + 1) × Fin (q + 1))
    (siteNormV siteNormRes siteNormY : ℕ) (mMax : ℝ),
    let nE : ℕ := (q + 1) * q + (q + 1) * (q + 1) + q * (q + 1)
    let nY : ℕ := (q + 1) * (q + 1)
    let L1_r (i k : Fin (q + 1)) : ℝ := (L1_q i k : ℝ)
    let L2_r (i k : Fin q) : ℝ := (L2_q i k : ℝ)
    let mu : Rnd4aC.DivIdx q → ℂ := Rnd4aC.cellMomentLocal r0 r1 z0 z1 q G_ι
    let mHat (i : Rnd4aC.DivIdx q) : ℂ := ⟨(mHatF i).1.val, (mHatF i).2.val⟩
    let v : Rnd4aC.DivIdx q → ℂ := Rnd4aC.stackedVecExact q L1_r L2_r mHat
    let A : Rnd4aC.DivIdx q → Fin (q + 1) × Fin (q + 1) → ℂ :=
      Rnd4aC.stackedConstraintExact r0 r1 z0 z1 q hAz L1_r L2_r
    let y (k : Fin (q + 1) × Fin (q + 1)) : ℂ := ⟨(yF k).1.val, (yF k).2.val⟩
    let vAy (i : Rnd4aC.DivIdx q) : ℂ := ⟨(vAyF i).1.val, (vAyF i).2.val⟩
    let cNormEx := Real.sqrt
      ((∑ col : Fin (q + 1) × Fin (q + 1), ∑ row : Fin (q + 1) × Fin q,
          (Rnd4aC.divMatRLocal r0 r1 q col row) ^ 2) +
       (∑ _col : Fin (q + 1) × Fin (q + 1), (hAz : ℝ) ^ 2) +
       (∑ col : Fin (q + 1) × Fin (q + 1), ∑ row : Fin q × Fin (q + 1),
          (Rnd4aC.divMatZLocal r0 r1 z0 z1 q col row) ^ 2))
    1 ≤ q → q ≤ 10 → 0 ≤ r0 → r0 < r1 → z0 < z1 → IsFloat64 (hAz : ℝ) →
    (∀ c : Fin 3, MeasureTheory.IntegrableOn (fun p => ‖G_ι p c‖ ^ 2 * p.1)
      (Set.Icc r0 r1 ×ˢ Set.Icc z0 z1) MeasureTheory.volume ∧
      MeasureTheory.AEStronglyMeasurable (fun p => G_ι p c)
        (MeasureTheory.volume.restrict (Set.Icc r0 r1 ×ˢ Set.Icc z0 z1))) →
    (∀ i k, (L1_f i k).IsFin ∧ (L1_f i k).val = L1_r i k) →
    (∀ i k, (L2_f i k).IsFin ∧ (L2_f i k).val = L2_r i k) →
    size.IsFin → 0 < size.val → size.val = (size_q : ℝ) → defect.IsFin → 0 ≤ defect.val → defect.val < 1 →
    cNorm.IsFin → 0 ≤ cNorm.val → cNormEx ≤ cNorm.val * (1 + 200 * u) →
    em.IsFin → 0 ≤ em.val → normBoundHolds L1_q size_q → normBoundHolds L2_q size_q →
    DefectBoundHolds (Rnd4aC.matQToR L1_q) r0 r1 defect.val →
    DefectBoundHolds (Rnd4aC.matQToR L2_q) r0 r1 defect.val →
    (∀ i, (mHatF i).1.IsFin ∧ (mHatF i).2.IsFin ∧ ‖mHat i‖ ≤ mMax) →
    0 ≤ mMax → (∀ i, ‖mu i - mHat i‖ + (99 / 10 ^ 14 : ℝ) * mMax ≤ em.val) →
    (∀ i, (vHatF i).1.IsFin ∧ (vHatF i).2.IsFin ∧
      match i with
      | .inl (j, l) =>
          Rnd4aC.IsDotReal M (fun k => L1_f j k) (fun k => (mHatF (.inl (k, l))).1) (vHatF i).1 ∧
          Rnd4aC.IsDotReal M (fun k => L1_f j k) (fun k => (mHatF (.inl (k, l))).2) (vHatF i).2
      | .inr (.inl (j, l)) =>
          Rnd4aC.IsDotReal M (fun k => L1_f j k) (fun k => (mHatF (.inr (.inl (k, l)))).1) (vHatF i).1 ∧
          Rnd4aC.IsDotReal M (fun k => L1_f j k) (fun k => (mHatF (.inr (.inl (k, l)))).2) (vHatF i).2
      | .inr (.inr (j, l)) =>
          Rnd4aC.IsDotReal M (fun k => L2_f j k) (fun k => (mHatF (.inr (.inr (k, l)))).1) (vHatF i).1 ∧
          Rnd4aC.IsDotReal M (fun k => L2_f j k) (fun k => (mHatF (.inr (.inr (k, l)))).2) (vHatF i).2) →
    (∀ col row, (cHatR col row).IsFin ∧
      |(cHatR col row).val - Rnd4aC.divMatRLocal r0 r1 q col row| ≤
        22 * u * |Rnd4aC.divMatRLocal r0 r1 q col row|) →
    (∀ col row, (cHatZ col row).IsFin ∧
      |(cHatZ col row).val - Rnd4aC.divMatZLocal r0 r1 z0 z1 q col row| ≤
        22 * u * |Rnd4aC.divMatZLocal r0 r1 z0 z1 q col row|) →
    (∀ i col, (AhatF i col).1.IsFin ∧ (AhatF i col).2.IsFin ∧
      match i with
      | .inl (j, l) =>
          Rnd4aC.IsDotReal M (fun k => L1_f j k) (fun k => cHatR col (k, l)) (AhatF i col).1 ∧
          (AhatF i col).2 = float64Zero
      | .inr (.inl (j, l)) =>
          (AhatF i col).1 = float64Zero ∧
          Rnd4aC.IsDotReal M (fun k => L1_f j k)
            (fun k => if col = (k, l) then heldReal (-(hAz : ℝ)) else float64Zero) (AhatF i col).2
      | .inr (.inr (j, l)) =>
          Rnd4aC.IsDotReal M (fun k => L2_f j k) (fun k => cHatZ col (k, l)) (AhatF i col).1 ∧
          (AhatF i col).2 = float64Zero) →
    (∀ k, (yF k).1.IsFin ∧ (yF k).2.IsFin) →
    (∀ i, ∃ t1 t2 t3 t4 : DotTree,
      (OutsideFactsV2.leafPairs t1).Perm (List.ofFn fun k : Fin nY => ((AhatF i (eY k)).1, (yF (eY k)).1)) ∧
      (OutsideFactsV2.leafPairs t2).Perm (List.ofFn fun k : Fin nY => ((AhatF i (eY k)).2, (yF (eY k)).2)) ∧
      (OutsideFactsV2.leafPairs t3).Perm (List.ofFn fun k : Fin nY => ((AhatF i (eY k)).1, (yF (eY k)).2)) ∧
      (OutsideFactsV2.leafPairs t4).Perm (List.ofFn fun k : Fin nY => ((AhatF i (eY k)).2, (yF (eY k)).1)) ∧
      DotNoUF M t1 ∧ DotNoUF M t2 ∧ DotNoUF M t3 ∧ DotNoUF M t4 ∧
      (t1.evalRN M).IsFin ∧ (t2.evalRN M).IsFin ∧ (t3.evalRN M).IsFin ∧ (t4.evalRN M).IsFin ∧
      (ayF i).1 = M.sub_rn (t1.evalRN M) (t2.evalRN M) ∧
      (ayF i).2 = M.add_rn (t3.evalRN M) (t4.evalRN M) ∧ (ayF i).1.IsFin ∧ (ayF i).2.IsFin) →
    (∀ i, (vAyF i).1 = M.sub_rn (vHatF i).1 (ayF i).1 ∧
      (vAyF i).2 = M.sub_rn (vHatF i).2 (ayF i).2 ∧ (vAyF i).1.IsFin ∧ (vAyF i).2.IsFin) →
    let vReal (j : Fin (2 * nE)) : FExpr :=
      let i := eIdx ⟨j.val / 2, by omega⟩
      .leaf (if j.val % 2 = 0 then (vHatF i).1 else (vHatF i).2)
    let vAyReal (j : Fin (2 * nE)) : FExpr :=
      let i := eIdx ⟨j.val / 2, by omega⟩
      .leaf (if j.val % 2 = 0 then (vAyF i).1 else (vAyF i).2)
    let yReal (j : Fin (2 * nY)) : FExpr :=
      let k := eY ⟨j.val / 2, by omega⟩
      .leaf (if j.val % 2 = 0 then (yF k).1 else (yF k).2)
    let e0 := constraintE0 size em nE
    let plain := constraintPlain Lb siteNormV vReal e0 defect
    let kept := constraintKept Lb siteNormRes siteNormY vAyReal yReal plain e0 size cNorm defect
    e0.Good M → plain.Good M → kept.Good M →
    let errV := Real.sqrt (∑ i : Rnd4aC.DivIdx q, ‖v i‖ ^ 2)
    let errVay := Real.sqrt (∑ i : Rnd4aC.DivIdx q, ‖v i - ∑ k : Fin (q + 1) × Fin (q + 1), A i k * y k‖ ^ 2)
    let bPlain := (errV + size.val * (⨆ i : Rnd4aC.DivIdx q, ‖mu i - mHat i‖) * Real.sqrt (nE : ℝ)) /
      Real.sqrt (1 - defect.val)
    let bRed := (errVay + size.val * (⨆ i : Rnd4aC.DivIdx q, ‖mu i - mHat i‖) * Real.sqrt (nE : ℝ)) /
      Real.sqrt (1 - defect.val)
    min bPlain bRed ≤ Real.sqrt (kept.eval M).val * (1 + 30 * u) ∧
    Rnd4aC.projNormSqLocal r0 r1 z0 z1 q hAz G_ι ≤ (kept.eval M).val * (1 + 70 * u)

def RND_340 : Prop :=
  ∀ (M : ArithModel) (Lb : ArithLibsV5), OutsideFactsV5 M Lb → ∀ (siteSum siteHyp siteHypR nCells nRows : ℕ)
    (keptEx : Fin nCells × Fin nRows → ℝ) (keptHeld : Fin nCells × Fin nRows → FExpr)
    (tableEx : ℤ → ℝ) (tableHeld : ℤ → Float64Val)
    (facEx : Fin nCells → ℝ) (facHeld : Fin nCells → Float64Val)
    (jRow lRow : Fin nRows → ℤ) (nkCell : Fin nCells → ℤ)
    (rho1 z1 : Fin nCells → Float64Val)
    (fitRes2Ex other2Ex unfitted2Ex torusErr2Ex : ℝ)
    (fitRes2 other2 unfitted2 torusErr2 : FExpr)
    (DR tauPi tau facMax : ℚ) (tauRowsPi tauRows : List ℚ),
    let weightEx (p : Fin nCells × Fin nRows) : ℝ :=
      if jRow p.2 + lRow p.2 ≤ nkCell p.1 then
        tableEx |lRow p.2| * facEx p.1 * (twiceOffMean (jRow p.2) (lRow p.2) : ℝ)
      else 0
    let weightHeld (p : Fin nCells × Fin nRows) : FExpr :=
      projectedRowWeight (tableHeld |lRow p.2|) (facHeld p.1) (jRow p.2) (lRow p.2) (nkCell p.1)
    let xN := projectedBound Lb siteSum siteHyp keptHeld weightHeld fitRes2 other2 unfitted2 torusErr2
    let fourPiEx := 4 * Real.pi
    let fittedEx := Real.sqrt (fourPiEx * ∑ p : Fin nCells × Fin nRows, keptEx p * weightEx p)
    let (resEx, otherEx) := (Real.sqrt (fourPiEx * fitRes2Ex), Real.sqrt (fourPiEx * other2Ex))
    let (unfEx, teEx) := (Real.sqrt (fourPiEx * unfitted2Ex), Real.sqrt (fourPiEx * torusErr2Ex))
    let x0 := Real.sqrt ((min (fittedEx + resEx + teEx) (unfEx + teEx)) ^ 2 +
      (otherEx + teEx) ^ 2)
    let rExprs : List Float64Val := List.ofFn fun K : Fin nCells =>
      (FExpr.fn2 (fun a b => Real.sqrt (a ^ 2 + b ^ 2)) (Lb.hypotHost siteHypR)
        (.leaf (rho1 K)) (.leaf (z1 K))).eval M
    let rHeld := (FExpr.leaf (listMax rExprs) * factorUp (1 / 10 ^ 12)).eval M
    0 < nCells → 432 * (nCells * nRows) < 92 * 10 ^ 10 → (∀ p : Fin nCells × Fin nRows, 0 ≤ keptEx p ∧ (keptHeld p).Good M ∧
      0 ≤ ((keptHeld p).eval M).val ∧ keptEx p ≤ ((keptHeld p).eval M).val * (1 + 70 * u)) →
    (∀ p : Fin nCells × Fin nRows, 0 ≤ tableEx |lRow p.2| ∧ NormalOrZero (tableEx |lRow p.2|) ∧
      (tableHeld |lRow p.2|).IsFin ∧ 0 ≤ (tableHeld |lRow p.2|).val ∧
      tableHeld |lRow p.2| = roundRNVal M.rn M.rn_mem (tableEx |lRow p.2|)) →
    (∀ K, 0 ≤ facEx K ∧ (facHeld K).IsFin ∧ 0 ≤ (facHeld K).val ∧
      facHeld K = (FExpr.lit (facEx K) * factorUp ((2 : ℝ) ^ (-22 : ℤ))).eval M ∧
      (FExpr.lit (facEx K) * factorUp ((2 : ℝ) ^ (-22 : ℤ))).Good M) →
    0 ≤ fitRes2Ex → 0 ≤ other2Ex → 0 ≤ unfitted2Ex → 0 ≤ torusErr2Ex →
    fitRes2.Good M → other2.Good M → unfitted2.Good M → torusErr2.Good M →
    fitRes2Ex ≤ (fitRes2.eval M).val → other2Ex ≤ (other2.eval M).val →
    unfitted2Ex ≤ (unfitted2.eval M).val → torusErr2Ex ≤ (torusErr2.eval M).val →
    (∀ p, (weightHeld p).Good M) → xN.Good M → (∀ a b : ℝ,
      let fourPi := (4 * FExpr.lit Real.pi) * UP
      a = ((FExpr.min ((FExpr.sqrt (fourPi * sumOf Lb siteSum (fun p => keptHeld p * weightHeld p))
            + FExpr.sqrt (fourPi * fitRes2)) + FExpr.sqrt (fourPi * torusErr2))
            (FExpr.sqrt (fourPi * unfitted2) + FExpr.sqrt (fourPi * torusErr2))).eval M).val →
      b = ((FExpr.sqrt (fourPi * other2) + FExpr.sqrt (fourPi * torusErr2)).eval M).val → Rnd4aC.HypotInRange a b) →
    ((.leaf (xN.eval M) * factorUp (1 / 10 ^ 15) : FExpr)).Good M →
    (∀ K, (rho1 K).IsFin ∧ (z1 K).IsFin ∧ 0 ≤ (rho1 K).val ∧ 0 ≤ (z1 K).val ∧
      Rnd4aC.HypotInRange (rho1 K).val (z1 K).val) →
    ((FExpr.leaf (listMax rExprs) * factorUp (1 / 10 ^ 12) : FExpr)).Good M →
    0 ≤ (DR : ℝ) → IsReprRat M rHeld.val DR → x0 ≤ projectedXPi M Lb (xN.eval M) ∧
    (∀ K : Fin nCells, Real.sqrt ((rho1 K).val ^ 2 + (z1 K).val ^ 2) ≤ (DR : ℝ)) ∧
    (tauPi = tauRowsPi.foldl max 0 * facMax → 0 < tauRowsPi.foldl max 0 →
      FinalTauPiTest tauPi tauRowsPi tauRows tau (1 / 2 ^ 19) →
      tauRows.foldl max 0 * facMax ≤ tau * (1 + 1 / 2 ^ 19))

end NSOrbit
