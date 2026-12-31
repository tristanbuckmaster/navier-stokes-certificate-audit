import NSOrbit.Statements.Rnd1bDefsA
import NSOrbit.Statements.Rnd1bDefsB

open scoped BigOperators Classical
open NSOrbit.Rnd1b

namespace NSOrbit

namespace Rnd1bA

def ballExprLeafTypes {κ : Type} (firstCx : κ → Bool) : BallExpr κ → Prop
  | .leaf k c => firstCx k = c
  | .exact _ => True
  | .add a b => ballExprLeafTypes firstCx a ∧ ballExprLeafTypes firstCx b
  | .sub a b => ballExprLeafTypes firstCx a ∧ ballExprLeafTypes firstCx b
  | .mul a b => ballExprLeafTypes firstCx a ∧ ballExprLeafTypes firstCx b
  | .div a b => ballExprLeafTypes firstCx a ∧ ballExprLeafTypes firstCx b
  | .neg a => ballExprLeafTypes firstCx a
  | .conj a => ballExprLeafTypes firstCx a
  | .re a => ballExprLeafTypes firstCx a
  | .im a => ballExprLeafTypes firstCx a
  | .inv a => ballExprLeafTypes firstCx a
  | .pow a _ => ballExprLeafTypes firstCx a
  | .toComplex a => ballExprLeafTypes firstCx a
  | .widen a r1 c1 r2 c2 _ =>
      ballExprLeafTypes firstCx a ∧ ballExprLeafTypes firstCx r1 ∧
      ballExprLeafTypes firstCx c1 ∧ ballExprLeafTypes firstCx r2 ∧
      ballExprLeafTypes firstCx c2

def ballExprWidenReal {κ : Type} : BallExpr κ → Prop
  | .leaf _ _ => True
  | .exact _ => True
  | .add a b => ballExprWidenReal a ∧ ballExprWidenReal b
  | .sub a b => ballExprWidenReal a ∧ ballExprWidenReal b
  | .mul a b => ballExprWidenReal a ∧ ballExprWidenReal b
  | .div a b => ballExprWidenReal a ∧ ballExprWidenReal b
  | .neg a => ballExprWidenReal a
  | .conj a => ballExprWidenReal a
  | .re a => ballExprWidenReal a
  | .im a => ballExprWidenReal a
  | .inv a => ballExprWidenReal a
  | .pow a _ => ballExprWidenReal a
  | .toComplex a => ballExprWidenReal a
  | .widen a r1 c1 r2 c2 X =>
      ballExprWidenReal a ∧ ballExprWidenReal r1 ∧ ballExprWidenReal c1 ∧
      ballExprWidenReal r2 ∧ ballExprWidenReal c2 ∧
      ((∃ n, a.build = some (.ball n) ∧ n.cx = false) → X.im = 0)

end Rnd1bA

def RND_31 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5) (A : ArbOps) (prec : ℕ)
    (v : ArbBall) (x : ℝ) (hi lo : Float64Val) (rv : ℝ) (hrv : IsFloat64 rv),
    (∀ mid rad : ℝ, 0 ≤ rad → ∀ t : ℝ, |t - mid| ≤ rad → t ≤ L.arbUpper (mid, rad)) →
    (∀ y : ℝ,
      ((2 : ℝ) ^ (-1022 : ℤ) ≤ |y| → |L.arbFloat y - y| ≤ 2 * u * |y|) ∧
      (|y| < (2 : ℝ) ^ (-1022 : ℤ) → |L.arbFloat y - y| ≤ etaMin)) →
    ArbOpsContain A → ArbMem x v → hi.IsFin → lo.IsFin →
    arbPairRad M L A prec v hi lo = .finite rv hrv →
    |x - hi.val - lo.val| + 2 * etaMin ≤ rv

def RND_32 : Prop :=
  (∀ (M : ArithModel) (hi lo : Float64Val),
    hi.IsFin → NormalisedTest M hi lo →
    lo.IsFin ∧
      (|lo.val| ≤ u * |hi.val| ∨
        (|hi.val| < (2 : ℝ) ^ (-969 : ℤ) ∧ |lo.val| ≤ u * |hi.val| + etaMin / 2))) ∧
  (∀ (M : ArithModel) (L : ArithLibsV5) (A : ArbOps) (prec : ℕ)
    (v : ArbBall) (x : ℝ) (hi lo : Float64Val),
    (∀ mid rad : ℝ, 0 ≤ rad → ∀ t : ℝ, |t - mid| ≤ rad → t ≤ L.arbUpper (mid, rad)) →
    (∀ y : ℝ,
      ((2 : ℝ) ^ (-1022 : ℤ) ≤ |y| → |L.arbFloat y - y| ≤ 2 * u * |y|) ∧
      (|y| < (2 : ℝ) ^ (-1022 : ℤ) → |L.arbFloat y - y| ≤ etaMin)) →
    ArbOpsContain A → ArbMem x v → hi.IsFin → lo.IsFin →
    let rad := arbPairRad M L A prec v hi lo
    (∀ rv hrv, rad = .finite rv hrv → |x - hi.val - lo.val| ≤ rv) ∧
    (|lo.val| ≤ 2 * u * |hi.val| → WeakValidReal ⟨hi, lo, rad⟩ x)) ∧
  (∀ (M : ArithModel) (L : ArithLibsV5) (A : ArbOps) (v : ArbBall),
    ArbOpsContain A → ArbSubMidRounded A →
    (∀ m : ℝ, L.arfGetD m = M.rn m) →
    (v.1 = 0 ∨ (2 : ℝ) ^ (-1021 : ℤ) ≤ |v.1|) →
    let b := arbToBall M L A 300 v
    b.hi.IsFin → b.lo.IsFin → |b.lo.val| ≤ u * |b.hi.val|)

def RND_33 : Prop :=
  let PartH1 (M : ArithModel) (h l : Float64Val) (h0 l0 : ℝ) : Prop :=
    h.IsFin ∧ l.IsFin ∧
      ((h0 = h.val ∧ l0 = l.val ∧ |l.val| ≤ u * |h.val|) ∨
        ∃ (hb lb : ℝ) (E : ℤ), IsFloat64 hb ∧ IsFloat64 lb ∧ |lb| ≤ u * |hb| ∧
          h0 = hb * (2 : ℝ) ^ E ∧ l0 = lb * (2 : ℝ) ^ E ∧
          h = roundRNVal M.rn M.rn_mem h0 ∧ l = roundRNVal M.rn M.rn_mem l0)
  ∀ (M : ArithModel),
    (∀ (h l : Float64Val) (h0 l0 : ℝ), PartH1 M h l h0 l0 →
      let out := ballOfPairReal h l
      ValidRealBall out (h.val + l.val) ∧ ValidRealBall out (h0 + l0) ∧
        |out.lo.val| ≤ u * |out.hi.val|) ∧
    (∀ (h l ih il : Float64Val) (h0 l0 ih0 il0 : ℝ),
      PartH1 M h l h0 l0 → PartH1 M ih il ih0 il0 →
      let out := ballOfPairComplex h l ih il
      ValidComplexBall out ⟨h.val + l.val, ih.val + il.val⟩ ∧
        ValidComplexBall out ⟨h0 + l0, ih0 + il0⟩ ∧
        |out.lo.val| ≤ u * |out.hi.val| ∧ |out.ilo.val| ≤ u * |out.ihi.val|)

def RND_34 : Prop :=
  ∀ (M : ArithModel) (keepLow : Bool) (κ : Type)
    (e : BallExpr κ) (op : Operand κ) (val : κ → ℂ)
    (firstCx : κ → Bool) (words : κ → LeafWords)
    (swap : BallNode κ → BallNode κ → Bool),
    e.build = some op →
    (∀ k, KBall.Valid (loadLeaf (firstCx k) (words k)) (val k)) →
    Rnd1bA.ballExprLeafTypes firstCx e →
    Rnd1bA.ballExprWidenReal e →
    match op with
    | .exact c => c.value = e.value val
    | .ball n =>
        n.WidenAll M keepLow firstCx words swap →
        KBall.Valid (n.eval M keepLow firstCx words swap) (e.value val)

def RND_35 : Prop :=
  ∀ (M : ArithModel) (n : ℕ) (y : ℕ → RealBall) (x : ℕ → ℝ) (mid rad : ℝ),
    (∀ e < n, ValidRealBall (y e) (x e)) →
    sumEnclosure M n y = some (mid, rad) →
    |(∑ e ∈ Finset.range n, x e) - mid| ≤ rad

def RND_36 : Prop :=
  ∀ (M : ArithModel) (keepLow : Bool) (mT nT m n : ℕ) (cx adjoint : Bool)
    (T : Fin mT → Fin nT → ComplexBall) (TV : Fin mT → Fin nT → ℂ)
    (rows : Option (Fin m → ℤ)) (cols : Option (Fin n → ℤ))
    (X : Fin m → Fin n → LeafWords) (XV : Fin m → Fin n → ℂ) (f : ExactNum),
    (∀ r c, ValidComplexBall (T r c) (TV r c)) →
    (∀ i j,
      if cx then ValidComplexBall (loadCBall (X i j).hi (X i j).ihi (X i j).lo (X i j).rad) (XV i j)
      else ValidRealBall (loadRBall (X i j).hi ((X i j).lo.map Prod.fst) (X i j).rad) (XV i j).re ∧
        (XV i j).im = 0) →
    (∀ rs, rows = some rs → GuardIndices rs mT true) →
    (∀ cs, cols = some cs → GuardIndices cs nT true) →
    (rows = none → m ≤ mT) →
    (cols = none → n ≤ nT) →
    let T' := accumulate M keepLow cx adjoint T rows cols X f
    (∀ (i : Fin m) (j : Fin n) (r : Fin mT) (c : Fin nT),
      indexAt rows i = (r : ℤ) → indexAt cols j = (c : ℤ) →
      ValidComplexBall (T' r c)
        (TV r c + f.value * if cx && adjoint then starRingEnd ℂ (XV i j) else XV i j)) ∧
    (∀ (r : Fin mT) (c : Fin nT),
      (¬ ∃ (i : Fin m) (j : Fin n), indexAt rows i = (r : ℤ) ∧ indexAt cols j = (c : ℤ)) →
      T' r c = T r c)

def RND_37 : Prop :=
  (∀ (M : ArithModel) (o ol x xl scale : Float64Val),
    o.IsFin → ol.IsFin → x.IsFin → xl.IsFin → scale.IsFin →
    |ol.val| ≤ u * |o.val| → |xl.val| ≤ u * |x.val| →
    ScaledSumScaleTest scale →
    let (h, l) := scaledSum M o ol x xl scale
    h.IsFin →
    l.IsFin ∧ |l.val| ≤ u * |h.val| ∧
    |h.val + l.val - (o.val + ol.val) - scale.val * (x.val + xl.val)| ≤
      (3 + u) * u ^ 2 * |o.val| + (8 + 20 * u) * u ^ 2 * |scale.val * x.val| + 3 * etaMin ∧
    ((scale.val = 1 ∨ scale.val = -1) →
      |h.val + l.val - (o.val + ol.val) - scale.val * (x.val + xl.val)| ≤
        3 * (1 + u) * u ^ 2 * (|o.val| + |x.val|))) ∧
  (∀ (M : ArithModel) (o ol x xl scale : Float64Val),
    o.IsFin → ol.IsFin → x.IsFin → xl.IsFin → scale.IsFin →
    |ol.val| ≤ 2 * u * |o.val| → |xl.val| ≤ 2 * u * |x.val| →
    (scale.val = 1 ∨ scale.val = -1) →
    let (h, l) := scaledSum M o ol x xl scale
    h.IsFin →
    l.IsFin ∧ (x.val ≠ 0 → |l.val| ≤ u * |h.val|) ∧ |l.val| ≤ 2 * u * |h.val| ∧
    |h.val + l.val - (o.val + ol.val) - scale.val * (x.val + xl.val)| ≤
      4 * u ^ 2 * (|o.val| + |x.val|))

def RND_38 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5) (A : ArbOps) (prec : ℕ)
    (cx : Bool) (n : ℕ) (hn : n ≤ 4095) (m : ℕ) (hm : 1 ≤ m)
    (idx : Fin n → Fin m) (T : Fin m → ℝ) (v : Fin m → ArbBall)
    (hi lo rad : Fin m → Float64Val) (c : Fin n → ComplexBall) (xc : Fin n → ℂ),
    (∀ mid r : ℝ, 0 ≤ r → ∀ t : ℝ, |t - mid| ≤ r → t ≤ L.arbUpper (mid, r)) →
    (∀ y : ℝ,
      ((2 : ℝ) ^ (-1022 : ℤ) ≤ |y| → |L.arbFloat y - y| ≤ 2 * u * |y|) ∧
      (|y| < (2 : ℝ) ^ (-1022 : ℤ) → |L.arbFloat y - y| ≤ etaMin)) →
    ArbOpsContain A →
    (∀ i, ArbMem (T i) (v i)) →
    (∀ i, (hi i).IsFin ∧ NormalisedTest M (hi i) (lo i)) →
    (∀ i, (T i = 0 ∧ hi i = float64Zero ∧ lo i = float64Zero ∧ rad i = float64Zero) ∨
      rad i = arbPairRad M L A prec (v i) (hi i) (lo i)) →
    (∀ k, if cx then ValidComplexBall (c k) (xc k)
          else ValidRealBall ⟨(c k).hi, (c k).lo, (c k).rad⟩ (xc k).re ∧ (xc k).im = 0 ∧
            (c k).ihi = float64Zero ∧ (c k).ilo = float64Zero) →
    let cEta := bandTableCEta M m hm hi rad
    let out := bandEntry M cx n hn (fun k => hi (idx k)) (fun k => lo (idx k)) c
      float64Pow2Neg104 cEta
    let Z : ℂ := ∑ k, (T (idx k) : ℂ) * xc k
    out.rad.IsFin →
    (if cx then ValidComplexBall out Z ∧ PartNormU out.hi out.lo ∧ PartNormU out.ihi out.ilo
     else ValidRealBall ⟨out.hi, out.lo, out.rad⟩ Z.re ∧ PartNormU out.hi out.lo)

def RND_39 : Prop :=

  (∀ (M : ArithModel) (L : ArithLibsV5) (A : ArbOps) (prec : ℕ)
    (v : ArbBall) (x : ℝ) (hi lo : Float64Val),
    (∀ mid r : ℝ, 0 ≤ r → ∀ t : ℝ, |t - mid| ≤ r → t ≤ L.arbUpper (mid, r)) →
    (∀ y : ℝ,
      ((2 : ℝ) ^ (-1022 : ℤ) ≤ |y| → |L.arbFloat y - y| ≤ 2 * u * |y|) ∧
      (|y| < (2 : ℝ) ^ (-1022 : ℤ) → |L.arbFloat y - y| ≤ etaMin)) →
    ArbOpsContain A → ArbMem x v → hi.IsFin → NormalisedTest M hi lo →
    WideValidReal ⟨hi, lo, arbPairRad M L A prec v hi lo⟩ x) ∧

  (∀ (M : ArithModel),
    ((∀ (a b : RealBall) (x y : ℝ), WideValidReal a x → WideValidReal b y →
        WideValidReal (ballAddRR M a b) (x + y)) ∧
      (∀ (a b : ComplexBall) (x y : ℂ), WideValidComplex a x → WideValidComplex b y →
        WideValidComplex (ballAddCC M a b) (x + y)) ∧
      (∀ (a : ComplexBall) (b : RealBall) (x : ℂ) (y : ℝ),
        WideValidComplex a x → WideValidReal b y →
        WideValidComplex (ballAddCR M a b) (x + (y : ℂ))) ∧
      (∀ (a : RealBall) (b : ComplexBall) (x : ℝ) (y : ℂ),
        WideValidReal a x → WideValidComplex b y →
        WideValidComplex (ballAddRC M a b) ((x : ℂ) + y))) ∧
    ((∀ (a b : RealBall) (x y : ℝ), WideValidReal a x → WideValidReal b y →
        ValidRealBall (ballMulRR M a b) (x * y)) ∧
      (∀ (a : ComplexBall) (b : RealBall) (x : ℂ) (y : ℝ),
        WideValidComplex a x → WideValidReal b y →
        ValidComplexBall (ballMulCR M a b) (x * (y : ℂ))) ∧
      (∀ (a : RealBall) (b : ComplexBall) (x : ℝ) (y : ℂ),
        WideValidReal a x → WideValidComplex b y →
        ValidComplexBall (ballMulRC M a b) ((x : ℂ) * y)) ∧
      (∀ (a b : ComplexBall) (x y : ℂ), WideValidComplex a x → WideValidComplex b y →
        ValidComplexBall (ballMulCC M a b) (x * y))) ∧
    ((∀ (a : RealBall) (x : ℝ), WideValidReal a x →
        WideValidReal (ballNegReal a) (-x) ∧ WideValidReal (ballConjReal a) x ∧
        WideValidComplex (ballTimesIReal a) (Complex.I * (x : ℂ)) ∧
        WideValidReal (ballReReal a) x ∧ WideValidComplex (ballToComplexReal a) (x : ℂ)) ∧
      (∀ (a : ComplexBall) (x : ℂ), WideValidComplex a x →
        WideValidComplex (ballNegComplex a) (-x) ∧
        WideValidComplex (ballConjComplex a) (starRingEnd ℂ x) ∧
        WideValidComplex (ballTimesIComplex a) (Complex.I * x) ∧
        WideValidReal (ballReComplex a) x.re ∧ WideValidReal (ballImComplex a) x.im ∧
        WideValidComplex (ballToComplexComplex a) x)) ∧
    (∀ (keepLow : Bool) (f : Float64Val), IsPow2Float64 f →
      (∀ (a : RealBall) (x : ℝ), WideValidReal a x →
        WideValidReal (ballScale2Real M keepLow a f) (f.val * x)) ∧
      (∀ (a : ComplexBall) (x : ℂ), WideValidComplex a x →
        WideValidComplex (ballScale2Complex M keepLow a f) ((f.val : ℂ) * x))) ∧
    (∀ (a : RealBall) (x : ℝ), WideValidReal a x → (ballInv M a).rad.IsFin →
      x ≠ 0 ∧ ValidRealBall (ballInv M a) (1 / x)) ∧
    (∀ (ca cb conjA : Bool) (K : ℕ) (hK : K ≤ 2047)
      (a b : Fin K → ComplexBall) (x y : Fin K → ℂ),
      (∀ k, if ca then WideValidComplex (a k) (x k)
            else WideValidReal ⟨(a k).hi, (a k).lo, (a k).rad⟩ (x k).re ∧ (x k).im = 0 ∧
              (a k).ihi = float64Zero ∧ (a k).ilo = float64Zero) →
      (∀ k, if cb then WideValidComplex (b k) (y k)
            else WideValidReal ⟨(b k).hi, (b k).lo, (b k).rad⟩ (y k).re ∧ (y k).im = 0 ∧
              (b k).ihi = float64Zero ∧ (b k).ilo = float64Zero) →
      let out := directEntry M ca cb conjA K hK a b
      let Z : ℂ := ∑ k, maybeConjC ca conjA (x k) * y k
      out.rad.IsFin →
      if ca || cb then ValidComplexBall out Z ∧ PartNormU out.hi out.lo ∧ PartNormU out.ihi out.ilo
      else ValidRealBall ⟨out.hi, out.lo, out.rad⟩ Z.re ∧ PartNormU out.hi out.lo) ∧
    (∀ (cx : Bool) (n : ℕ) (hn : n ≤ 4095) (T : Fin n → ℝ) (th tl : Fin n → Float64Val)
      (c : Fin n → ComplexBall) (xc : Fin n → ℂ)
      (kap : ℝ) (hkap : IsFloat64 kap) (eta0 : ℝ) (cEta : Float64Val),
      0 ≤ kap → kap < (2 : ℝ) ^ (-60 : ℤ) → 0 ≤ eta0 →
      (∀ k, ∃ thv hth tlv htl, th k = .finite thv hth ∧ tl k = .finite tlv htl ∧
        |tlv| ≤ u * |thv| ∧ |T k - thv - tlv| ≤ kap * |thv| + eta0) →
      (∀ ev hev, cEta = .finite ev hev → (1 + 2 * u) * eta0 ≤ ev) →
      (∀ k, if cx then WideValidComplex (c k) (xc k)
            else WideValidReal ⟨(c k).hi, (c k).lo, (c k).rad⟩ (xc k).re ∧ (xc k).im = 0 ∧
              (c k).ihi = float64Zero ∧ (c k).ilo = float64Zero) →
      let out := bandEntry M cx n hn th tl c (.finite kap hkap) cEta
      let Z : ℂ := ∑ k, (T k : ℂ) * xc k
      out.rad.IsFin →
      if cx then ValidComplexBall out Z ∧ PartNormU out.hi out.lo ∧ PartNormU out.ihi out.ilo
      else ValidRealBall ⟨out.hi, out.lo, out.rad⟩ Z.re ∧ PartNormU out.hi out.lo) ∧
    (∀ (keepLow : Bool) (κ : Type) (e : BallExpr κ) (op : Operand κ) (val : κ → ℂ)
      (firstCx : κ → Bool) (words : κ → LeafWords) (swap : BallNode κ → BallNode κ → Bool),
      e.build = some op →
      (∀ k, KBall.WideValid (loadLeaf (firstCx k) (words k)) (val k)) →
      Rnd1bA.ballExprLeafTypes firstCx e →
      Rnd1bA.ballExprWidenReal e →
      match op with
      | .exact c => c.value = e.value val
      | .ball n => n.WidenAll M keepLow firstCx words swap →
          KBall.WideValid (n.eval M keepLow firstCx words swap) (e.value val)) ∧
    (∀ (n : ℕ) (y : ℕ → RealBall) (x : ℕ → ℝ) (mid rad : ℝ),
      (∀ e < n, WideValidReal (y e) (x e)) → sumEnclosure M n y = some (mid, rad) →
      |(∑ e ∈ Finset.range n, x e) - mid| ≤ rad) ∧
    (∀ (keepLow : Bool) (mT nT m n : ℕ) (cx adjoint : Bool)
      (T : Fin mT → Fin nT → ComplexBall) (TV : Fin mT → Fin nT → ℂ)
      (rows : Option (Fin m → ℤ)) (cols : Option (Fin n → ℤ))
      (X : Fin m → Fin n → LeafWords) (XV : Fin m → Fin n → ℂ) (f : ExactNum),
      (∀ r c, WideValidComplex (T r c) (TV r c)) →
      (∀ i j,
        if cx then
          WideValidComplex (loadCBall (X i j).hi (X i j).ihi (X i j).lo (X i j).rad) (XV i j)
        else
          WideValidReal (loadRBall (X i j).hi ((X i j).lo.map Prod.fst) (X i j).rad) (XV i j).re ∧
            (XV i j).im = 0) →
      (∀ rs, rows = some rs → GuardIndices rs mT true) →
      (∀ cs, cols = some cs → GuardIndices cs nT true) →
      (rows = none → m ≤ mT) → (cols = none → n ≤ nT) →
      let T' := accumulate M keepLow cx adjoint T rows cols X f
      ∀ (i : Fin m) (j : Fin n) (r : Fin mT) (c : Fin nT),
        indexAt rows i = (r : ℤ) → indexAt cols j = (c : ℤ) →
        WideValidComplex (T' r c)
          (TV r c + f.value * if cx && adjoint then starRingEnd ℂ (XV i j) else XV i j)) ∧
    (∀ (a : RealBall) (x : ℝ) (G : ReaderExpr (Fin 3)) (t : Float64Val),
      WideValidReal a x → a.rad ≠ .negInf → G.FactorsPos → G.Occurs 0 → G.Occurs 2 →
      ReaderTest (G.eval M ![a.hi.abs, a.lo.abs, a.rad]) t →
      a.hi.IsFin ∧ a.rad.IsFin ∧ |x - (a.hi.val + a.lo.val)| ≤ a.rad.val ∧
        (∀ hv hh, a.hi = .finite hv hh → ∃ lv hl, a.lo = .finite lv hl ∧ |lv| ≤ 2 * u * |hv|) ∧
        |x| ≤ (1 + 2 * u) * |a.hi.val| + a.rad.val) ∧
    (∀ (a : ComplexBall) (x : ℂ) (G : ReaderExpr (Fin 5)) (t : Float64Val),
      WideValidComplex a x → a.rad ≠ .negInf → G.FactorsPos → G.Occurs 0 → G.Occurs 2 → G.Occurs 4 →
      ReaderTest (G.eval M ![a.hi.abs, a.lo.abs, a.ihi.abs, a.ilo.abs, a.rad]) t →
      a.hi.IsFin ∧ a.ihi.IsFin ∧ a.rad.IsFin ∧
        ‖x - (⟨a.hi.val + a.lo.val, a.ihi.val + a.ilo.val⟩ : ℂ)‖ ≤ a.rad.val ∧
        (∀ hv hh, a.hi = .finite hv hh → ∃ lv hl, a.lo = .finite lv hl ∧ |lv| ≤ 2 * u * |hv|) ∧
        (∀ hv hh, a.ihi = .finite hv hh → ∃ lv hl, a.ilo = .finite lv hl ∧ |lv| ≤ 2 * u * |hv|) ∧
        ‖x‖ ≤ (1 + 2 * u) * (|a.hi.val| + |a.ihi.val|) + a.rad.val) ∧
    (∀ (a : RealBall) (x : ℝ), WideValidReal a x → (upperEnd M a).IsFin →
      x ≤ (upperEnd M a).val)) ∧

  (∀ (M : ArithModel),
    (∀ (a b : RealBall) (x y : ℝ),
      WeakValidReal a x → WeakValidReal b y →
      (∀ r hr, a.rad = .finite r hr → (a.hi = .posInf → -r ≤ x) ∧ (a.hi = .negInf → x ≤ r)) →
      (∀ r hr, b.rad = .finite r hr → (b.hi = .posInf → -r ≤ y) ∧ (b.hi = .negInf → y ≤ r)) →
      ValidRealBall (ballAddRR M a b) (x + y)) ∧
    (∀ (a b : ComplexBall) (x y : ℂ),
      WeakValidComplex a x → WeakValidComplex b y →
      (∀ r hr, a.rad = .finite r hr →
        (a.hi = .posInf → -r ≤ x.re) ∧ (a.hi = .negInf → x.re ≤ r) ∧
        (a.ihi = .posInf → -r ≤ x.im) ∧ (a.ihi = .negInf → x.im ≤ r)) →
      (∀ r hr, b.rad = .finite r hr →
        (b.hi = .posInf → -r ≤ y.re) ∧ (b.hi = .negInf → y.re ≤ r) ∧
        (b.ihi = .posInf → -r ≤ y.im) ∧ (b.ihi = .negInf → y.im ≤ r)) →
      ValidComplexBall (ballAddCC M a b) (x + y)))

def RND_40 : Prop :=
  (∀ (M : ArithModel) (E : ℤ) (hb lb : Float64Val),
    (-900 ≤ E ∧ E ≤ 900) → hb.IsFin → lb.IsFin → |lb.val| ≤ u * |hb.val| →
    let h' := scalePow2Word M E hb
    let l' := scalePow2Word M E lb
    h'.IsFin → |h'.val| < (10 : ℝ) ^ 300 →
    l'.IsFin ∧ |l'.val| ≤ (2 - u) * u * |h'.val|) ∧
  (∀ (M : ArithModel),
    let hb := roundRNVal M.rn M.rn_mem (((2 : ℝ) ^ (52 : ℤ) + 1) * (2 : ℝ) ^ (53 : ℤ) * etaMin)
    let lb := roundRNVal M.rn M.rn_mem (((2 : ℝ) ^ (52 : ℤ) + 1) * etaMin)
    let h' := scalePow2Word M (-53) hb
    let l' := scalePow2Word M (-53) lb
    ScalePow2NoReport M false (-53) hb lb ∧
    ¬ ValidRealBall ⟨h', l', float64Zero⟩ (h'.val + l'.val)) ∧
  (∀ (n : ℕ) (S : Fin n → Fin n → ComplexBall),
    (∀ i j, j ≤ i →
      (S i j).hi.IsFin ∧ (S i j).lo.IsFin ∧ (S i j).ihi.IsFin ∧ (S i j).ilo.IsFin ∧
      (S i j).rad = float64Zero ∧
      |(S i j).lo.val| ≤ (2 - u) * u * |(S i j).hi.val| ∧
      |(S i j).ilo.val| ≤ (2 - u) * u * |(S i j).ihi.val|) →
    (hermitianOfPairs S).IsHermitian ∧
    ∀ i j, WeakValidComplex (hermitianBall S i j) (hermitianOfPairs S i j)) ∧
  (∀ (M : ArithModel) (hi lo lowered : Float64Val),
    let bd := batchDiagonal M hi lo lowered
    let amount := M.mul_rn (M.add_rn lowered bd.2) float64OneAddPow2Neg50
    hi.IsFin → lo.IsFin → lowered.IsFin → amount.IsFin →
    |lo.val| ≤ (2 - u) * u * |hi.val| →
    ValidRealBall bd.1 (hi.val + lo.val - amount.val))

def RND_41 : Prop :=
  (∀ (a : ComplexBall) (x : ℂ), ValidComplexBall a x → x.im = 0 →
    ValidComplexBall (zeroImag a) x) ∧
  (∀ (a : ComplexBall),
    a.hi.IsFin → a.lo.IsFin → a.ihi.IsFin → a.ilo.IsFin →
    |a.lo.val| ≤ u * |a.hi.val| → |a.ilo.val| ≤ u * |a.ihi.val| →
    ValidComplexBall (pairAsExact a) ⟨a.hi.val + a.lo.val, a.ihi.val + a.ilo.val⟩) ∧
  (∀ (M : ArithModel) (s : ComplexBall) (xs : ℂ) (x : KBall) (xx : ℂ),
    ValidComplexBall s xs → KBall.Valid x xx →
    ValidComplexBall (addIntoEntry M s x) (xs + xx)) ∧
  (ValidRealBall (exactBall float64Zero) 0 ∧
    ValidComplexBall ⟨float64Zero, float64Zero, float64Zero, float64Zero, float64Zero⟩ 0)

def RND_45 : Prop :=
  (∀ (M : ArithModel) (a : RealBall) (x : ℝ) (G : ReaderExpr (Fin 3)) (t : Float64Val),
    ValidRealBall a x → a.rad ≠ .negInf → G.FactorsPos → G.Occurs 0 → G.Occurs 2 →
    ReaderTest (G.eval M ![a.hi.abs, a.lo.abs, a.rad]) t →
    a.hi.IsFin ∧ a.rad.IsFin ∧ |x - (a.hi.val + a.lo.val)| ≤ a.rad.val ∧
      (∀ hv hh, a.hi = .finite hv hh → ∃ lv hl, a.lo = .finite lv hl ∧ |lv| ≤ 2 * u * |hv|) ∧
      |x| ≤ (1 + 2 * u) * |a.hi.val| + a.rad.val) ∧
  (∀ (M : ArithModel) (a : ComplexBall) (x : ℂ) (G : ReaderExpr (Fin 5)) (t : Float64Val),
    ValidComplexBall a x → a.rad ≠ .negInf → G.FactorsPos → G.Occurs 0 → G.Occurs 2 → G.Occurs 4 →
    ReaderTest (G.eval M ![a.hi.abs, a.lo.abs, a.ihi.abs, a.ilo.abs, a.rad]) t →
    a.hi.IsFin ∧ a.ihi.IsFin ∧ a.rad.IsFin ∧
      ‖x - (⟨a.hi.val + a.lo.val, a.ihi.val + a.ilo.val⟩ : ℂ)‖ ≤ a.rad.val ∧
      (∀ hv hh, a.hi = .finite hv hh → ∃ lv hl, a.lo = .finite lv hl ∧ |lv| ≤ 2 * u * |hv|) ∧
      (∀ hv hh, a.ihi = .finite hv hh → ∃ lv hl, a.ilo = .finite lv hl ∧ |lv| ≤ 2 * u * |hv|) ∧
      ‖x‖ ≤ (1 + 2 * u) * (|a.hi.val| + |a.ihi.val|) + a.rad.val)

def RND_46 : Prop :=
  ∀ (M : ArithModel) (a : RealBall) (x : ℝ),
    ValidRealBall a x → (upperEnd M a).IsFin → x ≤ (upperEnd M a).val

def RND_47 : Prop :=

  (∀ (hv : ℝ) (hhv : IsFloat64 hv), ValidRealBall (exactBall (.finite hv hhv)) hv) ∧

  (∀ (a : RealBall) (x : ℝ), ValidRealBall a x →
    ValidRealBall (loadRBall a.hi (some a.lo) (some a.rad)) x) ∧

  (∀ (M : ArithModel) (L : ArithLibsV5) (A : ArbOps) (prec : ℕ) (v : ArbBall) (x : ℝ),
    (∀ mid r : ℝ, 0 ≤ r → ∀ t : ℝ, |t - mid| ≤ r → t ≤ L.arbUpper (mid, r)) →
    (∀ y : ℝ,
      ((2 : ℝ) ^ (-1022 : ℤ) ≤ |y| → |L.arbFloat y - y| ≤ 2 * u * |y|) ∧
      (|y| < (2 : ℝ) ^ (-1022 : ℤ) → |L.arbFloat y - y| ≤ etaMin)) →
    ArbOpsContain A → ArbMem x v →
    (let b := backendTableEntry M L A prec v
     (b.hi.IsFin ∧ NormalisedTest M b.hi b.lo) → WideValidReal b x)) ∧

  (∀ (h l : Float64Val), h.IsFin → l.IsFin → |l.val| ≤ u * |h.val| →
    ValidRealBall (ballOfPairReal h l) (h.val + l.val)) ∧

  (∀ (cv : ℝ) (hcv : IsFloat64 cv) (rv : ℝ) (hrv : IsFloat64 rv) (kappa : ℝ),
    0 ≤ rv → |kappa - cv| ≤ rv →
    ValidRealBall ⟨.finite cv hcv, float64Zero, .finite rv hrv⟩ kappa)

end NSOrbit
