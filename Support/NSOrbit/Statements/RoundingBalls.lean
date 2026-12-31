import NSOrbit.Statements.ArithModel

open scoped BigOperators Classical

namespace NSOrbit

namespace RoundingBallsAux

lemma isFloat64_zero : IsFloat64 0 :=
  ⟨⟨0, -1074, by norm_num, le_rfl, by norm_num⟩, by
    rw [abs_zero]
    unfold omegaMax
    exact sub_nonneg.mpr
      (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (971 : ℤ) ≤ 1024))⟩

lemma isFloat64_zpow (e : ℤ) (hlo : (-1074 : ℤ) ≤ e) (hhi : e ≤ 1023) :
    IsFloat64 ((2 : ℝ) ^ e) := by
  refine ⟨⟨1, e, by norm_num, hlo, by simp⟩, ?_⟩
  rw [abs_of_nonneg (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)]
  unfold omegaMax
  have h1 : (2 : ℝ) ^ e ≤ (2 : ℝ) ^ (1023 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hhi
  have h2 : (2 : ℝ) ^ (971 : ℤ) ≤ (2 : ℝ) ^ (1023 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (971 : ℤ) ≤ 1023)
  have h3 : (2 : ℝ) ^ (1023 : ℤ) + (2 : ℝ) ^ (1023 : ℤ) = (2 : ℝ) ^ (1024 : ℤ) := by
    calc (2 : ℝ) ^ (1023 : ℤ) + (2 : ℝ) ^ (1023 : ℤ)
        = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (1023 : ℤ) := by rw [zpow_one]; ring
      _ = (2 : ℝ) ^ (1024 : ℤ) := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  exact le_sub_iff_add_le.mpr (by rw [← h3]; exact add_le_add h1 h2)

lemma isFloat64_one : IsFloat64 1 := by
  simpa using isFloat64_zpow 0 (by norm_num) (by norm_num)

lemma isFloat64_two : IsFloat64 2 := by
  simpa using isFloat64_zpow 1 (by norm_num) (by norm_num)

lemma isFloat64_omegaMax : IsFloat64 omegaMax := by
  have hnn : 0 ≤ omegaMax := by
    unfold omegaMax
    exact sub_nonneg.mpr
      (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (971 : ℤ) ≤ 1024))
  refine ⟨⟨(2 : ℤ) ^ 53 - 1, 971, by norm_num, by norm_num, ?_⟩, ?_⟩
  · unfold omegaMax
    have hpow : (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (971 : ℤ) = (2 : ℝ) ^ (1024 : ℤ) := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num
    rw [show (((2 : ℤ) ^ 53 - 1 : ℤ) : ℝ) = (2 : ℝ) ^ (53 : ℤ) - 1 by norm_num]
    rw [sub_mul, one_mul, hpow]
  · rw [abs_of_nonneg hnn]

lemma isFloat64_neg_omegaMax : IsFloat64 (-omegaMax) := by
  rcases isFloat64_omegaMax with ⟨⟨M, e, hM, he, hEq⟩, hle⟩
  refine ⟨⟨-M, e, by simpa [abs_neg] using hM, he, ?_⟩, by simpa [abs_neg] using hle⟩
  push_cast
  rw [hEq]
  ring

end RoundingBallsAux

def float64Zero : Float64Val := .finite 0 RoundingBallsAux.isFloat64_zero

def float64One : Float64Val := .finite 1 RoundingBallsAux.isFloat64_one

def float64Two : Float64Val := .finite 2 RoundingBallsAux.isFloat64_two

noncomputable def float64Pow2Neg102 : Float64Val :=
  .finite ((2 : ℝ) ^ (-102 : ℤ))
    (RoundingBallsAux.isFloat64_zpow (-102) (by norm_num) (by norm_num))

noncomputable def float64Pow2Neg103 : Float64Val :=
  .finite ((2 : ℝ) ^ (-103 : ℤ))
    (RoundingBallsAux.isFloat64_zpow (-103) (by norm_num) (by norm_num))

noncomputable def float64Pow2Neg104 : Float64Val :=
  .finite ((2 : ℝ) ^ (-104 : ℤ))
    (RoundingBallsAux.isFloat64_zpow (-104) (by norm_num) (by norm_num))

noncomputable def float64Pow2Neg105 : Float64Val :=
  .finite ((2 : ℝ) ^ (-105 : ℤ))
    (RoundingBallsAux.isFloat64_zpow (-105) (by norm_num) (by norm_num))

noncomputable def float64Pow2Neg1000 : Float64Val :=
  .finite ((2 : ℝ) ^ (-1000 : ℤ))
    (RoundingBallsAux.isFloat64_zpow (-1000) (by norm_num) (by norm_num))

def Float64Val.ltReal (x : Float64Val) (c : ℝ) : Prop :=
  match x with
  | .finite xv _ => xv < c
  | .negInf => True
  | .posInf => False
  | .nan => False

def IsPow2Float64 (f : Float64Val) : Prop :=
  ∃ (s : ℝ) (j : ℤ) (hf : IsFloat64 (s * (2 : ℝ) ^ j)),
    (s = 1 ∨ s = -1) ∧ f = .finite (s * (2 : ℝ) ^ j) hf

def IsNextAfterUp (x nx : Float64Val) : Prop :=
  match x with
  | .finite xv _ =>
      (∀ y : ℝ, IsFloat64 y → xv < y →
        match nx with
        | .finite nv _ => xv < nv ∧ nv ≤ y
        | _ => False) ∧
      ((∀ y : ℝ, IsFloat64 y → y ≤ xv) → nx = .posInf)
  | .posInf => nx = .posInf
  | .negInf => nx = .finite (-omegaMax) RoundingBallsAux.isFloat64_neg_omegaMax
  | .nan => nx = .nan

def pairSum (M : ArithModel) (ah al bh bl : Float64Val) : Float64Val × Float64Val :=
  let (s, t) := sumExact M ah bh
  let w := M.add_rn al bl
  let v := M.add_rn t w
  sumExact M s v

def pairProd (M : ArithModel) (ah al bh bl : Float64Val) : Float64Val × Float64Val :=
  let top := M.mul_rn ah bh
  let err := M.fma_rn ah bh top.neg
  let cross := M.fma_rn al bh err
  let e := M.fma_rn ah bl cross
  (top, e)

def ballNegReal (a : RealBall) : RealBall := ⟨a.hi.neg, a.lo.neg, a.rad⟩

def ballNegComplex (a : ComplexBall) : ComplexBall :=
  ⟨a.hi.neg, a.lo.neg, a.ihi.neg, a.ilo.neg, a.rad⟩

def ballConjReal (a : RealBall) : RealBall := a

def ballConjComplex (a : ComplexBall) : ComplexBall :=
  ⟨a.hi, a.lo, a.ihi.neg, a.ilo.neg, a.rad⟩

def ballTimesIReal (a : RealBall) : ComplexBall :=
  ⟨float64Zero, float64Zero, a.hi, a.lo, a.rad⟩

def ballTimesIComplex (a : ComplexBall) : ComplexBall :=
  ⟨a.ihi.neg, a.ilo.neg, a.hi, a.lo, a.rad⟩

def ballReReal (a : RealBall) : RealBall := a

def ballReComplex (a : ComplexBall) : RealBall := ⟨a.hi, a.lo, a.rad⟩

def ballImComplex (a : ComplexBall) : RealBall := ⟨a.ihi, a.ilo, a.rad⟩

def ballToComplexComplex (a : ComplexBall) : ComplexBall := a

def ballToComplexReal (a : RealBall) : ComplexBall :=
  ⟨a.hi, a.lo, float64Zero, float64Zero, a.rad⟩

noncomputable def ballAddRR (M : ArithModel) (a b : RealBall) : RealBall :=
  let (hi, lo) := pairSum M a.hi a.lo b.hi b.lo
  let rad := M.fma_ru (M.add_ru (magReal a) (magReal b)) float64Pow2Neg104 (M.add_ru a.rad b.rad)
  ⟨hi, lo, rad⟩

noncomputable def ballAddCC (M : ArithModel) (a b : ComplexBall) : ComplexBall :=
  let (hi, lo) := pairSum M a.hi a.lo b.hi b.lo
  let (ihi, ilo) := pairSum M a.ihi a.ilo b.ihi b.ilo
  let rad :=
    M.fma_ru (M.add_ru (magComplex M a) (magComplex M b)) float64Pow2Neg104 (M.add_ru a.rad b.rad)
  ⟨hi, lo, ihi, ilo, rad⟩

noncomputable def ballAddCR (M : ArithModel) (a : ComplexBall) (b : RealBall) : ComplexBall :=
  let (hi, lo) := pairSum M a.hi a.lo b.hi b.lo
  let rad := M.fma_ru (M.add_ru a.hi.abs (magReal b)) float64Pow2Neg104 (M.add_ru a.rad b.rad)
  ⟨hi, lo, a.ihi, a.ilo, rad⟩

noncomputable def ballAddRC (M : ArithModel) (a : RealBall) (b : ComplexBall) : ComplexBall :=
  ballAddCR M b a

noncomputable def productRadius (M : ArithModel) (ma ra mb rb c : Float64Val) : Float64Val :=
  let A := midBound M ma
  let B := midBound M mb
  M.fma_ru A (M.fma_ru B c rb) (M.fma_ru (M.add_ru B rb) ra float64Pow2Neg1000)

noncomputable def ballMulRR (M : ArithModel) (a b : RealBall) : RealBall :=
  let (p, e) := pairProd M a.hi a.lo b.hi b.lo
  let (hi, lo) := sumExactOrdered M p e
  let rad := productRadius M (magReal a) a.rad (magReal b) b.rad float64Pow2Neg103
  ⟨hi, lo, rad⟩

noncomputable def ballMulCR (M : ArithModel) (a : ComplexBall) (b : RealBall) : ComplexBall :=
  let (p₁, e₁) := pairProd M a.hi a.lo b.hi b.lo
  let (hi, lo) := sumExactOrdered M p₁ e₁
  let (p₂, e₂) := pairProd M a.ihi a.ilo b.hi b.lo
  let (ihi, ilo) := sumExactOrdered M p₂ e₂
  let rad := productRadius M (magComplex M a) a.rad (magReal b) b.rad float64Pow2Neg103
  ⟨hi, lo, ihi, ilo, rad⟩

noncomputable def ballMulRC (M : ArithModel) (a : RealBall) (b : ComplexBall) : ComplexBall :=
  ballMulCR M b a

noncomputable def ballMulCC (M : ArithModel) (a b : ComplexBall) : ComplexBall :=
  let (p₁, e₁) := pairProd M a.hi a.lo b.hi b.lo
  let (q₁, f₁) := pairProd M a.ihi a.ilo b.ihi b.ilo
  let (hi, lo) := pairSum M p₁ e₁ q₁.neg f₁.neg
  let (p₂, e₂) := pairProd M a.hi a.lo b.ihi b.ilo
  let (q₂, f₂) := pairProd M a.ihi a.ilo b.hi b.lo
  let (ihi, ilo) := pairSum M p₂ e₂ q₂ f₂
  let rad := productRadius M (magComplex M a) a.rad (magComplex M b) b.rad float64Pow2Neg102
  ⟨hi, lo, ihi, ilo, rad⟩

noncomputable def scaledLowPart (M : ArithModel) (keepLow : Bool) (h lo f : Float64Val) :
    Float64Val :=
  if keepLow then M.mul_rn lo f
  else if h.abs.ltReal ((2 : ℝ) ^ (-969 : ℤ)) then float64Zero
  else M.mul_rn lo f

noncomputable def ballScale2Real (M : ArithModel) (keepLow : Bool) (a : RealBall) (f : Float64Val) :
    RealBall :=
  let hi := M.mul_rn a.hi f
  let lo := scaledLowPart M keepLow hi a.lo f
  let rad := M.fma_ru a.rad f.abs float64Pow2Neg1000
  ⟨hi, lo, rad⟩

noncomputable def ballScale2Complex (M : ArithModel) (keepLow : Bool) (a : ComplexBall)
    (f : Float64Val) : ComplexBall :=
  let hi := M.mul_rn a.hi f
  let lo := scaledLowPart M keepLow hi a.lo f
  let ihi := M.mul_rn a.ihi f
  let ilo := scaledLowPart M keepLow ihi a.ilo f
  let rad := M.fma_ru a.rad f.abs float64Pow2Neg1000
  ⟨hi, lo, ihi, ilo, rad⟩

noncomputable def ballInv (M : ArithModel) (a : RealBall) : RealBall :=
  let q0 : RealBall := ⟨M.div_rn float64One a.hi, float64Zero, float64Zero⟩
  let one : RealBall := ⟨float64One, float64Zero, float64Zero⟩
  let centre : RealBall := ⟨a.hi, a.lo, float64Zero⟩
  let defect := ballAddRR M one (ballNegReal (ballMulRR M centre q0))
  let (qhi, qlo) := sumExactOrdered M q0.hi (M.mul_rn q0.hi defect.hi)
  let q : RealBall := ⟨qhi, qlo, float64Zero⟩
  let E := ballBoundReal M (ballAddRR M one (ballNegReal (ballMulRR M a q)))
  let rq :=
    if E.ltReal ((1 : ℝ) / 2) then M.mul_ru (M.mul_ru float64Two (midBound M qhi.abs)) E
    else .posInf
  ⟨qhi, qlo, rq⟩

noncomputable def ballWidenReal (M : ArithModel) (a row1 col1 row2 col2 : RealBall) : RealBall :=
  let rad :=
    M.fma_ru row1.hi col1.hi
      (M.fma_ru row2.hi col2.hi (M.fma_ru (magReal a) float64Pow2Neg105 a.rad))
  ⟨a.hi, a.lo, rad⟩

noncomputable def ballWidenComplex (M : ArithModel) (a : ComplexBall)
    (row1 col1 row2 col2 : RealBall) : ComplexBall :=
  let rad :=
    M.fma_ru row1.hi col1.hi
      (M.fma_ru row2.hi col2.hi (M.fma_ru (magComplex M a) float64Pow2Neg105 a.rad))
  ⟨a.hi, a.lo, a.ihi, a.ilo, rad⟩

def loadRBall (hi : Float64Val) (lo rad : Option Float64Val) : RealBall :=
  ⟨hi, lo.getD float64Zero, rad.getD float64Zero⟩

def loadCBall (hi ihi : Float64Val) (lo : Option (Float64Val × Float64Val))
    (rad : Option Float64Val) : ComplexBall :=
  match lo with
  | some (l, il) => ⟨hi, l, ihi, il, rad.getD float64Zero⟩
  | none => ⟨hi, float64Zero, ihi, float64Zero, rad.getD float64Zero⟩

def loadAsComplex (cplx : Bool) (hi ihi : Float64Val) (lo : Option (Float64Val × Float64Val))
    (rad : Option Float64Val) : ComplexBall :=
  if cplx then loadCBall hi ihi lo rad
  else ballToComplexReal (loadRBall hi (lo.map Prod.fst) rad)

def RND_09 : Prop :=
  ∀ (M : ArithModel) (ah al bh bl : Float64Val) (hv : ℝ) (hhv : IsFloat64 hv),
    (pairSum M ah al bh bl).1 = .finite hv hhv →
    (∀ alv hal, al = .finite alv hal → |alv| ≤ (2 : ℝ) ^ (1000 : ℤ)) →
    (∀ blv hbl, bl = .finite blv hbl → |blv| ≤ (2 : ℝ) ^ (1000 : ℤ)) →
    let st := sumExact M ah bh
    let w := M.add_rn al bl
    let v := M.add_rn st.2 w
    let l' := (pairSum M ah al bh bl).2
    ∃ (ahv : ℝ) (hah : IsFloat64 ahv) (alv : ℝ) (hal : IsFloat64 alv)
      (bhv : ℝ) (hbh : IsFloat64 bhv) (blv : ℝ) (hbl : IsFloat64 blv)
      (sv : ℝ) (hsv : IsFloat64 sv) (tv : ℝ) (htv : IsFloat64 tv)
      (wv : ℝ) (hwv : IsFloat64 wv) (vv : ℝ) (hvv : IsFloat64 vv)
      (lv : ℝ) (hlv : IsFloat64 lv),
      ah = .finite ahv hah ∧ al = .finite alv hal ∧
      bh = .finite bhv hbh ∧ bl = .finite blv hbl ∧
      st = (.finite sv hsv, .finite tv htv) ∧
      w = .finite wv hwv ∧ v = .finite vv hvv ∧ l' = .finite lv hlv ∧
      |lv| ≤ u * |hv| ∧
      (let t := ahv + bhv - M.rn (ahv + bhv)
       let w' := M.rn (alv + blv)
       |hv + lv - (ahv + alv + bhv + blv)| ≤ u * |alv + blv| + u * |t + w'|) ∧
      ((|alv| ≤ 2 * u * |ahv| ∧ |blv| ≤ 2 * u * |bhv|) →
        |hv + lv - (ahv + alv + bhv + blv)| ≤ 4 * u ^ 2 * (|ahv| + |bhv|))

def RND_10 : Prop :=
  ∀ (M : ArithModel) (ah al bh bl : Float64Val) (al0 be0 : ℝ)
    (p : ℝ) (hp : IsFloat64 p) (e : ℝ) (he : IsFloat64 e),
    pairProd M ah al bh bl = (.finite p hp, .finite e he) →
    al0 ∈ Set.Icc (0 : ℝ) 2 → be0 ∈ Set.Icc (0 : ℝ) 2 →
    (∀ ahv hah alv hal, ah = .finite ahv hah → al = .finite alv hal →
      |alv| ≤ al0 * u * |ahv|) →
    (∀ bhv hbh blv hbl, bh = .finite bhv hbh → bl = .finite blv hbl →
      |blv| ≤ be0 * u * |bhv|) →
    ∃ (ahv : ℝ) (hah : IsFloat64 ahv) (alv : ℝ) (hal : IsFloat64 alv)
      (bhv : ℝ) (hbh : IsFloat64 bhv) (blv : ℝ) (hbl : IsFloat64 blv),
      ah = .finite ahv hah ∧ al = .finite alv hal ∧
      bh = .finite bhv hbh ∧ bl = .finite blv hbl ∧
      (let Q := |ahv * bhv|
       |p + e - (ahv + alv) * (bhv + blv)| ≤
         (2 + 2 * al0 + be0 + al0 * be0 + u * (1 + al0)) * u ^ 2 * Q + 2 * etaMin ∧
       |e| ≤ (1 + u) ^ 2 * u * (1 + al0 + be0) * Q + 3 * etaMin ∧
       (|e| ≤ |p| ∨ (p = 0 ∧ e = 0)) ∧
       (Q = 0 → p = 0 ∧ e = 0))

def RND_11 : Prop :=
  ∀ (M : ArithModel),
    (∀ (a b : RealBall) (x y : ℝ), ValidRealBall a x → ValidRealBall b y →
      ValidRealBall (ballAddRR M a b) (x + y)) ∧
    (∀ (a b : ComplexBall) (x y : ℂ), ValidComplexBall a x → ValidComplexBall b y →
      ValidComplexBall (ballAddCC M a b) (x + y)) ∧
    (∀ (a : ComplexBall) (b : RealBall) (x : ℂ) (y : ℝ),
      ValidComplexBall a x → ValidRealBall b y →
      ValidComplexBall (ballAddCR M a b) (x + (y : ℂ))) ∧
    (∀ (a : RealBall) (b : ComplexBall) (x : ℝ) (y : ℂ),
      ValidRealBall a x → ValidComplexBall b y →
      ValidComplexBall (ballAddRC M a b) ((x : ℂ) + y))

def RND_12 : Prop :=
  ∀ (M : ArithModel) (a b : ComplexBall) (x y Z : ℂ) (c0 : ℝ) (hc0 : IsFloat64 c0)
    (Rv : ℝ) (hRv : IsFloat64 Rv),
    ValidComplexBall a x → ValidComplexBall b y →
    0 < c0 →
    productRadius M (magComplex M a) a.rad (magComplex M b) b.rad (.finite c0 hc0) =
      .finite Rv hRv →
    (∀ ah₁ hah₁ al₁ hal₁ ah₂ hah₂ al₂ hal₂ bh₁ hbh₁ bl₁ hbl₁ bh₂ hbh₂ bl₂ hbl₂,
      a.hi = .finite ah₁ hah₁ → a.lo = .finite al₁ hal₁ →
      a.ihi = .finite ah₂ hah₂ → a.ilo = .finite al₂ hal₂ →
      b.hi = .finite bh₁ hbh₁ → b.lo = .finite bl₁ hbl₁ →
      b.ihi = .finite bh₂ hbh₂ → b.ilo = .finite bl₂ hbl₂ →
      let ma := complexMagExact ah₁ ah₂
      let mb := complexMagExact bh₁ bh₂
      let Pa := complexExcess ah₁ al₁ ah₂ al₂
      let Pb := complexExcess bh₁ bl₁ bh₂ bl₂
      ‖Z - (⟨ah₁ + al₁, ah₂ + al₂⟩ : ℂ) * (⟨bh₁ + bl₁, bh₂ + bl₂⟩ : ℂ)‖ ≤
        c0 * ma * mb + (2 : ℝ) ^ (20 : ℤ) * u ^ 2 * (Pa * mb + Pb * ma) +
          (2 : ℝ) ^ (-1000 : ℤ)) →
    a.hi.IsFin ∧ a.lo.IsFin ∧ a.ihi.IsFin ∧ a.ilo.IsFin ∧ a.rad.IsFin ∧
    b.hi.IsFin ∧ b.lo.IsFin ∧ b.ihi.IsFin ∧ b.ilo.IsFin ∧ b.rad.IsFin ∧
    ‖Z - x * y‖ ≤ Rv

def RND_13 : Prop :=
  ∀ (M : ArithModel),
    (∀ (a b : RealBall) (x y : ℝ), ValidRealBall a x → ValidRealBall b y →
      ValidRealBall (ballMulRR M a b) (x * y)) ∧
    (∀ (a : ComplexBall) (b : RealBall) (x : ℂ) (y : ℝ),
      ValidComplexBall a x → ValidRealBall b y →
      ValidComplexBall (ballMulCR M a b) (x * (y : ℂ))) ∧
    (∀ (a : RealBall) (b : ComplexBall) (x : ℝ) (y : ℂ),
      ValidRealBall a x → ValidComplexBall b y →
      ValidComplexBall (ballMulRC M a b) ((x : ℂ) * y)) ∧
    (∀ (a b : ComplexBall) (x y : ℂ), ValidComplexBall a x → ValidComplexBall b y →
      ValidComplexBall (ballMulCC M a b) (x * y))

def RND_14 : Prop :=
  (∀ (a : RealBall) (x : ℝ), ValidRealBall a x →
    ValidRealBall (ballNegReal a) (-x) ∧
    ValidRealBall (ballConjReal a) x ∧
    ValidComplexBall (ballTimesIReal a) (Complex.I * (x : ℂ)) ∧
    ValidRealBall (ballReReal a) x ∧
    ValidComplexBall (ballToComplexReal a) (x : ℂ)) ∧
  (∀ (a : ComplexBall) (x : ℂ), ValidComplexBall a x →
    ValidComplexBall (ballNegComplex a) (-x) ∧
    ValidComplexBall (ballConjComplex a) (starRingEnd ℂ x) ∧
    ValidComplexBall (ballTimesIComplex a) (Complex.I * x) ∧
    ValidRealBall (ballReComplex a) x.re ∧
    ValidRealBall (ballImComplex a) x.im ∧
    ValidComplexBall (ballToComplexComplex a) x) ∧
  (∀ (hv : ℝ) (hhv : IsFloat64 hv),
    ValidRealBall ⟨.finite hv hhv, float64Zero, float64Zero⟩ hv) ∧
  (∀ (hv₁ : ℝ) (hhv₁ : IsFloat64 hv₁) (hv₂ : ℝ) (hhv₂ : IsFloat64 hv₂),
    ValidComplexBall ⟨.finite hv₁ hhv₁, float64Zero, .finite hv₂ hhv₂, float64Zero, float64Zero⟩
      ⟨hv₁, hv₂⟩) ∧
  (∀ (hi : Float64Val) (lo rad : Option Float64Val) (x : ℝ),
    ValidRealBall ⟨hi, lo.getD float64Zero, rad.getD float64Zero⟩ x →
    ValidRealBall (loadRBall hi lo rad) x) ∧
  (∀ (a : RealBall) (x : ℝ), ValidRealBall a x →
    ValidRealBall (loadRBall a.hi (some a.lo) (some a.rad)) x) ∧
  (∀ (hi ihi : Float64Val) (lo : Option (Float64Val × Float64Val))
    (rad : Option Float64Val) (x : ℂ),
    ValidComplexBall
      ⟨hi, (lo.map Prod.fst).getD float64Zero, ihi, (lo.map Prod.snd).getD float64Zero,
       rad.getD float64Zero⟩ x →
    ValidComplexBall (loadCBall hi ihi lo rad) x) ∧
  (∀ (a : ComplexBall) (x : ℂ), ValidComplexBall a x →
    ValidComplexBall (loadCBall a.hi a.ihi (some (a.lo, a.ilo)) (some a.rad)) x) ∧
  (∀ (cplx : Bool) (hi ihi : Float64Val) (lo : Option (Float64Val × Float64Val))
    (rad : Option Float64Val) (x : ℂ),
    (if cplx then ValidComplexBall (loadCBall hi ihi lo rad) x
     else ValidRealBall (loadRBall hi (lo.map Prod.fst) rad) x.re ∧ x.im = 0) →
    ValidComplexBall (loadAsComplex cplx hi ihi lo rad) x) ∧
  (∀ (ι ι' : Type) (σ : ι' → ι) (arr : ι → RealBall) (xs : ι → ℝ),
    (∀ i, ValidRealBall (arr i) (xs i)) → ∀ j, ValidRealBall (arr (σ j)) (xs (σ j))) ∧
  (∀ (ι ι' : Type) (σ : ι' → ι) (arr : ι → ComplexBall) (xs : ι → ℂ),
    (∀ i, ValidComplexBall (arr i) (xs i)) → ∀ j, ValidComplexBall (arr (σ j)) (xs (σ j)))

def RND_15 : Prop :=
  ∀ (M : ArithModel) (keepLow : Bool) (f : Float64Val),
    IsPow2Float64 f →
    (∀ (a : RealBall) (x : ℝ), ValidRealBall a x →
      ValidRealBall (ballScale2Real M keepLow a f) (f.val * x)) ∧
    (∀ (a : ComplexBall) (x : ℂ), ValidComplexBall a x →
      ValidComplexBall (ballScale2Complex M keepLow a f) ((f.val : ℂ) * x))

def RND_16 : Prop :=
  ∀ (M : ArithModel) (a : RealBall) (x : ℝ),
    ValidRealBall a x →
    (ballInv M a).rad.IsFin →
    x ≠ 0 ∧ ValidRealBall (ballInv M a) (1 / x)

def RND_17 : Prop :=
  ∀ (M : ArithModel) (row1 col1 row2 col2 : RealBall),
    (∀ v hv, row1.hi = .finite v hv → 0 ≤ v) →
    (∀ v hv, col1.hi = .finite v hv → 0 ≤ v) →
    (∀ v hv, row2.hi = .finite v hv → 0 ≤ v) →
    (∀ v hv, col2.hi = .finite v hv → 0 ≤ v) →
    (∀ (a : RealBall) (X : ℝ),
      (∀ r hr, a.rad = .finite r hr → 0 ≤ r) →
      (∀ h hh, a.hi = .finite h hh →
        ∃ l hl, a.lo = .finite l hl ∧
          (|l| ≤ u * |h| ∨ ∀ r hr, a.rad = .finite r hr → SizeCond h l r)) →
      (∀ h hh l hl r hr r1 hr1 c1 hc1 r2 hr2 c2 hc2,
        a.hi = .finite h hh → a.lo = .finite l hl → a.rad = .finite r hr →
        row1.hi = .finite r1 hr1 → col1.hi = .finite c1 hc1 →
        row2.hi = .finite r2 hr2 → col2.hi = .finite c2 hc2 →
        |X - (h + l)| ≤ r1 * c1 + r2 * c2 + (2 : ℝ) ^ (-105 : ℤ) * |h| + r) →
      ValidRealBall (ballWidenReal M a row1 col1 row2 col2) X) ∧
    (∀ (a : ComplexBall) (X : ℂ),
      (∀ r hr, a.rad = .finite r hr → 0 ≤ r) →
      (∀ h₁ hh₁, a.hi = .finite h₁ hh₁ →
        ∃ l₁ hl₁, a.lo = .finite l₁ hl₁ ∧
          (|l₁| ≤ u * |h₁| ∨ ∀ r hr, a.rad = .finite r hr → SizeCond h₁ l₁ r)) →
      (∀ h₂ hh₂, a.ihi = .finite h₂ hh₂ →
        ∃ l₂ hl₂, a.ilo = .finite l₂ hl₂ ∧
          (|l₂| ≤ u * |h₂| ∨ ∀ r hr, a.rad = .finite r hr → SizeCond h₂ l₂ r)) →
      (∀ h₁ hh₁ l₁ hl₁ h₂ hh₂ l₂ hl₂ r hr r1 hr1 c1 hc1 r2 hr2 c2 hc2,
        a.hi = .finite h₁ hh₁ → a.lo = .finite l₁ hl₁ →
        a.ihi = .finite h₂ hh₂ → a.ilo = .finite l₂ hl₂ →
        a.rad = .finite r hr →
        row1.hi = .finite r1 hr1 → col1.hi = .finite c1 hc1 →
        row2.hi = .finite r2 hr2 → col2.hi = .finite c2 hc2 →
        ‖X - (⟨h₁ + l₁, h₂ + l₂⟩ : ℂ)‖ ≤
          r1 * c1 + r2 * c2 + (2 : ℝ) ^ (-105 : ℤ) * complexMagExact h₁ h₂ + r) →
      ValidComplexBall (ballWidenComplex M a row1 col1 row2 col2) X)

def RND_18 : Prop :=
  ∀ (M : ArithModel),
    (∀ (r₁ r₂ f y : ℝ) (hr₁ : IsFloat64 r₁) (hr₂ : IsFloat64 r₂)
      (hf : IsFloat64 f) (hy : IsFloat64 y),
      0 ≤ r₁ → 0 ≤ r₂ → 1 + 4 * u ≤ f →
      M.mul_rn (M.add_rn (.finite r₁ hr₁) (.finite r₂ hr₂)) (.finite f hf) = .finite y hy →
      r₁ + r₂ ≤ y) ∧
    (∀ (r f y : ℝ) (hr : IsFloat64 r) (hf : IsFloat64 f) (hy : IsFloat64 y),
      0 ≤ r → 1 ≤ f →
      M.mul_rn (.finite r hr) (.finite f hf) = .finite y hy →
      r ≤ y)

def RND_19 : Prop :=
  ∀ (M : ArithModel),
    (∀ (x : ℚ) (hi : ℝ) (hhi : IsFloat64 hi),
      M.rn (x : ℝ) = hi →
      ∃ (lo : ℝ) (hlo : IsFloat64 lo) (rad : ℝ) (hrad : IsFloat64 rad),
        M.rn ((x : ℝ) - hi) = lo ∧
        (let err : ℝ := |(x : ℝ) - hi - lo|
         let rad0 := roundRNVal M.rn M.rn_mem err
         ∃ rad0v hrad0v, rad0 = .finite rad0v hrad0v ∧
           ((rad0v < err ∧ IsNextAfterUp rad0 (.finite rad hrad)) ∨
            (err ≤ rad0v ∧ rad = rad0v))) ∧
        ValidRealBall ⟨.finite hi hhi, .finite lo hlo, .finite rad hrad⟩ (x : ℝ) ∧
        |lo| ≤ u * |hi|) ∧
    (∀ (x₁ x₂ : ℚ) (hi₁ : ℝ) (hhi₁ : IsFloat64 hi₁) (lo₁ : ℝ) (hlo₁ : IsFloat64 lo₁)
      (rad₁ : ℝ) (hrad₁ : IsFloat64 rad₁)
      (hi₂ : ℝ) (hhi₂ : IsFloat64 hi₂) (lo₂ : ℝ) (hlo₂ : IsFloat64 lo₂)
      (rad₂ : ℝ) (hrad₂ : IsFloat64 rad₂),
      M.rn (x₁ : ℝ) = hi₁ → M.rn ((x₁ : ℝ) - hi₁) = lo₁ →
      (let err₁ : ℝ := |(x₁ : ℝ) - hi₁ - lo₁|
       let rad0₁ := roundRNVal M.rn M.rn_mem err₁
       ∃ v h, rad0₁ = .finite v h ∧
         ((v < err₁ ∧ IsNextAfterUp rad0₁ (.finite rad₁ hrad₁)) ∨
          (err₁ ≤ v ∧ rad₁ = v))) →
      M.rn (x₂ : ℝ) = hi₂ → M.rn ((x₂ : ℝ) - hi₂) = lo₂ →
      (let err₂ : ℝ := |(x₂ : ℝ) - hi₂ - lo₂|
       let rad0₂ := roundRNVal M.rn M.rn_mem err₂
       ∃ v h, rad0₂ = .finite v h ∧
         ((v < err₂ ∧ IsNextAfterUp rad0₂ (.finite rad₂ hrad₂)) ∨
          (err₂ ≤ v ∧ rad₂ = v))) →
      ∃ (s : ℝ) (hs : IsFloat64 s) (R : ℝ) (hR : IsFloat64 R),
        M.add_rn (.finite rad₁ hrad₁) (.finite rad₂ hrad₂) = .finite s hs ∧
        IsNextAfterUp (.finite s hs) (.finite R hR) ∧
        ValidComplexBall
          ⟨.finite hi₁ hhi₁, .finite lo₁ hlo₁, .finite hi₂ hhi₂, .finite lo₂ hlo₂,
           .finite R hR⟩ ⟨(x₁ : ℝ), (x₂ : ℝ)⟩ ∧
        |lo₁| ≤ u * |hi₁| ∧ |lo₂| ≤ u * |hi₂| ∧
        (s = 0 →
          ValidComplexBall
            ⟨.finite hi₁ hhi₁, .finite lo₁ hlo₁, .finite hi₂ hhi₂, .finite lo₂ hlo₂,
             float64Zero⟩ ⟨(x₁ : ℝ), (x₂ : ℝ)⟩))

end NSOrbit
