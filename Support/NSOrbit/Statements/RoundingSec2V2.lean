import NSOrbit.Statements.RoundingProducts

open scoped BigOperators Classical

namespace NSOrbit

def RND_22_V2 : Prop :=
  ∀ (M : ArithModel) (ca cb conjA : Bool) (K : ℕ) (hK : K ≤ 2047)
    (a b : Fin K → ComplexBall) (x y : Fin K → ℂ),
    (∀ k, if ca then ValidComplexBall (a k) (x k)
          else ValidRealBall ⟨(a k).hi, (a k).lo, (a k).rad⟩ (x k).re ∧ (x k).im = 0 ∧
            (a k).ihi = float64Zero ∧ (a k).ilo = float64Zero) →
    (∀ k, if cb then ValidComplexBall (b k) (y k)
          else ValidRealBall ⟨(b k).hi, (b k).lo, (b k).rad⟩ (y k).re ∧ (y k).im = 0 ∧
            (b k).ihi = float64Zero ∧ (b k).ilo = float64Zero) →
    let out := directEntry M ca cb conjA K hK a b
    let Z : ℂ := ∑ k, maybeConjC ca conjA (x k) * y k
    out.rad.IsFin →
    (if ca || cb then ValidComplexBall out Z ∧ PartNormU out.hi out.lo ∧ PartNormU out.ihi out.ilo
     else ValidRealBall ⟨out.hi, out.lo, out.rad⟩ Z.re ∧ PartNormU out.hi out.lo)

def RND_23_V2 : Prop :=
  ∀ (M : ArithModel) (cx : Bool) (n : ℕ) (hn : n ≤ 4095)
    (T : Fin n → ℝ) (th tl : Fin n → Float64Val)
    (c : Fin n → ComplexBall) (xc : Fin n → ℂ)
    (kap : ℝ) (hkap : IsFloat64 kap) (eta0 : ℝ) (cEta : Float64Val),
    0 ≤ kap → kap < (2 : ℝ) ^ (-60 : ℤ) → 0 ≤ eta0 →
    (∀ k, ∃ thv hth tlv htl,
      th k = .finite thv hth ∧ tl k = .finite tlv htl ∧
      |tlv| ≤ u * |thv| ∧ |T k - thv - tlv| ≤ kap * |thv| + eta0) →
    (∀ ev hev, cEta = .finite ev hev → (1 + 2 * u) * eta0 ≤ ev) →
    (∀ k, if cx then ValidComplexBall (c k) (xc k)
          else ValidRealBall ⟨(c k).hi, (c k).lo, (c k).rad⟩ (xc k).re ∧ (xc k).im = 0 ∧
            (c k).ihi = float64Zero ∧ (c k).ilo = float64Zero) →
    let out := bandEntry M cx n hn th tl c (.finite kap hkap) cEta
    let Z : ℂ := ∑ k, (T k : ℂ) * xc k
    out.rad.IsFin →
    (if cx then ValidComplexBall out Z ∧ PartNormU out.hi out.lo ∧ PartNormU out.ihi out.ilo
     else ValidRealBall ⟨out.hi, out.lo, out.rad⟩ Z.re ∧ PartNormU out.hi out.lo)

end NSOrbit
