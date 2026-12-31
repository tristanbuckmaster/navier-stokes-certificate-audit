import NSOrbit.Statements.RoundingProducts

open scoped BigOperators Classical

namespace NSOrbit

def RND_29_V2 : Prop :=
  ∀ (M : ArithModel) (cplx : Bool) (K : ℕ)
    (a b : Fin K → ComplexBall) (x y : Fin K → ℂ)
    (h l ihi ilo row1 col1 row2 col2 ra rb sqrt2Up : Float64Val)
    (sq2 : ℝ) (hsq2 : IsFloat64 sq2),
    sqrt2Up = .finite sq2 hsq2 → Real.sqrt 2 ≤ sq2 →
    (∀ k, ValidComplexBall (a k) (x k)) →
    (∀ k, ValidComplexBall (b k) (y k)) →
    (∀ v hv, row1 = .finite v hv → 0 ≤ v) →
    (∀ v hv, col1 = .finite v hv → 0 ≤ v) →
    (∀ v hv, row2 = .finite v hv → 0 ≤ v) →
    (∀ v hv, col2 = .finite v hv → 0 ≤ v) →
    (∀ v hv, ra = .finite v hv → 0 ≤ v ∧ (∀ k, (a k).rad.IsFin)) →
    (∀ v hv, rb = .finite v hv → 0 ≤ v ∧ (∀ k, (b k).rad.IsFin)) →
    PartNormU h l → (cplx = true → PartNormU ihi ilo) →
    (∀ h' hh' l' hl' ih' hih' il' hil' r1 hr1 c1 hc1 r2 hr2 c2 hc2,
      h = .finite h' hh' → l = .finite l' hl' →
      (if cplx then ihi = .finite ih' hih' ∧ ilo = .finite il' hil' else ih' = 0 ∧ il' = 0) →
      row1 = .finite r1 hr1 → col1 = .finite c1 hc1 →
      row2 = .finite r2 hr2 → col2 = .finite c2 hc2 →
      (∀ k, (a k).hi.IsFin ∧ (a k).lo.IsFin ∧ (a k).ihi.IsFin ∧ (a k).ilo.IsFin ∧
        (b k).hi.IsFin ∧ (b k).lo.IsFin ∧ (b k).ihi.IsFin ∧ (b k).ilo.IsFin) ∧
      let ah : Fin K → ℂ := fun k => ⟨(a k).hi.val + (a k).lo.val, (a k).ihi.val + (a k).ilo.val⟩
      let bh : Fin K → ℂ := fun k => ⟨(b k).hi.val + (b k).lo.val, (b k).ihi.val + (b k).ilo.val⟩
      let ma : ℝ := if cplx then complexMagExact h' ih' else |h'|
      (∀ rav hrav, ra = .finite rav hrav → Real.sqrt (∑ k, ‖x k - ah k‖ ^ 2) ≤ rav) ∧
      (∀ rbv hrbv, rb = .finite rbv hrbv → Real.sqrt (∑ k, ‖y k - bh k‖ ^ 2) ≤ rbv) ∧
      Real.sqrt (∑ k, ‖bh k‖ ^ 2) ≤ c1 ∧
      Real.sqrt (∑ k, ‖ah k‖ ^ 2) ≤ r2 ∧
      (if cplx then ‖(⟨h' + l', ih' + il'⟩ : ℂ) - ∑ k, ah k * bh k‖
       else |(h' + l') - ∑ k, ((ah k).re * (bh k).re + (ah k).im * (bh k).im)|) ≤
        r1 * c1 + r2 * c2 + (2 : ℝ) ^ (-105 : ℤ) * ma) →
    let out := ballProductEntry M cplx h l ihi ilo row1 col1 row2 col2 ra rb sqrt2Up
    let Z : ℂ := ∑ k, x k * y k
    let Zre : ℝ := ∑ k, ((x k).re * (y k).re + (x k).im * (y k).im)
    (if cplx then ValidComplexBall out Z ∧ PartNormU out.hi out.lo ∧ PartNormU out.ihi out.ilo
     else ValidRealBall ⟨out.hi, out.lo, out.rad⟩ Zre ∧ PartNormU out.hi out.lo)

end NSOrbit
