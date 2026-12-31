import Audit.Common.Assumptions
import Audit.holds.enclosures
import Mathlib.Analysis.Complex.Basic

/-!
# `holds/enclosures.py`, `HoldErrors.form` as `_majorants` needs it

Definitions only. `_majorants` (lines 512-525) calls `form` in the version for bounds. A proof about `_majorants`
takes one `Upper M` as a hypothesis and uses nothing else of `form`. The real `form` gives one
(`EnclosuresFormUpperProof.lean`).

`FU mean B Je` is the formula of `form` with moduli and plus signs, in exact arithmetic: `B` are the arguments and
`Je` the jets, all real. It grows with `B` and `Je`, and it is linear in `Je`.
-/

open NSOrbit NSOrbit.KitFloat Common Assume

namespace holds.enclosures.HoldErrors.form

/-- One entry of the result: `.inl i` is `U[i]`, `.inr (i, j)` is `D[i][j]`. -/
abbrev Entry := Fin 3 ⊕ Fin 3 × Fin 3

/-- The arguments of one call, for one mode at one place. `sg` is `s ** gamma`, `w` is `|w_phase|`, `k` is
`|k_theta|`. -/
structure Args (α : Type) where
  t : α
  s : α
  x : α
  Q : α
  ri : α
  chi : α
  ch1 : α
  sg : α
  w : α
  k : α
  beta : α
  gamma : α

/-- `jets_at[a, b][f]` for one mode at one place (and one hold). -/
abbrev Jets (α : Type) := Fin 3 → Fin 3 → Fin 2 → α

/-- The complex arguments of the true field at one place. `w` is `ω_a` and `k` is `k_a`, with their signs. -/
structure ExactArgs where
  t : ℂ
  s : ℂ
  x : ℂ
  Q : ℂ
  ri : ℂ
  chi : ℂ
  ch1 : ℂ
  sg : ℂ
  w : ℝ
  k : ℝ
  beta : ℝ
  gamma : ℝ

/-- All reference values are `≥ 0`. -/
structure Args.Nonneg (B : Args ℝ) : Prop where
  t : 0 ≤ B.t
  s : 0 ≤ B.s
  x : 0 ≤ B.x
  Q : 0 ≤ B.Q
  ri : 0 ≤ B.ri
  chi : 0 ≤ B.chi
  ch1 : 0 ≤ B.ch1
  sg : 0 ≤ B.sg
  w : 0 ≤ B.w
  k : 0 ≤ B.k
  beta : 0 ≤ B.beta
  gamma : 0 ≤ B.gamma

/-- `B ≤ B'`, with the same `k` (the formula divides by `k`). -/
structure Args.Le (B B' : Args ℝ) : Prop where
  t : B.t ≤ B'.t
  s : B.s ≤ B'.s
  x : B.x ≤ B'.x
  Q : B.Q ≤ B'.Q
  ri : B.ri ≤ B'.ri
  chi : B.chi ≤ B'.chi
  ch1 : B.ch1 ≤ B'.ch1
  sg : B.sg ≤ B'.sg
  w : B.w ≤ B'.w
  k : B.k = B'.k
  beta : B.beta ≤ B'.beta
  gamma : B.gamma ≤ B'.gamma

/-- The complex arguments are not above `B` in modulus. -/
structure Args.Dominates (B : Args ℝ) (z : ExactArgs) : Prop where
  t : ‖z.t‖ ≤ B.t
  s : ‖z.s‖ ≤ B.s
  x : ‖z.x‖ ≤ B.x
  Q : ‖z.Q‖ ≤ B.Q
  ri : ‖z.ri‖ ≤ B.ri
  chi : ‖z.chi‖ ≤ B.chi
  ch1 : ‖z.ch1‖ ≤ B.ch1
  sg : ‖z.sg‖ ≤ B.sg
  w : |z.w| = B.w
  k : |z.k| = B.k
  beta : z.beta = B.beta
  gamma : z.gamma = B.gamma

/-- The computed arguments are never `-∞` and never below 0. -/
structure Args.NonNegOrInf (a : Args Float64Val) : Prop where
  t : KitFloat.NonNegOrInf a.t
  s : KitFloat.NonNegOrInf a.s
  x : KitFloat.NonNegOrInf a.x
  Q : KitFloat.NonNegOrInf a.Q
  ri : KitFloat.NonNegOrInf a.ri
  chi : KitFloat.NonNegOrInf a.chi
  ch1 : KitFloat.NonNegOrInf a.ch1
  sg : KitFloat.NonNegOrInf a.sg
  w : KitFloat.NonNegOrInf a.w
  k : KitFloat.NonNegOrInf a.k
  beta : KitFloat.NonNegOrInf a.beta
  gamma : KitFloat.NonNegOrInf a.gamma

/-- What the caller shows: each finite computed argument is at least its reference value. `s ** gamma` may lose
`5u` (the error of the library). `k` is exact and in `[1, 4000]` where it is used (`mean = false`). -/
structure Args.Supplies (mean : Bool) (a : Args Float64Val) (B : Args ℝ) : Prop where
  t : a.t.IsFin → B.t ≤ a.t.val
  s : a.s.IsFin → B.s ≤ a.s.val
  x : a.x.IsFin → B.x ≤ a.x.val
  Q : a.Q.IsFin → B.Q ≤ a.Q.val
  ri : a.ri.IsFin → B.ri ≤ a.ri.val
  chi : a.chi.IsFin → B.chi ≤ a.chi.val
  ch1 : a.ch1.IsFin → B.ch1 ≤ a.ch1.val
  sg : a.sg.IsFin → (1 - 5 * u) * B.sg ≤ a.sg.val
  w : a.w.IsFin → B.w ≤ a.w.val
  k : mean = false → a.k.IsFin ∧ a.k.val = B.k ∧ 1 ≤ B.k ∧ B.k ≤ 4000
  beta : a.beta.IsFin → B.beta ≤ a.beta.val
  gamma : a.gamma.IsFin → B.gamma ≤ a.gamma.val

/-- `form` as `_majorants` needs it. `run` is the computed version for bounds, entry by entry. `quiet` says that
the range monitor saw no event inside it. `exact` is the true entry from the complex arguments and jets. -/
structure Upper (M : ArithModel) where
  run : Bool → Args Float64Val → Jets Float64Val → Entry → Float64Val
  quiet : Bool → Args Float64Val → Jets Float64Val → Entry → Prop
  FU : Bool → Args ℝ → Jets ℝ → Entry → ℝ
  exact : Bool → ExactArgs → Jets ℂ → Entry → ℂ
  /-- No entry is `-∞` or below 0. -/
  run_nonneg : ∀ mean a J, a.NonNegOrInf → (mean = false → a.k.IsFin ∧ 1 ≤ a.k.val) →
    (∀ i j f, KitFloat.NonNegOrInf (J i j f)) → ∀ o, KitFloat.NonNegOrInf (run mean a J o)
  FU_nonneg : ∀ mean (B : Args ℝ) (Je : Jets ℝ), B.Nonneg → (∀ i j f, 0 ≤ Je i j f) → ∀ o, 0 ≤ FU mean B Je o
  /-- `FU` grows with the arguments and with the jets. -/
  FU_mono : ∀ mean (B B' : Args ℝ) (Je Je' : Jets ℝ), B.Nonneg → B.Le B' → (∀ i j f, 0 ≤ Je i j f) →
    (∀ i j f, Je i j f ≤ Je' i j f) → ∀ o, FU mean B Je o ≤ FU mean B' Je' o
  /-- `FU` is homogeneous of degree 1 in the jets. -/
  FU_smul : ∀ mean (B : Args ℝ) (Je : Jets ℝ) (c : ℝ) o,
    FU mean B (fun i j f => c * Je i j f) o = c * FU mean B Je o
  /-- A finite computed entry is at least `(1 - 100u) ρ` times `FU`, if each finite computed jet is at least `ρ`
  times the reference jet. A jet that is not finite and not read by the entry does not matter. -/
  run_ge : ∀ mean a (J : Jets Float64Val) (B : Args ℝ) (Je : Jets ℝ) (ρ : ℝ), B.Nonneg → (∀ i j f, 0 ≤ Je i j f) →
    0 ≤ ρ → ρ ≤ 1 → a.NonNegOrInf → (∀ i j f, KitFloat.NonNegOrInf (J i j f)) → a.Supplies mean B →
    (∀ i j f, (J i j f).IsFin → ρ * Je i j f ≤ (J i j f).val) →
    ∀ o, quiet mean a J o → (run mean a J o).IsFin → (1 - 100 * u) * (ρ * FU mean B Je o) ≤ (run mean a J o).val
  /-- `FU` bounds the true entries, in `l^2` over the holds. -/
  field : ∀ mean (H : ℕ) (B : Args ℝ) (Je : Jets ℝ) (z : Fin H → ExactArgs) (Z : Fin H → Jets ℂ), B.Nonneg →
    (mean = false → 1 ≤ B.k) → (∀ h, B.Dominates (z h)) →
    (∀ i j f, Real.sqrt (∑ h, ‖Z h i j f‖ ^ 2) ≤ Je i j f) →
    ∀ o, Real.sqrt (∑ h, ‖exact mean (z h) (Z h) o‖ ^ 2) ≤ FU mean B Je o

end holds.enclosures.HoldErrors.form
