import Audit.models.cell_models
import Audit.holds.enclosures
import Audit.Common.Library
import Audit.Common.BallMatrix

/-!
# `holds/enclosures.py`: `raised_moduli`, one step of `Mesh.__init__`, one step of `HoldErrors.__init__`

Page: `enclosures.md`. Helper file of `enclosures.lean`. First the definitions and the statements, then the proofs.

Lines 93-95 of `Mesh.__init__` are the lines of `StatePolynomials.__init__` in `models/cell_models.py`, so their
definitions `half_t_of` and `half_diff` are taken from there.
-/

open NSOrbit NSOrbit.KitFloat Common Assume

namespace holds.enclosures

open models.cell_models (half_diff half_t_of unb_of_grid unb_one_sub grid_of_half)

/-! ## Definitions -/

open Classical in
/-- `clamp(min=floor)` of PyTorch: "not a number" stays at its place (L6). -/
noncomputable def clamp_floor (x floor : Float64Val) : Float64Val := if Float64Val.lt x floor then floor else x

/-- `abs()` of PyTorch: of a real number exact; of a complex number CUDA's `hypot` (L1: relative error `5u + 4u^2`
for results in the normal range, absolute error `3 * 2^-1074` below it). -/
def torch_modulus : {k : Kind} → NumOf k → Prog Float64Val
  | .real, x => pure (Float64Val.abs x)
  | .complex, z => Prog.any fun s => NonNegOrInf s ∧ (s.IsFin → ComplexF.IsFin z) ∧
      (ComplexF.IsFin z → ‖ComplexF.val z‖ ≤ omegaMax / 2 → s.IsFin) ∧
      (s.IsFin → (2 : ℝ) ^ (-1022 : ℤ) ≤ ‖ComplexF.val z‖ →
        |s.val - ‖ComplexF.val z‖| ≤ (5 * u + 4 * u ^ 2) * ‖ComplexF.val z‖) ∧
      (s.IsFin → ‖ComplexF.val z‖ < (2 : ℝ) ^ (-1022 : ℤ) → |s.val - ‖ComplexF.val z‖| ≤ 3 * etaMin)

open Classical in
/-- `raised_moduli`, lines 42-49, one entry for each index. An entry is "not 0" if a part is not 0; "not a number"
is not 0. -/
noncomputable def raised_moduli {k : Kind} {ι : Type} (v : ι → NumOf k) (floor : Float64Val) :
    Prog (ι → Float64Val) :=
  Prog.each fun i => do
    let s ← torch_modulus (v i)
    pure (if (v i).IsFin ∧ (v i).val = 0 then float64Zero else clamp_floor s floor)

/-- The fields of the object `Mesh`. -/
structure Mesh where
  nt : ℕ
  nx : ℕ
  L0 : Float64Val
  r_c : Float64Val
  beta : Float64Val
  t_knots : Fin (nt + 1) → Float64Val
  x_knots : Fin (nx + 1) → Float64Val
  s_knots : Fin (nt + 1) → Float64Val
  half_t : Fin nt → Float64Val
  half_x : Fin nx → Float64Val
  r_knots : Fin (nt + 1) → Float64Val

open Classical in
/-- `Mesh.__init__`, lines 88-98. -/
noncomputable def Mesh.__init__ (M : ArithModel) (L0 r_c beta : Float64Val) {nt nx : ℕ}
    (t : Fin (nt + 1) → Float64Val) (x : Fin (nx + 1) → Float64Val) : Mesh :=
  let s := fun i => M.sub_rn float64One (t i)
  ⟨nt, nx, L0, r_c, beta, t, x, s, half_t_of M t, fun j => half_diff M (x j.succ) (x j.castSucc),
    fun i => M.div_rn (M.mul_rn L0 (t i)) (if Float64Val.lt float64Zero (s i) then s i else lit M (1 / 10 ^ 300))⟩

/-- What the three lines of the step of `HoldErrors.__init__` make. -/
structure InitStep (d K : ℕ) where
  legendre_norms : Fin (d + 1) → Float64Val
  lebesgue : Float64Val
  mode_weights : Fin K → Float64Val

/-- `mult(a)` of the page: 1 for the mode `(0, 0)`, else 2. -/
def mult (a : ℤ × ℤ) : ℕ := if a = (0, 0) then 1 else 2

/-- `HoldErrors.__init__`, the step of lines 274, 275 and 278. `math.pi` is the double nearest to `pi`;
`math.pi ** 2` and `math.log` are functions of the C library (L10: a few ulp, `8 u` here); `np.sqrt` is the rounded
root. -/
noncomputable def HoldErrors.__init__ (M : ArithModel) (d N : ℕ) {K : ℕ} (mode : Fin K → ℤ × ℤ) :
    Prog (InitStep d K) := do
  let p2 ← Lib.rel True (8 * u) ((lit M Real.pi).val ^ 2)
  let lg ← Lib.rel True (8 * u) (Real.log ((N : ℝ) + 1))
  pure ⟨fun i => M.sqrt_rn (lit M (2 * (i.val : ℝ) + 1)),
    M.add_rn (lit M 4) (M.mul_rn (M.div_rn (lit M 4) p2) lg),
    fun a => M.mul_rn (M.mul_rn (M.mul_rn (lit M 4) (lit M Real.pi)) (lit M (mult (mode a) : ℝ)))
      (M.add_rn float64One (lit M (1 / 10 ^ 15)))⟩

/-! ## Statements -/

/-- `raised_moduli`, the conclusions of the page. `5u + 4u^2` where the page writes `5u`. -/
def raised_moduli.Contract : Prop :=
  ∀ (k : Kind) (ι : Type) (v : ι → NumOf k) (floor : Float64Val), floor.IsFin → (2 : ℝ) ^ (-1022 : ℤ) ≤ floor.val →
    ∀ b ∈ raised_moduli v floor, ∀ i,
      NonNegOrInf (b i) ∧
      (b i = float64Zero ↔ (v i).IsFin ∧ (v i).val = 0) ∧
      ((b i).IsFin → (v i).IsFin ∧ ((v i).val ≠ 0 → floor.val ≤ (b i).val ∧
        (1 - (5 * u + 4 * u ^ 2)) * ‖(v i).val‖ ≤ (b i).val ∧
        (floor.val ≤ ‖(v i).val‖ → (b i).val ≤ (1 + (5 * u + 4 * u ^ 2)) * ‖(v i).val‖)))

/-- For real entries: "not a number" gives "not a number", an infinite entry gives `+infinity`. -/
def raised_moduli.RealContract : Prop :=
  ∀ (ι : Type) (v : ι → Float64Val) (floor : Float64Val), ∀ b ∈ raised_moduli (k := .real) v floor, ∀ i,
    (v i = .nan → b i = .nan) ∧ (v i = .posInf ∨ v i = .negInf → b i = .posInf)

/-- The assumptions on the arguments of `Mesh.__init__`. `t_wide`, `x_wide`: the page says that halving is exact; it
is not for an odd multiple of the smallest double (knots `0, 2^-1074, 1` give a half width 0). The widths of the data
are at least `10^-12`. -/
structure MeshArgs (L0 : Float64Val) {nt nx : ℕ} (t : Fin (nt + 1) → Float64Val)
    (x : Fin (nx + 1) → Float64Val) : Prop where
  L0_fin : L0.IsFin
  L0_pos : 0 < L0.val
  L0_le : L0.val ≤ 10 ^ 8
  t_fin : ∀ i, (t i).IsFin
  t_first : (t 0).val = 0
  t_last : (t (Fin.last nt)).val = 1
  t_wide : ∀ i : Fin nt, (2 : ℝ) ^ (-1021 : ℤ) ≤ (t i.succ).val - (t i.castSucc).val
  x_fin : ∀ j, (x j).IsFin
  x_first : (x 0).val = 0
  x_last : (x (Fin.last nx)).val = 1
  x_wide : ∀ j : Fin nx, (2 : ℝ) ^ (-1021 : ℤ) ≤ (x j.succ).val - (x j.castSucc).val
  products : ∀ i, (t i).val = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ L0.val * (t i).val

def Mesh.__init__.Contract : Prop :=
  ∀ (M : ArithModel) (L0 r_c beta : Float64Val) (nt nx : ℕ) (t : Fin (nt + 1) → Float64Val)
    (x : Fin (nx + 1) → Float64Val), MeshArgs L0 t x →
    let G := Mesh.__init__ M L0 r_c beta t x
    (∀ i : Fin (nt + 1), (G.s_knots i).IsFin ∧ (G.s_knots i).val = M.rn (1 - (t i).val) ∧
      |(G.s_knots i).val - (1 - (t i).val)| ≤ u * (1 - (t i).val) ∧
      (1 / 2 ≤ (t i).val → (G.s_knots i).val = 1 - (t i).val)) ∧
    (G.s_knots (Fin.last nt)).val = 0 ∧
    (∀ i : Fin nt, (G.half_t i).IsFin ∧ 0 < (G.half_t i).val ∧
      |(G.half_t i).val - ((t i.succ).val - (t i.castSucc).val) / 2|
        ≤ u * (((t i.succ).val - (t i.castSucc).val) / 2) ∧
      (1 / 2 ≤ (t i.castSucc).val → (G.half_t i).val = ((t i.succ).val - (t i.castSucc).val) / 2)) ∧
    (∀ j : Fin nx, (G.half_x j).IsFin ∧ 0 < (G.half_x j).val ∧
      |(G.half_x j).val - ((x j.succ).val - (x j.castSucc).val) / 2|
        ≤ u * (((x j.succ).val - (x j.castSucc).val) / 2)) ∧
    (∀ i : Fin (nt + 1), (t i).val < 1 → (G.r_knots i).IsFin ∧
      |(G.r_knots i).val - L0.val * (t i).val / (1 - (t i).val)|
        ≤ 301 / 100 * u * (L0.val * (t i).val / (1 - (t i).val))) ∧
    (G.r_knots (Fin.last nt)).IsFin ∧ 10 ^ 299 * L0.val ≤ (G.r_knots (Fin.last nt)).val ∧
    Monotone (fun i => (G.r_knots i).val)

def HoldErrors.__init__.Contract : Prop :=
  ∀ (M : ArithModel) (d K : ℕ) (mode : Fin K → ℤ × ℤ), d ≤ 12 →
    ∀ out ∈ HoldErrors.__init__ M d 18 mode,
      (∀ i : Fin (d + 1), (out.legendre_norms i).IsFin ∧
        |(out.legendre_norms i).val - Real.sqrt (2 * (i.val : ℝ) + 1)| ≤ u * Real.sqrt (2 * (i.val : ℝ) + 1)) ∧
      (out.lebesgue.IsFin ∧ 519 / 100 ≤ out.lebesgue.val ∧ out.lebesgue.val ≤ 52 / 10) ∧
      (∀ a, (out.mode_weights a).IsFin ∧ 4 * Real.pi * mult (mode a) ≤ (out.mode_weights a).val ∧
        (out.mode_weights a).val ≤ 4 * Real.pi * mult (mode a) * (1 + 2 / 10 ^ 15))

/-! ## There is a result -/

theorem torch_modulus_exists {k : Kind} (z : NumOf k) : ∃ s, s ∈ torch_modulus z := by
  cases k with
  | real => exact Prog.exists_pure _
  | complex =>
    change ComplexF at z
    obtain ⟨M⟩ := arith_exists
    by_cases h : ComplexF.IsFin z ∧ ‖ComplexF.val z‖ ≤ omegaMax / 2
    · have om : (0 : ℝ) ≤ omegaMax := omegaMax_nonneg
      have n0 := norm_nonneg (ComplexF.val z)
      obtain ⟨f, v⟩ := lit_val M (x := ‖ComplexF.val z‖) (by rw [abs_of_nonneg n0]; linarith [h.2])
      have small : ‖ComplexF.val z‖ < (2 : ℝ) ^ (-1022 : ℤ) →
          |M.rn ‖ComplexF.val z‖ - ‖ComplexF.val z‖| ≤ 3 * etaMin := by
        intro w
        have e := abs_rn_sub_le_of_nonneg M n0
        have h1 : u * (2 : ℝ) ^ (-1022 : ℤ) ≤ etaMin := by
          unfold u etaMin
          rw [← zpow_add₀ two_ne_zero]
          exact zpow_le_zpow_right₀ one_le_two (by norm_num)
        have h2 := mul_le_mul_of_nonneg_left w.le u_nonneg
        linarith [etaMin_pos]
      refine ⟨lit M ‖ComplexF.val z‖, models.cell_models.nonNegOrInf_round M n0, fun _ => h.1, fun _ _ => f,
        fun _ big => ?_, fun _ w => by rw [v]; exact small w⟩
      rw [v]
      have r := rn_rel_err_of_ge M (x := ‖ComplexF.val z‖) (by rwa [abs_of_nonneg n0])
      rw [abs_of_nonneg n0] at r
      refine r.trans (mul_le_mul_of_nonneg_right ?_ n0)
      have := sq_nonneg u
      linarith [u_pos]
    · exact ⟨.posInf, ⟨by simp, fun a => a.elim⟩, fun a => a.elim, fun a b => absurd ⟨a, b⟩ h, fun a => a.elim,
        fun a => a.elim⟩

theorem raised_moduli.exists_result {k : Kind} {ι : Type} (v : ι → NumOf k) (floor : Float64Val) :
    ∃ b, b ∈ raised_moduli v floor :=
  Prog.exists_each fun _ => Prog.exists_bind (torch_modulus_exists _) fun _ _ => Prog.exists_pure _

theorem HoldErrors.__init__.exists_result (M : ArithModel) (d N : ℕ) {K : ℕ} (mode : Fin K → ℤ × ℤ) :
    ∃ out, out ∈ HoldErrors.__init__ M d N mode := by
  have h : u ≤ 8 * u := by linarith [u_nonneg]
  exact Prog.exists_bind (Lib.exists_rel h) fun _ _ => Prog.exists_bind (Lib.exists_rel h) fun _ _ =>
    Prog.exists_pure _

end holds.enclosures
