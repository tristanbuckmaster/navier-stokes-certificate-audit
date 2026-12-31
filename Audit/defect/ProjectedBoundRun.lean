import Audit.defect.ProjectedBound
import Audit.defect.ProjectedGram
import Audit.defect.ProjectedKappa
import Audit.Common.Library
import Audit.Common.Sum

/-!
# `projected_bound` of `defect/projected.py`: the rounded steps for one pair (cell, label)

Lines 852-870. NumPy is modelled by what is specified of it: a claim is made only for a finite result, and then all
arguments are finite (`'not a number' and infinity go through all sums`, page). Errors: an entry of a product of a
real matrix with a complex vector `100 u` (also with three real products, (C2)), of a complex one `1200 u` for at most
121 terms (also with three real products, (C1): page `1155 u`; NumPy forms four, `Assumptions.md`, section 5), of a real one `14 u` for at most 12 terms, each besides `10^-290`; a norm of at most 41261 entries
`500 u` besides `10^-158`; the modulus of a complex number `10 u`. The inverse factors, `size`, `defect` come from
`gram_factors`; the least-squares vector `y` is a proposal: any numbers.
-/

open NSOrbit NSOrbit.KitFloat Common
open NSOrbit.OutsideFactsV2 (SumTree)
open NSOrbit.OutsideFactsV3 (IsSumTreeResult)
open scoped ComplexConjugate

namespace defect.projected.Bound

/-! ### Library steps -/

abbrev CF := Float64Val × Float64Val

def CFin (z : CF) : Prop := z.1.IsFin ∧ z.2.IsFin

noncomputable def cv (z : CF) : ℂ := ⟨z.1.val, z.2.val⟩

/-- A row of a real matrix times a complex vector. -/
def npRow {ι : Type} [Fintype ι] (e a : ℝ) (A : ι → Float64Val) (x : ι → CF) : Prog CF := Prog.any fun z =>
  CFin z → (∀ j, (A j).IsFin ∧ CFin (x j)) ∧
    ‖cv z - ∑ j, ((A j).val : ℂ) * cv (x j)‖ ≤ e * ∑ j, |(A j).val| * ‖cv (x j)‖ + a

/-- A row of a complex matrix times a complex vector. -/
def npRowC {ι : Type} [Fintype ι] (e a : ℝ) (A x : ι → CF) : Prog CF := Prog.any fun z =>
  CFin z → (∀ j, CFin (A j) ∧ CFin (x j)) ∧
    ‖cv z - ∑ j, cv (A j) * cv (x j)‖ ≤ e * ∑ j, ‖cv (A j)‖ * ‖cv (x j)‖ + a

/-- A row of a real matrix times a real vector. -/
def npReal {ι : Type} [Fintype ι] (e a : ℝ) (A x : ι → Float64Val) : Prog Float64Val := Prog.any fun z =>
  z.IsFin → (∀ j, (A j).IsFin ∧ (x j).IsFin) ∧
    |z.val - ∑ j, (A j).val * (x j).val| ≤ e * ∑ j, |(A j).val| * |(x j).val| + a

def npNorm {ι : Type} [Fintype ι] (x : ι → CF) : Prog Float64Val := Prog.any fun f =>
  f.IsFin → (∀ j, CFin (x j)) ∧ 0 ≤ f.val ∧
    |f.val - n2 (fun j => cv (x j))| ≤ 500 * u * n2 (fun j => cv (x j)) + 1 / 10 ^ 158

/-- A square by `** 2`. -/
def npSq (x : Float64Val) : Prog Float64Val := Prog.any fun f =>
  f.IsFin → x.IsFin ∧ 0 ≤ f.val ∧ |f.val - x.val ^ 2| ≤ 2 * u * x.val ^ 2 + 1 / (10 ^ 150) ^ 2

/-- `np.minimum`: one of the arguments, or not a number. -/
def npMinimum (a b : Float64Val) : Prog Float64Val := Prog.any fun f => f = a ∨ f = b ∨ f = .nan

/-! ### Orders and indices -/

/-- The sizes of the three matrices; the same as `gramOrder` of `projected.lean`. -/
def gOrd (q : ℕ) : Fin 3 → ℕ := ![q + 1, q + 1, q]

def bOrder (q : ℕ) : Fin 3 → ℕ := ![q, q + 1, q + 1]

/-- The places of the coefficients of the three components. -/
abbrev Idx (q : ℕ) (i : Fin 3) : Type := Fin (gOrd q i) × Fin (bOrder q i)

abbrev Al (q : ℕ) : Type := Σ i : Fin 3, Idx q i

abbrev Jc (q : ℕ) : Type := Fin (q + 1) × Fin (q + 1)

lemma gOrd_le (q : ℕ) (i : Fin 3) : gOrd q i ≤ q + 1 := by
  fin_cases i <;> simp [gOrd]

lemma bOrder_le (q : ℕ) (i : Fin 3) : bOrder q i ≤ q + 1 := by
  fin_cases i <;> simp [bOrder]

/-! ### The exact matrix `C^H` -/

noncomputable def Gn (r0 r1 : ℝ) (i j : ℕ) : ℝ :=
  if i = j then (r0 + r1) / 2
  else if j = i + 1 then (r1 - r0) / 2 * ((i : ℝ) + 1) / Real.sqrt (4 * ((i : ℝ) + 1) ^ 2 - 1)
  else if i = j + 1 then (r1 - r0) / 2 * ((j : ℝ) + 1) / Real.sqrt (4 * ((j : ℝ) + 1) ^ 2 - 1)
  else 0

lemma gammaExact_eq (r0 r1 : ℝ) (n : ℕ) (i j : Fin n) : gammaExact r0 r1 n i j = Gn r0 r1 i j := by
  unfold gammaExact Gn
  simp only [Fin.ext_iff]

/-- The derivative matrix, lines 837-839. -/
noncomputable def dv (a k : ℕ) : ℝ :=
  if a < k ∧ (k - a) % 2 = 1 then Real.sqrt (((2 * a + 1) * (2 * k + 1) : ℕ)) else 0

noncomputable def dG (q : ℕ) (r0 r1 : ℝ) (a0 a : ℕ) : ℝ := ∑ k : Fin (q + 2), dv a0 k * Gn r0 r1 k a

noncomputable def cR (q : ℕ) (r0 r1 : ℝ) (a0 a : ℕ) : ℝ := dG q r0 r1 a0 a / ((r1 - r0) / 2)

noncomputable def cZ (r0 r1 z0 z1 : ℝ) (j1 a j2 b : ℕ) : ℝ := Gn r0 r1 j1 a * (dv j2 b / ((z1 - z0) / 2))

/-- `constraint`, line 862, exact: entry (coefficient, equation). `nm = n * m_order`. -/
noncomputable def Cx (q nm : ℕ) (r0 r1 z0 z1 : ℝ) : Al q → Jc q → ℂ := fun s j =>
  match s with
  | ⟨0, c⟩ => if (c.2 : ℕ) = (j.2 : ℕ) then (cR q r0 r1 j.1 c.1 : ℂ) else 0
  | ⟨1, c⟩ => if (c.1 : ℕ) = (j.1 : ℕ) ∧ (c.2 : ℕ) = (j.2 : ℕ) then ⟨0, -(nm : ℝ)⟩ else 0
  | ⟨2, c⟩ => (cZ r0 r1 z0 z1 j.1 c.1 j.2 c.2 : ℂ)

/-! ### The rounded matrix -/

noncomputable def derivH (M : ArithModel) (a k : ℕ) : Float64Val :=
  if a < k ∧ (k - a) % 2 = 1 then M.sqrt_rn (lit M (((2 * a + 1) * (2 * k + 1) : ℕ) : ℝ)) else float64Zero

noncomputable def hr (M : ArithModel) (r0 r1 : Float64Val) : Float64Val := M.div_rn (M.sub_rn r1 r0) float64Two

/-- Lines 855-856 and 862. `P` is the product `deriv @ gram`. -/
noncomputable def chat (M : ArithModel) (q nm : ℕ) (gram : Fin (q + 2) → Fin (q + 2) → Float64Val)
    (r0 r1 z0 z1 : Float64Val) (P : Fin (q + 1) → Fin (q + 1) → Float64Val) : Al q → Jc q → CF := fun s j =>
  match s with
  | ⟨0, c⟩ => if (c.2 : ℕ) = (j.2 : ℕ) then
      (M.div_rn (P j.1 ⟨(c.1 : ℕ), lt_of_lt_of_le c.1.isLt (gOrd_le q 0)⟩) (hr M r0 r1), float64Zero)
      else (float64Zero, float64Zero)
  | ⟨1, c⟩ => if (c.1 : ℕ) = (j.1 : ℕ) ∧ (c.2 : ℕ) = (j.2 : ℕ) then (float64Zero, lit M (-(nm : ℝ)))
      else (float64Zero, float64Zero)
  | ⟨2, c⟩ => (M.mul_rn (gram j.1.castSucc ⟨(c.1 : ℕ), by
        have := lt_of_lt_of_le c.1.isLt (gOrd_le q 2); omega⟩)
      (M.div_rn (derivH M j.2 c.2) (hr M z0 z1)), float64Zero)

noncomputable def derivGram (M : ArithModel) (q : ℕ) (gram : Fin (q + 2) → Fin (q + 2) → Float64Val) :
    Prog (Fin (q + 1) → Fin (q + 1) → Float64Val) :=
  Prog.each fun a0 => Prog.each fun a =>
    npReal (14 * u) (1 / (10 ^ 145) ^ 2) (fun k : Fin (q + 2) => derivH M a0 k) (fun k => gram k a.castSucc)

/-! ### One pair -/

/-- Lines 860-870 for one label on one cell. -/
noncomputable def pairKept (M : ArithModel) (q : ℕ)
    (L : (i : Fin 3) → Fin (gOrd q i) → Fin (gOrd q i) → Float64Val) (ch : Al q → Jc q → CF)
    (size defect em : Float64Val) (mhat : Al q → CF) (y : Jc q → CF) : Prog Float64Val := do
  let v ← Prog.each fun s : Al q =>
    npRow (100 * u) (1 / (10 ^ 145) ^ 2) (fun a' => L s.1 s.2.1 a') (fun a' => mhat ⟨s.1, (a', s.2.2)⟩)
  let A ← Prog.each fun s : Al q => Prog.each fun j : Jc q =>
    npRow (100 * u) (1 / (10 ^ 145) ^ 2) (fun a' => L s.1 s.2.1 a') (fun a' => ch ⟨s.1, (a', s.2.2)⟩ j)
  let w ← Prog.each fun s : Al q => npRowC (1200 * u) (1 / (10 ^ 145) ^ 2) (fun j => A s j) y
  let r : Al q → CF := fun s => (M.sub_rn (v s).1 (w s).1, M.sub_rn (v s).2 (w s).2)
  let normv ← npNorm v
  let normr ← npNorm r
  let normy ← npNorm y
  let ck ← Prog.each fun i : Fin 3 => npNorm (fun p : Idx q i × Jc q => ch ⟨i, p.1⟩ p.2)
  let csq ← Prog.each fun i => npSq (ck i)
  let tot ← Prog.any fun t => IsSumTreeResult M csq t
  let cn := M.sqrt_rn tot
  let e0 := M.mul_rn (M.mul_rn size em) (M.sqrt_rn (lit M (Fintype.card (Al q) : ℝ)))
  let up := M.add_rn float64One (lit M (1 / 10 ^ 9))
  let od := M.sub_rn float64One defect
  let s := M.add_rn (M.mul_rn normv up) e0
  let plain := M.div_rn (M.mul_rn s s) od
  let extra := M.mul_rn (M.mul_rn (M.mul_rn (lit M (1 / 10 ^ 12)) size) cn) normy
  let red := M.add_rn (M.add_rn (M.mul_rn normr up) e0) extra
  let other := M.div_rn (M.mul_rn red red) od
  npMinimum plain other

/-! ### Float facts -/

lemma u_num : u ≤ 1 / 10 ^ 15 := by rw [u_eq]; norm_num

lemma up_facts (M : ArithModel) : (M.add_rn float64One (lit M (1 / 10 ^ 9))).IsFin ∧
    1 + 9 / 10 ^ 10 ≤ (M.add_rn float64One (lit M (1 / 10 ^ 9))).val ∧
    (M.add_rn float64One (lit M (1 / 10 ^ 9))).val ≤ 2 := by
  have um := u_num
  have u0 := u_nonneg
  have om : |(1 : ℝ) / 10 ^ 9| ≤ omegaMax := by
    rw [abs_of_nonneg (by positivity)]
    exact le_trans (by norm_num) (le_trans (by norm_num : (1 : ℝ) ≤ 2) two_le_omegaMax)
  obtain ⟨ef, ev⟩ := lit_val M om
  have h := abs_le.1 (abs_rn_sub_le M (1 / 10 ^ 9))
  have eta : etaMin / 2 ≤ 1 / (10 ^ 150) ^ 2 := by
    rw [etaMin_eq, zpow_neg, ← one_div, show (1074 : ℤ) = ((1074 : ℕ) : ℤ) from rfl, zpow_natCast]
    have k : ((10 : ℝ) ^ 150) ^ 2 ≤ 2 ^ 1074 :=
      calc ((10 : ℝ) ^ 150) ^ 2 = (10 ^ 3) ^ 100 := by rw [← pow_mul, ← pow_mul]
        _ ≤ (2 ^ 10) ^ 100 := pow_le_pow_left₀ (by positivity) (by norm_num) 100
        _ = 2 ^ 1000 := by rw [← pow_mul]
        _ ≤ 2 ^ 1074 := pow_le_pow_right₀ one_le_two (by norm_num)
    have := one_div_le_one_div_of_le (by positivity) k
    have p : (0 : ℝ) ≤ 1 / 2 ^ 1074 := by positivity
    linarith only [this, p]
  have uu : u * |(1 : ℝ) / 10 ^ 9| ≤ 1 / 10 ^ 15 * (1 / 10 ^ 9) := by
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right um (by positivity)
  set e := M.rn (1 / 10 ^ 9) with he
  have el : 99 / 10 ^ 11 ≤ e := by
    refine le_trans ?_ (show 1 / 10 ^ 9 - (1 / 10 ^ 15 * (1 / 10 ^ 9) + 1 / (10 ^ 150) ^ 2) ≤ e by
      linarith only [h.1, uu, eta])
    norm_num
  have eu : e ≤ 2 / 10 ^ 9 := by
    refine le_trans (show e ≤ 1 / 10 ^ 9 + (1 / 10 ^ 15 * (1 / 10 ^ 9) + 1 / (10 ^ 150) ^ 2) by
      linarith only [h.2, uu, eta]) ?_
    norm_num
  have om1 : |1 + e| ≤ omegaMax := by
    rw [abs_of_nonneg (by linarith only [el, show (0 : ℝ) ≤ 99 / 10 ^ 11 by positivity])]
    have : (2 : ℝ) / 10 ^ 9 ≤ 1 := by norm_num
    exact le_trans (by linarith only [eu, this]) two_le_omegaMax
  obtain ⟨sf, sv⟩ := lit_val M om1
  have sum : M.add_rn float64One (lit M (1 / 10 ^ 9)) = lit M (1 + e) := by
    rw [add_rn_finite M isFin_float64One ef, val_float64One, ev]
    rfl
  rw [sum, sv]
  have f1 : IsFloat64Unbounded (1 : ℝ) := ⟨1, 0, by norm_num, by norm_num, by simp⟩
  have e0 : 0 ≤ e := rn_nonneg M (by positivity)
  have low : (1 - u) * (1 + e) ≤ M.rn (1 + e) := rn_add_ge M f1 (M.rn_mem _) (by linarith only [e0])
  have two : M.rn (1 + e) ≤ 2 := by
    refine rn_le_of_le M (f := 2) ⟨2, 0, by norm_num, by norm_num, by simp⟩ ?_
    have : (2 : ℝ) / 10 ^ 9 ≤ 1 := by norm_num
    linarith only [eu, this]
  refine ⟨sf, le_trans ?_ low, two⟩
  have k : 1 + 9 / 10 ^ 10 ≤ (1 - 1 / 10 ^ 15) * (1 + 99 / 10 ^ 11 : ℝ) := by norm_num
  refine k.trans (mul_le_mul (by linarith only [um]) (by linarith only [el]) (by positivity) ?_)
  have : (1 : ℝ) / 10 ^ 15 ≤ 1 := by norm_num
  linarith only [um, this]

/-- Rounding of a number `≥ 0`: the part that can be lost. -/
lemma rn_low (M : ArithModel) {x : ℝ} (x0 : 0 ≤ x) : (1 - u) * x - 1 / (10 ^ 150) ^ 2 ≤ M.rn x := by
  have h := abs_le.1 (abs_rn_sub_le M x)
  rw [abs_of_nonneg x0] at h
  have eta : etaMin / 2 ≤ 1 / (10 ^ 150) ^ 2 := by
    rw [etaMin_eq, zpow_neg, ← one_div, show (1074 : ℤ) = ((1074 : ℕ) : ℤ) from rfl, zpow_natCast]
    have k : ((10 : ℝ) ^ 150) ^ 2 ≤ 2 ^ 1074 :=
      calc ((10 : ℝ) ^ 150) ^ 2 = (10 ^ 3) ^ 100 := by rw [← pow_mul, ← pow_mul]
        _ ≤ (2 ^ 10) ^ 100 := pow_le_pow_left₀ (by positivity) (by norm_num) 100
        _ = 2 ^ 1000 := by rw [← pow_mul]
        _ ≤ 2 ^ 1074 := pow_le_pow_right₀ one_le_two (by norm_num)
    have := one_div_le_one_div_of_le (by positivity) k
    have p : (0 : ℝ) ≤ 1 / 2 ^ 1074 := by positivity
    linarith only [this, p]
  have e : (1 - u) * x = x - u * x := by ring
  linarith only [h.1, eta, e]

lemma mul_low (M : ArithModel) {a b : Float64Val} (h : (M.mul_rn a b).IsFin) (a0 : 0 ≤ a.val) (b0 : 0 ≤ b.val) :
    (1 - u) * (a.val * b.val) - 1 / (10 ^ 150) ^ 2 ≤ (M.mul_rn a b).val ∧ 0 ≤ (M.mul_rn a b).val := by
  rw [mul_rn_val M h]
  exact ⟨rn_low M (mul_nonneg a0 b0), rn_nonneg M (mul_nonneg a0 b0)⟩

lemma add_low (M : ArithModel) {a b : Float64Val} (h : (M.add_rn a b).IsFin) (a0 : 0 ≤ a.val) (b0 : 0 ≤ b.val) :
    (1 - u) * (a.val + b.val) ≤ (M.add_rn a b).val ∧ 0 ≤ (M.add_rn a b).val := by
  refine ⟨one_sub_mul_le_add_rn M h (add_nonneg a0 b0), ?_⟩
  rw [add_rn_val M h]
  exact rn_nonneg M (add_nonneg a0 b0)

lemma div_dividend_fin (M : ArithModel) {a b : Float64Val} (hb : b.IsFin) (b0 : b.val ≠ 0)
    (h : (M.div_rn a b).IsFin) : a.IsFin := by
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin hb
  have y0 : y ≠ 0 := b0
  cases a with
  | finite x hx => trivial
  | posInf =>
    rw [M.div_rn_posInf_fin_ne y hy y0] at h
    split_ifs at h <;> exact h.elim
  | negInf =>
    rw [M.div_rn_negInf_fin_ne y hy y0] at h
    split_ifs at h <;> exact h.elim
  | nan => rw [M.div_rn_nan_left] at h; exact h.elim

/-- Lines 866 and 870: from `X / sqrt(1 - δ)` to the square root of `X^2 / (1 - δ)` as computed. -/
lemma finish (M : ArithModel) {X defect : Float64Val} (dfin : defect.IsFin) (d0 : 0 ≤ defect.val)
    (d1 : defect.val < 1 / 10 ^ 6) (X0 : 0 ≤ X.val)
    (h : (M.div_rn (M.mul_rn X X) (M.sub_rn float64One defect)).IsFin) :
    X.IsFin ∧ 0 ≤ (M.div_rn (M.mul_rn X X) (M.sub_rn float64One defect)).val ∧
    X.val / Real.sqrt (1 - defect.val) ≤
      (1 + 4 * u) * Real.sqrt (M.div_rn (M.mul_rn X X) (M.sub_rn float64One defect)).val + 1 / 10 ^ 149 := by
  have um := u_num
  have u0 := u_nonneg
  have small : (1 : ℝ) / 10 ^ 15 ≤ 1 / 1000 := by norm_num
  have six : (1 : ℝ) / 10 ^ 6 ≤ 1 / 1000 := by norm_num
  have f1 : IsFloat64Unbounded (1 : ℝ) := ⟨1, 0, by norm_num, by norm_num, by simp⟩
  have h1d : (1 : ℝ) / 2 ≤ 1 - defect.val := by linarith only [d1, six]
  have om : |1 - defect.val| ≤ omegaMax := by
    rw [abs_of_nonneg (by linarith only [h1d])]
    exact le_trans (by linarith only [d0]) (le_trans (by norm_num : (1 : ℝ) ≤ 2) two_le_omegaMax)
  have ode : M.sub_rn float64One defect = lit M (1 - defect.val) := by
    rw [sub_rn_finite M isFin_float64One dfin, val_float64One]
    rfl
  obtain ⟨of', ov⟩ := lit_val M om
  rw [← ode] at of' ov
  set od := M.sub_rn float64One defect with hod
  have odr := abs_rn_sub_le M (1 - defect.val)
  have hl : (1 - u) * (1 - defect.val) ≤ od.val := by
    rw [ov]
    refine rn_ge_of_normal M (le_trans ?_ h1d)
    refine le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1022 : ℤ) ≤ -1)) (le_of_eq ?_)
    norm_num
  have hh : od.val ≤ (1 + u) * (1 - defect.val) := by
    rw [ov]
    refine rn_le_of_normal M (le_trans ?_ h1d)
    refine le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1022 : ℤ) ≤ -1)) (le_of_eq ?_)
    norm_num
  have od0 : 0 < od.val := lt_of_lt_of_le (mul_pos (by linarith only [um, small]) (by linarith only [h1d])) hl
  have mf : (M.mul_rn X X).IsFin := div_dividend_fin M of' od0.ne' h
  have Xf : X.IsFin := (mul_rn_isFin_args M mf).1
  obtain ⟨ml, m0⟩ := mul_low M mf X0 X0
  set m := M.mul_rn X X with hm
  have qv : (M.div_rn m od).val = M.rn (m.val / od.val) := div_rn_val M mf of' h
  have q0 : 0 ≤ (M.div_rn m od).val := by rw [qv]; exact rn_nonneg M (div_nonneg m0 od0.le)
  refine ⟨Xf, q0, ?_⟩
  set q := (M.div_rn m od).val with hq
  have ql : (1 - u) * (m.val / od.val) - 1 / (10 ^ 150) ^ 2 ≤ q := by
    rw [qv]; exact rn_low M (div_nonneg m0 od0.le)
  set D := 1 - defect.val with hD
  have D0 : 0 < D := by linarith only [h1d]
  have D1 : D ≤ 1 := by rw [hD]; linarith only [d0]
  have key : X.val ^ 2 / D ≤ (1 + 5 * u) * (q + 1 / (10 ^ 13) ^ 23) := by
    have a1 : m.val / od.val ≤ (q + 1 / (10 ^ 150) ^ 2) / (1 - u) := by
      rw [le_div_iff₀ (by linarith only [um, small])]
      linarith only [ql, show (1 - u) * (m.val / od.val) = m.val / od.val * (1 - u) by ring]
    have a2 : m.val ≤ (q + 1 / (10 ^ 150) ^ 2) / (1 - u) * ((1 + u) * D) := by
      have := (div_le_iff₀ od0).1 a1
      refine this.trans (mul_le_mul_of_nonneg_left hh ?_)
      exact div_nonneg (add_nonneg q0 (by positivity)) (by linarith only [um, small])
    have a3 : X.val ^ 2 ≤ (m.val + 1 / (10 ^ 150) ^ 2) / (1 - u) := by
      rw [le_div_iff₀ (by linarith only [um, small]), sq]
      linarith only [ml, show (1 - u) * (X.val * X.val) = X.val * X.val * (1 - u) by ring]
    have r : (1 + u) / ((1 - u) * (1 - u)) ≤ 1 + 4 * u := by
      have p : 0 < (1 - u) * (1 - u) := mul_pos (by linarith only [um, small]) (by linarith only [um, small])
      rw [div_le_iff₀ p]
      have uu : u * u ≤ u * (1 / 1000) := mul_le_mul_of_nonneg_left (um.trans small) u0
      have uuu : 0 ≤ u * u * u := mul_nonneg (mul_nonneg u0 u0) u0
      linear_combination 7 * uu + 4 * uuu + (993 / 1000 : ℝ) * u0
    have t : (1 : ℝ) / (10 ^ 150) ^ 2 / (1 - u) ≤ 2 / (10 ^ 150) ^ 2 := by
      rw [div_le_iff₀ (by linarith only [um, small])]
      have : (1 : ℝ) / 2 ≤ 1 - u := by linarith only [um, small]
      have := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ 2 / (10 ^ 150) ^ 2 by positivity)
      linarith only [this]
    have a4 : X.val ^ 2 ≤ (1 + 4 * u) * (q + 1 / (10 ^ 150) ^ 2) * D + 2 / (10 ^ 150) ^ 2 := by
      refine a3.trans ?_
      rw [add_div]
      refine add_le_add ?_ t
      rw [div_le_iff₀ (by linarith only [um, small])]
      refine a2.trans ?_
      have e : (q + 1 / (10 ^ 150) ^ 2) / (1 - u) * ((1 + u) * D)
          = (1 + u) / ((1 - u) * (1 - u)) * (q + 1 / (10 ^ 150) ^ 2) * D * (1 - u) := by
        have : (1 - u) ≠ 0 := by linarith only [um, small]
        field_simp
      rw [e]
      refine mul_le_mul_of_nonneg_right ?_ (by linarith only [um, small])
      refine mul_le_mul_of_nonneg_right ?_ D0.le
      exact mul_le_mul_of_nonneg_right r (add_nonneg q0 (by positivity))
    rw [div_le_iff₀ D0]
    refine a4.trans ?_
    have b1 : (2 : ℝ) / (10 ^ 150) ^ 2 ≤ (1 + 4 * u) * (4 / (10 ^ 150) ^ 2) * D := by
      have c : (1 : ℝ) / 2 ≤ (1 + 4 * u) * D := by
        refine h1d.trans (le_mul_of_one_le_left D0.le (by linarith only [u0]))
      have := mul_le_mul_of_nonneg_left c (show (0 : ℝ) ≤ 4 / (10 ^ 150) ^ 2 by positivity)
      linarith only [this]
    have b2 : (1 + 4 * u) * (q + 1 / (10 ^ 13) ^ 23) ≤ (1 + 5 * u) * (q + 1 / (10 ^ 13) ^ 23) :=
      mul_le_mul_of_nonneg_right (by linarith only [u0]) (add_nonneg q0 (by positivity))
    have b3 : q + 1 / (10 ^ 150) ^ 2 + 4 / (10 ^ 150) ^ 2 ≤ q + 1 / (10 ^ 13) ^ 23 := by
      have : (1 : ℝ) / (10 ^ 150) ^ 2 + 4 / (10 ^ 150) ^ 2 ≤ 1 / (10 ^ 13) ^ 23 := by norm_num
      linarith only [this]
    have b4 := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left b3 (show (0 : ℝ) ≤ 1 + 4 * u by linarith only [u0])).trans b2) D0.le
    refine le_trans ?_ b4
    have e : (1 + 4 * u) * (q + 1 / (10 ^ 150) ^ 2 + 4 / (10 ^ 150) ^ 2) * D
        = (1 + 4 * u) * (q + 1 / (10 ^ 150) ^ 2) * D + (1 + 4 * u) * (4 / (10 ^ 150) ^ 2) * D := by ring
    rw [e]
    exact add_le_add le_rfl b1
  have lhs : X.val / Real.sqrt D = Real.sqrt (X.val ^ 2 / D) := by
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq X0]
  rw [lhs]
  refine Real.sqrt_le_iff.2 ⟨add_nonneg (mul_nonneg (by linarith only [u0]) (Real.sqrt_nonneg _))
    (by positivity), key.trans ?_⟩
  have s : Real.sqrt q ^ 2 = q := Real.sq_sqrt q0
  have e : ((1 + 4 * u) * Real.sqrt q + 1 / 10 ^ 149) ^ 2
      = (1 + 4 * u) ^ 2 * q + 2 * ((1 + 4 * u) * Real.sqrt q * (1 / 10 ^ 149)) + (1 / 10 ^ 149) ^ 2 := by
    rw [add_sq, mul_pow, s]; ring
  rw [e]
  have c1 : (1 + 5 * u) * q ≤ (1 + 4 * u) ^ 2 * q := by
    refine mul_le_mul_of_nonneg_right ?_ q0
    have : 0 ≤ u * u := mul_nonneg u0 u0
    linear_combination 16 * this + 3 * u0
  have c2 : (1 + 5 * u) * (1 / (10 ^ 13) ^ 23) ≤ (1 / 10 ^ 149 : ℝ) ^ 2 := by
    have : 1 + 5 * u ≤ 2 := by linarith only [um, small]
    refine (mul_le_mul_of_nonneg_right this (by positivity)).trans ?_
    norm_num
  have c3 : 0 ≤ 2 * ((1 + 4 * u) * Real.sqrt q * (1 / 10 ^ 149)) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by linarith only [u0]) (Real.sqrt_nonneg _)) (by positivity))
  rw [mul_add]
  linarith only [c1, c2, c3]

/-! ### Vectors on the places -/

lemma card_Al_le {q : ℕ} (q10 : q ≤ 10) : Fintype.card (Al q) ≤ 341 := by
  rw [Fintype.card_sigma, Fin.sum_univ_three]
  simp only [Idx, gOrd, bOrder, Fintype.card_prod, Fintype.card_fin]
  change Fintype.card (Fin (q + 1) × Fin q) + Fintype.card (Fin (q + 1) × Fin (q + 1)) +
    Fintype.card (Fin q × Fin (q + 1)) ≤ 341
  simp only [Fintype.card_prod, Fintype.card_fin]
  have a : (q + 1) * q ≤ 11 * 10 := Nat.mul_le_mul (by omega) q10
  have b : (q + 1) * (q + 1) ≤ 11 * 11 := Nat.mul_le_mul (by omega) (by omega)
  have c : q * (q + 1) ≤ 10 * 11 := Nat.mul_le_mul q10 (by omega)
  omega

lemma n2_le_card {α : Type} [Fintype α] {x : α → ℂ} {c B : ℝ} (c0 : 0 ≤ c) (B0 : 0 ≤ B)
    (card : (Fintype.card α : ℝ) ≤ B ^ 2) (h : ∀ a, ‖x a‖ ≤ c) : n2 x ≤ B * c := by
  refine (n2_le_rn2 h).trans ?_
  rw [rn2_const c0]
  refine mul_le_mul_of_nonneg_right ?_ c0
  exact (Real.sqrt_le_sqrt card).trans_eq (Real.sqrt_sq B0)

/-- The matrix `Λ = L ⊗ I` and the Gram matrix `Γ ⊗ I`. -/
noncomputable def Lk {q : ℕ} (L : (i : Fin 3) → Fin (gOrd q i) → Fin (gOrd q i) → Float64Val) :
    (i : Fin 3) → Idx q i → Idx q i → ℝ := fun i => kron (fun a b => (L i a b).val)

noncomputable def Gk (q : ℕ) (r0 r1 : ℝ) : (i : Fin 3) → Idx q i → Idx q i → ℝ :=
  fun i => kron (gammaExact r0 r1 (gOrd q i))

lemma app_Lk {q : ℕ} (L : (i : Fin 3) → Fin (gOrd q i) → Fin (gOrd q i) → Float64Val)
    (x : Al q → ℂ) (s : Al q) :
    app (Lk L) x s = ∑ a', ((L s.1 s.2.1 a').val : ℂ) * x ⟨s.1, (a', s.2.2)⟩ :=
  sum_kron (fun a b => (L s.1 a b).val) s.2 (fun t => x ⟨s.1, t⟩)

lemma n2_app_le {q : ℕ} {L : (i : Fin 3) → Fin (gOrd q i) → Fin (gOrd q i) → Float64Val} {σ : ℝ}
    (σ0 : 0 ≤ σ) (spec : ∀ i (y : Fin (gOrd q i) → ℝ), ∑ a, (∑ b, (L i a b).val * y b) ^ 2 ≤ σ ^ 2 * ∑ b, y b ^ 2)
    (x : Al q → ℂ) : n2 (app (Lk L) x) ≤ σ * n2 x := by
  have h : ∑ s, ‖app (Lk L) x s‖ ^ 2 ≤ σ ^ 2 * ∑ s, ‖x s‖ ^ 2 := by
    rw [Fintype.sum_sigma, Fintype.sum_sigma, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => kron_spectral (fun a b => (L i a b).val) (spec i) (fun t => x ⟨i, t⟩)
  refine (Real.sqrt_le_sqrt h).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq σ0]; rfl

/-! ### The norm of the constraint matrix, line 867 -/

lemma cnorm_low (M : ArithModel) {q : ℕ} {ch : Al q → Jc q → CF} {C : Al q → Jc q → ℂ}
    {ck csq : Fin 3 → Float64Val} {tot : Float64Val}
    (hck : ∀ i, ck i ∈ npNorm (fun p : Idx q i × Jc q => ch ⟨i, p.1⟩ p.2)) (hsq : ∀ i, csq i ∈ npSq (ck i))
    (htot : IsSumTreeResult M csq tot) (fin : (M.sqrt_rn tot).IsFin)
    (near : ∀ s j, CFin (ch s j) → ‖cv (ch s j) - C s j‖ ≤ 40 * u * ‖C s j‖ + 1 / (10 ^ 140) ^ 2)
    (one : 1 ≤ n2 (fun p : Al q × Jc q => C p.1 p.2))
    (big : n2 (fun p : Al q × Jc q => C p.1 p.2) ≤ 10 ^ 11) (q10 : q ≤ 10) :
    (∀ s j, CFin (ch s j)) ∧
      (1 - 600 * u) * n2 (fun p : Al q × Jc q => C p.1 p.2) ≤ (M.sqrt_rn tot).val := by
  have um := u_num
  have u0 := u_nonneg
  have small : (1 : ℝ) / 10 ^ 15 ≤ 1 / 100000 := by norm_num
  have us : u ≤ 1 / 100000 := um.trans small
  have totf : tot.IsFin := (sqrt_rn_isFin_args M fin).1
  have allf : ∀ i, (csq i).IsFin := by
    obtain ⟨T, hp, e⟩ := htot
    have tree : ∀ T : SumTree, (T.evalRN M).IsFin → ∀ v ∈ T.leafVals, v.IsFin := by
      intro T
      induction T with
      | leaf v => intro h w hw; simp only [SumTree.leafVals, List.mem_singleton] at hw; rw [hw]; exact h
      | add a b iha ihb =>
        intro h w hw
        have hab := add_rn_isFin_args M h
        simp only [SumTree.leafVals, List.mem_append] at hw
        exact hw.elim (iha hab.1 w) (ihb hab.2 w)
    intro i
    exact tree T (e ▸ totf) _ (hp.mem_iff.2 (List.mem_ofFn.2 ⟨i, rfl⟩))
  have sqf : ∀ i, (ck i).IsFin ∧ 0 ≤ (csq i).val ∧
      |(csq i).val - (ck i).val ^ 2| ≤ 2 * u * (ck i).val ^ 2 + 1 / (10 ^ 150) ^ 2 := fun i => hsq i (allf i)
  have nf := fun i => hck i (sqf i).1
  have chf : ∀ s j, CFin (ch s j) := fun s j => (nf s.1).1 (s.2, j)
  refine ⟨chf, ?_⟩
  set C2 := n2 (fun p : Al q × Jc q => C p.1 p.2) with hC2
  set H := n2 (fun p : Al q × Jc q => cv (ch p.1 p.2)) with hH
  have H0 : 0 ≤ H := n2_nonneg _
  have cardle : (Fintype.card (Al q × Jc q) : ℝ) ≤ 250 ^ 2 := by
    rw [Fintype.card_prod]
    have a := card_Al_le q10
    have b : Fintype.card (Jc q) ≤ 121 := by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact Nat.mul_le_mul (show q + 1 ≤ 11 by omega) (show q + 1 ≤ 11 by omega)
    have := Nat.mul_le_mul a b
    exact_mod_cast le_trans this (by norm_num : 341 * 121 ≤ 250 ^ 2)
  -- the computed matrix is not smaller
  have err : n2 (fun p : Al q × Jc q => cv (ch p.1 p.2) - C p.1 p.2) ≤ 40 * u * C2 + 250 * (1 / (10 ^ 140) ^ 2) := by
    have h : ∀ p : Al q × Jc q, ‖cv (ch p.1 p.2) - C p.1 p.2‖ ≤ 40 * u * ‖C p.1 p.2‖ + 1 / (10 ^ 140) ^ 2 :=
      fun p => near _ _ (chf _ _)
    refine (n2_le_rn2 h).trans ((rn2_add_le _ _).trans ?_)
    rw [rn2_smul (mul_nonneg (by norm_num) u0), rn2_const (by positivity)]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact (Real.sqrt_le_sqrt cardle).trans_eq (Real.sqrt_sq (by norm_num))
  have tri : C2 ≤ H + n2 (fun p : Al q × Jc q => cv (ch p.1 p.2) - C p.1 p.2) := by
    have h := n2_add_le (fun p : Al q × Jc q => cv (ch p.1 p.2))
      (fun p => C p.1 p.2 - cv (ch p.1 p.2))
    simp only [add_sub_cancel] at h
    refine h.trans (le_of_eq ?_)
    congr 1
    unfold n2
    congr 1
    exact Finset.sum_congr rfl fun p _ => by rw [norm_sub_rev]
  have tri' : H ≤ C2 + n2 (fun p : Al q × Jc q => cv (ch p.1 p.2) - C p.1 p.2) := by
    have h := n2_add_le (fun p : Al q × Jc q => C p.1 p.2)
      (fun p => cv (ch p.1 p.2) - C p.1 p.2)
    simpa only [add_sub_cancel] using h
  have uC : u * C2 ≤ 1 / 100000 * C2 := mul_le_mul_of_nonneg_right us (n2_nonneg _)
  have tiny : (250 : ℝ) * (1 / (10 ^ 140) ^ 2) ≤ 1 / 10 ^ 15 / 10 ^ 200 := by norm_num
  have tiny' : (250 : ℝ) * (1 / (10 ^ 140) ^ 2) ≤ 1 / 10 ^ 100 := by norm_num
  have HC : (1 - 41 * u) * C2 ≤ H := by
    have t : 250 * (1 / (10 ^ 140) ^ 2) ≤ u * C2 := by
      have a : (1 : ℝ) / 10 ^ 100 ≤ u := by rw [u_eq]; norm_num
      exact tiny'.trans (a.trans (le_mul_of_one_le_right u0 one))
    linarith only [tri, err, t]
  have Hlow : (99 : ℝ) / 100 ≤ H := by
    refine le_trans ?_ HC
    have a : (99 : ℝ) / 100 ≤ 1 - 41 * u := by linarith only [us]
    exact le_trans a (le_mul_of_one_le_right (by linarith only [us]) one)
  have Hhigh : H ≤ 2 * 10 ^ 11 := by
    have t : (1 : ℝ) / 10 ^ 100 ≤ 1 := by norm_num
    linarith only [tri', err, uC, big, tiny', t]
  -- the three norms
  set nn : Fin 3 → ℝ := fun i => n2 (fun p : Idx q i × Jc q => cv (ch ⟨i, p.1⟩ p.2)) with hnn
  have HH : H ^ 2 = ∑ i, nn i ^ 2 := by
    rw [hH, n2_sq, Fintype.sum_prod_type, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hnn, n2_sq, Fintype.sum_prod_type]
  have nnH : ∀ i, nn i ≤ 2 * 10 ^ 11 := by
    intro i
    have h : nn i ^ 2 ≤ H ^ 2 := by
      rw [HH]
      exact Finset.single_le_sum (f := fun i => nn i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    exact (le_of_pow_le_pow_left₀ two_ne_zero H0 h).trans Hhigh
  have each : ∀ i, (1 - 1010 * u) * nn i ^ 2 - 1 / 10 ^ 140 ≤ (csq i).val := by
    intro i
    have n0 : 0 ≤ nn i := n2_nonneg _
    obtain ⟨-, k0, kb⟩ := nf i
    have kl : (1 - 500 * u) * nn i - 1 / 10 ^ 158 ≤ (ck i).val := by
      have := (abs_le.1 kb).1
      have e : (1 - 500 * u) * nn i = nn i - 500 * u * nn i := by ring
      rw [hnn] at e ⊢
      simp only at e ⊢
      linarith only [this, e]
    have a0 : (0 : ℝ) ≤ 1 - 500 * u := by linarith only [us]
    have ks : (1 - 1000 * u) * nn i ^ 2 - 1 / 10 ^ 145 ≤ (ck i).val ^ 2 := by
      have lin : (0 : ℝ) ≤ 2 * (1 / 10 ^ 158) * ((1 - 500 * u) * nn i) := by
        exact mul_nonneg (by positivity) (mul_nonneg a0 n0)
      have p : 2 * (1 / 10 ^ 158) * ((1 - 500 * u) * nn i) ≤ 1 / 10 ^ 145 := by
        have a1 : (1 - 500 * u) * nn i ≤ 2 * 10 ^ 11 :=
          (mul_le_of_le_one_left n0 (by linarith only [u0])).trans (nnH i)
        refine (mul_le_mul_of_nonneg_left a1 (by positivity)).trans ?_
        norm_num
      have sq500 : (1 - 1000 * u) * nn i ^ 2 ≤ ((1 - 500 * u) * nn i) ^ 2 := by
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have e : (1 - 500 * u) ^ 2 = 1 - 1000 * u + (500 * u) ^ 2 := by ring
        rw [e]
        exact le_add_of_nonneg_right (sq_nonneg _)
      rcases le_or_gt (1 / 10 ^ 158) ((1 - 500 * u) * nn i) with c | c
      · have h := pow_le_pow_left₀ (sub_nonneg.2 c) kl 2
        have e : ((1 - 500 * u) * nn i - 1 / 10 ^ 158) ^ 2
            = ((1 - 500 * u) * nn i) ^ 2 - 2 * (1 / 10 ^ 158) * ((1 - 500 * u) * nn i)
              + (1 / 10 ^ 158) ^ 2 := by ring
        rw [e] at h
        have z : (0 : ℝ) ≤ (1 / 10 ^ 158) ^ 2 := sq_nonneg _
        linarith only [h, z, p, sq500]
      · have h := pow_le_pow_left₀ (mul_nonneg a0 n0) c.le 2
        have t : (1 / 10 ^ 158 : ℝ) ^ 2 ≤ 1 / 10 ^ 145 := by norm_num
        have z : (0 : ℝ) ≤ (ck i).val ^ 2 := sq_nonneg _
        linarith only [sq500, h, t, z]
    have h := (abs_le.1 (sqf i).2.2).1
    have a : (1 - 2 * u) * (ck i).val ^ 2 - 1 / (10 ^ 150) ^ 2 ≤ (csq i).val := by
      have e : (1 - 2 * u) * (ck i).val ^ 2 = (ck i).val ^ 2 - 2 * u * (ck i).val ^ 2 := by ring
      linarith only [h, e]
    have b0 : (0 : ℝ) ≤ 1 - 2 * u := by linarith only [us]
    have b := mul_le_mul_of_nonneg_left ks b0
    have c : (1 - 1010 * u) * nn i ^ 2 ≤ (1 - 2 * u) * ((1 - 1000 * u) * nn i ^ 2) := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have e : (1 - 2 * u) * (1 - 1000 * u) = 1 - 1002 * u + 2000 * (u * u) := by ring
      rw [e]
      have := mul_nonneg u0 u0
      linarith only [this, u0]
    have d : (1 - 2 * u) * (1 / 10 ^ 145) ≤ 1 / 10 ^ 145 :=
      mul_le_of_le_one_left (by positivity) (by linarith only [u0])
    have f : (1 : ℝ) / 10 ^ 145 + 1 / (10 ^ 150) ^ 2 ≤ 1 / 10 ^ 140 := by norm_num
    have e : (1 - 2 * u) * ((1 - 1000 * u) * nn i ^ 2 - 1 / 10 ^ 145)
        = (1 - 2 * u) * ((1 - 1000 * u) * nn i ^ 2) - (1 - 2 * u) * (1 / 10 ^ 145) := by ring
    linarith only [a, b, c, d, f, e]
  have sum : (1 - 1010 * u) * H ^ 2 - 3 / 10 ^ 140 ≤ ∑ i, (csq i).val := by
    rw [HH, Finset.mul_sum]
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i _ => each i)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  have s := sum_lower M htot (fun i => nonNegOrInf_of_fin (allf i) (sqf i).2.1)
  obtain ⟨-, low⟩ := s.2 totf
  have S0 : 0 ≤ ∑ i, (csq i).val := Finset.sum_nonneg fun i _ => (sqf i).2.1
  have low2 : (1 - 2 * u) * ∑ i, (csq i).val ≤ tot.val := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ S0) low
    have e : (1 - u) ^ (3 - 1) = 1 - 2 * u + u * u := by norm_num; ring
    rw [e]
    exact le_add_of_nonneg_right (mul_nonneg u0 u0)
  have H2 : (9 : ℝ) / 10 ≤ H ^ 2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) Hlow 2)
    norm_num
  have tl : (1 - 1020 * u) * H ^ 2 ≤ tot.val := by
    refine le_trans ?_ low2
    have b0 : (0 : ℝ) ≤ 1 - 2 * u := by linarith only [us]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left sum b0)
    have c : (1 - 1013 * u) * H ^ 2 ≤ (1 - 2 * u) * ((1 - 1010 * u) * H ^ 2) := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have e : (1 - 2 * u) * (1 - 1010 * u) = 1 - 1012 * u + 2020 * (u * u) := by ring
      rw [e]
      have := mul_nonneg u0 u0
      linarith only [this, u0]
    have t : (3 : ℝ) / 10 ^ 140 ≤ u * H ^ 2 := by
      have a : (3 : ℝ) / 10 ^ 140 ≤ u * (9 / 10) := by rw [u_eq]; norm_num
      exact a.trans (mul_le_mul_of_nonneg_left H2 u0)
    have d : (1 - 2 * u) * (3 / 10 ^ 140) ≤ 3 / 10 ^ 140 :=
      mul_le_of_le_one_left (by positivity) (by linarith only [u0])
    have e : (1 - 2 * u) * ((1 - 1010 * u) * H ^ 2 - 3 / 10 ^ 140)
        = (1 - 2 * u) * ((1 - 1010 * u) * H ^ 2) - (1 - 2 * u) * (3 / 10 ^ 140) := by ring
    have uH : 0 ≤ u * H ^ 2 := mul_nonneg u0 (sq_nonneg _)
    linarith only [c, t, d, e, uH]
  have T0 : 0 ≤ tot.val := le_trans (mul_nonneg (by linarith only [us]) (sq_nonneg _)) tl
  have root : (1 - 511 * u) * H ≤ Real.sqrt tot.val := by
    refine Real.le_sqrt_of_sq_le (le_trans ?_ tl)
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have e : (1 - 511 * u) ^ 2 = 1 - 1022 * u + u * (261121 * u) := by ring
    have : u * (261121 * u) ≤ u * 2 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left um (by norm_num : (0 : ℝ) ≤ 261121)).trans
      (by norm_num)) u0
    linarith only [e, this]
  have v := sqrt_rn_val M fin
  rw [v]
  have rl := rn_low M (Real.sqrt_nonneg tot.val)
  refine le_trans ?_ rl
  have b0 : (0 : ℝ) ≤ 1 - u := by linarith only [us]
  refine le_trans ?_ (sub_le_sub_right (mul_le_mul_of_nonneg_left root b0) _)
  have a1 : (1 - 600 * u) * C2 ≤ (1 - 600 * u) * (H / (1 - 41 * u)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by linarith only [us])
    rw [le_div_iff₀ (by linarith only [us])]
    linarith only [HC, show (1 - 41 * u) * C2 = C2 * (1 - 41 * u) by ring]
  have a2 : (1 - 600 * u) * (H / (1 - 41 * u)) ≤ (1 - 550 * u) * H := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith only [us])]
    have e : (1 - 550 * u) * H * (1 - 41 * u) = ((1 - 591 * u) + 22550 * (u * u)) * H := by ring
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ H0
    have := mul_nonneg u0 u0
    linarith only [this, u0]
  have a3 : (1 - 550 * u) * H + 1 / (10 ^ 150) ^ 2 ≤ (1 - u) * ((1 - 511 * u) * H) := by
    have e : (1 - u) * ((1 - 511 * u) * H) = (1 - 512 * u + 511 * (u * u)) * H := by ring
    have t : (1 : ℝ) / (10 ^ 150) ^ 2 ≤ u * H := by
      have a : (1 : ℝ) / (10 ^ 150) ^ 2 ≤ u * (99 / 100) := by rw [u_eq]; norm_num
      exact a.trans (mul_le_mul_of_nonneg_left Hlow u0)
    have uH : 0 ≤ u * H := mul_nonneg u0 H0
    have uuH : 0 ≤ u * u * H := mul_nonneg (mul_nonneg u0 u0) H0
    rw [e]
    linarith only [t, uH, uuH]
  linarith only [a1, a2, a3]

end defect.projected.Bound
