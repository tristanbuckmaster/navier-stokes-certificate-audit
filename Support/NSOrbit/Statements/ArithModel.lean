import Mathlib

open scoped BigOperators Classical

namespace NSOrbit

noncomputable def u : ℝ := (2 : ℝ) ^ (-53 : ℤ)

noncomputable def etaMin : ℝ := (2 : ℝ) ^ (-1074 : ℤ)

noncomputable def omegaMax : ℝ := (2 : ℝ) ^ (1024 : ℤ) - (2 : ℝ) ^ (971 : ℤ)

noncomputable def u32 : ℝ := (2 : ℝ) ^ (-24 : ℤ)

noncomputable def eta32 : ℝ := (2 : ℝ) ^ (-126 : ℤ)

def IsFloat64Unbounded (x : ℝ) : Prop :=
  ∃ M e : ℤ, |M| ≤ (2 : ℤ) ^ 53 - 1 ∧ (-1074 : ℤ) ≤ e ∧ x = (M : ℝ) * (2 : ℝ) ^ e

def IsEvenFloat64Unbounded (x : ℝ) : Prop :=
  x = 0 ∨ ∃ M e : ℤ, Even M ∧ |M| ≤ (2 : ℤ) ^ 53 - 1 ∧ (-1074 : ℤ) ≤ e ∧
    ((2 : ℤ) ^ 52 ≤ |M| ∨ e = -1074) ∧ x = (M : ℝ) * (2 : ℝ) ^ e

def IsFloat64 (x : ℝ) : Prop :=
  IsFloat64Unbounded x ∧ |x| ≤ omegaMax

def IsFloat32Unbounded (x : ℝ) : Prop :=
  ∃ M e : ℤ, |M| ≤ (2 : ℤ) ^ 24 - 1 ∧ (-149 : ℤ) ≤ e ∧ x = (M : ℝ) * (2 : ℝ) ^ e

def IsEvenFloat32Unbounded (x : ℝ) : Prop :=
  x = 0 ∨ ∃ M e : ℤ, Even M ∧ |M| ≤ (2 : ℤ) ^ 24 - 1 ∧ (-149 : ℤ) ≤ e ∧
    ((2 : ℤ) ^ 23 ≤ |M| ∨ e = -149) ∧ x = (M : ℝ) * (2 : ℝ) ^ e

inductive Float64Val where
  | finite (x : ℝ) (hx : IsFloat64 x)
  | posInf
  | negInf
  | nan

namespace ArithModelAux

private lemma isFloat64Unbounded_zero : IsFloat64Unbounded 0 :=
  ⟨0, -1074, by norm_num, le_rfl, by norm_num⟩

private lemma omegaMax_nonneg : 0 ≤ omegaMax := by
  unfold omegaMax
  exact sub_nonneg.mpr
    (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (971 : ℤ) ≤ 1024))

private lemma isFloat64_zero : IsFloat64 0 :=
  ⟨isFloat64Unbounded_zero, by simpa using omegaMax_nonneg⟩

private lemma isFloat64Unbounded_neg {x : ℝ} (hx : IsFloat64Unbounded x) :
    IsFloat64Unbounded (-x) := by
  rcases hx with ⟨M, e, hM, he, rfl⟩
  refine ⟨-M, e, ?_, he, ?_⟩
  · simpa [abs_neg] using hM
  · push_cast; ring

private lemma isFloat64_neg {x : ℝ} (hx : IsFloat64 x) : IsFloat64 (-x) :=
  ⟨isFloat64Unbounded_neg hx.1, by simpa [abs_neg] using hx.2⟩

private lemma isFloat64_abs {x : ℝ} (hx : IsFloat64 x) : IsFloat64 |x| := by
  by_cases h : 0 ≤ x
  · simpa [abs_of_nonneg h] using hx
  · simpa [abs_of_neg (lt_of_not_ge h)] using isFloat64_neg hx

private lemma isFloat64_omegaMax : IsFloat64 omegaMax := by
  refine ⟨⟨(2 : ℤ) ^ 53 - 1, 971, by norm_num, by norm_num, ?_⟩, ?_⟩
  · unfold omegaMax
    have hpow : (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (971 : ℤ) = (2 : ℝ) ^ (1024 : ℤ) := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num
    rw [show (((2 : ℤ) ^ 53 - 1 : ℤ) : ℝ) = (2 : ℝ) ^ (53 : ℤ) - 1 by norm_num]
    rw [sub_mul, one_mul, hpow]
  · rw [abs_of_nonneg omegaMax_nonneg]

private lemma isFloat64_neg_omegaMax : IsFloat64 (-omegaMax) :=
  isFloat64_neg isFloat64_omegaMax

private lemma isFloat64_pow2_neg52 : IsFloat64 ((2 : ℝ) ^ (-52 : ℤ)) := by
  refine ⟨⟨1, -52, by norm_num, by norm_num, by simp⟩, ?_⟩
  rw [abs_of_nonneg (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)]
  unfold omegaMax
  have h1 : (2 : ℝ) ^ (-52 : ℤ) ≤ (2 : ℝ) ^ (971 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-52 : ℤ) ≤ 971)
  have h2 : (2 : ℝ) ^ (971 : ℤ) + (2 : ℝ) ^ (971 : ℤ) ≤ (2 : ℝ) ^ (1024 : ℤ) := by
    calc (2 : ℝ) ^ (971 : ℤ) + (2 : ℝ) ^ (971 : ℤ)
        = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (971 : ℤ) := by rw [zpow_one]; ring
      _ = (2 : ℝ) ^ (972 : ℤ) := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
      _ ≤ (2 : ℝ) ^ (1024 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (972 : ℤ) ≤ 1024)
  exact le_sub_iff_add_le.mpr (le_trans (add_le_add h1 le_rfl) h2)

end ArithModelAux

def Float64Val.IsFin : Float64Val → Prop
  | .finite _ _ => True
  | _ => False

def Float64Val.val : Float64Val → ℝ
  | .finite x _ => x
  | _ => 0

def Float64Val.neg : Float64Val → Float64Val
  | .finite x hx => .finite (-x) (ArithModelAux.isFloat64_neg hx)
  | .posInf => .negInf
  | .negInf => .posInf
  | .nan => .nan

noncomputable def Float64Val.abs : Float64Val → Float64Val
  | .finite x hx => .finite |x| (ArithModelAux.isFloat64_abs hx)
  | .posInf => .posInf
  | .negInf => .posInf
  | .nan => .nan

noncomputable def float64Pow2Neg52 : Float64Val :=
  .finite ((2 : ℝ) ^ (-52 : ℤ)) ArithModelAux.isFloat64_pow2_neg52

noncomputable def roundRNVal (rn : ℝ → ℝ) (hrn : ∀ x, IsFloat64Unbounded (rn x)) (x : ℝ) :
    Float64Val :=
  if h : |rn x| ≤ omegaMax then .finite (rn x) ⟨hrn x, h⟩
  else if 0 < x then .posInf else .negInf

noncomputable def roundRUVal (ru : ℝ → ℝ) (hru : ∀ x, IsFloat64Unbounded (ru x)) (x : ℝ) :
    Float64Val :=
  if h : |ru x| ≤ omegaMax then .finite (ru x) ⟨hru x, h⟩
  else if omegaMax < x then .posInf
  else .finite (-omegaMax) ArithModelAux.isFloat64_neg_omegaMax

noncomputable def ieeeAdd (f : ℝ → Float64Val) (a b : Float64Val) : Float64Val :=
  match a, b with
  | .finite x _, .finite y _ => f (x + y)
  | .posInf, .posInf | .posInf, .finite _ _ | .finite _ _, .posInf => .posInf
  | .negInf, .negInf | .negInf, .finite _ _ | .finite _ _, .negInf => .negInf
  | _, _ => .nan

noncomputable def ieeeMul (f : ℝ → Float64Val) (a b : Float64Val) : Float64Val :=
  match a, b with
  | .finite x _, .finite y _ => f (x * y)
  | .nan, _ | _, .nan => .nan
  | .posInf, .posInf | .negInf, .negInf => .posInf
  | .posInf, .negInf | .negInf, .posInf => .negInf
  | .finite x _, .posInf | .posInf, .finite x _ =>
      if x = 0 then .nan else if 0 < x then .posInf else .negInf
  | .finite x _, .negInf | .negInf, .finite x _ =>
      if x = 0 then .nan else if 0 < x then .negInf else .posInf

noncomputable def ieeeFma (f : ℝ → Float64Val) (a b c : Float64Val) : Float64Val :=
  match a, b, c with
  | .finite x _, .finite y _, .finite z _ => f (x * y + z)
  | .nan, _, _ | _, .nan, _ | _, _, .nan => .nan
  | .finite _ _, .finite _ _, .posInf => .posInf
  | .finite _ _, .finite _ _, .negInf => .negInf
  | _, _, _ => ieeeAdd f (ieeeMul f a b) c

structure ArithModel where
  rn : ℝ → ℝ
  rn_mem : ∀ x : ℝ, IsFloat64Unbounded (rn x)
  rn_nearest : ∀ x f : ℝ, IsFloat64Unbounded f → |rn x - x| ≤ |f - x|
  rn_tie_even : ∀ x f : ℝ, IsFloat64Unbounded f → |f - x| = |rn x - x| → f ≠ rn x →
    IsEvenFloat64Unbounded (rn x)
  ru : ℝ → ℝ
  ru_mem : ∀ x : ℝ, IsFloat64Unbounded (ru x)
  ru_ge : ∀ x : ℝ, x ≤ ru x
  ru_least : ∀ x f : ℝ, IsFloat64Unbounded f → x ≤ f → ru x ≤ f
  add_rn : Float64Val → Float64Val → Float64Val
  sub_rn : Float64Val → Float64Val → Float64Val
  mul_rn : Float64Val → Float64Val → Float64Val
  div_rn : Float64Val → Float64Val → Float64Val
  sqrt_rn : Float64Val → Float64Val
  fma_rn : Float64Val → Float64Val → Float64Val → Float64Val
  add_ru : Float64Val → Float64Val → Float64Val
  mul_ru : Float64Val → Float64Val → Float64Val
  fma_ru : Float64Val → Float64Val → Float64Val → Float64Val
  rn32 : ℝ → ℝ
  add_rn_eq : ∀ a b, add_rn a b = ieeeAdd (roundRNVal rn rn_mem) a b
  sub_rn_eq : ∀ a b, sub_rn a b = ieeeAdd (roundRNVal rn rn_mem) a b.neg
  mul_rn_eq : ∀ a b, mul_rn a b = ieeeMul (roundRNVal rn rn_mem) a b
  fma_rn_eq : ∀ a b c, fma_rn a b c = ieeeFma (roundRNVal rn rn_mem) a b c
  add_ru_eq : ∀ a b, add_ru a b = ieeeAdd (roundRUVal ru ru_mem) a b
  mul_ru_eq : ∀ a b, mul_ru a b = ieeeMul (roundRUVal ru ru_mem) a b
  fma_ru_eq : ∀ a b c, fma_ru a b c = ieeeFma (roundRUVal ru ru_mem) a b c
  div_rn_fin : ∀ a ha b hb, b ≠ 0 →
    div_rn (.finite a ha) (.finite b hb) = roundRNVal rn rn_mem (a / b)
  div_rn_fin_zero_zero : ∀ ha hb,
    div_rn (.finite 0 ha) (.finite 0 hb) = .nan
  div_rn_fin_zero_ne : ∀ a ha hb, a ≠ 0 →
    div_rn (.finite a ha) (.finite 0 hb) = .posInf ∨
    div_rn (.finite a ha) (.finite 0 hb) = .negInf
  div_rn_nan_left : ∀ b, div_rn .nan b = .nan
  div_rn_nan_right : ∀ a, div_rn a .nan = .nan
  div_rn_fin_posInf : ∀ a ha,
    div_rn (.finite a ha) .posInf = .finite 0 ArithModelAux.isFloat64_zero
  div_rn_fin_negInf : ∀ a ha,
    div_rn (.finite a ha) .negInf = .finite 0 ArithModelAux.isFloat64_zero
  div_rn_posInf_fin_ne : ∀ b hb, b ≠ 0 →
    div_rn .posInf (.finite b hb) = if 0 < b then .posInf else .negInf
  div_rn_negInf_fin_ne : ∀ b hb, b ≠ 0 →
    div_rn .negInf (.finite b hb) = if 0 < b then .negInf else .posInf
  div_rn_posInf_zero : ∀ hb,
    div_rn .posInf (.finite 0 hb) = .posInf ∨ div_rn .posInf (.finite 0 hb) = .negInf
  div_rn_negInf_zero : ∀ hb,
    div_rn .negInf (.finite 0 hb) = .posInf ∨ div_rn .negInf (.finite 0 hb) = .negInf
  div_rn_posInf_posInf : div_rn .posInf .posInf = .nan
  div_rn_posInf_negInf : div_rn .posInf .negInf = .nan
  div_rn_negInf_posInf : div_rn .negInf .posInf = .nan
  div_rn_negInf_negInf : div_rn .negInf .negInf = .nan
  sqrt_rn_eq : ∀ a, sqrt_rn a = match a with
    | .finite x _ => if 0 ≤ x then roundRNVal rn rn_mem (Real.sqrt x) else .nan
    | .posInf => .posInf
    | .negInf => .nan
    | .nan => .nan
  rn32_mem : ∀ x : ℝ, IsFloat32Unbounded (rn32 x)
  rn32_nearest : ∀ x f : ℝ, IsFloat32Unbounded f → |rn32 x - x| ≤ |f - x|
  rn32_tie_even : ∀ x f : ℝ, IsFloat32Unbounded f → |f - x| = |rn32 x - x| → f ≠ rn32 x →
    IsEvenFloat32Unbounded (rn32 x)

inductive PosRUExpr where
  | leaf (z : Float64Val)
  | add (e₁ e₂ : PosRUExpr)
  | mul (e₁ e₂ : PosRUExpr)
  | fma (e₁ e₂ e₃ : PosRUExpr)

def PosRUExpr.evalExact : PosRUExpr → ℝ
  | .leaf z => z.val
  | .add e₁ e₂ => e₁.evalExact + e₂.evalExact
  | .mul e₁ e₂ => e₁.evalExact * e₂.evalExact
  | .fma e₁ e₂ e₃ => e₁.evalExact * e₂.evalExact + e₃.evalExact

def PosRUExpr.evalRU (M : ArithModel) : PosRUExpr → Float64Val
  | .leaf z => z
  | .add e₁ e₂ => M.add_ru (e₁.evalRU M) (e₂.evalRU M)
  | .mul e₁ e₂ => M.mul_ru (e₁.evalRU M) (e₂.evalRU M)
  | .fma e₁ e₂ e₃ => M.fma_ru (e₁.evalRU M) (e₂.evalRU M) (e₃.evalRU M)

def PosRUExpr.AllLeavesNonneg : PosRUExpr → Prop
  | .leaf z => ∀ x hx, z = .finite x hx → 0 ≤ x
  | .add e₁ e₂ => e₁.AllLeavesNonneg ∧ e₂.AllLeavesNonneg
  | .mul e₁ e₂ => e₁.AllLeavesNonneg ∧ e₂.AllLeavesNonneg
  | .fma e₁ e₂ e₃ => e₁.AllLeavesNonneg ∧ e₂.AllLeavesNonneg ∧ e₃.AllLeavesNonneg

def PosRUExpr.AllFin (M : ArithModel) : PosRUExpr → Prop
  | .leaf z => z.IsFin
  | .add e₁ e₂ => ((PosRUExpr.add e₁ e₂).evalRU M).IsFin ∧ e₁.AllFin M ∧ e₂.AllFin M
  | .mul e₁ e₂ => ((PosRUExpr.mul e₁ e₂).evalRU M).IsFin ∧ e₁.AllFin M ∧ e₂.AllFin M
  | .fma e₁ e₂ e₃ =>
      ((PosRUExpr.fma e₁ e₂ e₃).evalRU M).IsFin ∧ e₁.AllFin M ∧ e₂.AllFin M ∧ e₃.AllFin M

inductive DotTree where
  | prod (a b : Float64Val)
  | add (t₁ t₂ : DotTree)
  | fma (a b : Float64Val) (t : DotTree)

def DotTree.leaves : DotTree → ℕ
  | .prod _ _ => 1
  | .add t₁ t₂ => t₁.leaves + t₂.leaves
  | .fma _ _ t => t.leaves + 1

def DotTree.evalExact : DotTree → ℝ
  | .prod a b => a.val * b.val
  | .add t₁ t₂ => t₁.evalExact + t₂.evalExact
  | .fma a b t => a.val * b.val + t.evalExact

def DotTree.evalAbs : DotTree → ℝ
  | .prod a b => |a.val * b.val|
  | .add t₁ t₂ => t₁.evalAbs + t₂.evalAbs
  | .fma a b t => |a.val * b.val| + t.evalAbs

def DotTree.evalRN (M : ArithModel) : DotTree → Float64Val
  | .prod a b => M.mul_rn a b
  | .add t₁ t₂ => M.add_rn (t₁.evalRN M) (t₂.evalRN M)
  | .fma a b t => M.fma_rn a b (t.evalRN M)

def DotTree.AllFin (M : ArithModel) : DotTree → Prop
  | .prod a b => ((DotTree.prod a b).evalRN M).IsFin ∧ a.IsFin ∧ b.IsFin
  | .add t₁ t₂ => ((DotTree.add t₁ t₂).evalRN M).IsFin ∧ t₁.AllFin M ∧ t₂.AllFin M
  | .fma a b t => ((DotTree.fma a b t).evalRN M).IsFin ∧ a.IsFin ∧ b.IsFin ∧ t.AllFin M

structure OutsideFacts (M : ArithModel) : Prop where

  out1_card :
    (∀ a b, M.add_rn a b = ieeeAdd (roundRNVal M.rn M.rn_mem) a b) ∧
    (∀ a b, M.sub_rn a b = ieeeAdd (roundRNVal M.rn M.rn_mem) a b.neg) ∧
    (∀ a b, M.mul_rn a b = ieeeMul (roundRNVal M.rn M.rn_mem) a b) ∧
    (∀ a b c, M.fma_rn a b c = ieeeFma (roundRNVal M.rn M.rn_mem) a b c) ∧
    (∀ a b, M.add_ru a b = ieeeAdd (roundRUVal M.ru M.ru_mem) a b) ∧
    (∀ a b, M.mul_ru a b = ieeeMul (roundRUVal M.ru M.ru_mem) a b) ∧
    (∀ a b c, M.fma_ru a b c = ieeeFma (roundRUVal M.ru M.ru_mem) a b c) ∧
    (∀ a ha b hb, b ≠ 0 →
      M.div_rn (.finite a ha) (.finite b hb) = roundRNVal M.rn M.rn_mem (a / b)) ∧
    (∀ a ha, 0 ≤ a →
      M.sqrt_rn (.finite a ha) = roundRNVal M.rn M.rn_mem (Real.sqrt a)) ∧
    (∀ n : ℤ, |n| ≤ (2 : ℤ) ^ 53 - 1 → IsFloat64 (n : ℝ))

  out2_compiler : True

  out3_memory_order : True

  out4_triton : True

  out5_processor :
    (∀ q : ℚ, IsFloat64Unbounded (M.rn (q : ℝ)) ∧
      ∀ f : ℝ, IsFloat64Unbounded f → |M.rn (q : ℝ) - (q : ℝ)| ≤ |f - (q : ℝ)|) ∧
    (∀ a ha b hb, b ≠ 0 →
      M.div_rn (.finite a ha) (.finite b hb) = roundRNVal M.rn M.rn_mem (a / b)) ∧
    (∀ a ha, 0 ≤ a →
      M.sqrt_rn (.finite a ha) = roundRNVal M.rn M.rn_mem (Real.sqrt a))

  out6_torch_numpy :
    ∀ a b : ℝ, IsFloat64 a → IsFloat64 b → b ≠ 0 →
      (2 : ℝ) ^ (-1022 : ℤ) ≤ |1 / b| →
      (2 : ℝ) ^ (-1022 : ℤ) ≤ |a * M.rn (1 / b)| →
      |M.rn (a * M.rn (1 / b)) - a / b| ≤ (2 * u + u ^ 2) * |a / b|

  out7_arb_flint :
    (∃ flt : ℝ → ℝ, ∀ y : ℝ,
      ((2 : ℝ) ^ (-1022 : ℤ) ≤ |y| → |flt y - y| ≤ 2 * u * |y|) ∧
      (|y| < (2 : ℝ) ^ (-1022 : ℤ) → |flt y - y| ≤ etaMin)) ∧
    (∀ m : ℝ, IsFloat64Unbounded (M.rn m) ∧
      ∀ f : ℝ, IsFloat64Unbounded f → |M.rn m - m| ≤ |f - m|)

  out8_nvidia_matmul :
    ∀ (N : ℕ) (a b : Fin N → Float64Val), 0 < N →
      ∃ t : DotTree,
        t.leaves = N ∧
        t.evalExact = ∑ i, (a i).val * (b i).val ∧
        t.evalAbs = ∑ i, |(a i).val * (b i).val|

  out9_longdouble : ∃ uLD : ℝ, 0 < uLD ∧ uLD ≤ u

  out10_lib_funcs :
    (∃ cosImpl : ℝ → ℝ, ∀ x ∈ Set.Icc (0 : ℝ) (Real.pi / 4),
      |cosImpl x - Real.cos x| ≤ (1 : ℝ) / 10 ^ 13) ∧
    (∃ sinImpl cosImpl expImpl logImpl : ℝ → ℝ, ∀ x : ℝ,
      |sinImpl x - Real.sin x| ≤ 4 * u * |Real.sin x| ∧
      |cosImpl x - Real.cos x| ≤ 4 * u * |Real.cos x| ∧
      |expImpl x - Real.exp x| ≤ 4 * u * |Real.exp x| ∧
      |logImpl x - Real.log x| ≤ 4 * u * |Real.log x|)

  out11_hashes : True

  out12_storage_transport : True

  out13_multi_device : True

  out14_python_numpy_flint :
    (∀ k : ℕ, M.rn ((-1 : ℝ) ^ k) = (-1 : ℝ) ^ k) ∧
    (∃ fltInt : ℤ → ℝ, ∀ n : ℤ, ∃ ρ : ℝ,
      (1 - u) ^ 3 ≤ ρ ∧ ρ ≤ (1 - u) ^ (-3 : ℤ) ∧ fltInt n = (n : ℝ) * ρ) ∧
    (∀ (a : ℝ) (ha : IsFloat64 a),
      M.mul_rn (.finite a ha) (.finite a ha) = roundRNVal M.rn M.rn_mem (a * a))

  out15_einsum3 : True

structure RealBall where
  hi : Float64Val
  lo : Float64Val
  rad : Float64Val

structure ComplexBall where
  hi : Float64Val
  lo : Float64Val
  ihi : Float64Val
  ilo : Float64Val
  rad : Float64Val

def sumExact (M : ArithModel) (a b : Float64Val) : Float64Val × Float64Val :=
  let s := M.add_rn a b
  let bv := M.sub_rn s a
  let av := M.sub_rn s bv
  let e := M.add_rn (M.sub_rn a av) (M.sub_rn b bv)
  (s, e)

def sumExactOrdered (M : ArithModel) (a b : Float64Val) : Float64Val × Float64Val :=
  let s := M.add_rn a b
  let e := M.sub_rn b (M.sub_rn s a)
  (s, e)

def prodExact (M : ArithModel) (a b : Float64Val) : Float64Val × Float64Val :=
  let p := M.mul_rn a b
  let e := M.fma_rn a b p.neg
  (p, e)

noncomputable def magReal (a : RealBall) : Float64Val := a.hi.abs

noncomputable def magComplex (M : ArithModel) (a : ComplexBall) : Float64Val :=
  M.add_ru a.hi.abs a.ihi.abs

noncomputable def midBound (M : ArithModel) (m : Float64Val) : Float64Val :=
  M.fma_ru m float64Pow2Neg52 m

noncomputable def ballBoundReal (M : ArithModel) (a : RealBall) : Float64Val :=
  M.add_ru (midBound M (magReal a)) a.rad

noncomputable def ballBoundComplex (M : ArithModel) (a : ComplexBall) : Float64Val :=
  M.add_ru (midBound M (magComplex M a)) a.rad

def SizeCond (h l r : ℝ) : Prop :=
  IsFloat64 h ∧ IsFloat64 l ∧ IsFloat64 r ∧ 0 ≤ r ∧
    (|l| ≤ u * |h| ∨
      ∃ g m M : ℤ, 0 ≤ g ∧ 1 ≤ m ∧
        |h| = (M : ℝ) * (2 : ℝ) ^ g * etaMin ∧
        |l| = (m : ℝ) * (2 : ℝ) ^ g * etaMin ∧
        max (2 * m - 2) 1 * (2 : ℤ) ^ 52 + 1 ≤ M ∧
        (2 : ℝ) ^ g * (2 : ℝ) ^ (-1000 : ℤ) ≤ r)

def ValidPart (hc lc : Float64Val) (r xc : ℝ) : Prop :=
  match hc, lc with
  | .finite h _, .finite l _ => SizeCond h l r
  | .finite _ _, _ => False
  | .posInf, .finite _ _ => -r ≤ xc
  | .negInf, .finite _ _ => xc ≤ r
  | _, _ => True

def partErrSq (hc lc : Float64Val) (xc : ℝ) : ℝ :=
  match hc, lc with
  | .finite h _, .finite l _ => (xc - h - l) ^ 2
  | _, _ => 0

def ValidRealBall (a : RealBall) (x : ℝ) : Prop :=
  match a.rad with
  | .finite r _ =>
      0 ≤ r ∧
      match a.hi, a.lo with
      | .finite h _, .finite l _ => SizeCond h l r ∧ |x - (h + l)| ≤ r
      | .finite _ _, _ => False
      | .posInf, .finite _ _ => -r ≤ x
      | .negInf, .finite _ _ => x ≤ r
      | _, _ => True
  | _ => True

def ValidComplexBall (a : ComplexBall) (x : ℂ) : Prop :=
  match a.rad with
  | .finite r _ =>
      0 ≤ r ∧
      ValidPart a.hi a.lo r x.re ∧
      ValidPart a.ihi a.ilo r x.im ∧
      partErrSq a.hi a.lo x.re + partErrSq a.ihi a.ilo x.im ≤ r ^ 2
  | _ => True

noncomputable def sizeAlpha (h l : ℝ) : ℝ :=
  if h = 0 then 0 else |l| / (u * |h|)

noncomputable def sizeExcess (h l : ℝ) : ℝ :=
  max (sizeAlpha h l - 1) 0

noncomputable def complexMagExact (h₁ h₂ : ℝ) : ℝ := |h₁| + |h₂|

noncomputable def complexExcess (h₁ l₁ h₂ l₂ : ℝ) : ℝ :=
  sizeExcess h₁ l₁ * |h₁| + sizeExcess h₂ l₂ * |h₂|

def ARITH_MODEL_NONEMPTY : Prop := Nonempty ArithModel

def OUTSIDE_FACTS_SATISFIABLE : Prop := ∃ M : ArithModel, OutsideFacts M

def SUP_26 : Prop :=
  ∀ (rn : ℝ → ℝ),
    (∀ x : ℝ, IsFloat64Unbounded (rn x)) →
    (∀ x f : ℝ, IsFloat64Unbounded f → |rn x - x| ≤ |f - x|) →
    ∀ a b : ℝ, IsFloat64Unbounded a → IsFloat64Unbounded b →
      let p := rn (a + b)
      let q := rn (p - a)
      let r := rn (p - q)
      let e := rn (rn (a - r) + rn (b - q))
      p + e = a + b ∧
      ((|b| ≤ |a| ∨ a = 0) → p + rn (b - rn (p - a)) = a + b)

def RND_01 : Prop :=
  ∀ (M : ArithModel),
    (Monotone M.rn ∧
      (∀ x : ℝ, M.rn (-x) = -M.rn x) ∧
      (∀ f : ℝ, IsFloat64Unbounded f → M.rn f = f) ∧
      (∀ x f : ℝ, IsFloat64Unbounded f → |M.rn x - x| ≤ |f - x|)) ∧
    (∀ (k m : ℤ), (-1074 : ℤ) ≤ k → |(m : ℝ) * (2 : ℝ) ^ k| ≤ (2 : ℝ) ^ (k + 53) →
      IsFloat64Unbounded ((m : ℝ) * (2 : ℝ) ^ k)) ∧
    (∀ (j : ℤ) (x : ℝ), (-1022 : ℤ) ≤ j → |x| ≤ (2 : ℝ) ^ (j + 1) →
      |M.rn x - x| ≤ u * (2 : ℝ) ^ j) ∧
    (∀ x : ℝ,
      (((2 : ℝ) ^ (-1022 : ℤ) ≤ |x| ∨ x = 0) → |M.rn x - x| ≤ u * |x|) ∧
      |M.rn x - x| ≤ max (u * |x|) (etaMin / 2)) ∧
    (∀ a b : ℝ, IsFloat64Unbounded a → IsFloat64Unbounded b →
      let d := a + b - M.rn (a + b)
      IsFloat64Unbounded d ∧
      |d| ≤ min |a| |b| ∧
      |d| ≤ u * |a + b| ∧
      |d| ≤ u * |M.rn (a + b)| ∧
      (|a + b| ≤ (2 : ℝ) ^ (-1021 : ℤ) → d = 0))

def RND_02 : Prop :=
  ∀ (M : ArithModel),
    (Monotone M.ru ∧
      (∀ x : ℝ, x ≤ M.ru x) ∧
      (∀ x : ℝ, 0 < x → 0 < M.ru x) ∧
      M.ru 0 = 0) ∧
    (∀ (e : PosRUExpr), e.AllLeavesNonneg →
      ∀ (y : ℝ) (hy : IsFloat64 y), e.evalRU M = .finite y hy →
        e.AllFin M ∧ e.evalExact ≤ y ∧ (y = 0 → e.evalExact = 0))

def RND_03 : Prop :=
  ∀ (M : ArithModel) (h : ℝ) (j : ℤ),
    IsFloat64Unbounded h →
    ((∃ m : ℤ, h * (2 : ℝ) ^ j = (m : ℝ) * etaMin) ∨
      (2 : ℝ) ^ (-1022 : ℤ) ≤ |h * (2 : ℝ) ^ j|) →
    IsFloat64Unbounded (h * (2 : ℝ) ^ j) ∧ M.rn (h * (2 : ℝ) ^ j) = h * (2 : ℝ) ^ j

def RND_04 : Prop :=
  ∀ (M : ArithModel) (a b : Float64Val),
    (let p := sumExact M a b
     ((¬p.1.IsFin ∨ ¬a.IsFin ∨ ¬b.IsFin) → ¬p.2.IsFin) ∧
     (∀ s hs e he, p = (.finite s hs, .finite e he) →
        ∃ (av : ℝ) (ha : IsFloat64 av) (bv : ℝ) (hb : IsFloat64 bv),
          a = .finite av ha ∧ b = .finite bv hb ∧
          s = M.rn (av + bv) ∧ s + e = av + bv ∧ |e| ≤ u * |s|) ∧
     (∀ av ha bv hb s hs, a = .finite av ha → b = .finite bv hb →
        p.1 = .finite s hs → |bv| < omegaMax → p.2.IsFin)) ∧
    ((∀ av ha bv hb, a = .finite av ha → b = .finite bv hb → |bv| ≤ |av| ∨ av = 0) →
     let p := sumExactOrdered M a b
     ((¬p.1.IsFin ∨ ¬a.IsFin ∨ ¬b.IsFin) → ¬p.2.IsFin) ∧
     (∀ s hs e he, p = (.finite s hs, .finite e he) →
        ∃ (av : ℝ) (ha : IsFloat64 av) (bv : ℝ) (hb : IsFloat64 bv),
          a = .finite av ha ∧ b = .finite bv hb ∧
          s = M.rn (av + bv) ∧ s + e = av + bv ∧ |e| ≤ u * |s|) ∧
     (∀ av ha bv hb s hs, a = .finite av ha → b = .finite bv hb →
        p.1 = .finite s hs → p.2.IsFin))

def RND_05 : Prop :=
  ∀ (M : ArithModel) (a b : ℝ), IsFloat64 a → IsFloat64 b → IsFloat64 (M.rn (a * b)) →
    let p := M.rn (a * b)
    let ρ := a * b - p
    let f := M.rn (a * b - p)
    |ρ| ≤ u * |a * b| + etaMin / 2 ∧
    ((a * b = 0 ∨ (2 : ℝ) ^ (-969 : ℤ) ≤ |a * b|) → f = ρ) ∧
    |f - ρ| ≤ etaMin / 2 ∧
    (|a * b| < (2 : ℝ) ^ (-1022 : ℤ) → f = 0)

def RND_06 : Prop :=
  ∀ (M : ArithModel) (t : DotTree),
    (t.leaves : ℝ) * u ≤ 1 / 2 →
    ∀ (x' : ℝ) (hx' : IsFloat64 x'), t.evalRN M = .finite x' hx' →
      t.AllFin M ∧
      |x' - t.evalExact| ≤
        ((1 + u) ^ t.leaves - 1) * t.evalAbs +
          (t.leaves : ℝ) * etaMin * (1 + u) ^ t.leaves / 2 ∧
      (1 + u) ^ t.leaves - 1 ≤ (t.leaves : ℝ) * u / (1 - (t.leaves : ℝ) * u)

def RND_07 : Prop :=
  (∀ h l r : ℝ, SizeCond h l r →
    |l| ≤ (2 - u) * u * |h| ∧
    |l| - u * |h| ≤ (2 : ℝ) ^ (-74 : ℤ) * r ∧
    (h = 0 → l = 0) ∧
    (∀ r' : ℝ, IsFloat64 r' → r ≤ r' → SizeCond h l r') ∧
    SizeCond (-h) (-l) r) ∧
  (∀ h₁ l₁ h₂ l₂ ra : ℝ, SizeCond h₁ l₁ ra → SizeCond h₂ l₂ ra →
    let xMid : ℂ := ⟨h₁ + l₁, h₂ + l₂⟩
    let ma := complexMagExact h₁ h₂
    complexExcess h₁ l₁ h₂ l₂ ≤ (2 : ℝ) ^ (-20 : ℤ) * ra ∧
    ‖xMid‖ ≤ (|h₁| + |l₁|) + (|h₂| + |l₂|) ∧
    (|h₁| + |l₁|) + (|h₂| + |l₂|) ≤ (1 + 2 * u - u ^ 2) * ma)

def RND_08 : Prop :=
  ∀ (M : ArithModel),
    (∀ (a : RealBall) (x : ℝ), ValidRealBall a x →
      (∀ Av hAv, midBound M (magReal a) = .finite Av hAv →
        ∃ h hv, a.hi = .finite h hv ∧ (1 + 2 * u) * |h| ≤ Av ∧
          (∀ r hr, a.rad = .finite r hr →
            ∃ l hl, a.lo = .finite l hl ∧ |h + l| + u ^ 2 * |h| ≤ (1 + 2 * u) * |h|)) ∧
      (∀ Bv hBv, ballBoundReal M a = .finite Bv hBv →
        ∃ h hv l hl r hr,
          a.hi = .finite h hv ∧ a.lo = .finite l hl ∧ a.rad = .finite r hr ∧ |x| ≤ Bv)) ∧
    (∀ (a : ComplexBall) (x : ℂ), ValidComplexBall a x →
      (∀ Av hAv, midBound M (magComplex M a) = .finite Av hAv →
        ∃ h₁ hv₁ h₂ hv₂, a.hi = .finite h₁ hv₁ ∧ a.ihi = .finite h₂ hv₂ ∧
          (1 + 2 * u) * complexMagExact h₁ h₂ ≤ Av ∧
          (∀ r hr, a.rad = .finite r hr →
            ∃ l₁ hl₁ l₂ hl₂, a.lo = .finite l₁ hl₁ ∧ a.ilo = .finite l₂ hl₂ ∧
              ‖(⟨h₁ + l₁, h₂ + l₂⟩ : ℂ)‖ + u ^ 2 * complexMagExact h₁ h₂ ≤
                (1 + 2 * u) * complexMagExact h₁ h₂)) ∧
      (∀ Bv hBv, ballBoundComplex M a = .finite Bv hBv →
        ∃ h₁ hv₁ l₁ hl₁ h₂ hv₂ l₂ hl₂ r hr,
          a.hi = .finite h₁ hv₁ ∧ a.lo = .finite l₁ hl₁ ∧
          a.ihi = .finite h₂ hv₂ ∧ a.ilo = .finite l₂ hl₂ ∧
          a.rad = .finite r hr ∧ ‖x‖ ≤ Bv))

end NSOrbit
