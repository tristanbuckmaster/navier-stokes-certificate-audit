import NSOrbit.Proofs.KitFloat

/-!
# Rounded numbers: additions to the arithmetic model

`Float64Val` is a stored 64-bit number: finite, `+∞`, `-∞` or not a number. The sign of zero is not kept.
`x.IsFin` says that `x` is finite. `x.val` is its value, and **0 if `x` is not finite**: a statement on
`x.val` means something only together with `x.IsFin`.
`M : ArithModel` is the rounded arithmetic of IEEE 754; `M.rn` and `M.ru` round a real number to nearest and
upwards. `u = 2^-53`, `etaMin = 2^-1074`, `omegaMax` is the largest finite number.
The basic facts stand in `NSOrbit.Proofs.KitFloat`. Here: numbers in the text of the program, comparisons,
and the rule that sums and products of numbers `≥ 0` never fall below 0 and are never `-∞`.
-/

open NSOrbit NSOrbit.KitFloat

/-- A decimal in the text of the program: the nearest 64-bit number. -/
noncomputable def lit (M : ArithModel) (x : ℝ) : Float64Val := roundRNVal M.rn M.rn_mem x

/-- `a < b` of IEEE 754 (false if one side is not a number). -/
def NSOrbit.Float64Val.lt : Float64Val → Float64Val → Prop
  | .finite x _, .finite y _ => x < y
  | .finite _ _, .posInf | .negInf, .finite _ _ | .negInf, .posInf => True
  | _, _ => False

/-- `a ≤ b` of IEEE 754 (false if one side is not a number). -/
def NSOrbit.Float64Val.le : Float64Val → Float64Val → Prop
  | .finite x _, .finite y _ => x ≤ y
  | .nan, _ | _, .nan => False
  | .negInf, _ | _, .posInf => True
  | _, _ => False

namespace Common

/-- A constant of moderate size is stored as a finite number, its value rounded once. -/
theorem lit_val (M : ArithModel) {x : ℝ} (hx : |x| ≤ omegaMax) : (lit M x).IsFin ∧ (lit M x).val = M.rn x := by
  have h : (lit M x).IsFin := (roundRNVal_isFin_iff M).2 (abs_rn_le_omegaMax M hx)
  exact ⟨h, roundRNVal_val M h⟩

/-! ### Numbers that are never below 0

`NonNegOrInf x`: `x` is `≥ 0`, or `+∞`, or not a number. -/

private lemma nni_rn (M : ArithModel) {x : ℝ} (hx : 0 ≤ x) : NonNegOrInf (roundRNVal M.rn M.rn_mem x) := by
  unfold roundRNVal
  split_ifs with h1 h2
  · exact ⟨by simp, fun _ => rn_nonneg M hx⟩
  · exact ⟨by simp, fun h => h.elim⟩
  · have h0 : x = 0 := le_antisymm (le_of_not_gt h2) hx
    rw [h0, rn_zero, abs_zero] at h1
    exact absurd omegaMax_nonneg h1

private lemma nni_ru (M : ArithModel) {x : ℝ} (hx : 0 ≤ x) : NonNegOrInf (roundRUVal M.ru M.ru_mem x) := by
  unfold roundRUVal
  split_ifs with h1 h2
  · exact ⟨by simp, fun _ => ru_nonneg M hx⟩
  · exact ⟨by simp, fun h => h.elim⟩
  · refine absurd ?_ h1
    rw [abs_of_nonneg (ru_nonneg M hx)]
    exact M.ru_least _ _ isFloat64Unbounded_omegaMax (le_of_not_gt h2)

private lemma nni_mul (f : ℝ → Float64Val) (hf : ∀ x, 0 ≤ x → NonNegOrInf (f x)) {a b : Float64Val}
    (ha : NonNegOrInf a) (hb : NonNegOrInf b) : NonNegOrInf (ieeeMul f a b) := by
  rcases a with ⟨x, hx⟩ | _ | _ | _ <;> rcases b with ⟨y, hy⟩ | _ | _ | _ <;>
    first
    | exact absurd rfl ha.1
    | exact absurd rfl hb.1
    | exact hf _ (mul_nonneg (ha.2 trivial) (hb.2 trivial))
    | (simp only [ieeeMul]
       split_ifs with h0 h1
       · simp [NonNegOrInf, Float64Val.IsFin]
       · simp [NonNegOrInf, Float64Val.IsFin]
       · first
         | exact absurd (lt_of_le_of_ne (ha.2 trivial) (Ne.symm h0)) h1
         | exact absurd (lt_of_le_of_ne (hb.2 trivial) (Ne.symm h0)) h1)
    | simp [NonNegOrInf, ieeeMul, Float64Val.IsFin]

private lemma nni_fma (f : ℝ → Float64Val) (hf : ∀ x, 0 ≤ x → NonNegOrInf (f x))
    (hadd : ∀ d c, NonNegOrInf d → NonNegOrInf c → NonNegOrInf (ieeeAdd f d c)) {a b c : Float64Val}
    (ha : NonNegOrInf a) (hb : NonNegOrInf b) (hc : NonNegOrInf c) : NonNegOrInf (ieeeFma f a b c) := by
  have hm := nni_mul f hf ha hb
  rcases a with ⟨x, hx⟩ | _ | _ | _ <;> rcases b with ⟨y, hy⟩ | _ | _ | _ <;> rcases c with ⟨z, hz⟩ | _ | _ | _ <;>
    first
    | exact absurd rfl ha.1
    | exact absurd rfl hb.1
    | exact absurd rfl hc.1
    | exact hf _ (add_nonneg (mul_nonneg (ha.2 trivial) (hb.2 trivial)) (hc.2 trivial))
    | exact hadd _ _ hm hc
    | simp [NonNegOrInf, ieeeFma, Float64Val.IsFin]

variable (M : ArithModel) {a b c : Float64Val}

lemma nonNegOrInf_mul_rn (ha : NonNegOrInf a) (hb : NonNegOrInf b) : NonNegOrInf (M.mul_rn a b) := by
  rw [M.mul_rn_eq]; exact nni_mul _ (fun _ => nni_rn M) ha hb

lemma nonNegOrInf_mul_ru (ha : NonNegOrInf a) (hb : NonNegOrInf b) : NonNegOrInf (M.mul_ru a b) := by
  rw [M.mul_ru_eq]; exact nni_mul _ (fun _ => nni_ru M) ha hb

lemma nonNegOrInf_fma_rn (ha : NonNegOrInf a) (hb : NonNegOrInf b) (hc : NonNegOrInf c) :
    NonNegOrInf (M.fma_rn a b c) := by
  rw [M.fma_rn_eq]
  exact nni_fma _ (fun _ => nni_rn M) (fun d c hd hc => by simpa [M.add_rn_eq] using nonNegOrInf_add_rn M hd hc) ha hb hc

lemma nonNegOrInf_fma_ru (ha : NonNegOrInf a) (hb : NonNegOrInf b) (hc : NonNegOrInf c) :
    NonNegOrInf (M.fma_ru a b c) := by
  rw [M.fma_ru_eq]
  exact nni_fma _ (fun _ => nni_ru M) (fun d c hd hc => by simpa [M.add_ru_eq] using nonNegOrInf_add_ru M hd hc) ha hb hc

end Common
