# What each part has to prove

**State.** All parts are complete. `Exp.lean` and `SinCos.lean` prove the two theorems; the eighteen rows are in `Rows.lean`, `RowsReal.lean`, `RowsAngle.lean`, `RowsComplexFun.lean` and `RowsComplexAlg.lean`; `All.lean` joins them. The text below is the plan from before the proofs, with the file names brought up to date.

All definitions and all statements are Lean text in `Kernel.lean`; the tools for pairs are in `Pairs.lean`. This page lists the propositions of each part, what may be used, and where the difficulties are. The names of the statements are the names in `Kernel.lean` (namespace `Common.FunctionCheck`).

`M : ArithModel` is the rounded arithmetic, explicit in every definition. There are no other hypotheses than those written in the propositions.

| file | imports | proves |
|---|---|---|
| `Exp.lean` | `Kernel` | `theorem theoremE (M : ArithModel) : TheoremE M` |
| `SinCos.lean` | `Kernel` | `theorem theoremSC (M : ArithModel) : TheoremSC M` |
| `Rows.lean` | `Kernel` | eight rows of the table below, from `(hE : TheoremE M)` and `(hS : TheoremSC M)`: `row_exp`, `row_cosh`, `row_log`, `row_log2`, `row_sin`, `row_cos`, `row_tan`, `row_modulus`; helper lemmas |
| `RowsReal.lean` | `Rows` | `row_log1p`, `row_pow` |
| `RowsAngle.lean` | `Rows` | `row_angle`, `row_acos`, `row_asin` |
| `RowsComplexFun.lean` | `Rows` | `row_cexp`, `row_csin`, `row_csqrt` |
| `RowsComplexAlg.lean` | `Rows` | `row_cmul`, `row_cdiv` |

One file `All.lean` imports all of them and applies the rows to `theoremE M` and `theoremSC M`. Nothing else is needed to join the parts: the rows use the two propositions word for word.

## What is there

From `Pairs.lean`:

| name | content |
|---|---|
| `Pr`, `Pr.val`, `Pr.Ok`, `Pr.of x` | a pair, its number `h + l`; `Ok`: both finite and `\|l\| ≤ u \|h\|`; the pair `(x, 0)` |
| `fc_sum_of_fin`, `fc_sum_of_l`, `fc_sum_ok` | `(fc_sum M a b).val = a.val + b.val` |
| `fc_prod_of_fin`, `fc_prod_ok` | the product up to `η/2`, exact if it is 0 or at least `2^-969` |
| `padd_of_fin`, `padd_ok` | Lemma A: `4 u² (\|a\| + \|b\|)` |
| `pmul_of_fin`, `pmul_ok` | Lemma M: `8 u² \|ab\| + 2 η` |
| `proot_ok`, `proot_zero` | Lemma R: `10 u² √a` for `2^-900 ≤ a.h ≤ 2^1000`; the root of 0 |
| `Near`, `Coef ρ cs gs`, `poly gs z` | pairs `cs` for exact coefficients `gs` with ratio at most `ρ`; the exact polynomial |
| `horner_ok`, `abs_poly_le`, `abs_poly_sub_le` | the Horner lemma: error `K u² \|g_0\|`; the size of the polynomial; the change when `z` changes |
| `Pr.abs_h_le_val`, `Pr.abs_val_le_h`, `Pr.abs_h_sub_val` | from `h` to `h + l` and back |
| `add_fin`, `sub_fin`, `mul_fin`, `fma_fin`, `div_fin`, `fma_err`, `div_err` | one rounded operation: finite, and its error |

`..._ok` goes forward (finite arguments of moderate size, so the result is finite). `..._of_fin` goes backward: from `(…).h.IsFin` alone it gives finite arguments and the bound. The rows need the backward form wherever the value `y` of the card enters, because nothing bounds `y`.

From `Kernel.lean`: `need_of_claim` (a passed entry has an error of at most `k u`), `lit_exact`, `lit_int`, `dbl_exact`, `fc_pow2_exact` (constants without rounding), `rint_spec`, `abs_sub_rintZ_le`, `fc_E_neg_fst` (opposite `k` for `-x`), `quotient_of_le` (from `v ≤ lim` to finite numbers), `judge_pass`, `feq_zero_iff`.

## Part Exp

```lean
def TheoremE : Prop := ∀ x : Pr, x.Ok → |x.h.val| ≤ 746 →
  (fc_E M x).2.Ok ∧ |(fc_E M x).1| ≤ 1077 ∧
  |1 + (fc_E M x).2.val - Real.exp x.val * (2 : ℝ) ^ (-(fc_E M x).1)| ≤ (2 : ℝ) ^ (-96 : ℤ) ∧
  ((fc_E M x).1 = 0 →
    |(fc_E M x).2.val - (Real.exp x.val - 1)| ≤ (2 : ℝ) ^ (-95 : ℤ) * |Real.exp x.val - 1| + 2 * etaMin) ∧
  |x.val - (fc_E M x).1 * Real.log 2| ≤ 35 / 100 ∧
  ((fc_E M x).1 ≠ 0 → 34 / 100 ≤ |x.val|)
```

1. *The constants.* `|LN2_1 + LN2_2 + LN2_3 - ln 2| ≤ 2^-138` as a statement on fractions. Mathlib has `ln 2` to 10 digits only; the series `Real.hasSum_log_sub_log_of_abs_lt_one` at `x = 1/3` gives more (about 44 terms). `Coef (1/2) (coefs M cExp) [1, 1/2, 1/6, ...]` for the coefficients. The bound `2^-200 ≤ |g|` in `Near` holds with a wide margin.
2. *The reduction.* `k L1` has at most 42 + 11 bits and `k L2` 40 + 11, so both products are exact. For `k = 0` all steps are exact and `r.val = x.val`: this is needed for the relative claim, and Lemma A alone does not give it.
3. *Horner* with `ρ = 1/2`, `Z = 35/100` (a little more for the computed `r`), `G = 1.22`, `K = 9.6`.
4. *The rest of the series* after 20 terms: `Real.exp_bound'` or a sum of a geometric series. The margin of the relative claim is small here: `2.14·10^-29` of `2.52·10^-29`.

## Part SinCos

```lean
def TheoremSC : Prop := ∀ x : Float64Val, x.IsFin → |x.val| ≤ 2 ^ 20 → ∀ S C : Pr, fc_SC M x = some (S, C) →
  S.Ok ∧ C.Ok ∧
  |S.val - Real.sin x.val| ≤ (2 : ℝ) ^ (-100 : ℤ) * |Real.sin x.val| + (2 : ℝ) ^ (-130 : ℤ) ∧
  |C.val - Real.cos x.val| ≤ (2 : ℝ) ^ (-100 : ℤ) * |Real.cos x.val| + (2 : ℝ) ^ (-130 : ℤ) ∧
  |S.val - Real.sin x.val| ≤ (2 : ℝ) ^ (-68 : ℤ) * |Real.sin x.val| ∧
  |C.val - Real.cos x.val| ≤ (2 : ℝ) ^ (-68 : ℤ) * |Real.cos x.val| ∧
  (|x.val| ≤ 785 / 1000 → |S.val - Real.sin x.val| ≤ (2 : ℝ) ^ (-100 : ℤ) * |Real.sin x.val| ∧
    |C.val - Real.cos x.val| ≤ (2 : ℝ) ^ (-100 : ℤ) * |Real.cos x.val|) ∧
  (x.val ≠ 0 → Real.sin x.val ≠ 0) ∧ Real.cos x.val ≠ 0 ∧
  (|x.val| < (2 : ℝ) ^ (-900 : ℤ) → S = Pr.of x ∧ C = Pr.of float64One)
```

1. *The constants.* `|PIO2_1 + ... + PIO2_4 - π/2| ≤ 2^-152`. Mathlib has `π` to 20 digits; its Machin formula `Real.four_mul_arctan_inv_5_sub_arctan_inv_239` with `Real.hasSum_arctan` gives more. `Coef (1/6)` for the sine, `Coef (1/2)` for the cosine.
2. *The reduction.* `n P1`, `n P2`, `n P3` have at most 51, 52, 48 bits; `|n| < 2^20`. Then `s1` is exact.
3. *Horner.* Sine: `ρ = 1/6`, `Z = 0.6172`, `G = 1.12`, `K = 7.4`. Cosine: `ρ = 1/2`, `Z = 0.6172`, `G = 1.45`, `K = 15.4`. The argument `z` is the computed square; `abs_poly_sub_le` pays for the difference to the exact one.
4. *Not zero.* `x` is a fraction, so `irrational_pi` gives `sin x ≠ 0` for `x ≠ 0`, and `cos x ≠ 0`.
5. *Small arguments* (`|x| < 2^-32`). Split at `2^-600`: below, `x²` is rounded to 0; above, `η` is nothing beside `2^-100 |x|`. The last clause (`2^-900`) is an equality of doubles; the row `tan` needs it, see below.

## Part Rows

Each proposition speaks of the whole case of `fc_eval`: code `pass` gives claim (V), code `byLoss` the loss near 0, code `notFinite` the reason for a value that is not finite.

| theorem | proposition | function of the script |
|---|---|---|
| `row_exp` | `RowExp M` | `exp` |
| `row_cosh` | `RowCosh M` | `cosh` |
| `row_log`, `row_log1p`, `row_log2` | `RowLog M`, `RowLog1p M`, `RowLog2 M` | `log`, `log1p`, `log2` |
| `row_pow` | `RowPow M` | `pow` |
| `row_sin`, `row_cos`, `row_tan` | `RowSin M`, `RowCos M`, `RowTan M` | `sin`, `cos`, `tan` |
| `row_modulus` | `RowModulus M` | `abs` of a complex number, `hypot` |
| `row_angle` | `RowAngle M` | `atan2`, `angle` |
| `row_acos`, `row_asin` | `RowAcos M`, `RowAsin M` | `acos`, `asin` |
| `row_cexp`, `row_csin`, `row_csqrt` | `RowCexp M`, `RowCsin M`, `RowCsqrt M` | complex `exp`, `sin` and `cos`, `sqrt` |
| `row_cmul`, `row_cdiv` | `RowCmul M`, `RowCdiv M` | complex product; quotient and `1/c` |

The form of each theorem: `theorem row_exp (hE : TheoremE M) : RowExp M`, with `(hS : TheoremSC M)` where the kernel calls `fc_SC`. `row_modulus`, `row_log2`, `row_csqrt`, `row_cmul`, `row_cdiv` need neither.

Tools in `Rows.lean`:
- `fc_ldexp`: if `fc_ldexp M y n` is finite and `|n| ≤ 2900`, then `y` is finite and the result is `y 2^n` up to `η`; it is `y 2^n` exactly if `|y 2^n| ≥ 2^-1022` or `y = 0`. And forward: finite if `|y 2^n| ≤ 2^1000`.
- `size_of`: relative error of a few `u`, besides an absolute error that is nothing beside `2^-64`.
- `fc_forward`: one lemma for `exp`, `cosh`, `sin`, `cos`, `pow`. The exactness of `y - R.h` is not needed: one more rounding costs `u²`.
- `fc_angle`: one lemma for `atan2`, `acos`, `asin`, from pairs `X`, `Y` near `ρ cos θ`, `ρ sin θ`.

Places where care is needed:
- `tan` for `|x| < 2^-1000`: the `2 η` of Lemma M is not small beside `|x|`. There `S = (x, 0)`, `C = (1, 0)` by the last clause of `TheoremSC`, and `pmul (y, 0) (1, 0)` is `(y, 0)` exactly.
- `pow`: nothing bounds the guess `y0`. If `|y0| > 746`, then `|k| > 1075`, and `xs` is not in `[1/2, 2]`. `delta_log` then gives `+∞`, and the entry stays open.
- `cosh`: `ref_cosh` scales `E(-|x|)` with the `k` of `E(|x|)`. This is right by `fc_E_neg_fst`.
- `div_rn` by a number that is not finite gives a finite 0, so finiteness goes backward through the numerator only. The divisors are `R.h`, `xs`, `X.h`, a size, or `|y|`; show first that they are finite and not 0.

## What is not in the model

Three names differ. The kernel's function `over` is called `against` in Lean, `exact` is `exactly`, `unsettled()` is `open_`: the first two names are words of Lean. Missing are:

- The loading of the numbers (`fc_load`: places, signs, conjugation), the counting (`fc_run_one`), the field `tiny`.
- The comparison of equal bits for real operations (the codes from `F_ADD` on). It proves nothing by itself; it says that two doubles are equal.
- The sign of zero. Three functions read it with `signbit`; there the sign bits are arguments of the definition.
- The conversion `(int)kd` for `|kd| ≥ 2^31` or a `kd` that is not finite. In Lean the whole number is kept, and it is 0 if `kd` is not finite. In the kernel this can happen only for a guess `y0` of `pow` beyond `10^9`; on a card the conversion then stops at the largest `int`, and `xs` is out of its range as well.
- The recorder and all Python code around the kernel.

## Lemmas of `Rows.lean` for the rows in the other files

They are public (namespace `Common.FunctionCheck`). The last column is the use that was expected before those rows were proved; the proofs may differ. For instance, `log1p` has its own version of `log_end` (`log_end66`), because its logarithms can be as small as about `2^-64`.

| lemma | what it says | row |
|---|---|---|
| `zlin` | tactic: `linarith` with powers `(2 : ℝ) ^ n` hidden | all ten of the other files |
| `mkClaim` | `Claim` from `d ≤ (v (1 + a) + b) T` with small `a`, `b` | all ten of the other files |
| `claim_zero` | `Claim` with `v = 0` when the error is 0 | log1p, angle, pow |
| `vq` | a passed quotient `n / d`: all finite, and `n ≤ (v + η)(1 + 2u) d` | log1p, angle, acos, asin, cexp, csin, csqrt, cmul, cdiv |
| `judge_v`, `judge_ite` | from code `pass`: `v ≤ lim`; the test of a guarded quotient holds | log1p, angle, pow |
| `ldexp_fin`, `ldexp_ok`, `ldexp_le`, `pscale_ok` | `fc_ldexp` and `pscale`: finiteness, error up to `η`, bounds | log1p, pow, cexp, csqrt, cmul, cdiv |
| `fwd`, `fwd_ref`, `fwd_plain` | `fc_forward`: a passed `y` is near the pair, or near the true number | pow |
| `against_pass`, `against_nf` | `against`: claim for `y` against `2^k R`; what a value not finite says | pow |
| `above_huge`, `huge_from`, `huge_le` | from `above` or a large number to `Huge` | pow, cexp, csin, cmul, cdiv |
| `E_facts` | Theorem E for `1 + m`: near `e^x 2^-k`, between 0.6 and 1.6 | pow, cexp |
| `cosh_facts` | `ref_cosh` is near `cosh x 2^-k`, between 0.3 and 2 | csin |
| `small20` | the test on `2^20` gives `\|x\| ≤ 2^20` for Theorem SC | angle, acos, asin, cexp, csin |
| `size_spec` | `size_of` is the modulus up to `4u` and `2^-500` | angle, csqrt, cmul, cdiv |
| `left_spec` | `fc_left` bounds the distance of a pair of pairs from two numbers | cexp, csin, cmul, cdiv |
| `scaled` | scaling by the exponent of the larger part: both at most 2, one at least 1 | angle, csqrt, cmul, cdiv |
| `hypot_scale` | `√(p² + q²)` is that of the scaled point times `2^e` | csqrt, cmul, cdiv |
| `loss_facts` | value and size of `fc_loss` for a loss of 1 to 16 units (for `e ≤ -1022`; the loss 1/2 is not covered) | cmul, cdiv |
| `delta_spec` | `delta_log` is near `δ` with `y0 - log x = log(1 + δ)` | pow |
| `log_away`, `log1p_bound` | `log x` is not tiny for a double `x ≠ 1`; bound for `log(1 + δ)` | log1p, pow |
| `log_end` | from a passed quotient to the claim of a logarithm | pow |
| `log_first`, `log_nf`, `neg_arg`, `posInf_of`, `negInf_of` | the tests of the logarithms on the argument and on values not finite | log1p, pow |
