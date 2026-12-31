# cells/charges.py

On each cell the program replaces the fields of the profile by polynomial models. The differences are bounded by numbers in a data file. In the energy inequality each difference gives an extra term. This file splits these terms with inequalities 2xy ≤ υx² + y²/υ, and computes how much of the good terms they use up. These amounts are called *charges*.

The weights υ, γ, β, ell, L in these inequalities may be any positive numbers. The file chooses them (`free_numbers`). The charges go to the leaves of the cells (`cells/leaf_data.py`), the global leaf (`cells/global_leaf.py`), the outer region (`exterior/labels.py`) and the far part of the weights (`weights/tail.py`).

## Notation, constants and suppliers (used by all sections)

**Rounding.** u = 2⁻⁵³. RN is rounding to nearest double. "Within k roundings of v" means: a finite double v' ≥ 0 with v' ≥ (1−u)ᵏ·v, and v' = 0 only if v = 0. All sections need k ≤ 100; the margins below allow k ≤ 5000. Python stops with an error if a number is divided by 0 or if a power overflows. The program does not catch these errors (`cells/block_leaves.py:36`), so there is no result.

**Bounds of a cell.** All are ≥ 0; 0 if the data file has no entry.
- e_S, e_G, e_W, e_O: bounds for the error of the strain, the gradient and the two row fields of the model.
- e_b, e_X, x_D: bounds for the errors of the hold columns. They act on blocks |l| ≤ l_b only. e_b belongs to the forces. e_X bounds the error of the gradients of the forces over all harmonics; x_D bounds the part of it with |n| > J'_K. *J'_K ≤ J of the cell: test `holds/stage.py:62`.* So x_D covers all modes that are not resolved because of n.
- p_S, p_G, p_O, p_W, p_X: errors "beyond the models". In a passing run all are 0 (see *Zero* below).
- e'_S, e'_G, e'_W, e'_O: the same four bounds for the *long part*, a set of harmonics (n', l') with |n'| > 2N, with its own weights β', υ_L, υ_H. A cell has no such part or one part.
- ε_a: half the length of the interval of Ω₁ for which the result is claimed (`count/count.py:121-133`). It is a choice, not an error bound.

**Sizes of the charges.** In a run that passes the rerun `checks/underflow.py`, the numbers d₁, d₂, d₃ of `deactivated_charges` and the numbers `x_om`, `x_s`, `x_v`, `ups` of `mode_charges` are at most 10³⁰⁵. The theorems about `charges_table` (`cells/suprema_stage.md`) and `CellBlock._mode` (`cells/leaf_data.md`) need this. In Lean: `RemainderCharges.deactivated_charges.le_1e305` and `RemainderCharges.mode_charges.le_1e305` in `cells/ChargeSizes.lean`, from the assumptions of the two contracts; the contracts themselves say only finite.

**Exact numbers.** k₉ = 3/√8 and g = k₉·e_G. [low] is 1 if |l| ≤ l_b and 0 otherwise. For the long part and a mode number n put f = 1+1/β' and w = υ_L+υ_H if |n| > N, and f = β', w = υ_H if |n| ≤ N. Then

H₀(n) = f·e'_S, H₁(n) = f·k₉·e'_G, H₂(n) = 2w·e'_W², H₃(n) = 2w·e'_O², H₄(n) = 1/υ_H if |n| > N and 1/υ_L if |n| ≤ N.

Without a long part all five are 0. With several parts they are sums over the parts. Where these factors come from: `Audit/Common/CellForm.md`, step 11.

**Constants of the file.**
- RAISE (25) is the double 1+9008u.
- KAPPA_9 (27) is a double ≥ k₉. *Test: `checks/clauses.py:682, 794-796` compares its square with 9/8 in fractions.*
- KAPPA_7 (26) is a double ≥ √(7/2). *Test: `checks/clauses.py:679, 794-796`.* It is used only with classes, so never in a passing run.
- PI_BELOW (29) is the fraction 3.14159265358979, which is < π.

**Suppliers that several sections use.**
- *Arithmetic.* Python's +, −, ×, / follow IEEE 754, with gradual underflow. *Specification; `checks/underflow.py:186-187` also tries gradual underflow.* The power x ** 2 goes to the C function `pow`. We count it as 8 roundings. An error of 1000u in a square would do no harm, since the margins allow 5000 roundings. *Checked on the numbers of the computation: the program's own methods ran again on the data of all 2,548 cells, on the same model of processor and with the same C library; every number that is squared at 289, 290, 327, 329, 330, 373, 375, 403 and 405 was compared with its exact square in fractions; largest error 0.5 units in the last place to two digits (`Audit/Common/Sources.md`, L7). For other data only the manual of the library remains (`Audit/Common/Assumptions.md`, section 5: 1 unit in the last place, measured).*
- *Which powers.* All powers in the methods are powers of Python floats, whole numbers or Fractions. None is taken of an array, so rows L5 and L7 play no part. The power at 423 is exact. The squares at 71 and 73 are of 0.0, which Python returns as 0 without calling `pow`. The squares at 195, 198, 199, 208 and 325 enter only free numbers or a cap of one, so their accuracy does not matter. The squares at 208, 397 and 399 belong to classes and never run. All other squares are covered by the 1000u above.
- *Zero.* p_S = p_G = p_O = p_W = p_X = 0 on all cells. *Data check: `count/count.py:123-126`, called at `count/count.py:233`; also `checks/mode_rule.py:72`, demanded at `checks/mode_rule_stage.py:34`.*
- *No classes.* No cell has an entry `cls`, and no cell has more than one long part. *Data check: `count/models_check.py:128` with `count/models_check.py:306`; `checks/clauses.py:917-923`.*
- *Size.* Each bound is 0 or lies between 10⁻¹⁰⁰ and 10¹⁰⁰; β', υ_L, υ_H lie there and are not 0. *Test: `RemainderCharges.__init__`.* A nonzero single precision number lies between 1.4·10⁻⁴⁵ and 3.5·10³⁸ if it is finite. So all nonzero products and quotients in the formulas below lie between 2·10⁻³⁰⁰ and 5·10³⁰⁰: none of them underflows or overflows. The smallest is 2w·e'_W², the largest is the same expression.
- *The rerun.* It is a *later test* (`Audit/Common/Words.md`, section 4): what it supplies is true in a run that ended with PASS. `checks/underflow.py:104-171` calls `free_numbers`, `field_constants`, `mode_charges`, `band_charges` and `deactivated_charges` again on the host. It does so for every cell, every set of options and all blocks 0 ≤ l ≤ last block of the cell: `mode_charges` for |n| ≤ J, `band_charges` for J < |n| ≤ J+J', where J' is the largest |n'| of a harmonic. These are the modes for which the leaves call them (page `cells/leaf_data.md`: a band mode has |n| > J, and there are no extra modes). A mode is skipped only if all inputs that depend on (n,l) are equal to those of an earlier one (159-164). The inputs are the same, only `single` is replaced by a version that also refuses a result 0 from a nonzero number and results ≤ 10⁻³⁰ (174-181, 188-194). It looks at the products, quotients and powers with such a followed number, not at sums (52-86) and not at products of plain doubles or NumPy arrays (list on the page `checks/underflow.md`, section `cell_range`). A pass (206-207, demanded at `checks/underflow_stage.py:39-42`, read by `driver/stages.py:77` and `final.py:157-162`) implies: no such result is 0 when the operands are not 0, none is infinite or "not a number", all nonzero ones lie between 2⁻¹⁰²² and 10³⁰⁰. Blocks l < 0 need no rerun: all inputs at (−n, −l) are those at (n, l) (`cells/leaf_setup.py:205-214`). It makes the same numbers as the leaves (`checks/underflow.md`, section `cell_range`), with one exception: the sum in line 347 is there a chain of plain additions, and Python's `sum` may round differently in the leaves. This does no harm: the last digits of `ups` decide neither whether it is finite nor whether it is 0. There is no circle, because the rerun uses nothing that this page concludes.

"Passing run" means: also the stages `clauses` and `side_conditions` have passed. They run after `final`.

**Failed calls.** The program can catch a failed test and go on with the next block (`cells/block_leaves.py:249`, `cells/block_leaves.py:304`). For the functions of this file this is harmless. They work only on the host, so no fault word on the card is set, and a reset is not needed. They keep three tables. An entry is written only after all tests of the call have passed (237, 248, 276), and it does not depend on the block that asked.

## `single` (lines 38-40)

**Assumes.** v is a double. *Caller: all call sites are in this file (188, 189, 195, 202, 207, 209, 213-221, 303, 326); all arguments are results of operations with doubles.*

**Concludes.** One output, returned as a double. Nothing is changed.
1. It is a number of 24 bits, +∞, −∞ or "not a number".
2. For finite |v| < 2¹²⁸ − 2¹⁰³ it is the nearest number of 24 bits, in gradual underflow. It is ≥ 0 if v ≥ 0. It can be 0 for 0 < v ≤ 2⁻¹⁵⁰, and it is +∞ for v ≥ 2¹²⁸ − 2¹⁰³, where the nearest number of 24 bits is outside the format.
3. +∞ gives +∞, and "not a number" stays "not a number".

It gives no bound for v from one side. No caller needs one: all results are chosen weights. That the result is not 0 for v ≠ 0 and that it is finite is supplied by the rerun, not by this function.

**Computes.** v rounded to the nearest number in single precision.

**Why.** *Specification: conversion between the formats of IEEE 754 in NumPy; every single precision number is a double.*

**Used by.** `free_numbers` 188-221, `_row_numbers` 303, `mode_charges` 326. The rerun replaces it (`checks/underflow.py:188-194`).

**Open.** Nothing.

## `upward` (lines 43-45)

**Assumes.** v' is ≥ 0, +∞ or "not a number". *Caller: this file at 71-73, 252-257, 285, 288, 291, 298, 341, 344-359, 373-375. All arguments are sums, products and quotients of numbers ≥ 0. At 252-254 the numbers C are ≥ 0, see `field_constants`.*

**Concludes.** One output r. Nothing is changed.
1. If v' = 0, then r = 0.
2. If v' is finite, then r ≥ (1+9000u)·v', or r = +∞.
3. If v' is within k ≤ 5000 roundings of a number v ≥ 0, then r ≥ (1+3900u)·v ≥ v.
4. +∞ gives +∞, and "not a number" stays "not a number".

No lower limit for v' is needed.

**Computes.** r = RN(RN(v'·(1+9008u)) + h) with h = 10⁻³⁰⁰ if v' ≠ 0, and r = 0 if v' = 0.

**Why.** Let v' > 0 be finite and no step overflow. If v' ≥ 2⁻¹⁰⁰⁰, the product is in the normal range, and two roundings cost at most a factor (1−u)². So r ≥ (1−u)²(1+9008u)v' ≥ (1+9000u)v'. If v' < 2⁻¹⁰⁰⁰, then RN(v'(1+9008u)) ≥ v', since rounding keeps order. So r ≥ (1−u)(v'+h) ≥ v' + h/2, and h/2 > 9000u·v'. For 3: (1+9000u)(1−u)⁵⁰⁰⁰ ≥ (1+9000u)(1−5000u) ≥ 1+3900u.

**Used by.** `tail_perp`, `field_constants`, `long_harmonic_terms`, `_row_numbers`, `mode_charges`, `band_charges`, at the lines given above.

**Open.** Nothing.

## `below` (lines 48-50)

**Assumes.** a and b' are finite doubles, b' ≥ 0, and b' = 0 or b' ≥ 2⁻¹⁰²². *Caller: only `mode_charges` (327-330, 334, 335, 337-339). There a is a result of the function `lower_weight` or of `below`, and b' is a charge; the size of b' comes from "Size" above.*

**Concludes.** One output r. Nothing is changed. If b' is within k ≤ 5000 roundings of a number b ≥ 0, then r ≤ a − b, or r = −∞. The branch b' = 0 is covered: then r ≤ a. If a or b' is not finite, nothing is claimed.

**Computes.** r = RN(RN(a − b₁) − c₁), where b₁ = RN(b'(1+9008u)) and c₁ = RN(10⁻¹³·RN(|a|+b')).

**Why.** Let s = |a|+b'. As 10⁻¹³ > 900u, c₁ ≥ 899u·s − 2⁻¹⁰⁷⁵. As b' is 0 or normal, b₁ ≥ (1+9006u)b'. The two subtractions change the result by at most 3u·s together, and by nothing if their results are below 2⁻¹⁰²². If b' > 0, then s ≥ 2⁻¹⁰²² and r ≤ a − (1+9006u)b' − 800u·s, and (1+9006u)(1−u)⁵⁰⁰⁰ ≥ 1. If b' = 0, then b₁ = 0 and c₁ ≥ 0, so r ≤ RN(a) = a.

**Used by.** `mode_charges`, lines above.

**Open.** Nothing.

## `tail_perp` (lines 68-74)

**Assumes.**
- p_S = p_G = p_O = p_W = 0. *Data check: "Zero" above. The entries come unchanged from the data (299).*
- β₁, β₂, β₃ > 0, and υ_perp = 0. *Test: `free_numbers` 224; υ_perp = 0 by its lines 193-194, since p_W = p_O = 0.*

**Concludes.** Three returned doubles; nothing is changed. All three are exactly 0.

For other data the three numbers would be charges for the errors p. This is not claimed here, since no certified call takes it.

**Computes.** Upper bounds of p_S/β₁ + 2υ_perp·p_W², k₉p_G/β₂ and k₉p_G/β₃ + 2υ_perp·p_O², each made with `upward`.

**Why.** Each term has a factor 0 and a finite second factor or a divisor > 0. So the argument of `upward` is 0, and `upward` gives 0.

**Used by.** `mode_charges` 331, `band_charges` 370, `deactivated_charges` 401.

**Open.** Nothing.

## `RemainderCharges.__init__` (lines 119-169)

**Assumes.** Nothing about the numbers in `bounds`: all is tested here. The other arguments are stored as they are. *Caller: only `cells/leaf_setup.py:156-163`, reached from `cells/leaf_setup.py:267` (leaves, rerun, checks) and `cells/leaf_setup.py:425` (global leaf, constants of the cells). The bounds come from `data/read.py:856-869`. The options are always the defaults of lines 77-90, since no caller gives others.* A subclass for a self-test does not call this function (`checks/selftest_stage.py:726-731`).

**Concludes.** No returned value. The fields of the object are set (154-169): the arguments unchanged, the set W of all harmonics, the folded harmonics of each cell, and three empty tables. If the call returns, then for the data:
1. The bounds are given for exactly the cells of the mesh (120). W contains (0,0) and with (n', l') also (−n', −l') (122).
2. ε_a and all bounds of each cell and of each long part are doubles, and each is 0 or lies between 10⁻¹⁰⁰ and 10¹⁰⁰ (123, 129, 130, 143). "Not a number", infinities and integers fail the test, as line 55 asks for a double inside these limits. The integer part of l_b is ≥ 0 (123); that l_b is one integer is tested at `count/global_stage.py:41`. A cell has no entry with an unknown name (126), so no bound is overlooked by a wrong name.
3. For each long part: N is an integer ≥ 0, all its harmonics are in W and have |n'| > 2N, so n' ≠ 0, and β', υ_L, υ_H > 0 (138-145).
4. Folded harmonics lie in W and are symmetric (146-152).
5. Given values of υ and L are > 0 (127).

The tests for classes (131-137) are passed trivially, since there are none.

That the bounds are true is not tested here. *Data check: `models/stage.py:230-249` for e_S, e_G, e_W, e_O and the long part (there also: the long part has N = 0 and consists of all harmonics with n' ≠ 0); `models/stage.py:162-177` for e_b, e_X, x_D; `models/stage.py:207-221` for W; `count/models_check.py:119-129` for the harmonics of the models and the folded ones.* These numbers are not smaller than 10⁻¹⁰⁰, so e_S, e_G, e_W, e_O > 0 on every cell (`models/stage.py:245`).

**Computes.** Comparisons only; no rounding, except the conversion of τ_max to a double, which is one of the constants in `cells/closing.py:10`.

**Why.** Read off from the lines named. Line 55 is false for "not a number", since both comparisons are false. In 3, |n'| > 2N ≥ 0 gives n' ≠ 0.

**Used by.** All other methods; the call sites above.

**Open.** Nothing.

## `RemainderCharges.free_numbers` (lines 174-238)

**Assumes.** Nothing that is needed for conclusions 1 to 3 except the test at the end of the function. Conclusion 4 needs the rerun. The box, the factor t_K = `taufac` of the cell, Q, τ_max and the options (77-90) are read, but every positive value of the result is allowed.

**Concludes.** One output: a tuple υ, υ_perp, υ_b, γ_o, γ_T, γ_D, β₁, β₂, β₃, ell, L and an empty tuple for the classes. The table of free numbers gets this tuple as entry of the cell, after the tests. A later call returns the stored tuple.
1. β₁, β₂, β₃, ell, L > 0 (224). υ > 0 if and only if e_W or e_O is not 0. υ_b > 0 iff e_b ≠ 0; γ_o > 0 iff e_X ≠ 0; γ_D > 0 iff x_D ≠ 0; υ_perp > 0 and γ_T > 0 iff the bounds p are not 0, so both are 0 in a passing run (226-233). None is "not a number", as such a value fails the comparisons with 0.
2. Where a number is not > 0 it is 0 for υ, υ_perp (194) and for the four others (213-216).
3. The tuple depends only on the bounds and the box of the cell, on `taufac`, Q, l_* and the fixed options. So the leaves of all blocks, the global leaf and the stage for the constants of the cells work with the same numbers. *Data check: options that may differ between blocks are only those of `count/count.py:23`, and Q and l_* are not among them (`count/count.py:98-109`).* The outer region compares both values of ell again (`exterior/labels.py:87`). That υ has the same bits in all these processes does not rest on the square at 195 for the data of the certificate: `errors.json` gives υ in every cell (key `ups`, 2,548 of 2,548, counted on 30 December), and then the computed value is only compared with 0. For data without this key it would rest on `Audit/Common/Assumptions.md`, section 8, L10 (equal bits of powers, a record of the certified run); between leaves the data key also tests it (`assembly/index_checks.py:936-946`).
4. All these numbers are finite. *The tests here let +∞ through. Supplier: the rerun, which would meet an infinite or a zero result: for ell in 0.3·ell, for L in the products (g+H₁)·L, for υ in 2υ, for υ_b in 1/υ_b.* All are 24-bit numbers, so the later formulas use exactly the stored values.

**Computes.** Proposals: with t = τ_max·t_K,
ell = (r₂−r₁)/(2√(Q(Q+1))), L₀ = 1+0.1·√(r₂²+z₂²), L = L₀ or the given value, υ = min(40t, √(0.07t/(2(e_W²+(L₀·e_O)²)))) or the given value, υ_perp by the same formula from p_W and p_O, υ_b = 5t, γ_o = 0.004, γ_T = 0.02 times a bound of an eigenvalue (198-199, 215), γ_D = 0.01, β₁ = 0.3, β₂ = 0.3/L₀, β₃ = 0.3·ell, each rounded by `single`. υ_perp, υ_b, γ_o, γ_T, γ_D are 0 if their bound is 0. A given L does not change υ and β₂. How well they are computed does not matter.

**Why.** 1 and 2 are the tests 224-236. Where a bound is 0, the number is set to 0 by the text itself, so it cannot be "not a number" there; where the bound is not 0, line 232 demands a number > 0. 3: the lines read nothing else.

**Used by.** This file 295, 314, 368, 387, 394, 412; `cells/global_leaf.py:92` (ell); `count/count.py:328` (υ_b, γ_o, γ_D for the independent test of the global leaf); `checks/clauses.py:853` (υ > 0 on every cell); `checks/side_conditions.py:417` (ell).

**Open.** Nothing.

## `RemainderCharges.field_constants` (lines 240-258)

**Assumes.**
- C holds λ, g₀, g₁ ≥ 0, finite, which are bounds for the *models* on the cell: the largest eigenvalue of the strain is ≤ λ, the mean of the gradient (its harmonic (0,0)) is ≤ g₀, the rest of the gradient is ≤ g₁. *Caller: `cells/leaf_data.py:86`, `cells/suprema_stage.py:84`, `checks/side_conditions.py:416`, `checks/underflow.py:117`. All take C from `cell_suprema` (`cells/leaf_data.py:52-67`), whose section concludes it from that of `CellSuprema.constants` (`cells/suprema.md`, conclusions 1 and 3), also that they are finite. λ ≥ 0 by `cells/leaf_data.py:59`; g₀ and g₁ are bounds of norms. The rerun would also stop at a number that is not finite (`checks/underflow.py:117`).*
- The true field differs from the model by at most e_S, e_G, and by at most e'_S, e'_G for the harmonics of the long part. *Data check: `models/stage.py:230-249`.*
- `harmonics` are the harmonics of the model of this cell. *Caller: the same four; the leaves pass the keys of the stored model.*
- The bounds of the cell are of the size above ("Size"), p_S = p_G = 0 ("Zero"), there is no class and at most one long part ("No classes"). *Test: `RemainderCharges.__init__`; the data checks named there.*
- In the last `upward` for each of `lambda`, `g0` and `g_prime` the product with RAISE is finite and below 10³⁰⁰. *The rerun, a later test (see above): `checks/underflow.py:117` calls `field_constants` on every cell with followed numbers; 206-207.*

**Concludes.** One output: a new dictionary. C is not changed. At the first call for a cell the sorted harmonics are stored; only `in_class_region` reads them.
1. `lambda` = λ' ≥ λ + e_S + e'_S; `g0` ≥ g₀ + e_G; `g_prime` ≥ g₁ + 2e_G + e'_G. All three are finite and ≥ 0.
2. So λ', g₀', g₁' are bounds of the same kind for the true field. The long part adds nothing to g₀, because its harmonics have n' ≠ 0. The mean of the gradient changes by at most e_G, so the rest changes by at most 2e_G.
3. Every harmonic of W is a harmonic of the model or is folded, and not both (245).
4. All other entries are those of C. `lambda_prime` is therefore a number for the model only. It enters only one number of `cells/budgets.py:100`, which no caller reads (`cells/leaf_data.py:23-24` lists what is read).

**Computes.** Two applications of `upward`: first to λ+e_S, g₀+e_G, g₁+2e_G, then to the first and the third result plus e'_S and e'_G. At most four roundings each.

**Why.** *Rounding.* All terms are ≥ 0, each of the two stages has at most four roundings, and `upward` pays for them (its conclusion 3). The entries p are 0. The sums over the long parts have at most one term, so they are exact. *Finite:* the rerun, which looks at the product in each `upward`. *2.* The largest eigenvalue of a symmetric matrix grows by at most the norm of the change. The mean over the angles of a field is at most its largest value; so the mean of the gradient changes by at most e_G, and what is left changes by at most 2e_G. The long part has mean 0, since n' ≠ 0. *3* is line 245, as there are no classes. ∎

**In Lean.** `RemainderCharges.field_constants.contract` (`charges.lean`) has 1, 3 and the kept `kappa`. Conclusion 2 is `RemainderCharges.field_constants.contract_true` (`ChargesTrueField.lean`): under the same assumptions, the returned `lambda`, `g0`, `g_prime` bound the strain, the mean and the rest of the gradient of every field that differs from the model by the errors of the model and of the long part, the long part having mean 0.

**Used by.** The four callers above. The leaves pass the result on to `mode_charges` and the functions of `cells/budgets.py`; the outer region reads it at `exterior/labels.py:85-88`.

**Open.** Nothing.

## `RemainderCharges.in_class_region` (lines 260-277)

Returns true or false: whether the class i of harmonics can couple the mode (n,l) with a mode outside the resolved ones, |n| > J or |l| > last block, in a way that the row rule does not already treat. It works with integers only, so nothing is rounded. It assumes that `field_constants` was called before for this cell, because it reads the stored harmonics. Its only call is line 355, inside a loop over the classes of the cell. *There are no classes ("No classes" above), so in a passing run it is never called and nothing is claimed.* It stores its answer (276).

## `RemainderCharges.long_harmonic_terms` (lines 279-292)

**Assumes.**
- The bounds and weights of the part are of the size given above, and β', υ_L, υ_H > 0. *Test: lines 143-145.*
- KAPPA_9 ≥ k₉. *Test: `checks/clauses.py:682, 794-796`.* (The Lean proof takes this from the library fact for the power `8 ** .5`.)
- There is at most one long part. *Data check: "No classes" above.*

It does not use anything that an earlier call has stored.

**Concludes.** One output: a list of five finite doubles h₀, …, h₄ ≥ 0. Nothing is changed.
1. No long part: all five are exactly 0.
2. n an integer: h_i ≥ H_i(n) for i = 0, …, 4. If there is a part, all of h₀, …, h₄ that belong to a bound ≠ 0 are > 0, and h₄ > 0 always.
3. n = None: h_i ≥ H_i(n) for i = 0, …, 3 and for *every* integer n. h₄ is then only a bound for |n| > N. The only caller with None, `deactivated_charges`, does not read h₄.

**Computes.** With f₁ = `upward`(1+1/β'), w₁ = `upward`(υ_L+υ_H): for |n| > N or n = None the terms f₁e'_S, f₁·KAPPA_9·e'_G, 2w₁e'_W², 2w₁e'_O², 1/υ_H; for |n| ≤ N the same with β' for f₁, υ_H for w₁ and 1/υ_L at the end. For None f₁ is replaced by max(f₁, β'). Each term is added to the list and `upward` is applied.

**Why.** There is at most one part, so each h_i is `upward`(0+term). Nothing is assumed from the rerun: no number here reaches 2¹⁰²⁴. Each term is a product or quotient of numbers ≥ 0 with fewer than 20 roundings, counted from the exact H_i(n), and by "Size" none underflows or overflows. So conclusion 3 of `upward` gives h_i ≥ H_i(n), and > 0 where the bound is not 0. For n = None: f₁' = max(f₁, β') and w₁ are at least the factors f and w of both cases |n| ≤ N and |n| > N. ∎

**Used by.** `mode_charges` 332, `band_charges` 371 (with the n of the mode), `deactivated_charges` 402 (None or 0).

**Open.** Nothing.

## `RemainderCharges._row_numbers` (lines 294-309)

**Assumes.**
- ε_a is 0 or between 10⁻¹⁰⁰ and 10¹⁰⁰. *Test: line 123.*
- If ν ≠ 0, then τ > 0. *Caller: 317 passes on ν and τ from `mode_charges`, see there. 367 and 400 pass ν = 0.*

**Concludes.** One output: a dictionary of 17 doubles. The table of free numbers may get the entry of the cell. No other change.
1. The eight bounds e_S, e_W, e_G, e_O, p_G, p_S, p_O, p_W of the cell, unchanged.
2. `eps_1` = ε₁, with 2·p·ε₁ ≥ (1+8900u)·ε_a, where p < π is the double `math.pi`; so ε₁ ≥ ε_a/(2π). ε₁ = 0 iff ε_a = 0.
3. υ, υ_perp, β₁, β₂, β₃ of `free_numbers`, unchanged.
4. υ_b and γ_o of `free_numbers` if |l| ≤ l_b, and 0 if |l| > l_b. The value 0 above l_b is right, because no hold column reaches these blocks. *Data check: `cells/columns.py:115` and `models/stage.py:157, 173-175`.*
5. `upsilon_freq` = υ_f, a proposal. It is 0 if ν = 0 or ε_a = 0. Otherwise it is > 0 and finite. *The rerun: it refuses 0 there.*

**Computes.** ε₁ = `upward`(RN(ε_a/RN(2p))), υ_f = `single`(40τ).

**Why.** Doubling is exact. The quotient is one rounding, in the normal range by the size of ε_a. With conclusion 2 of `upward`: ε₁ ≥ (1+9000u)(1−u)·ε_a/(2p). The rest is copying.

**Used by.** `mode_charges` 317, `band_charges` 367, `deactivated_charges` 400.

**Open.** Nothing.

## `RemainderCharges.mode_charges` (lines 311-363)

This is the main function of the file. For one mode (n,l) of a cell it lowers the weights of the good terms and hands them to `tail_budgets`.

**Assumes.**
- `weights` are five finite numbers e, e_ω, a_ω, a_s, a_v. *Caller: `cells/leaf_data.py:321`, `checks/side_conditions.py:429`, `checks/underflow.py:166`; all pass the result of `weights` (`cells/leaf_setup.py:211-236`), which refuses blocks |l| above the last block of the cell (217). Finite: `checks/mode_rule.py:46-52`. They are fractions that are exact doubles (conclusion 1 of `BlockRules.weights`, `cells/leaf_setup.md`); the Lean proof takes them as doubles.* Also e, e_ω ≥ 0. *`checks/mode_rule.py:51-52`; for e_ω also `cells/leaf_setup.py:226, 234`.*
- The function `lower_weight` gives for each such x a finite double ≤ x. *Its contract: `shade_down` (`cells/leaf_setup.py:29-31`, page `cells/leaf_setup.md`) at the first two callers, `_lowered` (`checks/underflow.py:100-101`) at the third. That `shade_down` is finite is concluded there only for x ≥ −1.797·10³⁰⁸. For e, e_ω ≥ 0 the result lies between 0 and x. For a_ω, a_s, a_v the test is the rerun, where `_lowered` has the same formula as `shade_down` and so gives the same number: a result −∞ would make the product 10⁻¹³·(|a|+b') in the next `below` infinite, and `checks/underflow.py:206` refuses this (demanded at `checks/underflow_stage.py:42`).*
- `ell` is the length of `free_numbers`. *Test: line 315, an exact comparison; "not a number" fails.*
- C is the result of `field_constants`. *Caller: `cells/leaf_data.py:86`, `checks/side_conditions.py:416`, `checks/underflow.py:117`.*
- `block_run(l)` gives the first and last block of the run that contains l. *Caller: `run_of` (`cells/leaf_setup.py:196-209`), set at `cells/leaf_setup.py:267`.*
- τ > 0. *Caller: τ is one of the constants 40, 60, 100, 200 (`cells/closing.py:9-10`) times `taufac`, rounded by `binary32`. `taufac` > 0 by the data check `count/count.py:143`, called at `count/count.py:234`. That the rounded product is not 0: `checks/underflow.py:166`.*
- The box, n·m, Q and the shares satisfy what `tail_budgets` assumes. They are passed on unchanged. *The suppliers of each stand in the section `tail_budgets` on the page `cells/budgets.md`.*
- The chosen weight υ_f is finite, ≥ 0, and not 0 if ν·ε_a ≠ 0. It is rounded by `single` twice (303, 326), and no line here tests it. *≥ 0: `single`, conclusion 2; the argument at 303 is 40τ, the one at 326 the smaller of that and a quotient of squares. Finite, not 0: the rerun, `checks/underflow.py:166`, for |n| ≤ J; it refuses a result 0 of `single`.*
- Python's built-in sum of at most three doubles > 0 (347) has a relative error of at most 13u, so it is within 14 roundings of the exact sum. *Specification: `Audit/Common/Assumptions.md`, section 8, L10 (≤ (n+2)u); documents and source of Python 3.13.* Much less is needed here: `upward` pays for 5000 roundings.
- p = 0 and no classes. *Data checks above.*
- ε_a and the bounds are of the size above ("Size"); the free numbers are finite and ≥ 0, and as numbers of 24 bits they are 0 or normal. *Test: `RemainderCharges.__init__`; conclusions of `free_numbers`.*
- In lines 303-353, with the calls of `long_harmonic_terms`, no product, quotient or power underflows or overflows, and no sum overflows. *The rerun, a later test (see above): `checks/underflow.py:166`, 206-207, for |n| ≤ J and l ≥ 0; l < 0 by conclusion 3.* The square of line 330 would else stop Python with an error.

**Concludes.** Outputs: a pair (b, x). The table of free numbers may get the entry of the cell; nothing else is changed.

Put ν = max |2l'−n| over the blocks l' of the run of l, and δ = ν·ε_a. This is a bound for the error of the frequency Ω₁(2l'−n) of each row of the run. Write H_i for H_i(n).

1. (None, {}) if `tail_budgets` finds no room for the lowered weights. Then nothing is claimed. The callers refuse such a mode (`cells/leaf_data.py:352`, `checks/side_conditions.py:430`, `checks/underflow.py:167`).
2. Otherwise there is one number υ_f with the following properties; υ_f > 0 if δ ≠ 0, and all terms with υ_f are absent if δ = 0.
   - b is the result of `tail_budgets` for the constants C', ell, the extras (0, 0), and doubles e'' ≤ e, e_ω'' ≤ e_ω,
     - a_ω'' ≤ a_ω − 2υe_W² − H₂ − (e_S + H₀),
     - a_s'' ≤ a_s − γ_o[low] − (g + H₁)·L,
     - a_v'' ≤ a_v − 2υe_O² − υ_f·δ² − H₃ − (g + H₁)/ell.
     - These five numbers are finite, and e'', e_ω'' are ≥ 0.
     - Finer, with the numbers of x below: a_ω'' ≤ `a_om` − (e_S + H₀), a_s'' ≤ `a_s` − (g + H₁)·L, a_v'' ≤ `a_v` − (g + H₁)/ell. The budgets need this form ((H7) of `Audit/Common/CellForm.md`); it does not follow from the three lines above.
   - x contains seven doubles, here in code letters; on the right stand the given weights:
     - `a_om` ≤ a_ω − 2υe_W² − H₂,
     - `a_s` ≤ a_s − γ_o[low],
     - `a_v` ≤ a_v − 2υe_O² − υ_f·δ² − H₃,
     - `x_om` ≥ 2e_S + 2H₀,
     - `x_s` ≥ (g + H₁)(L + ell),
     - `x_v` ≥ 2(g + H₁)/L,
     - `ups` ≥ 1/υ + 1/υ_f + [low]/υ_b + H₄, where a term is left out if its weight υ, υ_f or υ_b is 0.
   - All seven are finite.
3. The result depends on l only through the run of l, [low], the weights, the shares and τ. It is the same for (−n, −l) and (n, l), as ν is.

What this gives. The proof that these charges pay for the errors stands in `Audit/Common/CellForm.md`, step 11 (model, frequency, long part) and step 12 (holds); conclusion 2 is its hypothesis (H6) for the part of this file, and the five weights enter (H7), in the finer form. That theorem is proved by hand and in Lean; its hypotheses, some of them open, and its state stand on that page. In short: split the unknown field into its resolved part X and the rest R. The errors of the model between X and X and between X and R are paid by x_om, x_s, x_v on X, and by the last bracket of a_ω'', a_s'', a_v'' on R. The errors between R and R are in C'. The errors in the rows are paid by ups on the rows, and by the terms 2υe_W², 2υe_O², H₂, H₃, υ_fδ² on both parts. γ_o pays the errors of the hold columns; the other half of these costs stands in `global_coefficients`. The terms of (H6) for blocks beyond the last one are added by `cells/leaf_data.py`, not here.

*Branches.* With and without a long part (333, 348): both covered. δ = 0 and δ ≠ 0 (322): both covered. The loop over classes (354-359): never entered. γ_T (341, 360-361) and the terms with p: always 0. The case r₁ = 0 (319) only enters the extras, which are 0. That the extras are exactly 0 is tested again (`checks/side_conditions.py:363-366`).

**Computes.** The formulas of conclusion 2, in this order:
- υ_f is lowered to at most 0.02·k²/((r₂²+z₂²)(ν·ε_a)²) with k = max(|n|m−1, 1). This is a proposal.
- a_ω, a_s, a_v: first `lower_weight`, then `below` with the charge. The square of the frequency is made as (2p·ν·ε₁·RAISE)², which is ≥ δ² by conclusion 2 of `_row_numbers`, with a margin of about 17000u for the root.
- With a long part `below` is applied again with h₂ and h₃ of `long_harmonic_terms`.
- For `tail_budgets` `below` is applied once more.
- x_om, x_s, x_v and ups are made with `upward`, and again with h₀, h₁, h₄.

Each charge has fewer than 40 roundings; in `ups` the built-in sum is not counted here (see Assumes).

**Why.** *One υ_f.* It is fixed at 326 and then read at 330 and 347. If δ = 0, it is 0 (303), its product is 0, and line 347 leaves the term out. *Weights.* `lower_weight` gives a finite number ≤ the given one. Each `below` subtracts at least the exact charge (its conclusion), since all charges are ≥ 0 and have fewer than 40 roundings. The last `below` (337-339) starts from the returned `a_om`, `a_s`, `a_v`; this is the finer form. For the frequency: 2p·ν·ε₁ ≥ δ(1+8900u) before the rounding of the products, and ν is a whole number. If `any(H)` is false, h₀, …, h₄ and H₀, …, H₄ are 0, and nothing is missing. *x.* The same with `upward`. The terms of `tail_perp` and the products with p are 0. *Finite.* a_ω, a_s, a_v enter the next `below`, and a_ω'', a_s'', a_v'' enter the product with 10⁻¹³ at `cells/budgets.py:82`. The rerun looks at both products, and one infinite modulus would make them infinite. x_om, x_s, x_v and ups enter the product in their last `upward`. e'' and e_ω'' lie between 0 and e, e_ω, which are ≥ 0. *3.* l enters only at 316, 318 and in `_row_numbers`, by |l| ≤ l_b. n enters by ν and |n| here and in `long_harmonic_terms`, and by |k| in `tail_budgets`. At (−n, −l) the run is the negative one, so ν is the same. ∎

**Used by.** `cells/leaf_data.py:321` in `charges`. From there: the budgets for `lower` (`cells/leaf_data.py:324-326, 341`) and the data of the mode (`cells/leaf_data.py:351`). A mode without budgets is skipped in the minimum at `cells/leaf_data.py:306`; the page of that file has to treat this. The seven numbers x enter the matrix at `cells/cell_form.py:433, 440, 1131`. `checks/side_conditions.py:429` recomputes b and tests the room condition in fractions; `checks/underflow.py:166` is the rerun.

**Open.** Nothing.

## `RemainderCharges.band_charges` (lines 365-376)

**Assumes.**
- `ell` is the length of `free_numbers`. *Test: line 369.*
- KAPPA_9 ≥ k₉, p = 0. *As above.*
- The numbers of `free_numbers` are finite and ≥ 0. *Supplier: the section of `free_numbers`; in Lean an assumption (`ChargeInput.weights_nonneg`).*

**Concludes.** One output: three finite doubles c₁, c₂, c₃ ≥ 0. The table of free numbers may get the entry of the cell. With (n,l) the mode:
1. c₁ ≥ e_S + 2υe_W² + H₀(n) + H₂(n).
2. c₂ ≥ (g + H₁(n))·L + γ_o[low].
3. c₃ ≥ (g + H₁(n))/ell + 2υe_O² + H₃(n).

There is no term for the frequency error, because a mode of the band has no rows of its own (the caller passes no τ). That these three numbers pay for all errors on a band mode: `Audit/Common/CellForm.md`, (H10), steps 9, 11 and 12.

**Computes.** These three sums with h_i for H_i(n), the zeros of `tail_perp`, and `upward` at the end. Fewer than 40 roundings.

**Why.** All terms are ≥ 0, h_i ≥ H_i(n), KAPPA_9 ≥ k₉, and `tail_perp` gives 0. No product is lost and none overflows: the rerun makes these calls. So each argument is within 40 roundings of a number that is at least the right side, and conclusion 3 of `upward` applies. ∎

**Used by.** `cells/leaf_data.py:271-272`, which subtracts them from the weights in `band_weights` of `cells/budgets.py`; `checks/underflow.py:170`.

**Open.** Nothing.

## `RemainderCharges.numbers_used` (lines 378-390)

Returns a tuple with all numbers of the cell on which the charges depend: the bounds, the long part, the classes (none), the folded harmonics, the free numbers, ε_a, l_b, the option 40 for υ_f, and l_*. Lists are sorted, so equal data give equal tuples. With `holds` false, the bounds e_b, e_X, x_D, p_X, the weights υ_b, γ_o, γ_T, γ_D and l_b are left out. Nothing is rounded. It assumes only what `free_numbers` assumes. The two callers form a 64-bit key from it, together with other data (`cells/leaf_data.py:415`, without the holds; `cells/leaf_data.py:457`, with them). The first key must be the same for all blocks of a cell (`assembly/index_checks.py:936-946`), the second for all blocks up to the reach of the holds (`assembly/index_checks.py:1226-1230`). Not in the tuple are the options that are constants of the program (0.02 for υ_f), the runs of blocks and the row weight τ, on which υ_f also depends. That different tuples have different keys belongs to `short_tag` in `cells/leaf_data.py`.

## `RemainderCharges.deactivated_charges` (lines 392-406)

A *deactivated* mode is one that is not resolved on the cell; there the whole error is paid by the weights. The proof stands in `Audit/Common/CellForm.md`, steps 10 to 12: d₁, d₂, d₃ are the numbers ch₀, ch₁, ch₂ there without the sums over the shifts, which `cells/suprema_stage.py` adds.

**Assumes.** KAPPA_9 ≥ k₉, p = 0 and no classes. *As above.* The numbers of `free_numbers` are finite and ≥ 0 (the section of `free_numbers`; in Lean `ChargeInput.weights_nonneg`). n is None or an integer. *Caller: `cells/global_leaf.py:86` and `cells/suprema_stage.py:88` (None), `cells/global_leaf.py:95` (0), `checks/underflow.py:147-148` (None and 0).*

**Concludes.** Outputs: an array of three doubles d₁, d₂, d₃ and the double γ_D. The table of free numbers may get the entry of the cell.
1. d₁, d₂, d₃ are finite and ≥ 0.
2. d₁ ≥ e_S + 2υe_W² + H₀(n) + H₂(n), d₂ ≥ (g + H₁(n))·L, d₃ ≥ (g + H₁(n))/ell + 2υe_O² + H₃(n).
   - For n = None this holds for every integer n at once.
   - For n = 0 the numbers are valid for all |n| ≤ N, since H₀, …, H₃ are the same there. Without a long part they are valid for every n. This is how `cells/global_leaf.py:95-98` uses them.
3. γ_D is the number of `free_numbers`. It is *not* contained in d₂. It has to be added for |l| ≤ l_b. `cells/suprema_stage.py:88` drops it. The outer region adds it for the blocks up to the last block of the cell (`exterior/labels.py:124`). The tests of the far weights and of the patches on the plane read the charges without it. That is right: they use them only for |l| above the first level of the weight table (`weights/tail.py:372, 384, 388-389`; `plane/admissible_charge.py:58, 121, 130-131`, where l is one more than this level), and l_b is at most this level (*test: `exterior/labels.py:142`*).

**Computes.** The three sums as in `band_charges`, without γ_o; then in NumPy times RAISE, plus 0, times RAISE. The two factors 1+9008u cover the roundings. The rerun does not see these two products. This does no harm: since e_S, e_G > 0, each sum lies between 10⁻¹⁵⁰ and 10³⁰¹.

**Why.** As for `band_charges`, with the two factors RAISE in place of `upward`: (1+9008u)²(1−u)⁵⁰ ≥ 1. The scalar products are seen by the rerun (`checks/underflow.py:147-148`). For n = None use conclusion 3 of `long_harmonic_terms`, for n = 0 the definition of H₀, …, H₃. ∎

**Used by.** `cells/suprema_stage.py:88`, where d is added to the charges of the shifts and then read by `weights/tail.py:267-269`, and from there by `plane/admissible_charge.py:102`. `cells/global_leaf.py:86, 95`, then `exterior/labels.py:82-88, 122-124`; there it is tested that the numbers for n = 0 are not larger than those for None.

**Open.** Nothing.

## `RemainderCharges.global_coefficients` (lines 408-424)

Computes in fractions, without rounding, for c and t, μ > 0 four numbers: the coefficients

A = c·μ²/(4π₋) + B + Z/4, D = 1/(4π₋t) + Z, and B = Σ υ_b·e_b, Z = Σ (e_X/γ_o + x_D/γ_D),

with sums over all cells and π₋ = PI_BELOW. A term is left out if its bound is 0. Since π₋ < π and c > 0 (*test: `count/count.py:80`*), the first term of A and of D is larger than with π. Assumptions: the weights are > 0 where the bound is not 0 (*test: line 232*) and finite (*the rerun; an infinite number would stop the conversion to a fraction with an error*); t, μ > 0 (*test: `cells/global_leaf.py:51`*); p_X = 0 (*data check above; again `cells/global_leaf.py:60`*); all cells of the mesh are summed (*test: line 120*). The only caller, `cells/global_leaf.py:56`, uses A for the unknowns κ. It takes Z away from D again and tests that 1/(4π₋t) is left (58-63). This is right: e_X and x_D are errors of the columns that belong to κ only (`holds/merge.py:82-96`), and the errors p_X of the columns for ζ are 0. So the errors cost Z/4 on κ and nothing on ζ. The terms B and Z are the other half of the costs of the hold columns that `mode_charges` takes from the rows (1/υ_b) and from a_s (γ_o), and that the outer region takes for γ_D. `count/count.py:163-184` computes the sums again from `free_numbers` and compares them with the stored matrix. Nothing is changed except the table of free numbers.

## Other functions

| function | lines | class | remark |
|---|---|---|---|
| `admissible` | 53-55 | part of `RemainderCharges.__init__` | true for a double that is 0 or strictly between 10⁻¹⁰⁰ and 10¹⁰⁰; false for "not a number", infinities, negative numbers and integers |
| `pairs` | 58-60 | part of `RemainderCharges.__init__` | list of pairs of integers |
| `symmetric` | 63-65 | part of `RemainderCharges.__init__` | whether a set of pairs is equal to its negative |
| `FreeNumbers.items` | 112-113 | glue | names and values, for `numbers_used` |
| `RemainderCharges.forget_free_numbers` | 171-172 | glue | removes one stored entry; only `checks/underflow.py:114` calls it |
| `RemainderCharges.free_numbers.eps` | 181-182 | part of `RemainderCharges.free_numbers` | a bound, or 0 if there is no entry |
| `RemainderCharges.free_numbers.upsilon_of` | 191-195 | part of `RemainderCharges.free_numbers` | a proposal for υ; the tests at 224-236 decide |
| `RemainderCharges.global_coefficients.eps` | 414-415 | part of `RemainderCharges.global_coefficients` | a bound as a fraction, or 0 |
