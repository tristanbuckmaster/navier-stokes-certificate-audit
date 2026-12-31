# checks/clauses.py

This file tests again, just before the end of the run, the inequalities on which the last step of the proof rests.
Each test is a *clause*: a truth value and two printed numbers. A unit *passes* only if all its clauses are true.
There are four units. `certificate`: the closing inequalities for one list of fractions, the *instance*. `first_radial_row`: the tests of the weights near the origin, with a larger bound there. `exterior_charges`: finite charges outside the square. `side_conditions`: conditions on data and sizes.
`run` (:971) and `merge` (:983-986) stop if a unit did not pass or if a clause is missing. The stage `side_conditions` calls the fourth unit at `checks/side_conditions.py:582`. The word PASS needs both stages.
The printed numbers (left and right side, ratios, the instance as doubles) are records. No later function reads them.
**Both stages run after `final` and read data files again. No line tests that these are the files of the earlier stages** (`Audit/Common/Assumptions.md`, section 8, N27). The full text stands on the page of `checks/side_conditions.py`, section `side_conditions`. It is taken for granted.

## Notation (used by all sections)

- u = 2⁻⁵³, RN is rounding to nearest, Ω is the largest double, φ = 10⁻²⁰ (`final.py:24`). ":n" means line n of this file.
- A *ball* is an Arb number: a middle and a radius. Arb operations return a ball that contains the exact result for all points of the input balls. X < Y or X ≤ Y between balls is true only if it holds for all points of both. If a ball is "not a number" or has an infinite radius, no comparison with it is true. Exact ±∞ can make a comparison true (−∞ < 1), but no clause becomes true by it: the two printed numbers are formed from the same balls (:73-74), and an infinite end is no fraction, so the call stops. *Specification: `Audit/Common/Assumptions.md`, section 5 (Arb) and section 8, L3 (ends and mantissa).* So "ball" is not the triple (h, l, r) of `Audit/Common/Words.md`.
- λ is the loss of very small numbers (`Words.md`, section 3). η is here the loss of the transfer, as on the page of `final.py`, and not the smallest double.
- ↑X is the fraction made by `up`: not below any point of the ball X, and above its upper end by at most 2⁻¹⁹⁹ of it.
- A clause over components is true only if it is true for each component; an empty list stops the call (:87-105).
- "No result" means: a test failed or an error was raised. Nobody catches it, and the stage stops.

## `dyadic` (lines 36-39)

Exact. It turns an Arb number of radius 0 into the equal fraction: whole mantissa times a power of 2. Assumed: the radius is 0 (*callers* `up` :44 and `lower_end` :52, which hand over an upper or a lower end) and the number is finite (*callers of `up`, see there*). The mantissa and exponent given by Arb are exact (*specification: `Assumptions.md`, section 8, L3*). The callers use the equality. The function of the same name in `checks/fronts_exact.py:31` is another one.

## `up` (lines 42-44)

Exact, up to one rounding upwards. For a finite ball b it returns a fraction q with x ≤ q for all points x of b. Let e be the exact upper end of b. Then q is e rounded upwards to the working precision, so e ≤ q ≤ e + 2⁻¹⁹⁹|e| at 200 bits. Global value: the working precision. It is 200 bits in all calls (:197, :642, `checks/side_conditions.py:325`); any precision gives x ≤ q. Assumed:
- Arb's upper end is an exact number that is not below any point, rounded outwards. *Specification: `Assumptions.md`, section 8, L3 (documents of python-flint).*
- b is finite. *Test :584 for `upper_double`.* *For `certificate` (:211-236) and for `checks/side_conditions.py:330` see the section `certificate`:* a ball that is not finite makes one of the required tests false.

Callers use x ≤ q. `certificate` also uses that q is close to e, once, for the last inequality (N5). Used by :48, :211-236, :584 and `checks/side_conditions.py:330`.

**Open.** Nothing.

## `upper_end` (lines 47-48)

Exact. For a fraction it returns the fraction, for a finite ball b it returns ↑b. So the result is not below any point of the argument. The argument is a fraction or a ball (*callers* :73, :92, :179). All three callers use it only for printed numbers: the truth value of the clause is formed before and does not depend on it. A ball that is not finite can only stop the call or spoil a printed number. `final.py:76` has another function of the same name.

## `lower_end` (lines 51-52)

Exact. For a fraction it returns the fraction, for a finite ball the lower end, rounded downwards to the working precision. So the result is not above any point of the argument. Assumptions and use as for `upper_end` (*callers* :74, :91, :179): only printed numbers.

## `double_above` (lines 55-62)

**Assumes.**
- x is a fraction. *Callers: :73 and :180 (results of `upper_end`), :67, :396-397 and :531 (fractions), :584 and `checks/side_conditions.py:331` (results of `up`).*
- For |x| ≤ Ω, Python's `float` of a fraction gives one of the two doubles next to x (or x itself). *Specification: `Assumptions.md`, section 8, L10; source of Python 3.13 (it is the nearest double).*
- `nextafter` gives the next double. *Specification: `Audit/Common/Assumptions.md`, section 8, N33.*

**Concludes.** One output, a double d ≥ x, or +∞. It is never "not a number" and never −∞.
1. d = +∞ exactly if x > Ω. So a finite d shows x ≤ Ω. This does not need the rounding to nearest.
2. If `float` rounds to nearest, d is the least double that is not below x. For x < −Ω this is −Ω.

All three branches are covered. A tiny x > 0 gives 2⁻¹⁰⁷⁴, a tiny x < 0 gives −0.

**Computes.** *Exact object:* the least double ≥ x. d₀ = RN(x). If d₀ ≥ x, compared in fractions, d = d₀, otherwise the next double above d₀.

**Why.** For |x| ≤ Ω, d₀ is finite. If d₀ < x then d₀ < Ω, so the next double is finite; it is ≥ x because no double lies between d₀ and x. ∎

**In Lean.** `checks.clauses.double_above.contract` (`checks/clauses.lean`): the result is a double or +∞; it is +∞ exactly if x > Ω; and a finite result is ≥ x if `float` gives a double with no double strictly between it and x (`Neighbour`, the second point of Assumes; *supplier: L10, as there*). `double_above.nearest` is conclusion 2 for a `float` that rounds to nearest, and `neighbour_nearest` shows that such a `float` satisfies `Neighbour`. `nextafter` enters by its specification (`next_up`). Not in Lean: the sign of a zero result.

**Used by.** :67, :73, :180, :396-397, :531 and `checks/side_conditions.py:331`: records only. `upper_double` (:584) uses conclusion 1; its result decides the clause `charges_bounded` at :658.

**Open.** Nothing.

## `at_most` (lines 77-79)

Exact. It returns a clause for "left ≤ right", or for "left < right" if `strict` is set. **If the truth value is true, then x ≤ y (or x < y) for every real x in the left and every y in the right argument.** For two fractions it is true exactly if the inequality holds. For balls "false" says nothing. The arguments are two fractions or two balls. *Callers, by reading all of them: in `certificate` :256-373, in `side_conditions` :796-943, `not_negative` :84 (two fractions), `checks/side_conditions.py:471, 612` (two fractions).* The comparison is certain if true (*notation above; for fractions the arithmetic of Python*). A ball that is not finite gives "false" or no result. The two other entries of the clause are doubles for the record, left rounded upwards and right downwards.

## `agmon_factor` (lines 110-112)

Exact. It returns a ball that contains L₁ = (2π)^(−1/2)·(2√w)^(−1/2). Assumed: the argument is a ball of numbers w > 0 (*caller* :242, with the number w₀ of the count; *test* `final.py:517`, run before at :199; the clause at :334 demands w₀ = 39/50). For w ≤ 0 the ball would not be finite, and every clause with it would be false or stop the call. The caller uses that the ball contains L₁, in `small_first`, `small_third` and the two clauses for the fixed pair. The same formula stands at `final.py:536`.

## `coercive_l2_side` (lines 115-117)

Exact. It returns a ball that contains A₀ = ((1 + ε₀ + ε₁/√w)²/c + κ/c_μ)^(1/2)/√c, where the arguments are balls of the numbers ε₀, ε₁, κ, w, c, c_μ in this order. Assumed: w, c, c_μ > 0 and ε₀, ε₁, κ ≥ 0 (*caller* :208; *test* `final.py:517-519`, run before at :199 on the same numbers; c and c_μ of the count equal those of the parameters by `final.py:217-218`). A₀ grows with ε₀, ε₁, κ. So if these are upper bounds of the sums of the weights, A₀ is one of the constant that is meant. That they are is the conclusion of `tail_tests` (`weights/tail.py:436-451`). The caller uses only that the ball contains A₀.

## `adjoint_defects` (lines 131-158)

For the j-th adjoint field, row j of `norms` holds ten numbers. Name them T, P, F, Q, Q̂, Γ, V, G, S, Ŝ, in the order THETA, PHI, FLUX, REMAINDER, ROUNDING, GROWTH, VALUE, GRADIENT, SHARP, SHARP_ROUNDING (:123-125). Let f = `factor`, d = `sharp_divisor`, w = w₀, and U the double next to 1+10⁻⁹.

**Assumes.**
- Each row has ten finite numbers ≥ 0. *Test :148. Infinity and "not a number" stop earlier, at :226, by `data/exact.py:36` or because the text cannot be read.*
- As many radii r_i as weights ρ_i and drifts d_i, all ρ_i > 0, `n_sharp` at most the number of rows. *Test :140.*
- w > 0. *Test `adjoint/adjoint_stage.py:82`, and `final.py:217-218, 517`, run before at :191 and :199.*
- (f, d) = (1, m−½) or (√(9/5), ((m−1)²+¼)^(1/2)), and m ≥ 3. *Callers :228 and :231; test `adjoint/adjoint_stage.py:173-176`; the clause for m (:341-349) demands m = 19.*
- The parameters r_i, ρ_i, d_i, m, `n_sharp` are those with which the norms were made. *Both come from the same parameter file: `adjoint/adjoint_stage.py:177-185`.*
- Only for conclusion 2: each stored number N is at least N\* − λ, where N\* is the exact norm for its column. *Caller: `dual_norm_bounds` (`adjoint/adjoint_defect.py:662-685`), conclusion 1 of its section, through `adjoint/adjoint_stage.py:226`. The numbers are stored without rounding.* That conclusion also gives **λ ≤ 2·10⁻³⁵** for each of the ten numbers, in a run in which the stage `ranges` passed. *Test :188, before this function is called: `ranges` is among the stages that must have passed (`final.py:117, 155-162`).*
- Only for the number 1000 in conclusion 2: w = 39/50 and k = 48 (*clauses :334, :344*), r_i² ≤ 1000ρ_i (*data check `defect/ranges.py:258`*), Σ|2m·d_i|r_i ≤ 49 (*`adjoint/adjoint_stage.py:186-188` with `defect/ranges.py:246`*).

**Concludes.** One output, a list with one finite ball for each row, in the order of the rows.
1. Ball j contains D_j, the value of the formula below at the stored numbers.
2. Let Δ_j be the exact quantity defined in the section `dual_norm_bounds` of `adjoint/adjoint_defect.py`: the bound for the defect of ζ_j, with the weights 1/(|o|+½)² on the azimuthal number o. Let Δ′_j be the same with the larger weights 1/(o²+¼). Then **D_j + 1000λ ≥ Δ_j** for (f, d) = (1, m−½), and **D_j + 1000λ ≥ Δ′_j** for the second pair.

The caller pays 1000λ with φ = 10⁻²⁰ at :233. By the assumption 1000λ ≤ 2·10⁻³², so φ is enough. Both branches at :154 are covered.

**Computes.** All in balls, from exact fractions:
- ρ\* = (Σ r_i²/ρ_i)^(1/2), σ = ½Σ|2m·d_i·r_i|, L = wP + F + fQ + Q̂;
- g = 2G for j ≥ `n_sharp`, else g = min( 2G, ((fS+Ŝ)² + (G/d)²)^(1/2) );
- **D_j = U·( U·(T² + L²/w)^(1/2) + w^(−1/2)·[ρ\*(V+g) + σfΓ] )**.

**Why.** *1.* All arguments are exact, roots are taken of numbers ≥ 0, so all balls are finite. *2.* For whole o, (|o|+½)²/(o²+¼) = 1 + |o|/(o²+¼) ≤ 9/5, with equality at |o| = 1. So Q, Γ, S grow by at most f. Q̂ and Ŝ are large enough for both weights (conclusion of `cell_bounds`). In the second argument of the minimum all orders of the part G satisfy |o| ≥ m−1, which gives d. T, P, F, V, G contain no such weight. D_j grows with each number, and D_j(N+λ) ≤ D_j(N) + λ·C, where C ≤ 4.8 + (3.35·ρ\* + 1.35·σ)/√w < 900, since ρ\* ≤ √48000 and σ ≤ 24.5. ∎

**Used by.** `certificate` at :228 (first pair; compared with the stored `delta_adj`, a control only) and at :231 (second pair; the numbers D_j of the instance).

**Open.** Nothing.

## `inclusions` (lines 161-169)

Exact. For each n, with j = `indices`[n], it returns the two sides of

q_n·(2R)² + 2R·(D_n² + (e_n/μ)²)^(1/2) + o_n ≤ |s_j|·r_j

as balls, and a truth value. **If the truth value is true, the inequality holds for all points of the two balls**, so for the exact values. The arguments are q = `quad`, D = `defect`, e = `error`, o = `offset`, s = `scale`, r = `radius`, R = `rho`, μ = `mw`. Assumed: q, D, e, o have one entry for each n, in the order of `indices` (*caller* :306, :323, :327: all five lists are made from one list of components, :220-237); μ > 0 (*test* `final.py:517`, and the clause μ = 1 at :343). No sign is needed for the truth of the formula. That the inequality says something about the fields needs that q, D, e, o are upper bounds: *caller, see `certificate`*. `over_components` joins the truth values. An empty list stops there; the list has 48 entries.

## `certificate` (lines 183-403)

The numbers of all earlier stages are put once more into the closing inequalities, now for the instance, and with the Sobolev constant 2/√3 instead of the smaller sharp constant S₃ of `final.py:535`.

**Assumes.**
- The summaries that are read belong to this run and passed. *Tests :188 (`stages_passed`) and :192 (`final`); store and driver are glue.*
- Contracts of `gather`, `parameters`, `check_consistency`, `last_inequalities` and `pin_charge` (`final.py:165-271, 472-673`). Needed: `last_inequalities` returns balls that contain the exact values of its formulas for the numbers read; each entry of its table of tests is true only if the inequality holds for all points of the balls; the upper end of `pin_charge` is not below the charge of the pins. *Their own sections.*
- Arb encloses and compares as in the notation; Python's fractions are exact. *Specification.*
- Global value: the working precision, 200 bits, set at :197 and again inside `last_inequalities`. Every precision gives true conclusions; a low one would make tests fail.
- The balls handed to `up` at :211-236 are finite. *Test :402 demands the 54 tests of `last_inequalities`. Every one of these balls, or a sum or product with it, enters one of those tests; if it were not finite, one of the tests would be false (for r_∞ = +∞ it is test (i) of `last_inequalities`). Also `up` itself stops, because an infinite end has no mantissa. The balls :211, :219, :230 and :233 are finite because they are formed from finite numbers (and from `pin_charge`, which enters a test).*
- Only for conclusions 4 and 7: the numbers of the earlier stages bound what they are named after, some of them up to a loss λ. *Callers: the producing stages, table `final.py:98-147`.*
  - `delta_adj`: the loss is at most 10⁻³¹, conclusion 2 of `dual_norm_bounds` (`adjoint/adjoint_defect.py`). `zeta_L2_sup`, `zeta_L3_sup`, `beta`, `g3`, `gradWs_L3`: the loss is at most 1.1·10⁻²¹, table of `merge` (page of `adjoint/norms_stage.py`). φ is added to each of these six and is enough. `zeta_L3_sup`, `g3` and `gradWs_L3` rest in addition on NumPy's power (≤ 3u): *specification*, `Assumptions.md`, section 8, L7; on processors with AVX512, as in the certified run, two trials (≤ 1.19u for powers), otherwise the manual of the GNU C library.
  - `x_pi`: its loss is to be paid by φ, too. For this two limits are needed. No line tests them; on this data they hold, see Open.
  - `e_row`, `m0`, `m1`, `m2` have no amount of their own, and the pages that make them conclude them only up to a loss λ in the balls of the pairings. The one φ at `final.py:645` is contained in each offset o_j. It pays for all four if 1.03·10⁴·λ ≤ φ (Why, *Loss in the pairings*). This holds if, in each call of `add_pairing` with a tiny row, the lengths of the other row are at most 10¹²⁰. No line tests the lengths. By an estimate by hand they are at most 6·10⁹² in a run that ended with PASS (page `Common/Lengths.md`). (A row is *tiny* if its error length plus 1.01·n·u times its length is below 2·10⁻¹⁴⁹ and it is not exactly 0. Without a tiny row the radius pays the loss itself, however long the rows are. With one, the radii of the table still pay up to 10⁹⁸ for the other row, and φ pays up to 10¹²⁰.) This uses L4 in a weak form and L5: *specification*, `Assumptions.md`, section 8 (source of FLINT 3.6.0 and of PyTorch 2.9.1). See `orbit/box.md`, `add_pairing`, Why, 3 to 5. Only the tables of pairings are concerned.
  - `eps_chi`, `pin_gram`: conclusion 3 of `merge_parts` (page of `holds/merge.py`) pays the loss. It needs two things that no line tests; on this data both hold, see Open.
  - All other numbers are true bounds, without a loss. x\*, `x_star_box`: `defect_bounds`; `res`, `gradU_L3`, `U_sup`, `far_sup`, `far_gradL3`, `gradW_lower`: `norms_bounds` (both on the page of `defect/defect.py`). For `d_grad`, `d_0`, `sup_S`, `c_norm` see the list on the page of `final.py`, Why in `last_inequalities`. The three sums of the weights: conclusion 4 of `tail_tests` (`weights/tail.py`). `d_sup` is 0 (*test `final.py:268`*).
- The parameter files read here are those of the earlier stages. *Taken for granted ([glue]: `Audit/Common/Assumptions.md`, section 8, N27).* This unit reads them again after `final`, and no line compares their checksums with those of the earlier stages. `check_consistency` compares c, c_low, c_form, c_μ, w₀, t, τ, μ, k, m and the tables τ_l, τ^π_l with the stored summaries. It does not compare s, U and the couplings. The radii r_i and the drifts d_i are never compared as such; they enter three tests against stored numbers: `final.py:265-266`, the frequency interval at `final.py:528-530`, and `adjointNorms_agree`, up to 10⁻⁸. So the instance could have other s_j or r_j than the run, if a file was changed after `final`. The same holds for `parameters` (`final.md`).

**Concludes.** One output, the summary: 64 clauses, the instance as doubles, the table of the 54 tests, `passed`. The working precision is put back. Nothing else is changed. If `passed` is false, `run` stops at :971. **If `passed` is true, 1 to 7 hold.**

*1. The instance* consists of fractions. Exact data: w = 39/50, c = 3/50, t = 1000, c_μ = 1/10, μ = 1, τ = 400, k = 48, m = 19, the radii r_j ≥ 0 and the scales s_j ≠ 0. There are no stiff directions: their radius is ε_s ≥ 0, their offset and norm are 0. The target gap is 0. Upper ends:

| fraction | is not below |
|---|---|
| a, `coercive_l2` | A₀ of `coercive_l2_side` |
| a_p, `coercive_pin` | (t/c)^(1/2) |
| b, `row_bound` | (τ(1+2⁻¹⁸)/c)^(1/2) |
| g, `gap_size` and g′, `form_shift` | the distances ε and ε′ to the second model (`final.py:548-558`) |
| ϑ, `transfer_loss` | η = (A₀ + φ/√c + (τ(1+2⁻¹⁸)/c)^(1/2))·ε |
| M₀, `model_form_bound` and M, `form_bound` | the bounds of the frozen form, without and with ε′ |
| B, `actuator_bound` | the stored `beta` + φ |
| X, `defect_max` and N, `defect_row_bound` | x\* and (1−η)N′ |
| R, `size_bound` and r, `sup_bound` | ρ and r_∞ |
| P, `period_max` | 2π/(ω_c − δω), with ω_c = β_c/2 and δω = Σ m·abs(d_i)·r_i |
| z_j, q_j, o_j, e_j | the stored `zeta_L2_sup` + φ, the quadratic coefficient, the offset, the stored `e_row` |
| D_j and D⁰_j | the defect of ζ_j with the charge of the pins, for the weights 1/(o²+¼) and 1/(abs(o)+½)² |

and T = (a+b)/(1−ϑ), exact.

*2. For these fractions* (L₁ is the number of `agmon_factor`):
- a, a_p, b, g, g′, B, M₀, R, X, N, z_j, q_j, D_j ≥ 0 and r > 0;
- (a+b)g ≤ ϑ < 1, T > 0, and (a+b) ≤ (1−ϑ)T;
- M₀ + g′ ≤ M; ω_c > δω and 2π/(ω_c−δω) ≤ P; aX + N ≤ (1−ϑ)R;
- 2TL₁r < 1;
- 4R²·(1/w + PM + PB/μ + P/T) ≤ r²;
- 4(1/w + PM)R² + 2PR·(X + 2L₁Rr + 2(B/μ)R) ≤ r²;
- for each j: q_j(2R)² + 2R(D_j² + (e_j/μ)²)^(1/2) + o_j ≤ |s_j|r_j, and the same with D⁰_j;
- the Frobenius norm of UᵀU − I is below 1; the twist is 2;
- **(N5)** 2R/√w < G, where G is the stored lower bound `gradW_lower`. No clause says this for the fraction R; it follows, see Why.

*3. For the fixed pair* R′ = 59/250000, r′ = 1137/100000: ρ ≤ R′, r_∞ ≤ r′, and the three inequalities with r and the inclusions with D_j hold with R′, r′ in place of R, r. **(N5) is not tested for R′.** See Why.

*4. Meaning of D_j.* D_j ≥ Δ′_j + (charge of the pins) and D⁰_j ≥ Δ_j + (charge of the pins), with Δ_j, Δ′_j as in `adjoint_defects`, if `c_norm`, `eps_chi` and `pin_gram` are true bounds (assumptions of `pin_charge`). The losses in the ten norms and in `delta_adj` are paid by φ (Assumes). The charge of the pins is an L² norm divided by √w and a rounding part; it does not contain the weights in o, so the same number serves for D_j and D⁰_j.

*5. For the stated numbers* (the printed bounds, :29-31) and the constant S₃: 17.4245481 ≤ ω_c−δω, ω_c+δω ≤ 17.4245483, x\* ≤ 6.452·10⁻⁶, √c(1−η)N′ ≤ 2.473·10⁻⁵, M₋ ≤ 635.4, K₀·6.452·10⁻⁶ + N′ + K₂d_sup + φ ≤ 2.321·10⁻⁴ (this is ρ with the printed number in place of x\* in the first term; N′ keeps the calculated x\*), η < 1, the three smallness inequalities, (N5) with φ, and the 48 inclusions with D⁰_j, all with ρ = 2.321·10⁻⁴ and r_∞ = 7.1·10⁻³. The 54 tests of this second call are not demanded here (:352); the stage `final` has demanded them (:192).

*6. The 54 tests* of `last_inequalities` hold with the constant 2/√3.

*Branches.* If ϑ ≥ 1, or if ω_c > δω is not certain, the clauses that need it are set to false (:257-259, :269-272, :279-281, :297-299), so `passed` is false. Not part of the proof, but required: `adjointNorms_agree` compares the defects formed again with the stored ones, up to 10⁻⁸ relative.

*7. Meaning of the numbers.* Let the assumptions for the earlier stages hold, and let all losses be paid. Then the statements (e1) to (e7) of `last_inequalities` (page `final.md`) hold for the exact fields, for all q with |q_i| ≤ r_i. They say what these numbers bound: the distance to the second model, the form, the defect, the period and the pins, the matrix U, the pairings with ζ_j, and the gradient of W^q. They hold also with the fractions of the instance:
- (e1) with g and (a+b)g ≤ ϑ < 1; (e2) with M;
- (e3) as a·N(D^q) + S_c(D^q) ≤ aX + N ≤ (1−ϑ)R, because d_sup is 0; and N(D^q) ≤ X;
- (e4) with P, B, T, R, r and the three inequalities of 2 that contain r; (e5) as it stands;
- (e6) with q_j, e_j, o_j, R, and with D_j as well as with D⁰_j; (e7) with R, by (N5).

With R′, r′ in place of R, r the same holds, except (e7); except that (e6) is tested with D_j only, not with D⁰_j; and except that (e3) then needs aX + N ≤ (1−ϑ)R′. No clause says this last inequality; it follows if R ≤ R′ (Why).

The function does not say that these inequalities imply the theorem, and not that 2/√3 is allowed. The second is easy: an upper bound stays true if the constant in it is made larger, and 2/√3 > 1.15 > 0.43 > S₃.

**Computes.** The chain of `last_inequalities` in balls of 200 bits, once with 2/√3 and once with S₃. Then the upper ends as fractions. Then each inequality again: between fractions exactly, or between balls that are made from the fractions. D_j = ↑( ball j of `adjoint_defects` for the second pair + φ + charge ); D⁰_j = ↑( stored `delta_adj` + φ + charge ). At :396-398 every number of the instance is written as a double rounded upwards. For c, w, r_j, s_j a larger number is not always allowed. This is a record; whoever writes a certificate must take the fractions.

**Why.** *1, 2, 3, 5, 6:* a comparison that is true holds for all points of its balls, so for the exact values and for the fractions, which their balls contain; `up` gives the upper ends. *(N5):* let r₀ be the exact upper end of the ball ρ. The test `final.py:656` is true, so 2x/√w + φ < G for every x in that ball, also for r₀. R ≤ r₀(1+2⁻¹⁹⁹), and r₀ ≤ 59/250000 by :296. So 2R/√w ≤ 2r₀/√w + 10⁻⁶² < G. *4:* conclusion 2 of `adjoint_defects`, and 1000λ ≤ φ.
*7:* the 54 tests hold (:402) and 2/√3 ≥ S₃, so conclusion (e) of `last_inequalities` applies to the call :199. Each fraction g, g′, M, X, N, P, B, R, r, q_j, e_j, o_j, D⁰_j is not below the number whose place it takes, T is not below (a+b)/(1−η), and the inequalities that (e) uses hold for the fractions by 2. In (e3), S_c(D^q) ≤ (1−η)N′ ≤ N by the proof of (e3).
*(N5) for the fixed pair.* The verdict does not use it. If the final theorem is applied with R′ = 59/250000, it needs 2R′/√w < G, that is G > 5.3444·10⁻⁴. The tests guarantee only G > 5.2560·10⁻⁴ (:373) and G > 2R/√w. Example: G = 5.3·10⁻⁴ passes both if R ≤ 2.34·10⁻⁴, but w·G² = 2.191·10⁻⁷ < 4R′² = 2.228·10⁻⁷. With the instance's own R nothing is missing. No function of the program relies on the fixed pair. One look at `gradW_lower` in the summary of the stage `defect` settles it for a given run. Also aX + N ≤ (1−ϑ)R′ is no clause of its own; it follows from R ≤ R′, which one sees from the stored `sizeBound`.
*Loss in the pairings.* Let each ball of the pairings have a radius that is too small by at most λ. By the proof of (f) of `last_inequalities`, the exact e_j is then larger than the held one by at most 10λ, and the exact o_j without its φ by at most 10201λ. The root √(D_j² + (e_j/μ)²) grows by at most 10λ, since μ = 1 (clause :343, 346-349). Its factor is 2R < 5·10⁻⁴ (R ≤ ρ(1+2⁻¹⁹⁹) and ρ ≤ R′, clause :296), and 2R′ for the fixed pair; 2ρ < 5·10⁻⁴ for the stated numbers. So all inclusions of 2, 3 and 5 hold for the exact numbers if o_j is taken without φ and 1.03·10⁴·λ ≤ φ. *Size of λ:* only calls of `add_pairing` with a tiny row add to it. If the length and the error length of the other row are at most L there, L ≥ 1, then λ < 7.2·10⁻¹⁴⁵·L (`final.md`, `last_inequalities`, Why of (f)). For L = 10¹²⁰ this gives 1.03·10⁴·λ < 7.5·10⁻²¹ < φ. ∎

**In Lean.** `checks.clauses.certificate.contract` (statement in `checks/clauses.lean`; definition and proof in `checks/ClausesCertificate.lean`). In the model, `up` is any number not below its argument (for `size_bound` it is also at most a relative 2⁻¹⁹⁸ above the upper end of the ball of ρ, `R_near`; (N5) uses this), and a comparison can be true only if the inequality holds. So `Upper`, `Clauses`, `Tests` and `StatedBounds` below are part of the definition; the theorem derives (N5), ρ ≤ R′ and (e1) to (e7) from them, and proves S₃ ≤ 2/√3. If the truth value is true: each fraction is not below what it takes the place of (`Upper`, the table of 1); the inequalities of 2 and 3 hold (`Clauses`); the 54 tests hold with 2/√3 (`Tests`); the numbers of 5 satisfy their inequalities (`StatedBounds`); (N5) holds for the fraction R; ρ ≤ R′; and S₃ ≤ 2/√3. If in addition the sizes in `last_inequalities.Stages` hold (row weights > 0 and t_l ≤ τ(1+2⁻¹⁹), w₀ ≤ 39/50, r_i ≥ 0, m ≥ 0, the assumptions of `pin_charge`; *suppliers: named there, in `Audit/final.lean`*) and d_sup = 0 (*test `final.py:268`*), then (e1) to (e7) hold, each for all exact objects that the stored numbers bound, with the balls (`Concludes`) and with the fractions (`Meaning`), and D, D⁰ and the inclusions for the stated numbers contain the charge of the pins (`Charged`). Inputs of the theorem: the numbers that are read, and the bounds of `adjoint_defects` for the second pair. An instance with all assumptions: `certificate.example_core` (`checks/ClausesCertificateExample.lean`). Not in Lean: reading the summaries (185-195), the clauses on the values of the instance (341-349), writing the summary (384-403), `adjointNorms_agree`, the clauses on the twist and on the stiff directions (except ε_s ≥ 0), the last sentence of conclusion 7 (the statements with R′, r′ in place of R, r; only the inequalities `Clauses.fixed_*` are proved), and that the losses in the numbers of the earlier stages are paid (Assumes, Why).

**Used by.** The table of units (:957): `run` calls it at :968 and demands `passed` at :971; `merge` counts 64 clauses and 54 tests at :983-986.

**Open.**
- **[warning]** *`eps_chi` and `pin_gram`* are true bounds only if no cell at the edge of the support was left out and the numbers in the bubble table are not huge (page `holds/merge.md`; `LIMITS.md`, rows 3 and 29). No line tests either. On this data both hold.
- **[warning]** *Is φ enough for `x_pi`?* (`LIMITS.md`, rows 28 and 34.) By the page of `defect/projected.py` it is, if the last break before 1 in the state's mesh in t is at least 1/2 and the largest row weight is at most 10⁸⁰. No line tests either. Both hold for the data that was looked at.

## `weights_run` (lines 411-435)

It repeats the calculation of the stage `weights` (`weights/stage.py:17-30`), on request with a larger bound near the origin. Let g(j) ≥ 0 be the stored bound of the gradient of the vorticity on the mesh cells that touch R = 0 (`gradomega_unscaled`).

**Assumes.**
- The range monitor runs in this process, and the five modules `tail`, `functions`, `class_certificates`, `bernstein`, `mode_weights` are rewritten by it. *Test :418-420. It is started at `driver/worker.py:340-342` with the list `driver/stages.py:87` and never stopped.*
- No range event. *Test of the caller: :553, demanded at :563 and :569-571. It covers all products, quotients and powers in the five modules. It does not cover the product at :427, which stands in this file; see the next item.*
- With a factor F: F is a double ≥ 1, each g(j) is a double, and g(j) = 0 or 2⁻¹⁰⁰⁰ ≤ g(j). *Caller :537 gives F = RN(1011/1000). Test :533-534, demanded at :569-571. 64 bits: the array is made at `bounds/second_model_suprema.py:764`, filled at :783 and joined without a change of type at :827; the sections `suprema_of_rows` (conclusion 2) and `merge_rows` conclude it. The test :532 converts to 64 bits first, so it would not notice an array of 32 bits.* If F·g(j) were infinite, the test `weights/tail.py:92-93` stops.
- The stored potentials are upper bounds, for one a = `a_frame`. *Caller: the stage `bounds_second_model`, section `suprema_of_rows` of `bounds/second_model_suprema.py`.* The stored lengths and charges of the cells are right. *Caller: `charges_table`, `cells/suprema_stage.py`.*
- Contracts of `tail_enclosures`, `certificate_cells`, `tail_tests` (`weights/tail.py`). *Their own sections.*
- The weight functions, the weight tables, the cells and the modes of the forces are read from the files that the earlier stages read. *Taken for granted (`Audit/Common/Assumptions.md`, section 8, N27). The clause `weights_stage_agrees` (:551-552) compares the counts and four margins with those of the stage `weights`. A changed file would probably be seen there, but this is no proof.*
- a₋ = RN(ω₋/m) and a₊ = RN(ω₊/m) satisfy m·a₋ ≤ ω₋ and ω₊ ≤ m·a₊, for the limits ω₋, ω₊ of the parameters. Rounding to nearest alone does not give this. *Test :849-851, exact, in the unit `side_conditions`.*

**Concludes.** Outputs: four returned objects, and the event count of the monitor, which can only grow. The stored arrays are not changed: the factor goes into a new array.
1. `enc` is a result of `tail_enclosures` for the stored weight functions and the bounds g′ instead of g. So its conclusion holds for every a with ω₋ ≤ m·a ≤ ω₊, and with a constant c′ ≥ (1+7u)·c_form. Without a factor g′ = g. With a factor **g′(j) ≥ (1−u)·F·g(j)**; all other potentials are the stored ones.
2. `cc` is the result of `certificate_cells` for this `enc`: for each cell of the certificate the list of mesh cells that meet it.
3. `low_table` is the table of the data, unchanged. It is finite and has a column for each cell. *Tests `weights/tail.py:353-356`.*
4. `summary` is the summary of `tail_tests` for `enc` and `cc`. **The call does not demand that these tests passed.** The caller reads the results at :539 and :547-552.

A test that fails inside the three functions gives no result.

**Computes.** The three calls of `weights/stage.py:26-30` with the same arguments, except g′(j) = RN(F·g(j)). The constant of the tests is c′ = RN(RN(c_form)·(1+10u)) (`weights/tail.py:105`).

**Why.** If g(j) = 0 then g′(j) = 0. Otherwise F·g(j) ≥ 2⁻¹⁰⁰⁰, so the product has a relative error of at most u. Since ω₋ ≥ m·a₋ and ω₊ ≤ m·a₊, each a in question lies in [a₋, a₊]. The rest is the contract of the three functions; they use of g only that it is a finite number ≥ 0 that bounds what it is named after. ∎

**In Lean.** `checks.clauses.weights_run.contract` (`checks/clauses.lean`) is the product of line 427 alone: for a double F ≥ 1 and g = 0 or g ≥ 2⁻¹⁰⁰⁰, a finite product is ≥ (1−u)·F·g and ≥ g, and otherwise it is +∞. Not in Lean: the monitor, the three calls and their contracts, and the rest of conclusions 1 to 4.

**Used by.** `first_radial_row` at :537 (with F) and :542 (without).

**Open.** Nothing.

## `table_gaps` (lines 438-474)

The cells use, for blocks l and shifts l−n, five lower bounds from a table: b = (b_h, b_e, b_ω, b_s, b_v) for each cell K. This function compares the table with the bounds that `weights_run` has formed.
Notation: L is the last block with own weights. A class v is |l| = v for v ≤ L, and |l| > L for v = L+1. For a pair (v, v′) and a mesh cell Z, `coefficient_bounds` (`weights/tail.py:251-262`) gives held numbers h, e, a_ω, a_s, b̂. They are lower bounds of exact quantities h°, e°, a_ω°, a_s°, b̂°.

**Assumes.**
- `enc`, `cc`, `low_table` come from one call of `weights_run`. *Caller: `failures`, called at :538, :543, :546 with the results of :537 and :542.*
- `enc.levels` and `enc.harmonics` are whole numbers, and `enc.n_classes` = L+2. *Conclusion 1 of `tail_enclosures` (`weights/tail.py:86, 102, 131`).*
- Contract of `tail_classes` (`weights/class_certificates.py:54-97`), called at :447 with the form l for v and the form l−n for v′. *Its own section.* It wants a set of harmonics that contains −β with each β: line 444 adds the negatives. It gives one entry for each class 0, …, L+1, in this order, with `member` = 1 for the class L+1 and 0 for the others (its table, for one level). The test :448 compares the number of entries with `enc.n_classes`.
- Contract of `coefficient_bounds` and of `_pair_test` (`weights/tail.py:331-334`): if its result is ≥ 0 and 0 ≤ b_ω ≤ 80000, then a_s° + 2·min(a_ω° − b_ω, 0) ≥ b_s for every Z in the list of K. *Their own sections.*
- No entry of a_ω or a_s of `coefficient_bounds` is +∞. *As for `_pair_test` (`weights/tail.md`): their inputs are tested finite (`weights/tail.py:224, 234`), and an overflow would be a range event, demanded absent at :553, :563.* The tests :466 and :473 do not see this, since the gaps are minima. The same suppliers give that h, e and b̂ are not +∞; the last step of conclusion 2 (to the exact numbers) needs this.
- b_ω ≤ 80000 in both tables. *Data check `checks/data_conditions.py:502, 628-647`, demanded at `checks/side_conditions.py:690-704`. The number b_ω of `all_cells` is taken from the base table without a change (`cells/mode_weights.py:36-42`).* The bound is needed: for larger b_ω the rounding inside `_pair_test` is not covered.
- There is exactly one level of weights. *Test `weights/functions.py:73`.* All cells belong to it. *Test `weights/tail.py:283`.*
- The cells take their numbers from the same function. *`cells/mode_weights.py:45-50` calls `all_cells` with (|l|, |l−n|). So a table stored in 32 bits does no harm here.* For |l−n| > L+1 the value is that of L+1.

**Concludes.** It hands out one triple for each pair (v, v′) with 0 ≤ v ≤ L and 0 ≤ v′ ≤ L+1, in this order; for v = L+1 no cell reads the table, and nothing is handed out (:456-458). Nothing else is changed, except that the event count of the monitor can grow. A triple is:
1. a truth value: v′ = L+1 (or v = L+1), that is, the pair lies in the part where the weights are glued to the tail. It is `member` of v or of v′ from `tail_classes`;
2. `gaps`, a 5 × (number of cells) array of finite doubles. In the column of K, the entry is **≥ 0 if and only if**: (row 0) h ≥ b_h for all Z in the list of K; (row 1) e ≥ b_e for all these Z; (row 2) b_ω ≥ 0; (row 4) b̂ ≥ b_v for all these Z. If the entries of rows 2 and 3 are ≥ 0, then a_s° + 2·min(a_ω° − b_ω, 0) ≥ b_s for all these Z. By the contract of `coefficient_bounds` the exact h°, b̂° then satisfy the same inequalities, and e° does if e ≥ 0 on these Z. This function does not test e ≥ 0. It is demanded elsewhere: for the raised bound by the pointwise result (`weights/tail.py:371, 445`, read at :539), for the plain run by the equality with the passed stage `weights` (:551-552);
3. `low_gaps`: the same for the second table, or nothing if v is above its last block. For v′ > 46 the entry for 46 is used (`weights/tail.py:26`). Outside `weights/` and `checks/` the second table is only loaded and checked for its form (`data/read.py:899-908`, `data/checks_stage.py:24`), not used, so nothing rests on this rule.

A gap that is infinite or "not a number" gives no result: tests :466 and :473. Cells without a column in the second table would be left out (:450-451, :471-472); there are none, by the test `weights/tail.py:353-355` on the same objects.

**Computes.** With minima over the list of K: RN(min h − b_h), RN(min e − b_e), b_ω, RN(min RN(a_s + 2·min(RN(a_ω − b_ω), 0)) − b_s), RN(min b̂ − b_v). These are the formulas of `weights/tail.py:415-417`, written a second time.

**Why.** For doubles x ≠ y, |x−y| ≥ 2⁻¹⁰⁷⁴, and rounding keeps order. So RN(x−y) has the sign of x−y, and no error enters rows 0, 1, 4. Row 3 is the contract of `_pair_test`. ∎

**In Lean.** `checks.clauses.table_gaps.contract` (`checks/clauses.lean`), for one cell K and one pair of classes, if the five gaps are finite: the gaps of rows 0, 1, 4 are ≥ 0 exactly if the inequality holds on all mesh cells of the list of K; row 2 is the number of the table; and if 0 ≤ b_ω ≤ 80000 and gap 3 is ≥ 0, then a_s° + 2·min(a_ω° − b_ω, 0) ≥ b_s on each of these mesh cells whose a_ω, a_s are not +∞. There a_ω°, a_s° are numbers that stand to a_ω, a_s as in conclusions 3 and 4 of `coefficient_bounds` (`PairHeld`; it asks also |a_ω| ≤ 1 + 10(|A₊| + |A₋| + S), with the A_± and S of the reserve in conclusion 3; `pairHeld_of_coefficient_bounds` obtains all of it from that contract and the formula for a_ω). Not in Lean: the truth value `member` and `tail_classes`, which cells are active, the second table, the choice of the row of the table, and that the inequalities for the held h, e, b̂ pass to the exact ones.

**Used by.** `failures` at :482.

**Open.** Nothing.

## `failures` (lines 477-492)

**Assumes.**
- The triples are as `table_gaps` concludes, in particular finite. *Tests :466, :473.*
- `rows` is a function that gives, for the truth value of a triple, a list of row numbers from 0 to 4; it may be empty. *Callers :538 (all five rows inside the glued part, rows 0-3 outside), :543 (no row inside, row 4 outside), :546 (all rows).*

**Concludes.** Two outputs, each with an entry for `table` and one for `low_table`.
1. `count`: the number of pairs (triple, cell) with a negative gap in at least one of the rows asked for. So **`count` = 0 means that all gaps in these rows are ≥ 0**, for every triple and every cell. If no row is ever asked for, it is 0 and says nothing.
2. `smallest`: the least of these gaps and of the number 9. It is used only for a comparison with the stored result (:549-550) and in the record.

The two calls :538 and :543 together ask for all five rows of every triple. The first uses the raised bound g′, the second the stored g. That row 4 outside the glued part may be tested with g alone belongs to `first_radial_row`.

**Computes.** Counting and minima, without rounding.

**Why.** All gaps are finite, so g < 0 is false only if g ≥ 0. ∎

**Used by.** `first_radial_row` at :538, :543 and :546. The clauses `supGradVort_ge` and `ampGradVort_ge` need the counts 0 (:544-545).

**Open.** Nothing.

## `exterior_labels_run` (lines 498-514)

The stage `exterior` tests the angular modes (n, l) that the elimination does not treat. It does so on the cells and on the region outside the square [0, H₀]². This function makes the same test for another list of bounds, `enc`. Its only caller gives the `enc` with the raised bound near the origin, and wants to know that nothing changes.

**Assumes.**
- `enc` is a result of `tail_enclosures`, with its conclusion. *Caller :540, from `weights_run` (:537); section `weights_run`, conclusion 1.*
- The weight table lies below the exact coefficients that belong to this `enc` (assumption 2 of `exterior_labels`): on each cell K, for |l| ≤ L and every n, the row T₀, …, T₄ for (|l|, |l−n|) satisfies T₀ ≤ h°, T₁ ≤ e°, T₃ ≤ a_s° + 2·min(a_ω° − T₂, 0), T₄ ≤ b̂°. *Later tests in the same unit: the counts of :538 and :543 must be 0 (:544-545, 569-571); conclusions 2 and 3 of `first_radial_row`. This is no circle: these counts do not use the result of `exterior_labels`.*
  - T₀ to T₃, and T₄ for |l−n| > L, are tested with the raised bound F·g, which is the one in `enc`.
  - **T₄ for |l−n| ≤ L is tested only with the stored bound g.** So for these labels a row of the first test in `exterior_labels` speaks of a b̂° formed with g. This is enough: in b̂° the factor 1/(1−t₁)² stands in the formula already (**Why** of `first_radial_row`).
- The range monitor runs in this process and the module `exterior/labels.py` is rewritten by it. *Test :503.* No range event during the call. *Test of the caller: the events are counted at :553, after this call, and 0 is demanded at :563 and :569-571.*
- The other arguments are those of the stage `exterior`: cells, table of weights, stored bounds of the cells, charges of block 0 with their l_b, the limits a₋, a₊ of the frequency, and κ. *Read side by side: :504-509 and `exterior/stage.py:26-31` take the same stored objects and the same parameters.*
- κ ≥ √(7/2) as a number. *Test `exterior/labels.py:89-90` in doubles; exact test κ² ≥ 7/2 at :680 with :794-796.*
- Contract of `exterior_labels` (`exterior/labels.py:59-286`). *Its own section.*

**Concludes.** Outputs: a truth value, a whole number, and the event count of the monitor, which can only grow. Nothing stored is changed.
1. The truth value is true only if both tests outside the square pass for `enc`: the one for n = 0 and the one for n ≠ 0 (`exterior/labels.py:255, 278, 286`).
2. The number is the count of keys (cells, and the word "exterior") whose lists of accepted modes differ between this call and the stored result. A key that stands on one side only is counted too. **It is 0 if and only if the two results are equal.**

So the answer (true, 0) says: each list of modes that the stage `exterior` has accepted is also accepted with `enc`. The caller demands this answer (:557).

*Not concluded:* that the stored numbers of the two tests outside the square (smallest coefficients, margin) are the same. They are not compared. They use only mesh cells outside the square, and none of these lies on the first ring (test `exterior/labels.py:140`), so the raised bound does not enter them.

**Computes.** The call; then a comparison of whole numbers, words and texts. The new result is first written as JSON text and read again, because the stored one went the same way. No rounding.

**Why.** Equality of the entries for all stored keys, and no new key, is equality of the two dictionaries. ∎

**Used by.** `first_radial_row` (:540).

**Open.** Nothing of its own. Handed on from `exterior_labels`: **[warning]** no line tests whether the weight table is stored with 64 bits (`LIMITS.md`, row 20: it is, on this data).

## `first_radial_row` (lines 517-572)

Let t = R/(R+L₀) and s = 1−t. The *first ring* is 0 ≤ t ≤ t₁, so 1−t₁ ≤ s ≤ 1 there. In the theorem the bound for the gradient of the vorticity has on each mesh cell the form s²·(constant). Near R = 0 the program stores a plain bound g(j) of its size on the mesh cell j of the first ring. The constant must then be g(j)/(1−t₁)², and s² times it can be larger than g(j), by the factor 1/(1−t₁)² at most. So the tests of the stages `weights` and `exterior` must also hold with a larger g. This function makes them again with F·g, F = RN(1011/1000) (:408). **Without this unit the first ring is not covered.**

**Assumes.**
- 0 = t₀ < t₁ < … ≤ 1. *Test `weights/tail.py:82`, run inside the call :537. If t₁ = 1, the division at :528 stops.*
- g(j) ≥ 0 and finite. *Test `weights/tail.py:92-94`, in both runs; finite also by the clause at :534.*
- g(j) is an upper bound of the size of the gradient of the vorticity on the cell j, summed over the harmonics. *Caller: the stage `bounds_second_model`, section `suprema_of_rows` of `bounds/second_model_suprema.py`.*
- g is an array of 64-bit numbers. The array is raised in its own type at :427; the function converts only its own copy (:532). *Sections `suprema_of_rows` (conclusion 2) and `merge_rows` of the page `bounds/second_model_suprema.md`; the array is made so at `bounds/second_model_suprema.py:764, 783`. No line of this file tests it.*
- Contracts of `weights_run`, `failures` and `exterior_labels_run`. *Their sections.*
- The stored summary of the stage `weights` has passed. *Required at `weights/stage.py:43, 50`; the stage `weights` runs before (`driver/stages.py:81-87`).*

**Concludes.** Output: a summary with eight clauses, a record, and `passed`, the conjunction of the eight (:569-571). `run` stops if it is not true (:971). If `passed` is true, then:
1. RN(F·g(j)) ≥ (1−u)·F·g(j) ≥ g(j)/(1−t₁)² for each j. (Clauses `factor_covers_first_cell`, `firstRow_normal`.)
2. With the raised bound, all pointwise tests of the weights hold, and so do rows 0 to 3 of the comparison with both tables of weights, for every triple that `table_gaps` hands out. (These are all pairs of classes with |l| ≤ L. In the second table: up to its last block.) For pairs inside the glued part row 4 holds with it too. (Clauses `supGradVort_ge`, `ampGradVort_ge`; they are one truth value under two names.)
3. For the other pairs row 4 holds with the stored bound g. This is enough, see **Why**.
4. The modes that the stage `exterior` accepted are accepted with the raised bound. (Clause `labels_at_factor`.)
5. The second text of the comparison (`table_gaps`) gives the same counts and the same smallest gaps, bit for bit, as the text in `weights/tail.py`, and the plain run gives the stored entry `tests` of the stage `weights`: the counts of failures and the four smallest margins. The other entries of that summary are not compared. (Clauses `plain_run_agrees`, `weights_stage_agrees`.)
6. No range event in both runs and in the call of `exterior_labels_run`. (Clause `range_events`.)

*Not repeated with the raised bound:* the test in `plane/admissible_charge.py`. This does no harm. Its credits belong to cells with inner radius r₁ > 0, and the clause `firstRing_lt_cells` (:857-861) says that the first ring ends before the smallest such r₁.

**Computes.**
- The exact fractions 1/(1−t₁)² and F·(1−2⁻⁵³), and their comparison.
- For the entries g(j) ≠ 0: the exact comparison |g(j)| ≥ 2⁻¹⁰⁰⁰. An infinite entry or "not a number" makes the clause false.
- Run 1: `weights_run` with F, `failures` with rows 0-4 (glued part) or 0-3 (others), the pointwise result, the modes outside. Run 2: `weights_run` without F, `failures` with no row (glued part) or row 4 (others), and once more with all rows for clause 5.
- `supGradVort_ge` is true only if the factor covers, the pointwise tests pass and all four counts are 0.

**Why.** 1: if g(j) = 0 both sides are 0. Otherwise F·g(j) ≥ 2⁻¹⁰⁰⁰, so the relative error of the product is at most u. 2 and 3: `failures` says that a count 0 means "all gaps ≥ 0". Row 4 compares the lower bound of the velocity coefficient. There g enters only as L₀²·g/(1−t₁)² (`weights/tail.py:59-62`, used at :186 and :212 of that file; outside the glued part only at :186), so the factor stands in the formula already. The unscaled g enters only row 3, through the lower bound of a_ω (:135, :201, :205 of that file). ∎

**In Lean.** `checks.clauses.first_radial_row.contract` (`checks/clauses.lean`) is the step of lines 527-534 (conclusion 1): if the two truth values are true, 0 ≤ t₁ ≤ 1 and g ≥ 0 (*tests `weights/tail.py:82, 92-94`*), then t₁ < 1 and for each j: g(j)/(1−t₁)² ≤ (1−u)·F·g(j) ≤ RN(F·g(j)), and a finite RN(F·g(j)) is ≥ g(j)/(1−t₁)². Not in Lean: the two runs and conclusions 2 to 6.

**Used by.** The table of units (:957), hence `run` (:968-972) and `merge` (:979-989), which demands `passed` and exactly 8 clauses. The numbers in the record are not read.

**Open.** Nothing of its own. Handed on: the **[warning]** named in `exterior_labels_run`.

## `upper_double` (lines 582-584)

**Assumes.** b is an Arb ball. *Callers :649, :650, :653, :654.*

**Concludes.** One double. It is ≥ every number of the ball b, or it is +∞. It is +∞ in particular if b is not finite (also for "not a number") or if the upper end is larger than the largest double. It is never "not a number". So a finite result says that b is bounded above by it.

**Computes.** The upper end, rounded upwards to the working precision (200 bits, :642), by `up`; then the least double at or above it by `double_above`. If b is not finite, +∞.

**Why.** The conclusions of `up` (:42-44) and `double_above` (:55-62). ∎

**In Lean.** `checks.clauses.upper_double.contract` (`checks/clauses.lean`). The input is the upper end that `up` gives, as mantissa and exponent, or nothing if b is not finite. The result is a double or +∞. It is +∞ if b is not finite. If b is finite, it is +∞ exactly if the upper end is > Ω. Under `Neighbour` (see `double_above`) a finite result is ≥ the upper end, and ≥ every number of b if the upper end is not below b. Not in Lean: `up` itself, which supplies the last condition.

**Used by.** `exterior_charges` at :649, :650, :653, :654.

**Open.** Nothing.

## `beyond_square` (lines 587-596)

The mesh cell (i, j) is the set t_i ≤ t ≤ t_(i+1), x_j ≤ x ≤ x_(j+1), with R = L₀·t/(1−t), ρ = R·√(1−x²), z = R·x. On the last ring R is unbounded.

**Assumes.**
- 0 = t₀ < t₁ < … = 1 and 0 = x₀ < x₁ < … = 1, in doubles. *Test `weights/tail.py:82` on the same stored arrays, in the stage `weights` and in the unit `first_radial_row`. They are made so at `bounds/second_model_suprema.py:735-737, 812-815`.*
- 1−x_j ≥ 10⁻⁴ for each x_j < 1. *Test `weights/tail.py:68-74`, called at :84 of that file. Sharper: 1−x_j² ≥ 4·10⁻⁴ at :867-868.*
- NumPy rounds each sum, difference, product, quotient and root of real doubles once. *Specification: `Assumptions.md`, section 5.*
- L₀ is finite and > 0, and H₀ is finite and ≥ 1; with a very small H₀ the products could underflow. *Test `weights/functions.py:76-77` for the L₀ of the weights, run at `weights/tail.py:101`; H₀ = 40960 by the clause `cellsH0_eq`, `checks/side_conditions.py:672-674`.*

**Concludes.** One table of truth values, one for each mesh cell. **Each mesh cell that contains a point with ρ ≥ H₀ or z ≥ H₀ is marked.** All cells of the last ring are marked. A cell may be marked although it has no such point; this only makes the later tests stronger.

**Computes.** Exact: the largest ρ and z on the cell are at most P = R_(i+1)·√(1−x_j²) and Z = R_(i+1)·x_(j+1), with R_(i+1) = L₀t_(i+1)/(1−t_(i+1)), and ∞ on the last ring. In doubles all operations are rounded to nearest; at the end each product is multiplied by RN(1+10⁻¹²). A cell is marked if one of the two results is ≥ H₀. The replacement of "not a number" is never used: x_j < 1 and x_(j+1) > 0, so ∞ is never multiplied by 0.

**Why.** Let y = 1−x_j². If x_j > 0, the error of RN(x_j²) is at most u, relative to y at most 10⁴·u, so RN(√·) has relative error at most 5004u. With the at most 5 other roundings the held product is ≥ (1−5010u)·P. The factor 1+10⁻¹² is larger than 1+9006u, so the result is ≥ P. For Z no root occurs. A product that overflows is ∞, so the cell is marked. A product that comes near H₀ is far from the smallest numbers. ∎

**In Lean.** `checks.clauses.beyond_square.contract` (`checks/clauses.lean`) proves the conclusion, under the assumptions above (`Grid` for t and for x): the cell (i, j) is marked if it has a point with t < 1 and ρ ≥ H₀ or z ≥ H₀, and all cells of the last ring are marked. NumPy's operations are those of `ArithModel`; the function is modelled entry by entry. Not in Lean: the shapes of the arrays.

**Used by.** `exterior_charges` at :635. The same formulas stand at `exterior/labels.py:135-139` and `weights/tail.py:289-296`.

**Open.** Nothing.

## `formed_charges` (lines 599-620)

**Assumes.** The arrays have the shapes (rings × x-intervals), or this times the number of harmonics. *Caller: `bounds/second_model_suprema.py:764-766`. For the arrays that are used, :638 and :656 reshape them to these sizes; a wrong number of entries stops.* The grid is increasing from 0 to 1. *As in `beyond_square`.* No assumption on rounding is needed, because of what is claimed.

**Concludes.** Seven new arrays of doubles; the inputs are not changed. **The only property that is used: if an entry is finite, then the stored number from which it is formed is finite.** On the first ring the three bounds of the gradient are not used; there the entry is the stored first row. The function gives no upper bounds: the products are rounded to nearest and no margin is added. Nothing may be built on their values.

**Computes.** With s = 1−t_i, h a stored bound, all operations rounded to nearest: s²h/L₀ for the strain, the vorticity and the gradients of the harmonics; s³h/(t_i·L₀²) for the three bounds of the gradient of the vorticity, and the stored first row in place of it on the first ring; t_(i+1)·s·h for the velocities of the harmonics.

**Why.** ∞ or "not a number" times a positive number, divided by a positive number, is not finite. ∎

**Used by.** `exterior_charges` at :655, only for the test "finite" on the marked cells (:656-657).

**Open.** Nothing.

## `exterior_charges` (lines 623-665)

Outside the square the theorem has one charge function for all modes: the strain, the products and the gradient of the vorticity, and the last one also times and divided by the length c_ex/s. It asks that these functions are bounded, by one constant for all modes. The size of the constant does not matter.

**Assumes.**
- The grid, L₀ and H₀ are as in `beyond_square`. *See there.*
- c_ex > 0. *Tests `weights/tail.py:314-315`, `exterior/labels.py:141-142`, `final.py:237`. In this function a c_ex equal to 0 would give infinite numbers, hence no pass.*
- Every stored bound is ≥ 0. *Test `weights/tail.py:92-94` for 12 of the 14 arrays. `strain_opnorm` and `W_sup` are not in that list; that they are upper bounds of sizes, hence ≥ 0, is the contract of `_sub_cell_suprema` (`bounds/second_model_suprema.py`).* It is needed only to read "finite" as "bounded". The products in conclusion 3 use only arrays that are tested.
- The 14 stored arrays (:578-579) are the bounds that the theorem uses outside the square. *Caller: the stage `bounds_second_model`.*
- L₀, c_ex and H₀ are read again from data files. That these are the files of the earlier stages is *taken for granted* (`Audit/Common/Assumptions.md`, section 8, N27; see `side_conditions`).
- The range monitor is not needed. Events are counted in this unit too, but not read.

**Concludes.** Output: a summary with one clause, `charges_bounded`, some records, and `passed`, which is the same truth value. If the function returns with `passed` true, then:
1. No mesh cell of the first ring is marked by `beyond_square` (:636), and t_i > 0 on each marked cell (:640).
2. On all marked cells the 14 stored bounds are finite, for all harmonics. (For `gradomega_unscaled` this says nothing: off the first ring the array is 0 and bounds nothing.) The seven arrays of `formed_charges` are finite there too.
3. On all marked cells and for all harmonics the four products s²h·c_ex/(t_i·L₀²), s⁴h/(t_i·L₀²·c_ex), s·h′·c_ex/L₀ and s³h′/(L₀·c_ex), with s = 1−t_i, are finite. Here h bounds the gradient of the vorticity and h′ the gradient of the harmonics. The returned numbers `gradient_times_length` and so on are ≥ these products.

So the charge functions are bounded outside the square, by finitely many finite numbers that do not depend on the mode. If one number is infinite or not a number, then `passed` is false. If no cell were marked, the maximum of an empty list would stop the call; but the last ring is always marked.

*Not concluded:* any useful size of the constant. The records are not read by any later line.

**Computes.** Balls with 200 bits from the exact doubles t_i, h and the exact fractions L₀, c_ex; then `upper_double`, then maxima of doubles. The maximum is taken after rounding up, so it is an upper bound.

**Why.** On a marked cell s ≤ 1−t_i and 1/t ≤ 1/t_i with t_i > 0. Each charge function is increasing in s and in 1/t, so its value at t_i bounds it on the cell. There are finitely many cells and harmonics. ∎

**Used by.** The table of units (:957), `run` (:968-972), `merge` (:979-989).

**Open.** Nothing.

## `root_constants` (lines 670-683)

It gives a table of the constants of the program that stand for a square root, each with the number q that its square must reach. For q = 7/2: the constants at `exterior/labels.py:18`, `weights/tail.py:21`, `cells/suprema.py:31`, `cells/charges.py:26` and the parameter κ of the modes outside. For q = 9/8: `cells/leaf_data.py:20` and `cells/charges.py:27`. For q = 9/2: `cells/suprema.py:32`. It computes nothing. The only caller (:794-796) demands that each constant K is a finite double and that K² ≥ q as exact fractions. With K > 0 this gives K ≥ √q, so no accuracy of the library's power function is needed. **Assumes:** K > 0; seven constants are products of positive numbers by their formula, and κ is tested at `exterior/labels.py:89-90`, the only place where it is used. The list must be complete: a new constant would not be noticed by the program. All files were searched for such constants, and no other was found; `plane/admissible_charge.py:18` takes the one of `exterior/labels.py`, and `checks/underflow.py:121` uses its own only in a study of sizes. **Used by.** `side_conditions` (:794). **Open.** Nothing.

## `field_format_faults` (lines 691-736)

It returns a list of texts. **The list is empty if and only if each named field has the following form.** A field is a sum of terms; each term has a key (j₁, j₂), a name, exponents (e₀, e₁), a number k_q, a number k_x, and coefficients with a row number. The pressure is left out here.
1. For j₁+j₂ ≠ 0: exactly two terms, named u_r and u_θ, with the same exponents, e₀ ≥ 2, k_q = 2 and k_x = 0.
2. For j₁+j₂ = 0: exactly one ψ and one swirl with k_x = 0, k_q = 0, e₀ = 1, the same e₁, and no coefficient in row 0. Besides them at most one term with k_x = 1. It is a ψ with k_q = 0, constant in x, with exponents (1, e₁) with the same e₁, not empty, and all its coefficients stand in row 0.
3. No term is named ω.
4. All terms with k_x = 1 of one field use splines in t with 3 stored jets at each break, and with the same first inner break.

It only compares whole numbers, names and exact doubles. A key whose velocity terms are missing altogether is not a fault here.

**Assumes** that the index file is well formed and that its row numbers belong to the terms. *Data checks `data/read.py:194-199` (in this call) and `data/read.py:231`: the terms do not reach beyond the end of the file. The second is not run by this function, which would silently take a shorter list; the stage `format` runs it for every field (`data/format.py:113`).* The caller must give the full list of names. *:888-889 takes all states, surrogates, tangents and adjoints from `data/format.py:37-43`; `checks/side_conditions.py:533` takes the forces and generators, and there k_x = 1 is forbidden altogether (:534-536 of that file).* **Used by.** `side_conditions` (:890, clause `fieldFormat`: empty list) and `checks/side_conditions.py:533` (clause `forceFormat`). What rests on it: the formulas for the velocity near the axis and near the origin. **Open.** Nothing.

## `hold_faults` (lines 739-760)

For each cell with stored columns of the side conditions it goes through all stored arrays, of the three kinds b, Xb, Xc and for each mode (n, l). It returns two lists and a number.
1. The first list is empty if and only if for each stored mode (n, 0) the mode (−n, 0) is stored too, with an array of the same shape that is the exact complex conjugate. For n = 0 this says that the array is real. The values are compared only from the side n ≥ 0; this covers n < 0 as well. "Not a number" counts as equal to itself here; finiteness is tested by the clause `holdColumns` (`checks/side_conditions.py:187-199, 599-601`).
2. The second list is empty if and only if each complex array has 32-bit real and imaginary parts. An array of real numbers is not judged here. It cannot occur in an accepted run: the stage `holds` computes all columns again and demands the same type, shape and bits (`holds/columns.py:34-45, 75-76`).
3. The number counts the arrays. It is recorded, but no line demands that it is positive. The number of files is tested at `data/read.py:964`.

**Assumes** that `cells` is the full list of cells. *Caller :894.* No rounding: conjugation only changes a sign. **Used by.** `side_conditions` (:894), which demands two empty lists (clauses `holdMirror`, `holdComplex64`). The first is tested again when a leaf reads the columns (`cells/columns.py:111-112`). What rests on it: the forces are real fields. **Open.** Nothing.

## `side_conditions` (lines 763-948)

This function collects 39 separate conditions on data, options and sizes. Each is a clause. Other sections name these clauses as suppliers; so for each clause the table says exactly what "true" means.

**Assumes.**
- The summaries and arrays that it reads are those of this run. *The order of the stages, `driver/stages.py:88-93`, and the store.* It reads the stages `assembly`, `conformity`, `count`, `trees`, `geometries`, `holds`, `bounds_second_model`, `cell_suprema` (through `leaf_setup_of`, :852), and the data. That the data files are still those of the earlier stages is *taken for granted* ([glue]: `Audit/Common/Assumptions.md`, section 8, N27). The stages `clauses` and `side_conditions` read data files after `final` has compared all checksums (`final.py:818-824`); what they read is written down (`driver/worker.py:381, 396`) but compared with nothing. So a clause on data speaks of the file as it is at this moment. All clauses here read data, except those on `assembly`, `conformity`, `trees`, `geometries`, `holds`, the stored grid, and the constants of the program. It matters only if a file was changed during the run (with an example on the page of `checks/side_conditions.py`, section `side_conditions`).
- `Fraction(x)` is the exact value of a double x, and for ∞ or "not a number" it stops. *Specification of Python.* `final.exact` gives the stored rational number.
- The upper bounds of a stage are formed right. *Their own sections.* A clause says only what is compared.

**Concludes.** Output: a summary with the 39 clauses, three whole numbers for the record, and `passed`. The caller drops `passed` and forms it again over all clauses (`checks/side_conditions.py:583, 690-691`); it is demanded at :704 and :736-739 of that file, and the number of clauses must be 63+29. If the stage passes, then each line of this table is true.

| clause | lines | what is true | what rests on it |
|---|---|---|---|
| eight names ending in `_ge` | 794-796 | the constants of `root_constants` have squares ≥ 7/2, 9/8 or 9/2 | all bounds with √(7/2), 3/√8, 3/√2 |
| `shift_lt_closingBase` | 804 | each shift of a cell is smaller than the block number l_c at which one common closing begins | `cells/leaf_data.py:370-379`; tested also at `checks/mode_rule.py:63` |
| `closingBase_le_lastBlock` | 805 | l_c ≤ the last block of each cell | the same |
| `lastBlock_eq_lStar` | 806-808 | all cells have the last block l\_\* | each cell takes part in each block |
| `copies_zero` | 810-813 | the last system has no unknown that is tied to a copy | the count of the unknowns, `assembly/final_system.py:706-710` |
| `treeOrder_le` | 816-822 | no front of the trees of the blocks has order above 70568 | orders below 2²¹ in the elimination |
| `joinOrder_le` | 823 | no front of the last *real* system has order above 152642 | the same; the last complex system has its own clause, `checks/side_conditions.py:656` |
| `axisBandCells_zero` | 824-826 | on each cell at the axis the second model has only harmonics (0, s) | such a cell has no neighbours in n (`assembly/index_checks.py:281-291`) |
| `deletedPsi_zero` | 828-833 | on no level of the conformity test an unknown ψ was removed | the map between the levels, `count/conformity_gauge.py:270-308` |
| `shares_pos` | 835-838 | the shares number 2 and 3 of the room are > 0, for the high and the low blocks | `cells/budgets.py:104-105`; see note 1 |
| `lowShares_pos` | 839-845 | each run of blocks that begins at or below l_b has low shares, valid up to l_b, and share number 4 is > 0 | columns stand only in blocks ≤ l_b (`cells/columns.py:115`), and their closing divides by this share |
| `frameLow_le`, `frameHigh_ge` | 847-851 | m·RN(ω₋/m) ≤ ω₋ and ω₊ ≤ m·RN(ω₊/m) | `weights_run` (:430) and `weights/stage.py:27` cover the whole interval of frequencies |
| `upsilon_pos` | 852-855 | the weight υ of each cell is > 0 | 1/υ in the charges, `cells/charges.py:174-238` |
| `firstRing_lt_cells` | 857-861 | L₀t₁/(1−t₁)·(1+10⁻¹²) < the smallest positive inner radius of a cell | `first_radial_row`; credits lie off the first ring |
| `harmonics_le` | 862 | at most 1200 harmonics | sums over harmonics in `weights/tail.py`, and the reserves for sums over labels in `_sub_cell_suprema` (`bounds/second_model_suprema.py:249-725`) and in `enclose` (`models/cell_models.py:590-745`) |
| `cMu_le` | 863-866 | c_μ ≤ 9/10, in the file and in the parameters | 1−c_μ loses no digits, `weights/tail.py:213` |
| `xBreaks_away_from_poles` | 867-868 | 1−x² ≥ 4·10⁻⁴ for each break 0 < x < 1 | `beyond_square` and the same formulas elsewhere |
| `theta_ge_c`, `theta_ge_cForm` | 870-873 | each coefficient of each spline θ is ≥ c and ≥ c_form | θ ≥ c_form everywhere; see note 2 |
| `bubbleConstants_eq` | 875-885 | the stored constants of the basis equal those of `orbit/bases.py:132-141`, for 4 contact orders and 48 degrees each | data and program use the same basis |
| `fieldFormat` | 887-892 | `field_format_faults` gives an empty list | see there |
| `holdMirror`, `holdComplex64` | 894-898 | both lists of `hold_faults` are empty | see there |
| `forcingModes_upper` | 899-903 | each listed mode of the forces has l > 0, or l = 0 and n ≥ 0 | of each pair ±(n, l) one is listed; `weights/tail.py:109-110` tests the listed ones |
| `frontSizes` | 906-914 | each front of the trees of the blocks, with order n and k pivots, has n < 2¹⁸ and (n−k ≤ 65536 or k ≥ 5723); there is at least one front | the elimination has room for 65536 rows in one pass; **not the last system**: there, at most 65,536 rows in a pass is *taken for granted ([glue]: `Audit/Common/Assumptions.md`, section 8, N27 (f))* |
| `errorParts_le_one` | 917-921 | each cell has at most one part with long harmonics in its error | `models/stage.py:269-270` treats only the first part; tested also at :236 of that file |
| `errorClasses_empty` | 919-923 | no cell has classes of errors | the branches for classes in `cells/charges.py:203-209` are not used |
| `geometries_all` | 925-927 | the stage `geometries` tested every mode, not a sample | `count/geometry_stage.py:96` |
| `holdRadius_le_rInner` | 929-934 | the forces vanish outside the square of the cells: their radius is ≤ H₀ | support of the forces; r_inner = H₀ by `count/count.py:146-149, 236` |
| `gramTrace_gt` | 937-939 | the trace of the matrix of the generators is > 1.8·10⁻⁴ | conclusions 2 and 3 of `merge_parts`; absolute losses there are small against the margin 10⁻⁹·trace, `holds/merge.py:120-121`. Through it `pin_charge` (`final.py:472-493`) |
| `gramTerms_le` | 940-943 | (n₁+n₂+1)·2⁻⁵³ ≤ 5.2·10⁻¹¹, where n₁ is the longest sum in this matrix and n₂ the number of further additions | the same conclusions of `merge_parts`: rounding of this matrix, `holds/merge.py:100-104`; and `pin_charge` |

Note 1. The options of block 0 are read. The options "shares" and "low shares" are equal in all runs of blocks: `count/count.py:98-109` demands this for all options that are not in the list at `count/count.py:23`. The shares number 0 and 1 are tested at `checks/mode_rule.py:22-24, 60`.

Note 2. B-splines are ≥ 0 and add up to 1. So the smallest coefficient is a lower bound of the function.

Note 3 (`frontSizes`). The list of fronts is complete: it contains also the fronts that several cards make in parts (`elimination/block.py:380-393`, `count/tree_stage.py:340-346`). If k ≥ 5723, the room for the rows, at most 12·10⁹ bytes (`elimination/numeric.py:97`), holds 12·10⁹/(32k) < 65536 rows (`elimination/factor.py:899-902`).

An empty list never passes silently: the smallest or largest element of an empty list stops the call, or the clause demands a positive number (:819, :830, :844, :913). The exceptions are `holdMirror` and `holdComplex64` (see `hold_faults`), `forcingModes_upper`, and the two clauses on errors; there an empty list would count as true.

**Computes.** Only comparisons of exact fractions and whole numbers. The printed numbers left and right are rounded, but the comparison is made before.

**Why.** Each line of the table is the tested relation itself.

**Used by.** `checks/side_conditions.py:582`. The entry "side_conditions" in the table of this file (:958) is not used: the stage of this name runs the other module (`driver/stages.py:88-93`).

**Open.** Nothing.

## Other functions

This table is for the whole file. There are no proposals and no function that is never called; only one table entry (:958) is never used.

| function | lines | kind | one line |
|---|---|---|---|
| `double_below` | 65-67 | part of `double_above` | the same with the signs changed: a double at or below x, or −∞ |
| `outcome` | 70-74 | glue | puts the truth value that the caller has found next to two printed numbers; the left one is rounded up, the right one down |
| `not_negative` | 82-84 | part of `at_most` | 0 ≤ x, or 0 < x if strict |
| `over_components` | 87-97 | part of `certificate` | true only if all truth values in the list are true; prints the worst pair; an empty list stops |
| `signs_over_components` | 100-105 | part of `certificate` | true only if all numbers in the list are ≥ 0; an empty list stops |
| `ball_of` | 172-174 | part of `inclusions` | the ball around an exact fraction |
| `largest_ratio` | 177-180 | glue | largest quotient of printed pairs; only recorded |
| `table_gaps.against` | 461-463 | part of `table_gaps` | the five rows of differences for one pair of classes |
| `formed_charges.area` | 609-610 | part of `formed_charges` | s²h/L₀ |
| `formed_charges.gradient` | 612-613 | part of `formed_charges` | s³h/(t·L₀²), and the stored row on the first ring |
| `psi_e1` | 686-688 | part of `field_format_faults` | the exponent e₁ of ψ |
| `units` | 962-963 | glue | names of the units of the stage `clauses`: `certificate`, `first_radial_row`, `exterior_charges` |
| `run` | 966-972 | glue | runs one unit, stores its summary, and stops if `passed` is not true |
| `merge` | 979-989 | glue | demands that each unit passed, that they hold 64, 8 and 1 clauses (:975), and that `certificate` holds 54 further tests (:976, :985-986) |
