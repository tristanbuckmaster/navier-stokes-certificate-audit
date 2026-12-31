# final.py

This file takes the constants, norms and scalar products that the earlier stages stored, and tests the finitely many inequalities of the closing argument: a fixed point argument for the remainder (size ρ, sup bound r_∞) and k inclusions for the k parameters q_i, |q_i| ≤ r_i.
The numbers are read exactly. The formulas run in ball arithmetic with 200 bits. A test passes only if it holds for all points of the balls.
`gather` and `parameters` collect the input, `check_consistency` tests that all stages used the same constants, `last_inequalities` tests the 6+k inequalities (54 for k = 48).
The rest compares checksums, start records and code lists of the run.
The result is the summary of the stage `final`. `checks/clauses.py` and `checks/side_conditions.py` call the same functions again. The program prints PASS only after those stages too (`driver/run.py:270-283`).

**Second reading** (of `gather` at :178, `pin_charge` and `last_inequalities` only). Compared: the definitions in `final.lean` with :178, :472-493 and :496-673, line by line, for order, constants, signs and roundings; the four assumption lists and conclusions of the Lean theorems with these sections; the assumptions of `pin_charge` with conclusions 2 and 3 of `merge_parts` (`holds/merge.md`) and with the lines named for them. The other sections of this page and `upper_end` were not part of this reading.

## Notation (used by all sections)

- u = 2⁻⁵³. ":n" means line n of this file. F = 10⁻²⁰ (:24).
- A ball is an Arb ball: a midpoint and a radius. "The ball contains x" is the only claim. A comparison of balls is true only if it holds for all points of both. With "not a number" (NaN) every comparison is false. *Specification: Arb, `Common/Assumptions.md`, section 5.* "N9" and "L" with a number are entries of section 8 there.
- A *stored number* is an integer, a double written in hexadecimal, or a text "p/q" or decimal. A stored pair [m, r] stands for the interval [m−r, m+r].
- c, c_μ, w₀, t, τ, μ: constants of the coercive estimate. τ_l: the table of τ for the blocks l. s_j: scales. U: a k×k matrix. a_i: the change of the rotation number with q_i. c_n: row n of the couplings. J_a: the components treated here, all k of them (:631).
- A failed `require` means that the call returns no result.

## The numbers read, and who must bound them

`last_inequalities` tests numbers. What the numbers mean is the conclusion of the stage that made them. The exact norms are defined on the pages of those stages. W^q = W₀ + Σ q_i W_i is the approximate solution, W^s the second model, ζ_j the adjoint fields, b_l the forces.

| name | made at | meaning |
|---|---|---|
| x_star | `defect/defect.py:164` | upper bound of the defect of W^q in its norm, for all q in the box |
| x_star_box | `defect/defect.py:169` | the same on the inner rings without the part at q = 0 |
| gradW_lower | `defect/defect.py:199` | lower bound of the norm of ∇W^q in the box |
| U_sup, gradU_L3 | `defect/defect.py:219-221` | for each tangent W_i: sup norm over the whole space, and L³ norm of the gradient, at every time and for all κ of the box |
| far_sup, far_gradL3 | `defect/defect.py:222-224` | the same two norms for the change of W₀ by κ(q), for the whole box; this change is 0 for R ≤ R_m |
| x_pi | `defect/projected_stage.py:117` | upper bound of the projected defect at q = 0 |
| tau_pi, tau_rows_pi | `defect/projected_stage.py:119-120` | largest τ used there (largest table value times largest cell factor), and its table τ^π_l |
| d_grad, d_0 | `adjoint/second_model.py:228, 230` | upper bounds, at every time, of the L² norm of ∇(W₀−W^s) and of sup of W₀−W^s; W₀ with κ = 0 |
| zeta_L2_sup, zeta_L3_sup | `adjoint/norms.py:377-378` | for each ζ_j: sup in time of the L² norm, and sup in time of the L³ norm |
| beta | `adjoint/norms.py:379` | root of the sum of squares of the sup in time of the L² norms of the b_l |
| g3 | `adjoint/norms_stage.py:131-134` | sup in time of the L³ norm of the gradient of Σ q_i W_i plus the change of W₀ by κ(q), for all q in the box |
| gradWs_L3 | `adjoint/norms_stage.py:135` | sup in time of the L³ norm of ∇W^s; empty without a second model, then :584 stops |
| delta_adj | `adjoint/adjoint_stage.py:224` | upper bound of the defect of ζ_j without the change of the pins |
| c_norm | `adjoint/adjoint_stage.py:227-228` | upper bound of the length of c_n |
| e_row | `adjoint/adjoint_stage.py:230-232` | length of the row ⟨b_l, ζ_j⟩ − U_lj, l = 1..k |
| m0, m1 | `adjoint/adjoint_stage.py:233-236` | intervals for the constant and the linear part of the scalar products with ζ_j |
| m2, res | `defect/defect.py:274-275` | intervals for the quadratic part, one for each i ≤ l; bound for the far part |
| sup_S | `bounds/second_model_summary.py:44-50` | sup of the operator norm of the strain of W^s |
| eps_chi | `holds/merge.py:124, 141` | √w₀ times the bound of the pins (operator norm) plus the rounding r_X |
| pin_gram | `holds/stage.py:71` | GH, E_T, R₂, r_X, see `pin_charge` |

**Loss of very small numbers** (λ in `Common/Words.md`, section 3). A product below 2⁻¹⁰²² has no small relative error. For delta_adj, zeta_L2_sup, zeta_L3_sup, beta, x_pi (:569-573), g3 (:554) and gradWs_L3 (:586) the program adds F for this. The other numbers of the table enter as they are. For e_row, m0, m1 and m2 the radii pay by themselves, except in calls of `add_pairing` with a very small row; there the F at :645 can pay, see (f) under `last_inequalities`. The rest need no payment. The **[warning]** on x_pi stands there under Open.

## `exact` (lines 31-33)

It returns the exact rational value of a stored number: a fraction as it is, an integer or finite double exactly, a hexadecimal text as the double it names, a text "p/q" or a decimal text as that rational number. An infinite number or NaN, a truth value, a list, or an empty entry stops the call (*test* `data/exact.py:33-38`; the texts "nan" and "inf" are refused by the fraction type). A hexadecimal text with more than 53 bits would be rounded to nearest. None is written: `driver/store.py:39` writes doubles with their exact value. A decimal text means the decimal number, not the double next to it. No assumption is needed. All callers use: the value is exact and finite.

## `ball` (lines 36-43)

For a stored number it returns a ball that contains the exact value. For a pair [m, r] it returns a ball that contains the whole interval [m−r, m+r]; a negative r stops the call (*test* :40). It is true at every working precision (*specification:* Arb encloses the quotient of two integers, sums and products). For a stored number v ≠ 0 the ball does not contain 0, because the rounding error is smaller than |v|. So for stored numbers "the ball is not certainly negative" means v ≥ 0. The tests :540-541 use exactly this. For pairs it would mean only that the interval reaches a number ≥ 0; no pair is tested in this way. Callers: this file, and `checks/clauses.py:142-149, 174, 194, 643`.

## `floored` (lines 46-50)

It returns a ball that contains v + F, where the sum is formed exactly. For a list it returns the list of these balls. No assumption. A pair [m, r] would be taken for a list of two numbers, and the list that comes back stops the next product with a type error. It is called only at :569-573, for upper bounds stored as single numbers or lists of single numbers. The callers use: result ≥ v + F.

## `square_up` (lines 66-68)

It returns a ball that contains a number ≥ x² for every x in the ball v. It takes the largest modulus of v, rounded up, and squares it in ball arithmetic (*specification: Arb*). If v is infinite or NaN, the result is not finite and every later test is false. Callers: :619, 637, 638 and `checks/clauses.py:377-378`.

## `root_up` (lines 71-73)

It returns a ball that contains a number ≥ √x for every x ≥ 0 in the ball v: the root of the upper end, rounded up (*specification: Arb*). If the upper end is negative, the result is NaN and every later test is false. All callers give sums of squares: :620, 637 and `checks/clauses.py:377`.

## `upper_end` (lines 76-92)

**Assumes.** The upper end of a ball is given exactly as man·2^exp and is not below any point of the ball. *Specification: Arb.* The conversion of a fraction to a double gives one of the two doubles next to it, or stops with an overflow. *Specification: `Common/Assumptions.md`, section 8, L10; source of Python 3.13 (it is the nearest double).* Nothing is assumed about the ball or the working precision.

**Concludes.** One output, a double E with E ≥ x for every x in the ball. E = +∞ if the ball is not finite or is NaN. E is never NaN. All branches are covered:
- upper end 0: E = 0;
- modulus at least 2¹¹⁰⁰: +∞, or minus the largest double if negative;
- modulus below 2⁻¹¹⁰⁰, not 0: the smallest positive double, or −0 if negative (the program's branch is exp + bit_length < −1100, that is modulus below 2⁻¹¹⁰¹; a modulus in [2⁻¹¹⁰¹, 2⁻¹¹⁰⁰) goes through the last branch and gives the same values unless the conversion overflows, which it does not do for a number this small);
- otherwise the double next to the exact end; one step up if it lies below; +∞ only if the conversion overflows or the end is above the largest double. So a finite E of this branch is the smallest double ≥ the upper end (the conversion returns the end itself if the end is a double: it gives the nearest double).

In Lean: `upper_end.contract` (`final.lean`). The last branch stands there with the conversion as any double next to the end or an overflow; minimality is under "a double is converted to itself". That a number below 2⁻¹¹⁰⁰ does not overflow the conversion is not in Lean.

**Computes.** The smallest double ≥ the upper end of the ball. At :853 the working precision is 53 bits, so this end is itself already rounded up to 53 bits. *Supplier of the 53: `driver/worker.py:375`, page `driver/worker.md`, `main`, conclusion 5; the numbers are only stored, and the conclusion above does not need it.* (Only an end between −2¹¹⁰⁰ and minus the largest double is treated more coarsely: if the conversion overflows, E = +∞.)

**Why.** In the last branch E is compared with the end as exact fractions. The other branches are clear from the size of the end.

**Used by.** `run` (:853), for the quotients left side / right side that are stored with the result (:861-863). No test uses them, and no line was found that reads them later.

**Open.** Nothing.

## `stages_passed` (lines 155-162)

Glue, but it supplies one property. **Assumes.** Nothing. **Concludes.** No output. If it returns, every summary in the table is a dictionary whose entry `passed` is the truth value True. Every direct part of a summary that is a dictionary with an entry `passed` has True there too. Deeper levels are not looked at. **Used by.** `run` (:807), `checks/clauses.py:188`. `checks/side_conditions.py:316-326` calls the later functions without it, but it runs after `final`. **Open.** Nothing.

## `gather` (lines 165-180)

**Assumes.**
- The summaries are those of the stages named in the tables :98-147, unchanged since they were written. *Caller: `run` (:806), `checks/clauses.py:187`, `checks/side_conditions.py:321`; all read through `driver/store.py:239-241`, which compares the checksum.*
- The text of a double that Python writes with the fewest digits is read back as the same double, and the text of 0.0 is "0.0". *Specification: Python.*
- The stored entries of GH are doubles. *Caller: `holds/stage.py:71` writes each with its exact value.* So :178 does not round when it makes the double.

**Concludes.** One output, a table q. The summaries are not changed.
- Every name in the tables :98-118 and :121-147 has the stored value, unchanged, if the stage stored it.
- A name that the stage did not store is left out without a message (:169, 174). This cannot hide anything: each name of the two tables, with one exception, is read later in `check_consistency`, `pin_charge` or `last_inequalities` without a default, so the call stops there. The exception is the entry "exterior" of the count (:124). Nobody reads it under this name; its content is read as "(M3)" (:143), and there a missing part stops the call. (Compared by script and by eye.)
- The entries of the Gram matrix are replaced by decimal texts GH′ with |GH′ − GH| ≤ u|GH| + 2⁻¹⁰⁷⁵ for each entry. Equal entries stay equal, so GH′ is symmetric if GH is. Signs do not change.

**Computes.** A copy, and for GH the shortest decimal text that is nearest to the same double.

**Why.** The text lies in the interval of numbers that are rounded to the double. That interval reaches at most half the distance to the next double.

**Used by.** `run` (:808), `checks/clauses.py:189`, `checks/side_conditions.py:322`. The change of GH is paid in `pin_charge`.

**Lean.** `final.gather.contract` in `final.lean`, one step: :178 only. It gives the three statements on GH′ in Concludes. The copying of the other names is not in Lean.

**Open.** Nothing.

## `parameters` (lines 183-197)

It returns a table p of the parameters under the names used here. The values are not changed, except that `kappa_bound` is the smaller one of the two stored bounds for κ. If it returns, then these variants are chosen: twisted class, Gram matrix of the pins, projected defect without tangent terms, norms of the adjoints, a constant second model, M_− from the second model, and no component outside J_a (*test* :185-190). So the other variants need no formula in this file. Assumed: the parameters are those of the data files that the earlier stages read. *Test for the call in `run`: :818-823 compares the checksums.* For the calls in `checks/clauses.py` and `checks/side_conditions.py` it is taken for granted (`Audit/Common/Assumptions.md`, section 8, N27), see below. The sizes come from *data checks*: the a_i and the couplings have k entries or rows (`Data.orbit_parameters`, `data/read.py:774-780`), radii and s have k entries and J_a lies in 1..k (`Data._parameters`, conclusion 2, `data/read.py:1159-1160`); both on the page `data/read.md`. The size of U is tested only at :612. Callers: `run` (:809), `checks/clauses.py:190`, `checks/side_conditions.py:322`. They use the values, the choice of variants, and `kappa_bound` ≤ both bounds.

*The calls after `final`* ([glue], N27). The two stages after `final` read the parameter files again (`driver/worker.py:166-168`). The checksums of these files are recorded (`driver/worker.py:381`), but no line was found that compares them with those of the earlier stages; `one_file_each` looks only at the stages before `final`. `check_consistency` compares c, c_low, c_form, c_μ, w₀, t, τ, τ_l, τ^π_l, μ, k and m with the summaries, but not s, U or the couplings; the radii and a_i enter only the test :265-266 (and in `checks/clauses.py:317-321` a comparison of the adjoint defects up to 10⁻⁸). It matters only if a data file is changed between two stages of one run. N9 excludes a change that is changed back. A change that stays is found only by the check of all checksums after the run, which the README of the program (line 46) asks for by hand.

**Open.** Nothing.

## `check_consistency` (lines 200-271)

It has no output and changes nothing. If it returns, the following statements hold exactly. All comparisons are between exact fractions, integers or texts. NaN cannot occur, because `exact` refuses it, and a missing name stops the call. No assumption is needed.

1. τ ≥ τ_nominal > 0, and 0 < τ_l ≤ τ(1+2⁻¹⁹) for all l (:211-212).
2. The count used the same τ_l, τ, c, c_μ, w₀, t, μ and the same k and m; its rows lie in the envelope of the cells; m agrees with the field files and the cell models; there are k forces and k generators (:213-221).
3. Weights and patches end at the last block (:216).
4. c ≤ c_low = c_form − d ≤ c_form, where d ≥ 0 is the largest raise of a block (:223-231). c_form is at most the constant c with which the weights, the exterior, (M3) and the patches were tested (:232). These four used the same c_μ and w₀ (:234-236).
5. The exterior length is positive and the same for weights and exterior (:237). The stored frequency interval of the patches contains that of the count (:238-240). The texts of this interval can reach beyond the speeds of the test by 4u relative. This does no harm: conclusions 2 and 4 of `admissible_charges` (page `plane/admissible_charge.md`) hold for the whole interval of the texts.
6. Six stored counts of range events are 0: weights, exterior, patches, holds, cell models, second model (:241-243). They come from five stages, because the patches are a part of the summary of the stage `exterior` (:135). This says something only about the lines that the monitor watches in these stages.
7. The modes of the forces and l_b are not above the first tail level; the modes of the holds are not above l_b (:244-250). The supports of the b_i lie inside the mesh: 0 < r_b ≤ r_inner (:251).
8. w₀ ≤ 39/50, the pin weight for which `eps_chi` was tested (:252).
9. The number of negative directions is n_− = b ≥ k, and two independent counts of b agree (:256).
10. The table τ^π_l of the projected defect is the one of the parameters, is positive and has the same length as τ_l (:258-260). Its rows lie inside R_m (:262). λ̄⁰ = 0 (:263).
11. Σ 2m|a_i| r_i ≤ κ_b, the smaller bound for κ (:265-266).
12. In the passes C, D, T, Q, L, N of the defect and in the adjoints at least one cell was computed twice (:269-271).

Some tests compare a constant that the producing stage writes as a literal, so they say nothing about data: `hold_format`, `within_budgets` and the pin weight (:252; written at `models/stage.py:178, 257`), the normalisation of the generators (:254; `holds/merge.py:147` and `adjoint/adjoint_stage.py:241`), the word "operator" (:261; `bounds/second_model_summary.py:43`), the floor (:267; `defect/ranges.py:382`), `d_sup` = 0 (:268; `adjoint/adjoint_stage.py:239`), and `rows_within_envelope`, which can only be True when it is written (:215; tested at `count/count.py:234-235`). The fact behind the pin weight is an exact test at `models/stage.py:162`. The fact behind the budgets is tested at `models/stage.py:230-249`. The fact behind the normalisation is that both stages read the same generator files and do not scale them (`holds/stage.py:50`, `adjoint/adjoint_stage.py:62-63`). `d_sup` = 0 is a definition of the mathematics: the target value of a pin is its value at the centre field. No line shows it. Whether the floor F is large enough is treated under `last_inequalities`, Why and Open.

Callers: `run` (:810), `checks/clauses.py:191`, `checks/side_conditions.py:323`. `last_inequalities` uses items 1, 2, 4, 8 and 10; `pin_charge` uses item 8.

## `one_file_each` (lines 283-305)

Glue, but it supplies one property. **Assumes.** The list `read.json` of a unit or merge names the data files that its own process opened, with the checksums. *Caller: `driver/worker.py:302-307, 381, 396` with `_opened` (page `data/read.md`).* It does **not** name all files that were opened for the unit, see below. **Concludes.** One output: a table data file → checksum. If the call returns, every stage before `final` has a folder, every planned unit has a list, and all lists of all units and merges agree: no data file was listed with two contents. Every unit and merge with a list ran with the tested binary64 arithmetic. A merge without a list is not noticed here; `reads_current` (:773-784) demands it. **Used by.** `run` (:818). There :820-823 test that each data file opened by `final` has the same checksum in this table. So the parameters are the ones that the earlier stages used. The stages after `final` (`clauses`, `side_conditions`) are not compared, see `parameters`.

*Files that child processes open* ([glue]; *taken for granted: `Audit/Common/Assumptions.md`, section 8, N27*). They are missing in the lists, except in `cells/columns.py`, which hands the names back (:163-188 there). Missing are the hold files of the unit "columns" (`holds/columns.py:55, 70-71`), the model files read by the workers of the stages "leaves" (`cells/block_leaves.py:835`) and "input_checks" (`count/models_check.py:284, 339`), and the model, hold and port files read by the workers of the stage "assembly" (`assembly/skeleton_data.py:317, 325, 330, 366`); see `_opened` on the page `data/read.md` and `book_tables` on the page `assembly/skeleton_data.md`. The names are missing in every run (in "assembly" if there is more than one worker, `count/assembly.py:135`). It does harm only if a file is changed during the run. The stage "data_checks" lists each of these files once (`data/checks_stage.py:31-42`), but it runs before these four stages (`driver/stages.py:41-58`). So a later change can stay unseen. N9 excludes only a change that is changed back. A change that stays would be found by the checksums of all data files after the run. The README of the program (line 46) asks for this check by hand; the program does not make it.

**Open.** Nothing.

## `compare_reads` (lines 308-323)

Glue, the inner part of `one_file_each`. **Assumes.** Nothing. What the lists leave out stands at `one_file_each`. **Concludes.** No returned value. The table `digests` is extended by all lists `read.json` in the folder and below it, except in folders that end in ".tmp". If the call returns, each of these lists has `arithmetic` equal to True (*test* :320), and each file name has one checksum, also compared with the earlier entries (*test* :323). **Used by.** `one_file_each` (:304). **Open.** Nothing.

## `over_box` (lines 464-469)

**Assumes.**
- `radius` holds balls of the radii r_i, and r_i ≥ 0. *Test: `adjoint/adjoint_stage.py:47` (r_i > 0) and `defect/ranges.py:255-257` (10⁻¹² ≤ r_i ≤ 1), both in stages before this one and on the same data file (`run` :818-823).*
- `values` has exactly k entries. *Test: :550.* This is needed: with more than k entries the summand without a radius (:469) would be the entry k+1 and not `far`. Example: k = 2, r = (1, 1), values (1, 2, 3), far = 100 gives 1 + 2 + 3 = 6. With fewer entries the call stops.

**Concludes.** One output, a ball that contains f + Σ_{i≤k} r_i v_i, where v_i are the values and f is `far`. All v_i ≥ 0 and f ≥ 0 (*test* :468, false for NaN). So it is an upper bound of f + Σ |q_i| v_i for all |q_i| ≤ r_i.

**Computes.** This sum in ball arithmetic.

**Why.** |q_i| v_i ≤ r_i v_i because v_i ≥ 0.

**Used by.** `last_inequalities` (:554, 555).

**Open.** Nothing.

## `pin_charge` (lines 472-493)

Let c = c_n be row n of the couplings, X_l the exact pins and Φ_l the stored ones, D = Σ_l c_l (X_l − Φ_l), and N the L² norm over the whole space. E_T, R₂, r_X are the stored numbers `ET`, `round_Xi2`, `round_Xh`. ρ\* is the exact bound for the rounding of the stored columns, for vectors c of length 1 (page of `holds/merge.py`). G is the exact Gram matrix of the values at the Gauss nodes, GH the stored one, GH′ its decimal text from `gather`.

**Assumes.**
- `w0` is a ball of w₀, and w₀ > 0. *Test: :517 for the call :636. For `checks/clauses.py:233` the same w₀ passed :517 in the call `checks/clauses.py:199`.* It is the w₀ with which `holds/merge.py` made eps_chi. *Caller: `holds/stage.py:65` takes it from the parameters; test :218.*
- w₀ ≤ 39/50. *Test: :252; all callers call `check_consistency` first.* The contract of `holds/merge.py` needs it.
- eps_chi ≥ 0. *Test: :540-541, before the call at :636; for `checks/clauses.py:233` in the call `checks/clauses.py:199`.*
- G is symmetric and cᵀGc ≥ 0 for all c. *Mathematics: a Gram matrix.* GH is symmetric. *Caller: `holds/merge.py:108`.*
- tr(GH) > 1.8·10⁻⁴. *Later test: `checks/clauses.py:937-939`.* It is needed: the change GH → GH′ has an absolute part 2⁻¹⁰⁷⁵ in each entry, which 10⁻⁹·tr(GH) does not pay if all entries of GH are tiny.
- k ≤ 1000. *Test: `defect/ranges.py:260`.*
- `c_norm`[n] ≥ |c|. *Caller: `adjoint/adjoint_stage.py:227-228`, and n = j because J_a = 1..k (test :631).*
- For all real c:
  (1) √w₀·N(D) + |c|ρ\* ≤ |c|·eps_chi;
  (2) √w₀·N(D) + |c|ρ\* ≤ √w₀·[1.001·(√(cᵀGc) + √(|c|²E_T)) + √(|c|²R₂)] + |c|·r_X.
  *Caller: `merge_parts`, `holds/merge.py:98-141`, conclusion 3 of its section.* R₂ and `eps_Xi` alone are not claimed to be large enough there, only together with r_X. The section needs two things that no line tests but that this data keeps, see **Open**.
- cᵀGc ≤ f(c) := cᵀGH′c + 10⁻⁹·tr(GH′)·|c|² for all real c. *Test: `checks/clauses.py:939-943`. With conclusion 2 of `merge_parts` it gives |cᵀ(G−GH)c| ≤ 5.3·10⁻¹¹·tr(GH)·|c|². The change GH → GH′ costs at most 1.1u√k·tr(GH)·|c|² more, below 10⁻¹⁴·tr(GH)·|c|² for k ≤ 1000 (`defect/ranges.py:260`).* That conclusion also needs a bound for the entries of `gram`, because the three additions `holds/merge.py:98, 108` round each entry. *Contract of `_quadrature`, page `holds/enclosures.md`: Σ_ij|c_i||c_j||gram_ij| ≤ (1.001·tr G + 10⁻²⁹⁰)·|c|² for each part. The additions change an entry by at most 3.01u times the sum of these moduli, so they cost at most (3.02u·tr G + 10⁻³⁰⁰)·|c|², besides 2⁻¹⁰⁷⁴ for each halved entry. This is what step 3 of `merge_parts` counts, and 5.3·10⁻¹¹ stays.* These clauses run after `final`, but before PASS. `final` alone has only the test `holds/merge.py:102`, (n₁+n₂)u < 10⁻⁹, which leaves no room for the last roundings.

**Concludes.** One output, a ball that contains a number ≥ N(D) + |c|ρ\*/√w₀. The inputs are not changed. If a stored matrix has a wrong size, or a diagonal entry, E_T, R₂ or r_X is negative, or the quadratic form is certainly negative, the call stops (*test* :481-487). If the root of the form is taken of a ball whose upper end is not positive, 0 is used (:490); then f(c) = 0, because f(c) ≥ cᵀGc ≥ 0.

**Computes.** The minimum of two upper bounds, in ball arithmetic:
- A₁ = `c_norm`[n]·eps_chi/√w₀;
- A₂ = 1.001·(√f + √(|c|²E_T)) + √(|c|²R₂) + |c| r_X/√w₀, with f = f(c).

Each root in A₂ except √w₀ is the root of the upper end of its ball, so the ball contains a number ≥ A₂.

**Why.** Divide (1) by √w₀ and use `c_norm`[n] ≥ |c|: this gives A₁ ≥ N(D) + |c|ρ\*/√w₀. Divide (2) by √w₀ and use cᵀGc ≤ f(c): this gives the same for A₂. The minimum of two upper bounds is an upper bound. For the change GH → GH′: its matrix has Frobenius norm at most u·‖GH‖_F + k·2⁻¹⁰⁷⁵, and ‖GH‖_F ≤ √k·‖GH‖₂ ≤ √k·(tr G + 5.3·10⁻¹¹·tr GH), because G has no negative eigenvalue. The part k·2⁻¹⁰⁷⁵ is far below 10⁻¹⁴·tr(GH), by the lower bound of the trace.

**Used by.** `last_inequalities` (:636), `checks/clauses.py:233`.

**Lean.** `final.pin_charge.contract` in `final.lean`: if the call returns, the tests of :486-487 passed and the ball contains a number ≥ N(D) + |c|ρ\*/√w₀. The assumptions are the fields of `pin_charge.Supplied`; (1), (2) and the bound |cᵀ(G−GH)c| ≤ 5.3·10⁻¹¹·tr(GH)·|c|² are among them. `pin_charge.printed_pays` proves cᵀGc ≤ f(c) from these. N(D), ρ\* and G enter as a number, a number and a matrix with these properties. The test of :488 is left out: it says nothing about the exact numbers.

**Open.** Nothing of its own. Handed on:
- **[warning]** (1) and (2) rest on two things that no line tests (page `holds/merge.md`). A cell at the edge of the support can be missing (page `holds/merge.md`, `_stack`, Open), and the table of bubble coefficients has no tested upper limit (page of `holds/splines.py`, `HoldSplines.columns`). In both cases eps_chi and the second bound could be too small. *On this data neither happens* (`LIMITS.md`, rows 3 and 29, by a reading of the data): the radius of the support is 165 and the nearest corner of a cell is 0.0758 away; the entries of the table that are not 0 lie between 0.94 and 37.9. The program does not test it.

## `last_inequalities` (lines 496-673)

**Assumes.**
- q and p come from `gather` and `parameters`, and `check_consistency` has returned. *Caller: `run` (:808-810, 842), `checks/clauses.py:189-191, 199, 352`, `checks/side_conditions.py:322-326`.*
- m ≥ 0 (in fact 3 ≤ m ≤ 20). *Test: `defect/ranges.py:74`, in the stage `ranges`, which `final` reads (:117, 267), and the m agree by :219.*
- r_i ≥ 0. *Test: `adjoint/adjoint_stage.py:47`, `defect/ranges.py:255-257`.* It is not tested here, and it is needed: with r₁ < 0 the left side of an inclusion can be negative. `checks/side_conditions.py:608` tests r_i > 0 once more.
- `sobolev` is not given, or is a ball of a number ≥ S₃ (see Computes). *Caller: not given at :842, `checks/clauses.py:352`, `checks/side_conditions.py:326`; 2/√3 at `checks/clauses.py:199`.*
- Arb encloses sums, products, quotients, roots, π, minimum and maximum. *Specification: Arb.*

No assumption is made about the meaning of the numbers. It is used only in (e) and (f) of the conclusion.

**Concludes.** Outputs: `numbers` (20 balls), `rows` (k rows: the number j and two doubles, only printed), `tests` (6+k truth values), with `details` also `parts` (22 entries; one of them is the list of the k components). If `ratios` is given, that table gets 6+k balls left side / right side. q and p are not changed.
- *(a) Numbers.* Each ball in `numbers` and `parts` contains the exact value of its formula below, for every choice of points in the stored intervals. Exceptions: `r_inf` is an exact double. `u`, `adjoint_defect` and `left` contain a number ≥ the exact value.
- *(b) Tests.* If a test is True, its inequality holds for these exact values, for all points of the stored intervals. If a NaN enters a test, the test is False. An infinite left side also gives False, with one exception: if the chosen r_∞ were +∞, (ii) and (iii) could be True, but then (i) is False.
- *(c) Side conditions.* If the call returns: 0 < c_μ < 1, 0 < c < 1, w₀, t, τ, μ > 0, all bounds of norms ≥ 0, Ω_c > δΩ, and [Ω_c−δΩ, Ω_c+δΩ] lies in the stored frequency intervals of the count, the weights, the exterior and (M3) (:517, 525, 528-531, 540-541, 547, 553, 584). s_j ≠ 0, all lists have the right length, and each pair i ≤ l occurs once in m2 (:612, 626-631, 643).
- *(d) A little more than (N5).* If all tests are True and ρ̂ is the upper end of the ball ρ rounded up to 200 bits, then still 2ρ̂/√w₀ < gradW_lower. `checks/clauses.py:218` uses such a ρ̂.
- *(e) Meaning.* Suppose that each number of the table above bounds what it is said to bound, and that each loss of very small numbers is paid, by F or by (f). Let all 6+k tests be True. Then for every q with |q_i| ≤ r_i the statements (e1) to (e7) hold for the exact objects. Here v is a real field without divergence on ℝ³, with period in time; at almost every time v is in L⁶ and ∇v, Δv are in L², and E is finite. This is the class of `adjoint/adjoint_defect.md`, `dual_norm_bounds`, conclusion 3. "v in L⁶" is needed: a constant v ≠ 0 has e(v) = 0, but v·∇(W^q−W^s) is not 0 in general, and then (e1) is false. "At each time" means below: at each time at which v is in L⁶ and ∇v, Δv are in L². Further, w ≥ w₀ is the weight function; e(v) = ‖Δv‖² + ∫w|∇v|² at one time, E its integral over one period (scaled to length 1), N the L² norm over space and the period; κ_1, …, κ_k are real numbers.
  - (e1) N((W^q−W^s)·∇v + v·∇(W^q−W^s)) ≤ ε√E, with (K₀°+K_π°)ε = η < 1.
  - (e2) At each time ∫(W^q·∇v + v·∇W^q)·(−Δv) ≥ −M·e(v).
  - (e3) *Size.* Let S_c(H)² be the sum, over the cells K and the labels, of a weight ≤ τ_l·f_K/c times the square of the L² norm of the projection of H on K; f_K is the cell factor and the projections are those of `projected_bound` (page `defect/projected.md`). Then K₀°N(D^q) + S_c(D^q) + K₂°d_sup ≤ (1−η)ρ, and N(D^q) ≤ x_star.
  - (e4) The period is at most P, so half of it is at most h, and (Σ_l sup over the times of ‖b_l‖₂²)^½/μ ≤ β. With these numbers (i), (ii), (iii) hold.
  - (e5) U is invertible.
  - (e6) For each j: |∫(v·∇v)·ζ_j| ≤ ℓ_jE, the integral over space and the period; |Σ_l κ_l(⟨b_l,ζ_j⟩−U_lj)| ≤ e_row_j·(Σκ_l²)^½; the number o_j(q) = Σ_l U_lj λ_l(q) − ⟨D^q,ζ_j⟩ − s_jq_j has size ≤ `offset`_j; and ℓ_j(2ρ)² + 2ρ√(d_j² + (e_row_j/μ)²) + `offset`_j ≤ |s_j|r_j.
  - (e7) N(∇W^q) > 2ρ/√w₀.

  Not concluded: the coercive estimate with the constants a, c, τ, t and the rows of (e3); that d_j bounds the defect of ζ_j for all q (this is mathematics, page `adjoint/adjoint_defect.md`, `dual_norm_bounds`; for the pins see `pin_charge`); that the fields are continuously differentiable, decay and have the symmetry ((e) uses this; it is shown on the page `orbit/defect_program.md`, "The velocity as a field in space"); and that (e1) to (e7) with these facts give a true solution. The last step is not part of this audit.
- *(f) What the F at :645 can pay.* e_row, m0, m1 and m2 are made from the balls of the pairings with ζ_j: the balls `pair_F0`, `pair_Fe`, `pair_b`, and the balls of the summands of m2 (`second_order` in `defect/defect.py:242-259`). Let the radius of each of these balls be too small by at most λ. If all tests are True and μ = 1, the inclusions without F still hold for the exact numbers, as soon as 1.03·10⁴·λ ≤ F. μ = 1 is a *later test*: `checks/clauses.py:346-349`. Nothing in (a) to (e) uses this F for another purpose. Only calls of `add_pairing` with a *tiny* row can add to λ. A row is tiny if its error length plus 1.01·n·u times its length is below 2·10⁻¹⁴⁹ and the row is not exactly 0 (n is the number of its entries). In all other calls the radius pays the loss itself, however long the rows are (page `orbit/box.md`, `add_pairing`, Why, 3 and 5). That page assumes a bound for the error of the library's Euclidean length (`Assumptions.md`, section 8, L5; source of PyTorch 2.9.1).

**Lean.** In `final.lean`.
- The definition `final.last_inequalities` has the tests that stop the call (`Requires`), the calls of `pin_charge`, and the numbers that depend on the size of the balls (ρ, r_∞, u, the roots of :637). Every other number is an exact definition: (a) is taken from Arb, it is not a theorem. `numbers`, `rows`, `parts` and `ratios` are not modelled. r_∞ is any number ≥ 0.
- `final.last_inequalities.contract`: if the call returns, `Requires` holds, which is (c); and if all 6+k tests hold (`Tests`, which is (b)), then `Concludes` holds, which is (d) and (e1) to (e7). It assumes `Stages`: items 1, 2, 8 and 10 of `check_consistency`, r_i ≥ 0, m ≥ 0, S ≥ 0, and `pin_charge.Supplied` for each row.
- In (e) the fields stand as their norms at one time. The inequalities between these norms are assumptions of each part: Hölder, Cauchy and Schwarz, Agmon and Sobolev, the integration by parts in (e2), the triangle inequality and the sum of the squares of the projections in (e3), and the bounds that the stored numbers give. Lean does not know the fields.
- `final.last_inequalities.floor_pays` is (f). The two counts of the loss, (R²+R)λ for the sum with m2 and 10λ for e_row, are its assumptions; they are made in **Why**. The size of λ is not in Lean.
- An example with k = 1 meets all assumptions and passes all tests.

Options: with or without `sobolev`, `details`, `ratios` the same tests are formed. If the lower end of |s_j| r_j is 0, a division for the printed rows (:649) stops the call.

**Computes.** All in ball arithmetic with 200 bits; F = 10⁻²⁰.

*Constants.*
- a = √((1 + ε_s + ε_g/√w₀)²/c + κ_v/c_μ) + F, with the sums ε_s, ε_g and the bound κ_v of the weights.
- Ω_c = β_c/2, δΩ = Σ m|a_i| r_i, P = 2π/(Ω_c−δΩ), h = P/2.
- S = S₃ = √((4/√π)^(2/3)/(3π)) ≈ 0.4273, the sharp constant in ‖f‖_{L⁶} ≤ S‖∇f‖_{L²} on ℝ³ (J. Dolbeault, M. J. Esteban, A. Figalli, R. L. Frank, M. Loss, arXiv:2209.08651, Introduction; for a vector field apply it to its length), or the argument `sobolev`.
- L₁ = (2π·2√w₀)^(−1/2).
- K₀° = a/√c, K_π° = √(τ(1+2⁻¹⁸)/c), K₂° = √(t/c).

*Distance to the second model.*
- G₃ = min(g3 + F, far_gradL3 + Σ r_i gradU_L3_i), b₀ = far_sup + Σ r_i U_sup_i, e = (S G₃ + b₀)/√w₀.
- ε = L₁ d_grad + d_0/√w₀ + e + F and ε′ = L₁ d_grad + d_0/(2√w₀) + e/2 + F.
- η = (K₀°+K_π°)ε, g = 1/(1−η), and K₀, K_π, K₂ are g times the numbers with °. K_N = K₀ + K_π.

*Size of the remainder.*
- k_x = √(max_l τ_l/τ^π_l). Test :580: tau_pi·max τ_l/max τ^π_l ≤ τ(1+2⁻¹⁹).
- N′ = min(K_π x_star, g k_x (x_pi+F)/√c + K_π x_star_box).
- r_L = S(gradWs_L3 + F), β = (beta+F)/μ.
- M = sup_S/w₀ + r_L/(2√w₀) + ε′ + F, m_b = 1/w₀ + 2hM.
- ρ = K₀ x_star + N′ + K₂ d_sup + F.
- r_∞ is a double, chosen a little above the larger root of the conditions (ii), (iii) (:591-595). Its choice needs no argument, because the tests check it.

*Tests.*
1. η < 1.
2. (i) 2K_N L₁ r_∞ < 1.
3. (ii) 4ρ²(m_b + 2hβ + 2h/K_N) ≤ r_∞².
4. (iii) 4m_b ρ² + 4hρ(x_star + 2L₁ρ r_∞ + 2βρ) ≤ r_∞².
5. (U4) the Frobenius norm of UᵀU − I is < 1.
6. For j = 1..k, the inclusion: ℓ_j(2ρ)² + 2ρ√(d_j² + (e_row_j/μ)²) + F + |m0_j| + Σ_i |m1_ji − s_j δ_ij| r_i + Σ_{i≤l} |m2_jil| r_i r_l + res_j ≤ |s_j| r_j. Here ℓ_j = min(L₁(zeta_L2_sup_j+F)/√w₀, S(zeta_L3_sup_j+F)/w₀) and d_j = delta_adj_j + F + `pin_charge`(j).
7. (N5) gradW_lower > 2ρ/√w₀ + F.

`parts` holds the same numbers, the ones with °, `model_form` = sup_S/w₀ + r_L/(2√w₀), and for each j: ℓ_j, d_j, e_row_j, the left side without its first two terms (`offset`), both sides.

**Why.** (a) and (b) are the rules of ball arithmetic. If η ≥ 1 for a point of its ball, the first test is False, so g need not be looked at.
(d): all terms of M are ≥ 0, so m_b ≥ 1/w₀. With (ii) and (i), 2ρ/√w₀ ≤ r_∞ < 1/(2K_N L₁). Also K_N ≥ K₀° ≥ 1/c > 1. So 2ρ/√w₀ < (4π√w₀)^(1/2)/2 < 1.7 for every ρ in the ball, by w₀ ≤ 39/50. Rounding up at 200 bits changes this by less than 2⁻¹⁹⁸, and (N5) has 10⁻²⁰ to spare.
(e): *From outside*, for v as above and each time: sup|v|² ≤ ‖∇v‖‖Δv‖/(2π), and ‖f‖₆ ≤ S₃‖∇f‖₂ (for a vector field take f = |v|, with |∇|v|| ≤ |∇v|). *The first of these* is conclusion 7 of "The velocity as a field in space" (page `orbit/defect_program.md`), which uses that v is in L⁶. In short: |v(x)| ≤ (2π)^(−3/2)∫|v̂|. By Cauchy and Schwarz with the weight k²(k²+a²), and since ∫_{R³} dk/(k²(k²+a²)) = 2π²/a, this gives |v(x)|² ≤ (‖Δv‖² + a²‖∇v‖²)/(4πa). Take a = ‖Δv‖/‖∇v‖ (v ≠ 0). From e ≥ ‖Δv‖² + w₀‖∇v‖² follow ‖Δv‖ ≤ √e, ‖∇v‖ ≤ √(e/w₀) and ‖∇v‖‖Δv‖ ≤ e/(2√w₀). So sup|v| ≤ L₁√e. All balls are used at the exact points, by (a) and (b).
- *The norms.* Each norm in (e1) to (e7) is a norm of a field on ℝ³. (The projected sums S_c are treated under (e3).) The number that stands for a norm bounds it by a conclusion of the page that made it: x_star, x_star_box (`defect/defect.md`, `defect_bounds`); d_grad, d_0 (`adjoint/second_model.md`, `second_model_distance`); U_sup, far_sup, gradU_L3, far_gradL3, gradW_lower (`defect/defect.md`, `norms_bounds`); g3, gradWs_L3, zeta_L2_sup, zeta_L3_sup, beta (`adjoint/norms.md`, `norm_bounds`, and `adjoint/norms_stage.md`, `merge`); sup_S (`bounds/second_model_summary.md`). Those pages calculate on cells in (R, x) and over two angles. The step from there to ℝ³ is "From a cell to the space" on `defect/defect.md`. That the derivatives on the cells are all of the derivative in space, with nothing on the breaks, on the axis and at the origin, is "The velocity as a field in space" on `orbit/defect_program.md`, conclusions 1 and 2.
- *(e1)* Write W^q−W^s = d + δ with d = W₀−W^s, where W₀ has κ = 0. Then |d| ≤ d_0 and ‖∇d‖₂ ≤ d_grad at every time (page `adjoint/second_model.md`). The rest δ is Σq_iW_i plus the change of W₀ by κ(q). So |δ| ≤ b₀. Both numbers in the minimum bound ‖∇δ‖₃, so ‖∇δ‖₃ ≤ G₃. At each time ‖d·∇v‖ ≤ d_0√(e/w₀), ‖v·∇d‖ ≤ sup|v|·d_grad ≤ L₁d_grad√e, ‖δ·∇v‖ ≤ b₀√(e/w₀), and by Hölder ‖v·∇δ‖ ≤ ‖v‖₆‖∇δ‖₃ ≤ S₃G₃√(e/w₀). The sum is ≤ ε√e. Integrate the squares over the period. The first test is η < 1.
- *(e2)* The same four terms times ‖Δv‖: d_0‖∇v‖‖Δv‖ ≤ d_0e/(2√w₀), L₁d_grad√e·‖Δv‖ ≤ L₁d_grad·e, and (b₀+S₃G₃)‖∇v‖‖Δv‖ ≤ (b₀+S₃G₃)e/(2√w₀). So the part of W^q−W^s is ≥ −ε′e. For W = W^s integrate by parts. This is allowed: W and ∇W are bounded, div W = 0 (conclusions 1, 3 and 4 of "The velocity as a field in space"), and all second derivatives of v are in L², because ‖∇²v‖₂ = ‖Δv‖₂. With a cut-off function η(y/n) the additional terms are at most (C/n)·sup|W|·‖∇v‖², and they tend to 0 for n → ∞. So ∫(W·∇v)·(−Δv) = Σ_i∫(∇v_i)ᵀ(∇W)∇v_i + ½∫W·∇|∇v|². The last term is 0, and in the first one only the symmetric part of ∇W counts. So it is ≥ −sup_S‖∇v‖² ≥ −(sup_S/w₀)e. And ‖v·∇W^s‖‖Δv‖ ≤ S₃‖∇v‖‖∇W^s‖₃‖Δv‖ ≤ r_L·e/(2√w₀). So the whole is ≥ −(sup_S/w₀ + r_L/(2√w₀) + ε′)e ≥ −M·e.
- *(e3)* N(D^q) ≤ x_star. Every weight is at most τ_l·f_K/c ≤ τ(1+2⁻¹⁸)/c = (K_π°)² (item 1 of `check_consistency`, and f_K ≤ 1 by the page `count/count.md`). The projections are orthogonal and the cells disjoint, so S_c(H) ≤ K_π°N(H), with the norm only over the cells K. This gives S_c(D^q) ≤ K_π°x_star. The other way: S_c(D^q) ≤ S_c(F₀) + S_c(D^q−F₀). Since τ_l ≤ k_x²τ^π_l, S_c(F₀) ≤ k_xS^π(F₀)/√c ≤ k_x(x_pi+F)/√c (page `defect/projected_stage.md`, `_merge`, conclusion 1; F₀ is the same field because λ̄⁰ = 0). The cells K lie in R ≤ R_m (item 10 of `check_consistency`). There χ = 0 (*test* `data/format.py:176`, page `data/format.md`, `combine`, conclusion 3), so they lie in the inner rings, and S_c(D^q−F₀) ≤ K_π°x_star_box. The smaller one of the two bounds is (1−η)N′, because K_π° = (1−η)K_π and g = 1/(1−η). So the left side is ≤ (1−η)(K₀x_star + N′ + K₂d_sup) = (1−η)(ρ−F).
- *(e4)* The frequency is Ω_c + Σ m a_iq_i ≥ Ω_c−δΩ > 0, so its period is ≤ P. `beta`+F bounds the root of the sum of squares. The rest are the tests 2 to 4.
- *(e5)* By test 5 the operator norm of UᵀU−I is < 1. So UᵀU is invertible, hence U.
- *(e6)* At each time |∫(v·∇v)·ζ_j| ≤ sup|v|‖∇v‖‖ζ_j‖₂ ≤ (L₁/√w₀)‖ζ_j‖₂e, and also ≤ ‖v‖₆‖∇v‖₂‖ζ_j‖₃ ≤ (S₃/w₀)‖ζ_j‖₃e. The second claim is the inequality of Cauchy and Schwarz. For the third, m0_j = Σ_lU_ljλ⁰_l − ⟨F₀,ζ_j⟩ and m1_ji = Σ_lU_ljλ_il − ⟨F_i,ζ_j⟩, on the inner rings (`adjoint/adjoint_stage.py:233-236`). With the formula for ⟨D^q,ζ_j⟩ under `norms_bounds` (page `defect/defect.md`), o_j(q) = m0_j + Σ_i(m1_ji−s_jδ_ij)q_i + Σ_{i≤l}m2_jil·q_iq_l − ⟨D^q,ζ_j⟩_far. The last term is ≤ res_j. With |q_i| ≤ r_i this is the sum called `offset`. The fourth claim is test 6. It serves its purpose because d_j√E + (e_row_j/μ)·μ|κ| ≤ √(d_j²+(e_row_j/μ)²)·√(E+μ²|κ|²).
- *(e7)* N(∇W^q) ≥ gradW_lower and test 7. The first is `norms_bounds` on the page `defect/defect.md`. It uses N(∇W^q) = N(curl W^q), which holds for every κ by conclusion 6 of "The velocity as a field in space". ∎ (for e)
(f): let R = Σ r_i. Then R ≤ 100, since r_i ≤ 1 and k ≤ 100 (*test* `defect/ranges.py:255-257, 166`; the stage is read at :117). m0 loses λ and the terms with m1 lose Rλ. In m2 the products of second order lose R²λ in all, because a pair i < l has two of them. The products with dβ_i = 2m·a_i lose at most (Σ|dβ_i| r_i)·Rλ ≤ Rλ, by item 11 of `check_consistency` and κ_b ≤ 1 (*test* `defect/ranges.py:162`). Together at most 10201·λ. e_row is the length of a vector with k entries, so it loses at most √k·λ ≤ 10λ. The root √(d² + (e/μ)²) grows by at most the growth of e/μ, and 2ρ < 1.5 by the proof of (d). So this term grows by at most 15λ. Together at most 10216·λ.
*Size of λ.* Let L bound the length and the error length of the other row in each call with a tiny row. By `add_pairing`, Why, 4, such a call loses at most 3.1·10⁻¹⁵⁷·L, or 5·10⁻²⁹⁰ if both rows are tiny. One entry gets fewer than 1.84·10¹¹ calls (counted there), and the balls are 4π times the entries (page `defect/defect.md`, `norms_bounds`). So λ < 7.2·10⁻¹⁴⁵·L for L ≥ 1, and 1.03·10⁴·λ < 7.5·10⁻²¹ < F for L = 10¹²⁰. With the older and larger count 8·10¹¹ and L = 10¹¹⁸ it is below 3.3·10⁻²².

*Lost small numbers without F* (:636-646; `LIMITS.md`, section 5; by an estimate by hand): e_row, m0, m1 and m2 have no F of their own. They come from the pairings with the ζ_j. In a call of `add_pairing` without a tiny row (see (f)) the radius pays the loss of very small numbers for any length, if L5 holds. In a call with a tiny row the length and the error length of the *other* row need a limit. No line tests one, and no line excludes tiny rows. But by the page `Common/Lengths.md` all these lengths are at most 10⁹⁶, from the tests of the data (`Common.Lengths.rows`). This holds in a run that ended with PASS: one of these tests, on the knots of the cut-off, stands in a stage after `final` (*later test* `checks/side_conditions.py:632-637, 704`), and `final.py` does not read it. The radii of the tables pay for lengths up to 10⁹⁸ with a large reserve (page `orbit/box.md`, `add_pairing`). So nothing is handed on to these four numbers, and by (f) the F at :645 would pay a second time, up to 10¹²⁰. (Other pages say "about 10¹¹⁸", from an older count of the calls; that stays true.) The estimate uses L4, in a weaker form, and L5 (`Common/Assumptions.md`, section 8; source of FLINT 3.6.0 and of PyTorch 2.9.1).
For the other numbers without F the pages of the producing stages conclude a true bound, with no condition on lost small numbers: x_star, x_star_box (`defect_bounds`), res, gradU_L3, U_sup, far_sup, far_gradL3, gradW_lower (`norms_bounds`), d_grad, d_0 (`second_model_distance`), sup_S (`second_model_suprema`), c_norm (`merge` of `adjoint/adjoint_stage.py`). They still rest on the library facts named on those pages (`Common/Assumptions.md`, section 8); for d_grad and d_0 these are L3, L5, L6, L12 and L15, for d_0 also L1 (the modulus in `cell_suprema`, `orbit/suprema.py:107`). For x_star and x_star_box a later test pays the loss (`defect/ranges.py:96-106, 151-158`), so this holds for a run in which the stage `ranges` passed; `final.py` reads that stage (:117, 267). For eps_chi and `pin_gram` see `pin_charge`.

*The loss in delta_adj (:569).* F covers it. By `dual_norm_bounds` on the page `adjoint/adjoint_defect.md`, conclusion 2, the stored number is at least Δ_j − 10⁻³¹, and `adjoint/adjoint_stage.py:224` rounds it upwards. No limit for the derivatives of the cut-off χ has to be tested: the knots of χ are doubles, so t|χ′| ≤ (degree of χ)·2⁵³, and the second derivative is not needed (`cell_bounds` there, Why (m)). This holds for a run in which the stage `ranges` passed; `final.py` reads that stage (:117, 267). It also uses w₀ = 39/50, a later clause (`checks/clauses.py:334-335`). The library facts used on that page (`cell_bounds`, `twiddle`) stand in `Common/Assumptions.md`, section 8, L1, L3 and L4.

*The numbers with F from the stage `norms`* (zeta_L2_sup, zeta_L3_sup, beta, g3, gradWs_L3; :554, 570-572, 586). By `norm_bounds` on the page `adjoint/norms.md` their loss is at most 10⁻²¹, by an estimate by hand, without a condition on χ. A bound for κ that is not 0 but below 2⁻¹⁰²² is not excluded by a test; by `prepare` there, conclusion 1, it changes the norms by a tiny part of F only. `adjoint/norms_stage.py` makes the 10⁻²¹ at most 1.1·10⁻²¹.

*The frequency interval (:528-530).* The interval stored for the weights is a text of rounded numbers and can be wider than the tested one by about 4u relative. The test here allows the whole stored interval. This does no harm: by conclusion 5 of `tail_tests` (page `weights/tail.md`) the results hold in all of it. Besides, the frequencies must also lie in the intervals of the count, the exterior and (M3). The one of the exterior is exact (page `exterior/labels.md`).

**Used by.** `run` (:842); `checks/clauses.py:199` (S = 2/√3; it demands 54 tests, `checks/clauses.py:976, 986`) and `checks/clauses.py:352`; `checks/side_conditions.py:326`.

**Open.**
- **[warning]** (:573) F must cover the loss of very small numbers in x_pi. It grows like the root of the largest product τ^π_l·(cell factor), and no line limits this product; a common factor of all τ^π_l cancels at :578-580. By the page `defect/projected.md` (`projected_bound`, Loss) products up to 10⁸⁰ do no harm under the condition (M): the last break before 1 in the mesh in t of the state is ≥ 1/2. Products up to 10¹⁸⁰ do no harm under (M′): no cell K meets the last ring, and each cell in x that does not end at 1 has a half length of at most 4 times its distance from 1. No line tests (M) or (M′). Both hold for the state file of the data of the certificate (SHA-256 beginning f3711f5a; `LIMITS.md`, section 0 and row 34). Carried over from there. For the products: `LIMITS.md`, row 28. The stored number `tau` of the stage `defect_projected` settles it for a given run; in the certified run it is about 400 (`LIMITS.md`, section 0), so this run does not reach the point. The program does not test it.

## `report` (lines 676-693)

Glue, but it supplies one property. **Assumes.** Nothing. **Concludes.** One output: True if and only if every value in `tests` is True. An empty table would give True; `last_inequalities` always gives 6+k entries. It prints the numbers. Outside the 200 bits the printed upper ends are first rounded up to a double and then to 3 to 6 digits, to nearest, so a printed digit is not a bound. The numbers in `rows` are nearest doubles already. If r_∞ were 0, a division (:686) stops the call. **Used by.** `run` (:849). **Open.** Nothing.

## `run` (lines 803-864)

Glue, but it supplies the property that the whole stage is for.

**Assumes.**
- Each summary is the one that its stage stored. *Caller: `driver/store.py:239-241` compares the checksum.*
- `OPENED` names all data files that this process opened. *Caller: `_opened`, page `data/read.md`, for the files that `data/read.py` opens. `final.py` opens no data file in another way and starts no child process.*
- If the function stops with a failed test, the unit is not closed and the stage has no summary. *Caller: `driver/worker.py:376-386, 401-409`.*

**Concludes.** No returned value. It writes the record `last_step`, with the entry `passed`, before the last test (:856, 864). If the call returns, then:
- all stages that were read passed (`stages_passed`), and `check_consistency` returned;
- all 6+k tests of `last_inequalities` are True, with S = S₃, and the 20 numbers are finite (*test* :850-852, 864);
- there are k force files and k generator files among the units of `format` (:811-815);
- the parameters come from data files with the same checksum as in all lists of the earlier stages (:818-823; what the lists leave out: `one_file_each`), and these are the files that `data_hash` listed (:824);
- the functions of the table below that compare records found no fault.

If a test is False, the record is on the disk with `passed` False, but :864 stops the unit. `checks/clauses.py:192` demands True once more.

**Computes.** The calls in this order; no number of its own except the largest quotient, which is only stored.

**Why.** Each item is a `require` or the conclusion of the named function.

**Used by.** The driver, as the only unit "all" of the stage `final`.

**Open.** Nothing.

## Other functions

| function | lines | class | in one line |
|---|---|---|---|
| `upper` | 53-54 | proposal | the double nearest to the upper end of a ball at 200 bits (not a bound), a true upper end at 53 bits; enters a test only through `double_root_up`, decided by the tests (i)-(iii) :597-601; otherwise printed |
| `lower` | 57-58 | glue | the same for the lower end; only printed (:649, 686) |
| `double_root_up` | 61-63 | proposal | a double above the upper end of the given number by about a relative 10⁻⁹; candidate for r_∞, decided by :597-601 |
| `inside` | 274-280 | glue | joins folder and name; stops if the result leaves the folder |
| `data_digest` | 326-329 | glue | one checksum for the table of data files |
| `data_listed` | 332-344 | glue | tests that the data files read are exactly those that `data_hash` hashed |
| `data_named` | 347-351 | glue | tests that a unit names one unit of `data_hash` that was merged |
| `releases` | 354-389 | glue | tests the records of stages whose large files were deleted; counts them |
| `records` | 392-405 | glue | goes through the lists `read.json` of all units and merges |
| `one_package` | 408-414 | glue | tests that all units ran the same program files |
| `starts_of` | 417-448 | glue | reads the starts of a unit; stops if a test of the unit failed at an earlier start (merges and the stages named in `driver/worker.py` as judging are excepted); counts restarts |
| `starts_and_package` | 451-459 | glue | `one_package` and `starts_of` for all records; also called at `checks/side_conditions.py:742` |
| `root` | 489-490 | part of `pin_charge` | root of the upper end, 0 if that is not positive |
| `units_by_code` | 696-745 | glue | tests that every stage, unit and merge was made by the program code that runs now, and that the units found are the planned ones; counts them |
| `report_codes` | 748-751 | glue | prints these counts |
| `reads_current` | 758-794 | glue | tests that no unit and no merge used a result that was computed again later, and that every unit of the eight stages in `TIED` (:755) names at least one unit that it read, apart from `data_hash` |
| `units` | 799-800 | glue | the stage has one unit, "all" |
| `merge` | 867-868 | glue | returns the stored record `last_step` as the summary of the stage |

No function of this file is never called.
