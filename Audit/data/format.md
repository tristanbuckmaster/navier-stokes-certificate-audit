# data/format.py

This is the stage "format". It tests the stored fields before anything is computed with them: the state W₀, the second model, and k tangents, k forces, k generators, k adjoints.
A field is a sum over keys (j₁, j₂) of e^{i(j₁α₁+j₂α₂)} times amplitudes; n = j₁+j₂ and w = j₁−j₂. The amplitude of a scalar (u_r, u_θ, ψ, ω, swirl, pressure) is a sum of terms t^{e₀}(1−t)^{e₁}x^{k_x}q^{k_q}·S(t, x). Here t = R/(R+L₀), x = cos θ, q = 1−x² = sin²θ (not its root; `orbit/tables.py:174`, `bounds/traced_modes.py:330`), and S is a spline whose coefficients are stored as doubles. The keys (−j₁, −j₂) carry the complex conjugate and are not listed. Which exact field the files mean is fixed by `data/read.py`; see its page.
Each field is tested alone (`check_field`), then the results are compared and joined (`merge`, `combine`).
The results m, β_c, r_b (outer radius of the forces) and the largest index of a force go to `final.py:138-140`, and from there to :219, 221, 245, 251, 523-524.
Nothing is rounded in the results. One test rounds (`data/field_guards.py:58`), and nothing rests on it.

**For all sections.** A line number without a file belongs to this file. "No result" means: a test or a Python error stops the call and the stage is not complete. The spline space in t has the breaks 0 = b₀ < … < b_N = 1, ν jets at each break and p−1 numbers for each cell. Basis function number I = c(p−1)+a, with 0 ≤ a < p−1, is for a < ν the jet of order a at b_c (it carries the value, a = 0, or the a-th derivative there), and for a ≥ ν a function that lives in the cell [b_c, b_{c+1}] only. *This numbering: `orbit/bases.py:77-79, 105-117, 165-175`; `data/read.py:250-265` uses the same.*

**The mesh is tested elsewhere.** The stage "format" does not test that p > ν, that the breaks in t increase from 0 to 1, or that the breaks in x increase from −1 to 1 with 0 as the middle one. (That breaks and scales in x are symmetric is tested here too, at `data/read.py:452`, but this holds also for an even number of breaks, where 0 is none of them.) All this is a *data check* at `data/read.py:143-173, 381-382`, made for every scalar of every field of this page (page of `data/read.py`: `_mesh_ok` for order and p > ν, `_t_space` for the first break in t, `_x_half` for the symmetry and the break at x = 0) by the stage "reader_check" (`defect/reader_check.py:86, 104-111`). That stage reads the files itself and takes nothing from this one, so there is no circle. `final.py` needs that stage (`driver/stages.py:77-80`, `final.py:805-807`) and tests that all stages read the same files (`final.py:283-323`, called at `final.py:818`).

## `field_names` (lines 37-43)

Exact. For a whole number k it returns the list of 2+4k pairs (name, role): the state, the second model ("surrogate"), then for each of the roles tangent, force, generator, adjoint the k fields with the numbers 1, …, k. The names are all different, and the first pair is the state.

**The callers use** that the list is complete: a clause that goes through all its names sees every field of these six roles. The folder of the fields holds exactly these names and k more, `potentials_01`, …; *test `data/read.py:787-798`*. **So no test of this file sees the potentials.** They have their own tests at `data/read.py:587-683`. One property is tested nowhere: that a pressure stored with a potential, with n = 0, has one value at the origin. This point, and the argument why it does no harm, stand on the page of `data/read.py`, section `potentials`.

*Assumption:* k is a whole number ≥ 1. *Test `data/read.py:769`, and :208.* In the certified run k = 48 (*test `checks/clauses.py:344-349`*).

**Used by.** :197, :201, :209; `checks/clauses.py:888`; `checks/side_conditions.py:532`. (The functions of the same name in `adjoint/adjoint_stage.py:37` and `data/read.py:787` are others.)

**Open.** Nothing.

## `_support_end` (lines 52-61)

A part of `check_field`, with a short contract because `combine` rests on it.

**Assumes.**
- `rows` are the row numbers (numbers in t) of the coefficients ≠ 0 of one scalar, all in the range of the space. *Caller: :127, with the output of `full_domain` (range `data/read.py:497`, zeros removed :502-503).*
- If there is such a row, the space in t is a spline space. *Test :57.*
- The mesh in t is as in the introduction, and ν ≥ 1. *Data check named there (`_mesh_ok`, `_t_space`); ν: test `data/field_guards.py:31-32`, called at :114.*

**Concludes.** One output, a double T, exactly 0 or one of the breaks. S(t, x) = 0 for all t ≥ T, t < 1, and all x. If there is no row, T = 0; if there is one, T ≥ b₁ > 0. So T = 0 only if all coefficients are 0. If T = 1, nothing is claimed about S.

**Computes.** Let I be the largest row and c = ⌊I/(p−1)⌋. Then T = b_{min(c+1, N)}. Whole numbers only; the break is copied.

**Why.** ν ≤ p−1 since p > ν. The jets at b_c live on [b_{c−1}, b_{c+1}], the other functions with this c on [b_c, b_{c+1}]. For c = N there are only jets, and they end at b_N = 1. So function I ends at b_{min(c+1, N)} or before, and this number does not decrease with I. The largest row decides. Since c ≥ 0 and N ≥ 1, the end is at least b₁. ∎

**Used by.** `check_field` (:127).

**Open.** Nothing.

## `_origin_conventions` (lines 64-90)

A part of `check_field`, with a short contract because the estimates near the origin use what it tests.

**Assumes.**
- `scalar` is one term of the full field, for x in the whole interval [−1, 1], with finite coefficients. *Caller: :123, with the output of `full_domain` (finite: `data/read.py:500-501`).* The potentials do not come here, see `field_names`.
- The number v is the smallest row with a coefficient ≠ 0, but at most ν; it is 0 for a space that is constant in t. *Caller: `data/read.py:540-548`.* So S has the factor t^v on the first cell.
- The mesh is as in the introduction, also in x. *Data check named there (`_mesh_ok`, `_t_space`, `_x_half`).* Only keys with n = 0 are tested here. They are self-paired: `full_domain` makes the part on x < 0 from the part on x ≥ 0, and this needs the break at x = 0.

**Concludes.** No output. If the call returns:
1. n ≠ 0: nothing is claimed.
2. n = 0, ψ, constant in x: the term is t(1−t)^{e₁}·x·S(t).
3. n = 0, ψ, not constant in x: the term is O(t²) at the origin.
4. n = 0, pressure: the term tends to 0 at t = 0, or it tends to a number that does not depend on x. In the second case it has e₀ = k_x = k_q = 0.
5. Other scalars: nothing is claimed here. Their orders are in conclusion 4 of `check_field`.

**Computes.** In case 4 with e₀+v = 0 let a_c be the coefficients of the first row, which is the value at t = 0. The test is a_c = a₀ if c is the number of a value (a jet of order 0), and a_c = 0 otherwise. The comparison is exact: the products are with 1 and 0.

**Why.** 2 and 3 are the tests at :75, 77. For 4: if e₀+v ≥ 1 the term has the factor t. Otherwise its value at t = 0 is a₀ times the sum of all functions "value 1 at one break, all other jets 0". On each cell this sum is the polynomial of degree ≤ 2ν−1 with value 1 and derivatives 0 up to order ν−1 at both ends, so it is 1. ν ≥ 1 by `data/field_guards.py:31-32`. ∎

**Used by.** `check_field` (:123). *Stronger tests of the same fields for ψ:* `checks/clauses.py:718-724`. *The same test of the pressure with less:* `data/read.py:325-333`, without k_x and k_q.

**Open.** Nothing.

## `check_field` (lines 93-134)

An exact function, written like a contract because the pages of the later stages name it as supplier.

**Assumes.**
- `role` belongs to `name`. *Caller: `run` (:201-202), the only one; both come from `field_names`.*
- `field_index`, `field_constants` and `full_domain` of `data/read.py:179-210, 469-537` decode the files; `full_domain` gives every key (j₁, j₂) of the field with j₁+j₂ > 0, or j₁+j₂ = 0 and j₁ ≥ 0. For j₁+j₂ > 0 this includes the partner (j₂, j₁) of a stored key. *Contracts of `field_index` and `full_domain` on the page of `data/read.py`, there conclusions 1 to 4; `data/read.py:482-483, 531-536`.*
- The mesh is as in the introduction. *Data check named there (`_mesh_ok`, `_t_space`, `_x_half`).* The contract of `full_domain` assumes it. The break at x = 0 is needed for the self-paired keys (j₁ = j₂, or n = 0): of these `full_domain` keeps the coefficients on x ≥ 0 and makes the others by the mirror rule. Without the break a cell would lie across x = 0. So for these keys the conclusions 4 to 6 speak of the field as `full_domain` gives it, not of coefficients that are stored for x < 0.

**Concludes.** One output, a dictionary; no file and no argument is changed. If the call returns:
1. The dictionary has the name, the role, m, L₀, r_c, β_c, χ_m (the knots, degree and coefficients of the cut-off, or nothing), T = `t_end`, J = `j_max`, and the mark "passed". L₀, r_c, β_c are finite (*test :96; "not a number" and infinity fail*); m is a whole number ≥ 3 (*test `data/read.py:183`*). That L₀ and r_c are > 0 is not tested here, but in `combine`.
2. *Cut-off.* If the field has one: sorted knots from 0 to 1, 0 and 1 each exactly d+1 times; coefficients in [0, 1], as many as knots less d+1 (*test `data/read.py:563-574`*). Hence 0 ≤ χ ≤ 1. And d ≥ 3, inner knots at most (d−2)-fold, the first coefficient is 0, the last d+1 are 1 (*test `data/field_guards.py:53-56`*). Hence χ is C², and χ = 1 on its last cell. The name is not in the list of fields without a radius R_m (:103).
3. No stored key has both ω and swirl (:110).
4. For each scalar of each key, with v as in the section before (*test `data/field_guards.py:21-43`, called at :114*): e₀, e₁, k_x, k_q ≥ 0; finite coefficients; and

| scalar | continuous derivatives of S in t, in x | e₁ ≥ | near the axis and the origin |
|---|---|---|---|
| u_r (n ≠ 0) | 2, 1 | 1 | k_q ≥ 2, e₀+v ≥ 2 |
| u_θ (n ≠ 0) | 1, 2 | 1 | k_q ≥ 2, e₀+v ≥ 2 |
| ψ (n = 0) | 2, 2 | 1 | `_origin_conventions` |
| swirl (n = 0) | 1, 1 | 1 | e₀+v ≥ 2 |
| ω (n = 0) | 1, 1 | 2 | e₀+v ≥ 1 |
| pressure | 0, 0 | 2 | n ≠ 0: k_q ≥ 1, e₀+v ≥ 1; n = 0: `_origin_conventions` |

5. *Decay by role.* Forces: e₁ ≥ 2; generators and adjoints: e₁ ≥ 3; for ω one more. This holds for each term of u_r, u_θ, ψ, ω, swirl. For the other roles only the table holds.
6. *Support.* Force and generator: every amplitude is 0 for T ≤ t < 1. Adjoint: every amplitude with w ≠ 0 is 0 for T ≤ t < 1; about w = 0 nothing is claimed. For a force or a generator T = 0 only if all its coefficients are 0. State, second model, tangents: T = 0 is stored **and means nothing**. `combine` reads T for the first three roles only.
7. |j₁| ≤ J and |j₂| ≤ J for each key of the field, also for the conjugate keys (−j₁, −j₂).
8. *What is stored* (*tests in `full_domain`, called at :113*): each stored key has j₁+j₂ > 0 and j₁ ≥ j₂, or j₁+j₂ = 0 and j₁ ≥ 0 (`data/read.py:482-483`); the entries of each scalar lie in the file (`data/read.py:231`), and their row and column numbers lie in the spaces (`data/read.py:497`); no pair (row, column) occurs twice in one scalar (`data/read.py:498`). `bounds/second_model_state.md` and the page of `checks/clauses.py` use this.

*What it does not give.* The form in which the later proofs want the scalars (u_r and u_θ with equal exponents, e₀ ≥ 2 and so on) is tested by the clauses `fieldFormat` and `forceFormat` (`checks/clauses.py:691-736`, `checks/side_conditions.py:528-537`), not here. The radius in `data/field_guards.py:58-59` is a rounded number, made smaller by the factor 1−10⁻¹⁵. So this test alone does not show χ = 0 for all R ≤ R_m, and it passes if the stored R_m is "not a number" or infinite (∞/∞ is "not a number", and every comparison with it is false). `combine` tests it exactly, with the R_m of the parameters.

**Computes.** T is the largest `_support_end` of the scalars named in 6, or 0. J is the largest |j₁| or |j₂|. The smallest e₁ (for ω: e₁−1) starts at 99, which only matters for a field without velocity.

**Why.** 1 to 5 are tests. For 6 use `_support_end` for each term: beyond a larger T it is 0 too. Partners have the same rows (`data/read.py:532-533`), and their w is −w. A pressure is included in 6. ∎

**Used by.** `run` (:202); the result reaches `combine` through `merge` (:213). As a data check it is named for the table on several pages, for example `bounds/traced_modes.md`, `adjoint/second_model.md`.

**Open.** Nothing.

## `check_rounding` (lines 137-143)

**Assumes.** Each sum of two doubles is the exact sum, rounded once in one of the five directions of the standard. *Specification: IEEE 754.*

**Concludes.** No output. If the call returns, then in this process at this moment two sums were rounded to nearest, ties to even; and NumPy says that its doubles store 52 binary digits. So the direction of rounding for sums was "to nearest, ties to even".

It does **not** show that all operations are rounded in this way: products, quotients, roots, very small numbers, other processes and the card are not tried. That is the standing assumption on IEEE 754. A wider test, which contains these two sums, runs at the start of each unit and each merge (`arith/float_checks.py:69, 146-164`; `driver/worker.py:370, 388`).

**Computes.** With u = 2⁻⁵³ the results of 1+u and 1+3u are compared with 1 and 1+4u. The factor 3u is exact.

**Why.** 1+u lies in the middle between the doubles 1 and 1+2u, and 1+3u in the middle between 1+2u and 1+4u. Upwards, or to nearest with ties away from 0, gives 1+2u for the first. Downwards or towards 0 gives 1+2u for the second. All four fail. Ties to even give 1 and 1+4u. ∎

**Used by.** `combine` (:148). Nothing after that line rounds: `combine` uses fractions, whole numbers and texts. So no conclusion of this page rests on this function.

**Open.** Nothing.

## `combine` (lines 146-193)

An exact function, written like a contract because `final.py` rests on its result.

**Assumes.**
- `results` are the results of `check_field` for all names of `field_names`(k), in this order, for the same data. *Caller: `merge` (:220), the only one. (`cells/cell_geometry.py:662` has another function of this name.)*
- They were stored and read back: a double is now a hexadecimal text that gives the same double, a whole number is a whole number. *Contracts of `encode` and `Store.get`, `driver/store.py:32-49, 194-210`; back to a fraction `data/exact.py:31-42`.*
- `R_m` is a fraction and `d_a` a list of fractions. *Caller: `data/read.py:1131, 1136-1139`.* Neither the sign of R_m nor its equality with the number in `field_constants.json` is tested. The conclusions here do not need it, see 3. The other number is read at two places only: `data/field_guards.py:58` (through :105) and `holds/enclosures.py:166`.
- Coefficient number i of a cut-off belongs to the B-spline that lives between the knots K_i and K_{i+d+1}. *`orbit/polynomials.py:145-174` with `orbit/bases.py:80-83`; order and number of the knots: `check_field`, conclusion 2.*

**Concludes.** One output, a dictionary with m, β_c, J_b = `largest_force_mode` and r_b; nothing is changed. If the call returns:
1. m, L₀, r_c, β_c and the cut-off (knots, degree, coefficients) are the same in the state, all tangents, forces, generators and adjoints. The second model has the same m; its other numbers are not compared here (*they are at `checks/side_conditions.py:278-291` and `adjoint/norms_stage.py:62-63`*).
2. m ≥ 3, L₀ > 0, r_c > 0.
3. If some a_i ≠ 0, the state has a cut-off. If the state has one, then by 1 all fields named there have the same. Let t_χ be the smallest knot whose coefficient is not 0, and r_χ = L₀t_χ/(1−t_χ). Then t_χ < 1, **χ = 0 for R ≤ r_χ, and R_m ≤ r_χ**.
4. Every force and every generator is 0 for R ≥ r_χ, and so is the part w ≠ 0 of every adjoint. (The message of the program says R_m. What is tested, and what the callers need, is r_χ: these fields vanish where χ is not 0.)
5. r_b is an exact fraction ≥ 0, r_b ≤ r_χ, and every force is 0 for R ≥ r_b. It is 0 only if all forces are 0; `final.py:251` excludes this.
6. |j₁| ≤ J_b and |j₂| ≤ J_b for each key of each force. So a mode (n, l) = (j₁+j₂, j₂) of a force has |l| ≤ J_b and |n−l| ≤ J_b.
7. m and β_c are the numbers of the state. β_c > 0 is not claimed; `final.py:525` tests what is needed.

*A branch that the certified run does not take:* no cut-off (:172). Then 4 and 5 hold with R_m instead of r_χ, if R_m ≥ 0. `adjoint/norms_stage.py:34` and `adjoint/adjoint_stage.py:66` demand a cut-off.

**Computes.** With exact fractions: t_m = R_m/(R_m+L₀); test t_m ≤ t_χ; test T ≤ t_χ for each force, generator, adjoint; t_b = the largest T of a force; r_b = L₀t_b/(1−t_b). For 1 the texts are compared. Equal texts are equal doubles. The two texts of 0 and −0 count as different, which only makes the test stricter.

**Why.** *3.* B-splines with K_i < t_χ have coefficient 0, the others live on [t_χ, 1]; χ is continuous. The last coefficient has the knot K_{−d−2} < 1 (`data/read.py:571`) and is 1, so t_χ exists and is < 1. If R_m+L₀ < 0, then t_m > 1 and the test fails; if it is 0, Python stops. If it is > 0, t_m ≤ t_χ gives R_m(1−t_χ) ≤ L₀t_χ. *4 to 6.* The function t ↦ L₀t/(1−t) increases on [0, 1); use conclusions 6 and 7 of `check_field` and T ≤ t_b ≤ t_χ < 1. ∎

**Used by.** `merge` (:220), and through the stored summary `final.py:219` (m), `:245` (J_b lies below the tails of the weights), `:251` (r_b lies inside the mesh), `:523-524` (β_c and m in the frequency). Conclusion 4 is tested again on the cells: for forces at `defect/defect.py:425`; that no key with w ≠ 0 is left where χ is not 0, for adjoints and generators at `adjoint/adjoint_defect.py:271-274`, for adjoints and forces at `adjoint/norms.py:78-81`.

Conclusion 3 is used in the page `final.md`, `last_inequalities`, (e3). The cells of the projected defect lie in R ≤ R_m (*test `final.py:262`*), and R_m ≤ r_χ. So χ = 0 on them. r_χ is a knot of χ, hence a break of the grid of the stage "defect" (`orbit/cell_grid.py:88-91`), so the cells lie in its inner rings. Conclusions 3 and 4 are used in `holds/enclosures.md`, conclusion 5 in `Common/ExteriorForm.md`.

**Open.** Nothing.

## `merge` (lines 205-221)

Glue, with a short contract because it supplies the first assumption of `combine`.

**Assumes.** k is the number that the units used. *Caller: the same data (`data/read.py:1129-1131`); same files in all units and merges: test `final.py:283-323`.* A stored result is the one that `run` wrote. *Test: checksum in `driver/store.py:178-192`.*

**Concludes.** One output, the summary of the stage: that of `combine`, the numbers `forces` = `generators` = k, the list of names, and the mark "passed". If the call returns, k ≥ 1 (:208), and for **every** name of `field_names`(k) there is a stored result with this name whose test passed (:216-218). They are handed to `combine` in the order of the list. `forces` is the number k itself and not a second count; that each name has a result makes it right.

A missing result is caught at :214. Nothing of the failed call is used: the result is then "nothing", and the test at :216 stops the merge. A file that was changed raises another error, which is not caught.

**Used by.** `driver/worker.py:393`; `final.py:138-140, 221`.

**Open.** Nothing.

## Other functions

| function | lines | class | what it does |
|---|---|---|---|
| `_cutoff_key` | 46-49 | part of `combine` | knots, degree, coefficients of a cut-off as one tuple, or nothing; equal exactly if all entries are equal |
| `combine.constants_of` | 152-154 | part of `combine` | m, L₀, r_c, β_c and the cut-off of one result as one tuple |
| `units` | 196-197 | glue | one unit for each name of `field_names`(k); `final.py:811-815` counts the units of forces and generators |
| `run` | 200-202 | glue | calls `check_field` with the role that belongs to the name, and stores the result |
