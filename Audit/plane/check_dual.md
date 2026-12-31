# plane/check_dual.py

This file tests the same inequality as `plane/check_bernstein.py`, a second time with other functions, other formulas and another way to show that a matrix is positive definite:
g\*(H_t + L_t)g ≤ ∫_D b|v|² r dr dz for all vector fields v with divergence 0 and angular frequency k on a patch D = [ρ₁, ρ₂] × [0, H].
Here g is the list of moments of v_z on the plane z = 0, and H_t, L_t are the stored matrices of the patch, proposed by `plane/credit_matrices.py`.
The final system uses H_t + L_t as a credit (`assembly/final_map.py:352-367`). Both tests are required (`plane/patches_stage.py:95-96`); for the inequality one is enough.
The matrices of the test are fractions or Arb balls with 320 bits. Doubles occur only in proposals. No card, no streams.

## Notation

":n" means line n of this file. Segments [a_s, c_s], layers with numbers b, the polynomials P_j and P_{s,j}, the fields v and the moments g are those of `Audit/plane/check_bernstein.md`. r is the distance to the axis, w_s = c_s − a_s.

## `check_patch` (lines 79-221)

The list calls this function exact. It decides something and has several proposals inside, so it is written like a contract.

**Assumes.**
- `segments`, the layers and H are exact fractions. *Caller: `plane/patches_stage.py:52-56, 68-69`: exact values of the doubles in the data files. `Audit/plane/patches_stage.md`, conclusions 1 to 5 of `test_dual`; the items below cite them.*
- S ≥ 1 segments, a₀ > 0, k > 0. *Test: :92; S ≥ 1 also at `plane/patches_stage.py:60`.* The segments are adjacent. *Caller, conclusion 2: test `plane/patches_stage.py:62-63`, exact; this function does not test it.*
- a_s < c_s. *Data check: the segments are the sides on z = 0 of all cells of the count between ρ₁ and ρ₂ (`plane/patches_stage.py:54-56`; conclusion 1), and each cell has r₁ < r₂ (`models/exact_checks.py:236-238`, called at `models/stage.py:255-256`; also `cells/skeleton.py:28-30`).*
- One list of layers for each segment. *Caller, conclusion 5: test `plane/patches_stage.py:67`.* The layers of a segment begin at 0, end at H, are adjacent, and have z₁ < z₂ and b > 0. *Test: :109-114, in fractions.*
- k and q are whole numbers, q ≥ 1. *Caller, conclusion 4: `plane/patches_stage.py:59, 77`: k = −n·m, q the degree of the count. Later test: 3 ≤ q ≤ 6, `checks/side_conditions.py:458-464, 655`.*
- `upper` = H_t and `lower` = L_t have the order S(q+2) and are symmetric. *Test: :186-189, and :184 stops if an order does not fit; NaN fails.* Infinite entries are not refused by these two lines. *Entries finite: later test `assembly/final_map.py:363-364`, before the matrices are used.*
- Fractions and polynomials of FLINT are exact. Arb balls contain the exact result, also for root and logarithm. A comparison of balls is true only if it holds for all their points; it is false for NaN. The midpoint of a ball, as a ball of radius 0, is an exact number. *Specification: `Audit/Common/Assumptions.md`, section 5, and for the midpoint section 8, L3.*

**Nothing** is assumed about the results of `numpy.linalg` and of the matrix products in doubles (:174-181, and :68 inside `positive_definite`). That G is positive definite (test :176) is not needed for the conclusion. That the numbers b are allowed charges is a separate test (`assembly/index_checks.py:1530-1542`).

**Concludes.** One output, a pair (verdict, whole number). No argument is changed; the ball precision is set back at the end.
- (True, n): n = S(q+2), and for every field v, g\*(H_t + L_t)g ≤ ∫_D b|v|² r dr dz, for the very doubles in H_t and L_t.
- (False, j) from :200, (False, n) from :218 or :220: nothing is claimed. The caller stops (`plane/patches_stage.py:96`) before anything is stored.
- An error or a failed test: no result. Nobody catches it and goes on.

**Computes.** *The exact object:* N = TᵀX + XᵀT − XᵀGX − H_t − L_t (`margin`), for one matrix X of exact binary numbers, with
- functions f_i(r)·g_u(z), u = 0, …, 5, where g_u(z) = P_u(2z/H − 1) − P_{u+1}(2z/H − 1). That g_u(H) = 0 is tested at :97.
- the f_i: S − 1 hat functions, each 1 at one inner end of a segment and linear to 0 on the two neighbouring segments; and on each segment the q − 1 functions P_{e+2} − P_e of the scaled variable, e = 0, …, q−2, and 0 outside.
- G, symmetric, with entries Σ_s { [∫ r f_i′f_i′′ dr + k²∫ f_i f_i′/r dr]·Σ (1/b)∫ g_u g_w dz + ∫ r f_i f_i′ dr·Σ (1/b)∫ g_u′g_w′ dz } (i, i′ two indices). The integral with 1/r is exact here: with F = f_i f_i′ it is ∫(F − F(0))/r dr + F(0)·log(c_s/a_s).
- T, with the entries g_u(0)·∫ r f_i(r) P_{s,j}(r) dr. Here g_u(0) = 2(−1)^u.

*Steps.* The rational integrals have no error; sums, roots, logarithms and matrix products are balls. X is a proposal: an approximate solution of GX = T in doubles, improved twice, then its midpoints as exact numbers (:177-181).
Then a lower triangular matrix R is proposed by an approximate elimination of N on midpoints (:192-212); its entries are exact numbers. *The test* (:214-220): E = R·N·Rᵀ in balls; for every i the ball E_ii lies above Σ_{c≠i}|E_ic|, and R_ii > 0, and R_ic = 0 for c > i.

**Why.**
1. The exact E is symmetric and E_ii > Σ_{c≠i}|E_ic| for every i, so E is positive definite. R is triangular with diagonal > 0, so invertible. Hence N is positive definite.
2. P_u(1) = 1, and P_{e+2} − P_e is 0 at both ends. So every φ = Σ c_{i,u} f_i g_u is continuous, piecewise polynomial, and 0 for r = ρ₁, r = ρ₂, z = H; r f_i has degree ≤ q+1 on each segment. Here c\*Gc = ∫_D |∇_kφ|² r/b exactly, and ∫ r f_i g_u(0) v_z(r, 0) dr = (Tg)_{i,u}.
3. Step 3 of the proof in `Audit/plane/check_bernstein.md`, with c = −Xg, gives ∫_D b|v|² r ≥ g\*(TᵀX + XᵀT − XᵀGX)g ≥ g\*(H_t + L_t)g. Any X may stand here. ∎

A NaN from a proposal makes X or R, and then E, not a number; the comparison at :217 is false.

**Used by.** `test_dual` (`plane/patches_stage.py:70`), called at `plane/patches_stage.py:94`. Only the verdict is used (`plane/patches_stage.py:96`). Both verdicts are demanded before the matrices are stored: `run`, conclusion 1, in `Audit/plane/patches_stage.md`.

**Open.** Nothing.

## Other functions

| function | lines | what it is |
|---|---|---|
| `rational` | 26-29 | part of `check_patch`: a Python fraction as a FLINT fraction, exact |
| `legendre` | 32-38 | part of `check_patch`: P₀, …, P_d at a polynomial argument, by the three-term rule, in fractions |
| `integral` | 41-44 | part of `check_patch`: exact integral of a polynomial with rational coefficients |
| `midpoints` | 47-52 | part of `check_patch`: midpoints of balls as doubles; used in proposals only |
| `exact_midpoints` | 55-57 | part of `check_patch`: midpoints of balls as exact numbers |
| `positive_definite` | 60-76 | part of `check_patch`, called at :176. It is true only if the row sums of \|FGFᵀ − 1\| are below 1 for a proposed F, so G is positive definite. The conclusion of `check_patch` does not use this |
