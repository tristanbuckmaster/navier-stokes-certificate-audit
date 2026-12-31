# What the audit establishes

The stages are listed in the order of the computation. "Bound" and "encloses" always mean: with all rounding included, under [ASSUMPTIONS.md](ASSUMPTIONS.md) and for data that pass the program's tests. Page names are relative to `Audit/`; each page is `<name>.md`, with `<name>.lean` beside it where there is a Lean file. The statements of a row are carried by proofs on those pages; which functions also have a Lean proof is recorded on the page. [FUNCTIONS.md](FUNCTIONS.md) lists the state of the functions that do numerics, except glue and the functions marked in `functions.json` as planned without Lean; most of the latter have a section on their page.

The data describe a trial field W^q = W₀ + Σ qᵢWᵢ with k = 48 real parameters |qᵢ| ≤ rᵢ, a simpler second model W^s of the profile, adjoint fields ζⱼ and forces. The computation has two halves. The first bounds a quadratic form from below. The second bounds how far W^q is from a solution. The last stage combines them.

## Arithmetic and data

| stage | what it computes and what comes out | pages |
|---|---|---|
| Arithmetic (used by all) | Balls (midpoint of two doubles and a radius), long matrix products through exact integer arithmetic with an error bound, elimination with a proved lower bound, and a monitor for underflow. The results enclose the exact values, or lie on the stated side, when no fault is reported. | `arith/…` |
| `data_hash`, `arithmetic`, `format`, `data_checks` | Checksums of the data; tests of the arithmetic of the machine (evidence, not proof); tests of shapes, signs, finiteness and orders of vanishing. The reader fixes which exact fields the stored numbers mean, and the tests imply that the velocity fields are continuously differentiable, divergence free and decaying. | `data/…`, `driver/…`, `orbit/defect_program` |

## The quadratic form

| stage | what it computes and what comes out | pages |
|---|---|---|
| `cell_suprema` | On each cell K of the mesh: upper bounds for the suprema of the model of the profile, and the constants ("charges") that pay for errors of the model. | `cells/suprema`, `cells/suprema_stage`, `cells/charges` |
| `bounds_second_model` | Upper bounds, on each piece of a fine mesh and at all angles, for \|W^s\|, its vorticity and the gradient of the vorticity, the largest eigenvalue and the norm of its strain, and each harmonic. Uses the matrix library ([CUDA.md](CUDA.md)). | `bounds/…` |
| `weights` | Lower bounds for the coefficients of the form on each class of Fourier labels. The table of weights used by the cells lies below them. Beyond the resolved labels the pointwise quadratic form is nonnegative. | `weights/…` |
| `holds` | For each cell, upper bounds for the L² distance between the true forcing fields and the splines that replace them, and for the second family of fields a Gram matrix bound of Σ c_h (g_h − X_h), for all real c. Uses the matrix library. | `holds/…` |
| `cell_models`, `input_checks` | On each cell the difference between W^s and its polynomial model is at most four numbers e_W, e_Ω, e_S, e_G (velocity, vorticity, strain, vorticity gradient), and these lie below the numbers that the later stages use. Uses the matrix library. | `models/…`, `count/models_check` |
| `plane_patches` | For rectangles at the plane z = 0: a matrix M with g*Mg ≤ ∫ b\|v\|² r dr dz for all divergence-free v with moments g. Tested by two exact methods. | `plane/…` |
| `leaves` | For each cell and block l: a Hermitian matrix that lies below the cell's part of the form, after the interior unknowns are minimized out. | `cells/…` |
| `tree_parts`, `trees` | For each block: the matrices of all cells are summed and eliminated. The result lies below the Schur complement on the shared unknowns, and the negative directions are counted. | `elimination/…`, `count/tree_stage` |
| `global_leaf` | The diagonal part of the form in the hold coefficients, as a matrix that lies below the exact one. | `cells/global_leaf`, `count/global_stage` |
| `exterior` | For the labels that are not in the matrices, on the cells and outside the square that they fill, the form is nonnegative. Tests at points, with the arguments of the pages, give this everywhere. Near z = 0 the admissible charges are computed. | `exterior/…`, `plane/admissible_charge` |
| `assembly`, `count` | All blocks are joined. The result is a number n₋ of squares of linear functionals that make the whole form positive, and a number b of free real unknowns. The test is n₋ = b. Exact identifications of the unknowns are checked in integers and fractions. | `assembly/…`, `count/assembly`, `count/count` |
| `selftest`, `conformity`, `geometries`, `front_check`, `free_count`, `mode_rule`, `underflow` | Further tests: that eliminating the gauge unknowns loses nothing, that the maps between cell unknowns are right, signs of the weights, and limits on very small and very large numbers. Some are sample tests on which no bound rests. | `count/conformity…`, `checks/…` |

Two theorems join these rows. They belong to no source file.

- **Cells** (`Common/CellForm`). For each cell K, the form J_K of the cell is at least the sum over the blocks of the ten-term formulas 𝓔_l (the leaves lie below these), plus explicit integrals for the labels that are not in the matrices, minus a multiple of the squares of the hold coefficients. Lean proof, relative to its hypotheses.
- **Outside** (`Common/ExteriorForm`). The whole form is the sum of the J_K and an integral over the outside, and that integral is nonnegative. Lean proof, relative to its hypotheses. One hypothesis is a symmetry of the test fields: the vertical velocity of the components with n = 0 vanishes on z = 0. It is a property of the problem and no line of the program tests it. The paper supplies it: all perturbations in the hypotheses of the certificate are invariant under a group that contains the rotation by π about a horizontal axis (Subsection B.1). By (B.24) the vertical velocity of a component with n = 0 is then odd in z. In the Lean formalization of the paper the invariance is a field of the structure `IsPerturbation`.

A third page, `Common/Lengths`, shows that the radii of certain pairings pay for numbers lost near zero. All 8 of its theorems have a Lean proof, relative to their hypotheses. What stays by hand is listed in [LIMITS.md](LIMITS.md), section 5.

## Distance from a solution

Here D^q is the residual of W^q in the equation, N the L² norm over space and one period, and all statements hold for every q with \|qᵢ\| ≤ rᵢ.

| stage | what comes out | pages |
|---|---|---|
| `defect` | N(D^q) ≤ x_*; norms and suprema of the tangent fields Wᵢ; a lower bound for N(∇W^q); enclosures of the products of D^q with the adjoint fields. | `defect/defect`, `orbit/…` |
| `defect_projected` | A sharper bound x_π for the part of the residual at q = 0 that divergence-free test fields see. | `defect/projected`, `defect/projected_stage` |
| `second_model` | Upper bounds for ‖∇(W₀ − W^s)‖₂ and sup \|W₀ − W^s\| at every time. | `adjoint/second_model` |
| `adjoint` | For each adjoint field ζⱼ, an upper bound of its defect in the dual norm; enclosures of the constant, linear and quadratic parts of the products. | `adjoint/adjoint_defect`, `adjoint/adjoint_stage` |
| `norms` | Upper bounds of the L² and L³ norms of the ζⱼ, the forces and the gradients. | `adjoint/norms`, `adjoint/norms_stage` |
| `reader_check`, `ranges` | A second reader of the field files agrees bit for bit; data and results lie in the ranges under which the error estimates were proved. | `defect/reader_check`, `defect/ranges` |

## The last inequalities

The stage `final` reads the stored numbers exactly and tests 6 + k = 54 inequalities in ball arithmetic with 200 bits. A test passes only if it holds for all points of the balls (`final`, with a Lean proof of the step from the tests to the statements below).

Suppose that each stored number bounds what the rows above say, and that all tests pass. Let e(v) = ‖Δv‖² + ∫w\|∇v\|² for a divergence-free periodic field v, with weight w ≥ w₀ > 0, and let E be its integral over a period. Then, with explicit constants ε, M, ρ, for every q in the box:

1. N((W^q − W^s)·∇v + v·∇(W^q − W^s)) ≤ ε√E, with a smallness condition on ε;
2. ∫(W^q·∇v + v·∇W^q)·(−Δv) ≥ −M e(v) at each time;
3. the residual of W^q, measured in the norm of the coercive estimate, is small enough for a remainder of size ρ, and N(D^q) ≤ x_*;
4. the period and the forces are bounded so that the conditions of the fixed-point argument for the remainder hold;
5. a certain k × k matrix is invertible;
6. for j = 1, …, k, the inclusion holds that solves the equation for qⱼ within \|qⱼ\| ≤ rⱼ;
7. N(∇W^q) > 2ρ/√w₀.

The stage `clauses` then repeats the closing tests for one list of stated constants, and `side_conditions` demands 92 conditions, among them conditions on data and sizes. The program reports success only if every stage passes (`checks/clauses`, `checks/side_conditions`).

**Not concluded by the audit.** Two steps are mathematics of the paper.

- *From the count to the coercive estimate.* The estimate (7.18), with the constants used in the last stage, follows from n₋ = b, the bounds for the cells and the outside estimates by Lemmas B.2 and B.7 and Propositions B.1, B.4 and B.8. The full proofs of Propositions B.1 (an inequality for a multiplier) and B.4 (the form of one cell) are in the Lean formalization of the paper, as `PieceMultiplierDensityWeakHolds` and `IsCellFormBound`. The audit has its own proof of the bound for one cell (`Common/CellForm`). It does not treat Proposition B.1.
- *From the statements 1 to 7 to a solution of the Navier–Stokes equations.* This is Theorem 7.1 of the paper, and `extended_certificate_orbit` in its Lean formalization.

The README describes how the two sides were compared, and the limits of that comparison ([From the program to the theorem](README.md#from-the-program-to-the-theorem)).

## Library functions of the graphics card

The statements above use error bounds for two kinds of library calls that the manufacturer does not guarantee. For the computation with the data of the certificate these bounds were tested, and the stored results were reproduced bit for bit.

- **Mathematical functions, and complex products and quotients formed entry by entry.** Nine stages were computed again, and all 222 work units passed. Among them are all stages in which a value of a mathematical function of the card enters a bound. In two further stages, complex products with a factor 0, 1/2, 1, 2 or i enter bounds; they are exact by the source of PyTorch and were not tested. Of the 23,130,175,184,996 values at lines that enter a bound, every finite one is within the error that the proofs allow. 1,479,624 values that are not finite were accepted without a comparison; the program does not use them.
- **Matrix products.** In the three stages concerned, all 108 work units passed, with 12,179,959,356,690 numbers checked.

[CUDA.md](CUDA.md) describes both tests and their limits.

## Conditions read from the data

A few limits are needed by the proofs and are not tested by the program: for example, that no corner of a cell lies on the rounded radius of the support, that the weight table is stored in double precision, and that certain tables and meshes have bounded sizes. They were read from the data of the certificate and hold there, except where [LIMITS.md](LIMITS.md), section 3, says otherwise for a row. That section lists all of them. A computation with other data must test them.

## How many functions have a Lean proof

The first table is computed from the lists `functions.json` and `shared.json`. A *contract* function rounds, or returns a bound; an *exact* function does not round. A function was chosen for Lean if a bound rests on it, either as a whole or for one step. The reason for each choice is in `functions.json`.

<!-- counts:begin -->

| kind | whole function chosen for Lean | one step chosen | no Lean planned | all |
|---|---|---|---|---|
| contract | 258 | 115 | 178 | 551 |
| short contract | 0 | 0 | 8 | 8 |
| exact | 17 | 2 | 807 | 826 |

| page with shared theorems | theorems |
|---|---|
| `Common/CellForm` | 13 |
| `Common/ExteriorForm` | 6 |
| `Common/Lengths` | 8 |

<!-- counts:end -->

The command:

```bash
python3 - <<'EOF'
import json
F = json.load(open("functions.json"))["functions"]
S = json.load(open("shared.json"))["theorems"]
for k in ("contract", "short contract", "exact"):
    r = [f.get("lean", "no") for f in F if f["class"] == k]
    print(k, r.count("yes"), r.count("part"), r.count("no"), len(r))
for p in sorted({t["page"] for t in S}):
    print(p, sum(t["page"] == p for t in S))
EOF
```

A *short contract* states one property of a function that otherwise gives only a proposal, or is glue. Not in the table are glue, functions whose result is only a proposal, parts of other functions, functions that are never called, and the eight basic rounded operations of the card, which are standing assumptions.

The state of the proofs, from `FUNCTIONS.md`:

| | whole statement in Lean | one step in Lean, the rest on the page | all |
|---|---|---|---|
| functions chosen for Lean | 274 | 120 | 394 |
| shared theorems | 27 | – | 27 |

The first two columns count entries with a Lean theorem and a second reading. Some of these theorems still leave a point outside Lean, or use another function through a placeholder ("any result that its contract allows"); `FUNCTIONS.md` marks them, and each page says under *In Lean* what a theorem leaves out. The two numbers should not be added: in the second column Lean has checked only the step that [LEAN_SCOPE.md](LEAN_SCOPE.md) names. The total can differ by a few from the sum in the table above, because a basic operation or a further function with a theorem is counted too. Three functions chosen as a whole have a theorem for one step only and are counted in the second column (the script `check` names them).
