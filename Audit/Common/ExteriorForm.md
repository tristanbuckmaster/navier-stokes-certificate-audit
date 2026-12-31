# The energy form outside the square of the cells

This page belongs to no file of the program. `CellForm.md` treats one cell. This page treats the region outside the square [0, H₀]² that the cells fill. There are no matrices there, only tests at points (`exterior/labels.py`, `weights/tail.py`). The page shows that the whole energy form is the sum of the forms J_K of the cells and one integral over the outside (a), that this integral is at least a sum over single labels (b), and that each term of this sum is ≥ 0 (c). Everything is exact arithmetic.

**State.** No step failed. The theorem is relative to the hypotheses of section 3. The proof is by hand. It was read a second and a third time, and the last corrections a fourth time (29 December 2026). It is also proved in Lean: the theorem of section 2 is `Common.ExteriorForm.outside_nonneg`, and each step has a theorem, named at its place. A Lean theorem is relative to its hypotheses: that the program meets them is not proved in Lean. Not from the program: (E2), which no line of the program tests (a property of the class); the representative of the field that step 5 uses is proved by hand under step 5, not in Lean; the rounding behind (E6) and (E7), which was not proved again for this page.
- *Second reader.* He did steps 1 to 5 again by hand, with every entry of the table in step 4, and found no mistake. He opened the lines of the program and the pages named in section 3; they say what is claimed here. He did not repeat the proofs on those pages. Before him another reader had done steps 4 and 5 again, with the same result.
- *After this reading* the second reader changed the notation, the references, (E2) (the pressure is in H¹ on each cell), the reason for the convergence on a cell in step 1, and section 6.
- *Third reader.* He did steps 1 to 5 again by hand, with the places just named, and compared section 3 line by line with `exterior/labels.py`, `exterior/stage.py`, `weights/tail.py`, `assembly/label_cover.py` and `final.py`. He looked for a failure on the sides of the square, on the axis, for n = 0 and for labels that are not resolved, and found none. One hypothesis was missing: in (a), the convergence on the cells (now in section 2). He also added the image of a label under the symmetry in (E2), the common number "top" in (E6), w₀ and c_μ in (E9), and the constant ¼ under Open.
- *Reader of the last corrections.* One more reader checked every place that had been changed after an earlier version, these additions among them: he did the arguments again, opened the lines and pages named there, and read the page once in one piece. He found no mistake in the mathematics and no wrong supplier. He made two phrases more exact, and **these have been read only by him**: the bounds in (E3) and (E5) are for Ω only (section 2; the formulas in (E3) hold on all of 𝔻); the mean over the second angle in (E2).
- *Numbers.* The identities for F in step 4 and the entries of the first three rows of the table were checked with a computer algebra program. The third reader repeated the finite elements named below with a program of his own. The numerical test of `CellForm.md` does not touch this page.

**The inequality ∫|∇f|² ≥ 2∫|f|²/R² for n = 0 is true here, but not in general.** It needs two things, and both hold:
- *v_z = 0 on the plane z = 0.* Without this, f = R^(−1/2), cut off slowly far out, gives a quotient near 1/4 instead of 2.
- *The cells fill a square.* For the outside of the flat rectangle [0, 1] × [0, 0.2] a small calculation found a function with f = 0 on z = 0 and a quotient below 1.53 (1.50 in the repetition). For the square the smallest quotients come down to 9/4 when the region is cut off farther out (2.251 at R = e¹⁵⁰H₀, both for (i) and for (ii) of step 4), so 2 has some room. (Finite elements; a calculation, not a proof.)

## 1. The region and the form

The notation is that of `CellForm.md`, sections 1 and 2: labels ι = (n, l), k = nm, the fields v, s, ω of a label, S, G, 𝓛_G, ŝ, κ°, λ°, g₀°, g₁°. r is the distance to the axis, z the height, R = √(r²+z²), ŝ = L₀/(R+L₀). 𝔻 = {r > 0, z > 0}. Ω is the part of 𝔻 with r > H₀ or z > H₀. As there, "top" is the last block (L on the pages `exterior/labels.md` and `weights/tail.md`). Two warnings: H₀ is the side of the square here, not the number H₀(n) of the long part; and 𝔻 has nothing to do with the set D of shifts in `CellForm.md`. ∫_A f means ∫∫_A f·r dr dz. λ°, g₀°, g₁° are the exact values at the point: the largest eigenvalue of S over all angles, |G_(0,0)|, and the maximum of |G−G_(0,0)| over all angles. They are measurable functions of (r, z). κ° = √(7/2).

For a part A of 𝔻 let

𝓠_A(U) = Σ_ι ∫_A [h°|∇s|² + e°|∇ω|² + a_ω°|ω|² + a_s°|s|² + a_v°|v|²]_ι + ∫_A mean Re(−ω̄·Sω + s̄·𝓛_Gv).

The sum runs over **all** labels, the mean over both angles. For A = K these are the first two terms of J_K (`CellForm.md`, section 2; the second one is 𝒫_tr(U, U), by Parseval). The whole form is

𝓕 = 𝓠_𝔻(U) + Σ_K Σ_{ι resolved on K} τ_ι f_ι\*Γ_ι⁻¹f_ι + Re Σ_ι ∫_𝔻 s̄_ι·Σ_c(κ_c g_{c,ι} + 2ζ_cΞ_{c,ι}).

## 2. The theorem

Assume (E1) to (E9). For (a) assume also (H2) and (H4) of `CellForm.md` on each cell, and that b_c and g_c are square-integrable: then the sums on the cell converge (step 1(g) there). The warning at (H5) there plays no part here. (The bounds in (E3) and (E5) are for Ω only.) Let ℓ = c_ex/ŝ, a function of the position. Then:

**(a)** 𝓕 = Σ_K J_K + 𝓠_Ω(U).

**(b)** 𝓠_Ω(U) ≥ Σ_ι o_ι^Ω, the sum over all labels, with

o_ι^Ω = ∫_Ω [ h°|∇s|² + e°|∇ω|² + (a_ω°−λ°)|ω|² + (a_s°−½κ°g₁°ℓ)|s|² + 𝒱|v|² − κ°g₀°|s||v| ]_ι, 𝒱 = a_v° − ½κ°g₁°/ℓ.

This is o_ι of `CellForm.md`, section 5, with Ω in place of K and with all charges 0.

**(c)** o_ι^Ω ≥ 0 for every label. For n ≠ 0 or |l| > top the integrand is ≥ 0 at almost every point. For n = 0 and |l| ≤ top only the integral is.

So 𝓕 ≥ Σ_K J_K, and the theorem of `CellForm.md`, section 5, bounds each J_K from below by the formulas 𝓔_l of the blocks, the o_ι of the off labels and −(B_K+¼Z_K)|κ|².

- **[Lean]** `Common.ExteriorForm.outside_nonneg` (`Audit/Common/ExteriorForm/ProofOutsideNonneg.lean`) is (a), (b), (c) and Σ_K J_K ≤ 𝓕, with the existence of the sums and integrals of 𝓠, of the holds and of the o_ι^Ω; the rows are the same on both sides, and their integrals are not looked at. Its hypotheses are (E1), a field that is square-integrable as in `Fld.Good`, real, and regular on lines as in `Lines`, ∇p square-integrable on each cell, (E3), (E4) (with it, that on each cell Ξ_c is square-integrable and has only labels that are resolved there), (E5), b_c and g_c square-integrable on each cell, and (E8). In place of (H2) and (H4) it asks for what (a) needs of them: the weights and the true profile are bounded on each cell (in (E3) and (E5)). The statements stand in `Audit/Common/ExteriorForm/Statements.lean`, the hypotheses in `Audit/Common/ExteriorForm/Setting.lean`; J_K is the definition of `Audit/Common/CellForm/`.

## 3. The hypotheses and who supplies them

**(E1) Square.** The closed cells cover [0, H₀]², H₀ > 0. Two cells meet at most in a set of area 0. The tests outside use the same H₀.
- *test* `assembly/skeleton.py:149-164` (`check_triples`, `check_cover`), run through `assembly/index_checks.py:1678-1680`; the boxes are those of the cells: *test* `assembly/index_checks.py:236-241`. Same square: *test* `exterior/labels.py:130-131`, `weights/tail.py:270-271`. H₀ = 40960: *later test* `checks/side_conditions.py:672-674`.

**(E2) Field.** U is real with divergence 0. U, ∇U, ∇²U are square-integrable on ℝ³, in the mean over the second angle (`CellForm.md`, section 1). The pressure p is in H¹ on each cell; it occurs only in the rows. So on each cell U and p are as `CellForm.md`, section 5, "Field", asks. For n = 0 and every l: v_z = 0 on z = 0 (this follows from the symmetry of the class, next item).
- *Property of the problem*, not of the program: the fields are symmetric under (θ, z) → (−θ, −z). This takes the label (n, l) to (−n, l−n), with the same frequency Ω₁(2l−n). So each label (0, l) goes to itself, and its v_z is odd in z; hence it is 0 on the plane (*[Lean]* `ZeroOnPlane.of_odd` and `Lines.of_flip`, `Audit/Common/ExteriorForm/Flip.lean`; the representative that they are applied to is given in step 5). (For the harmonics of W the program tests this symmetry of the labels: `weights/tail.py:91`.) The cells use the same property: they drop this datum at `cells/mesh.py:155-157, 175-176` with `cells/skeleton_maps.py:73, 84` (page `count/conformity_maps.md`, `zero_on_plane`).

**(E3) Weights.** h°, e°, a_ω°, a_s°, a_v° = (ŝ²/L₀²)B° are the functions of `weights/tail.md`. On all of 𝔻 they are given by one formula, which depends on the label only through the classes of l and l−n. The square does not occur in it. A class depends only on the absolute value of the integer (`weights/tail.md`, "Labels"). So the five functions are equal for a label and its negative. On Ω the first four and R²a_v° are bounded.
- *caller:* `weights/tail.md`, `tail_enclosures` (Computes; conclusions 6 and 7) and `coefficient_bounds`, 1 to 5. Bounded: there are finitely many classes and mesh cells. Below, the held numbers are finite (*test* `weights/tail.py:224, 234`). Above, the only terms with plus are constants and splines. R²ŝ²/L₀² = (R/(R+L₀))² ≤ 1.

**(E4) Rows and holds.** The rows are integrals over cells. g_c = 0 and Ξ_c = 0 on Ω.
- g_c is the gradient of the force b_c, and b_c = 0 for R ≥ r_b: *caller* `data/format.md`, `combine`, 5. r_b ≤ H₀: *test* `final.py:251`, with H₀ from `count/count.py:146-149, 236`. Ξ_c consists of the stored polynomials of the cells, taken as they are ((H5) of `CellForm.md`), so it is 0 elsewhere.

**(E5) Profile.** S is real and symmetric, G = ∇O is real with trace 0. S, R·g₀°, R·g₁°, g₁°ℓ and R²g₁°/ℓ are bounded on Ω.
- W is the second model of `models/stage.md`, O its curl. Bounds for all angles: *caller* `bounds/second_model_suprema.md`, table (I): |∇O| ≤ ŝ³P/(L₀²t) with t = R/(R+L₀) = Rŝ/L₀. S has trace 0, so |S| ≤ 2λ°. Finite: *test* `weights/tail.py:92-94`; no mesh cell with t_lo = 0 meets Ω: *test* `exterior/labels.py:140`.

**(E6) Tests at points.** Let n ≠ 0 or |l| > top. Put p₁ = (k′−1)₊/r, p₂ = (k′−2)₊/r with k′ = |k| = m|n|, and
𝒜 = a_s° − ½κ°g₁°ℓ + 2min(a_ω°−λ°+e°p₁², 0) + h°p₂².
At almost every point of Ω: h° ≥ 0, e° ≥ 0, and there is σ ≥ 0 with 𝒜 ≥ σ, 𝒱+σp₁² ≥ 0, 4(𝒜−σ)(𝒱+σp₁²) ≥ (κ°g₀°)². The number c_ex in ℓ is the same for all labels.
- |l| ≤ top, n ≠ 0: *caller* `exterior/labels.md`, `exterior_labels`, 2 (condition (P) with charges 0; `exterior/labels.py:258-281`).
- |l| > top, all n: *caller* `weights/tail.md`, `tail_tests`, 3. There the second and third inequality are multiplied by L₀²/ŝ²; r = L₀tQ/ŝ gives (L₀²/ŝ²)p₁² = (k′−1)₊²/(tQ)². h° ≥ 0: *data check* `checks/clauses.py:873`.
- *The same "top" in both:* `exterior/labels.py:143, 262` goes up to the first level of the weights, `weights/tail.py:372-373, 457` begins above it. There is only one level (*test* `weights/functions.py:73`), and it is the last block (*test* `final.py:216`).
- Both reports passed: *test* `weights/stage.py:43`, `exterior/stage.py:42`, `assembly/index_checks.py:1593`. One c_ex: *test* `final.py:237`; both files read the same number (`exterior/labels.py:141`, `weights/tail.py:314`).

**(E7) Numbers for n = 0, |l| ≤ top.** There are a, b₀, c₀ ≥ 0 with a ≥ b₀/2 + c₀/√2, and at almost every point of Ω: h° ≥ 0, e° ≥ 0, a_s° − ½κ°g₁°ℓ + 2min(a_ω°−λ°, 0) ≥ a, R²𝒱 ≥ −b₀, Rκ°g₀° ≤ c₀.
- *caller* `exterior/labels.md`, `exterior_labels`, 2; the test is `exterior/labels.py:250-255`.

**(E8) No label is forgotten.** For each label, it or its negative lies in a row for the outside: a row of (E6), or the row n = 0, |l| ≤ top of (E7).
- *test* `assembly/index_checks.py:1603-1605`; *caller* `assembly/label_cover.md`, `uncovered`, 2 and 3. The constant 2 is accepted only for n = 0 and a square: `assembly/label_cover.py:48-49, 144-161`.

**(E9) Constants.** The tests hold for the true frequency and for the constant c of 𝓕.
- Frequency: *test* `count/count.py:201`, `final.py:528-530`. c ≤ c_low ≤ c_form ≤ the c of the tests: *test* `final.py:223-233`. A smaller c only makes h° and a_s° larger, and (E6), (E7) stay true. w₀ and c_μ are the same numbers in the count and in the tests: *test* `final.py:217-219, 234-236`; the tests used their doubles, and this is paid: `exterior/labels.md`, `exterior_labels`, 4, and `weights/tail.md`, `tail_tests`, 5.

## 4. The proof

### Step 1. Splitting (a)
By (E1) 𝔻 is the union of the cells and Ω, up to a set of area 0. All terms of 𝓠 are integrals of functions: by (E2) U has second derivatives in L², so ∇s and ∇ω have no part that sits on the side of the square. The integrals and the sum over ι converge absolutely: by (E3), (E5) and Parseval the integrand on Ω is at most a constant times |∇s|² + |∇ω|² + |s|² + |v|²/R² (|ω|² ≤ 2|s|²), and R ≥ H₀ there. On a cell the sums converge by step 1(g) of `CellForm.md`. So 𝓠_𝔻 = Σ_K𝓠_K + 𝓠_Ω. By (E4) the rows and the holds belong to the cells alone. With 𝓠_K they form J_K. ∎

- **[Lean]** `Common.ExteriorForm.sum_of_cells` (`Audit/Common/ExteriorForm/ProofSumOfCells.lean`) is (a). Its proof does not use (b): on each cell and on Ω the sums and integrals exist directly, because S and G are bounded there.

### Step 2. Single labels (b)
This is step 4 of `CellForm.md` with 𝓡 = U: no label is resolved on Ω, so there is no X, no row, no model and no error. That is why all charges are 0. Fix a point of Ω. For all angles −ω·Sω ≥ −λ°|ω|². Split G = G_(0,0) + G′. By step 1(b) of that page |s̄·𝓛_{G′}v| ≤ κ°g₁°|s||v| ≤ ½κ°g₁°(ℓ|s|²+|v|²/ℓ). The mean G_(0,0) joins no two labels and gives at least −κ°g₀°Σ_ι|s_ι||v_ι|. Parseval over the angles turns the other means into sums over ι. Now integrate over Ω. ∎

Here ℓ may be any positive function of the position, but it must be the same for all labels, because it splits products of two labels. In a cell it is ℓ_K, on Ω it is c_ex/ŝ.

- **[Lean]** `Common.ExteriorForm.single_labels` (`Audit/Common/ExteriorForm/ProofSingleLabels.lean`) is (b), under H₀ > 0, a field as in `Fld.Good`, (E3) and (E5).

### Step 3. n ≠ 0 or |l| > top
By steps 1(c), 1(d) and 9 of `CellForm.md`: |∇ω| ≥ p₁|ω|, |∇s| ≥ p₂|s|, |ω|² ≤ 2|s|², p₁|v| ≤ |s|. For n = 0 we have p₁ = p₂ = 0, and nothing is to show. So by (E6) the integrand of o_ι^Ω is at least

𝒜|s|² + 𝒱|v|² − κ°g₀°|s||v| ≥ (𝒜−σ)|s|² + (𝒱+σp₁²)|v|² − κ°g₀°|s||v| ≥ 0.

If the test was made for −ι: v_{−ι} is the conjugate of v_ι and the classes are the same, so both integrals are equal.

- **[Lean]** `Common.ExteriorForm.tested_labels` (`Audit/Common/ExteriorForm/ProofTestedLabels.lean`): for a label with the test of (E6) for it or for its negative, the integrand of o_ι^Ω is ≥ 0 at almost every point. It passes from −ι to ι by the equal weights of (E3).

### Step 4. The inequality with the constant 2
**Lemma.** Let H > 0, Ω = {r, z > 0 : r > H or z > H}, and f a complex function on Ω with |∂_rf|, |∂_zf|, f/R square-integrable (for ∫_Ω). Here f is taken absolutely continuous on almost every line parallel to an axis (in (i), on the lines r > H down to z = 0).
(i) If f = 0 on z = 0, then ∫_Ω(|∂_rf|²+|∂_zf|²) ≥ 2∫_Ω|f|²/R².
(ii) If f/r is square-integrable, then ∫_Ω(|∂_rf|²+|∂_zf|²+|f|²/r²) ≥ 2∫_Ω|f|²/R².

*Proof.* Let F = (F_r, F_z) be a real vector field and div F = (1/r)∂_r(rF_r)+∂_zF_z. From |∇f−fF|² ≥ 0 we get |∇f|² ≥ div(|f|²F) − |f|²(div F+|F|²). Take

(i) F = (−2r/R², 1/z−2z/R²), (ii) F = (1/r−2r/R², −2z/R²).

(These are the gradients of log(z/R²) and log(r/R²).) Then div F+|F|² = −2/R² in (i) and 1/r²−2/R² in (ii). So in both cases the left side minus the right side is at least ∫ div(|f|²F). Integrate over the part of Ω with R < ρ, and z > ε in (i), r > ε in (ii). The boundary gives |f|²F·ν, ν the normal that points out of the region:

| part of the boundary | F·ν in (i) | F·ν in (ii) |
|---|---|---|
| z = H, r < H | (H²−r²)/(HR²) ≥ 0 | 2H/R² ≥ 0 |
| r = H, z < H | 2H/R² ≥ 0 | (H²−z²)/(HR²) ≥ 0 |
| R = ρ | −1/ρ | −1/ρ |
| z = ε, r > H; in (ii) z = 0 | ≥ −1/ε | 0 |
| r = ε, z > H; in (i) the axis | ≥ 0 | ≥ −1/ε |

- *First two rows.* Here the square is used. Nothing is asked of f on these sides.
- *R = ρ.* Let j(ρ) be the integral of |f|²r/ρ over this arc. ∫j(ρ)dρ/ρ over large ρ is a part of ∫|f|²/R², so it is finite. Hence j(ρ) → 0 for a sequence ρ → ∞.
- *z = ε in (i).* f(r, 0) = 0 gives |f(r, ε)|² ≤ ε∫₀^ε|∂_zf|²dz. So the term is ≥ −∫_{z<ε}|∂_zf|² → 0.
- *r = ε in (ii).* The term is ≥ −i(ε), with i(ε) = ∫|f(ε, z)|²dz over z > H. ∫i(ε)dε/ε near 0 is a part of ∫|f|²/r², so i(ε) → 0 for a sequence ε → 0. ∎

- **[Lean]** `Common.ExteriorForm.square_inequality` (`Audit/Common/ExteriorForm/Square.lean`) is the lemma, (i) and (ii). There f is, on almost every line, the integral of its two derivative functions between any two points of the part in Ω; in (i) down to z = 0. The work on one line is in `Audit/Common/ExteriorForm/Line.lean`.

### Step 5. n = 0, |l| ≤ top
For k = 0 we have N_0v = (−v₁, v₀, 0), so |s|² = Σ_j(|∂_rv_j|²+|∂_zv_j|²) + (|v₀|²+|v₁|²)/r². By (E2) the lemma applies on Ω with H = H₀: (i) to v₂ = v_z, (ii) to v₀ and v₁. It is applied to the continuous representative of the field, which is absolutely continuous on almost every line. (v₀/r, v₁/r are parts of s, and |v|/R ≤ |v|/H₀.) With X² = ∫_Ω|s|² and Y² = ∫_Ω|v|²/R² the sum is X² ≥ 2Y².

*The representative* (by hand; in Lean it is the hypothesis `Lines`). By (E2) the Fourier coefficient of U in the second angle that belongs to the label is a field on ℝ³ with square-integrable derivatives up to order 2, so it has a continuous representative (H² embeds in C⁰ in three dimensions). Its component v_j of the label (0, l) in cylindrical coordinates is a mean over θ. So it is continuous for r > 0 on the whole half plane, also across z = 0, and it lies in H¹_loc of {r > 0} with the weak derivatives s_{j0}, s_{j2}. A continuous function of H¹_loc is absolutely continuous on almost every line parallel to an axis, with these derivatives (*mathematics:* Evans and Gariepy, *Measure Theory and Fine Properties of Functions*, the theorem on Sobolev functions on lines). By (E2) v_z = 0 on z = 0 for n = 0, and by continuity this value is taken on every line r > H₀ down to z = 0. So `Lines` holds for every field of (E2).

By |ω|² ≤ 2|s|² and (E7) the integrand of o_ι^Ω is at least a|s|² − b₀|v|²/R² − c₀|s||v|/R. So o_ι^Ω ≥ aX² − b₀Y² − c₀XY ≥ (a − b₀/2 − c₀/√2)X² ≥ 0. With step 3 and (E8) this is (c). ∎

- **[Lean]** `Common.ExteriorForm.zero_labels` (`Audit/Common/ExteriorForm/ProofZeroLabels.lean`): o_(0,l)^Ω ≥ 0 under (E3), (E5) and (E7). It takes as a hypothesis (`Lines`) that each component v_j of a label with n = 0 agrees almost everywhere on Ω with a function that is regular on almost every line, and that for v_z this function vanishes on z = 0. That every field of (E2) has such a representative is proved by hand under step 5. The part on z = 0 is in Lean: `Lines.of_flip` (`Audit/Common/ExteriorForm/Flip.lean`) takes a representative of v_z that is odd in z (the symmetry of the class) and whose increments from z = 0 along almost every line are the integral of s_(22), and derives that it is 0 on z = 0, so `Lines`.

## 5. Where something could be lost or counted twice

| place | why not |
|---|---|
| side of the square | area 0, and no term sits on it (step 1). The lemma asks nothing of U there. So the leaves need no condition from outside, and the outside needs none from them |
| a mesh cell of the weights that the side cuts | its test holds at each of its points: at those in K with ℓ_K and the charges of K, at those in Ω with c_ex/ŝ and without charges. The integrals run over K and over Ω, not over mesh cells |
| a label that is resolved on a cell beside Ω | the split U = X + Y + U^⊥ is made in each cell alone. On Ω this label is treated like every other one |
| a label in no matrix at all | it has its o_ι on every cell and its o_ι^Ω outside |
| a label in two rows | only "o_ι^Ω ≥ 0" is used, and o_ι^Ω stands once in (b) |
| ι and −ι | both stand in the sums; the tests need only one of them (step 3) |
| what the patches at z = 0 may use up | it is taken from rectangles inside cells only (`plane/admissible_charge.md`, Notation, "Rectangle") |

## 6. What is not covered

- That the form of the main theorem is 𝓕, with these five functions; that the half space z < 0 gives the same amount; the pressure on the sides of the cells. This is as in `CellForm.md`, section 10.
- That o_ι ≥ 0 for the off labels **on a cell**, and the credits at the plane z = 0: `CellForm.md`, section 10, names the pages.
- Rounding: it is paid on the pages named in section 3. (E6) and (E7) are their conclusions, for exact functions.

## Open

- The hypotheses (E1) to (E8) are assumptions of the Lean theorems. No theorem in Lean yet puts the conclusion of a function into the form of a hypothesis here. The functions named in section 3, by `FUNCTIONS.md` on 30 December 2026:

| hypothesis | page | function has a theorem in Lean | no theorem in Lean |
|---|---|---|---|
| (E1) | `assembly/index_checks.md`, `assembly/skeleton.md` | none of those used | `check_cover`, `check_triples`, the checks of the index |
| (E3) | `weights/tail.md` | `coefficient_bounds`, `tail_enclosures` | none of those used |
| (E4) | `data/format.md` | none of those used | `combine` |
| (E5) | `models/stage.md`, `bounds/second_model_suprema.md` | most functions of the second page | `_sub_cell_suprema`, `power_bound` |
| (E6) | `exterior/labels.md`, `weights/tail.md` | none of those used | `exterior_labels`, `tail_tests` |
| (E7) | `exterior/labels.md` | none of those used | `exterior_labels` |
| (E8) | `assembly/label_cover.md`, `assembly/index_checks.md` | none of those used | `uncovered`, the checks of the index |

  (E2) is a property of the problem; (E9) has nothing to state in Lean.
- In Lean (E2) has three parts: the field is square-integrable with the relations of ∂_θ, it is real, and `Lines` of step 5. That every field of (E2) has such a representative is proved by hand under step 5.
- `Audit/Common/ExteriorForm/Check.lean` shows that the hypotheses of the Lean theorem of section 2 can hold together on an example that is not zero. Its field has only the label (0, 0) and is not divergence-free, and its profile does not depend on the angles.
- (E2) is a property of the class of fields in the main theorem; v_z = 0 on z = 0 follows from the symmetry of the class (`Flip.lean`) and is not a further assumption. No line of the program can test (E2). Without v_z = 0 on z = 0 the constant is ¼ in place of 2. (Step 4 with F = −½∇log R gives ¼ for every f: div F+|F|² = −1/(4R²), and F·ν ≥ 0 on both sides of the square and 0 on z = 0. The function R^(−1/2) above shows that ¼ cannot be raised.) Then the test for n = 0 would have to be a ≥ 4b₀ + 2c₀, and the program does not test that.
- (E6) and (E7) are conclusions of `exterior/labels.md` and `weights/tail.md`. Their statements are used here; their proofs of the rounding were not checked for this page, neither by the writer nor by a reader. What the pages named in section 3 leave to reading or to hand is not repeated here.
