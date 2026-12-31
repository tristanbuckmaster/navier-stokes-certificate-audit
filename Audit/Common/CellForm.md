# The formula with ten terms lies below the exact form of a cell

This page belongs to no file of the program. The pages of `cells/` show that each stored leaf matrix lies below a formula 𝓔_l, a sum of ten amounts, for one cell K and one block l. This page defines 𝓔_l once (section 4) and shows that the 𝓔_l of all blocks together lie below the exact quadratic form of the cell (sections 5 and 7). Everything here is exact arithmetic. Section 9 says where the rounding of the other pages meets the theorem. `ExteriorForm.md` treats the region outside the cells, with the same notation.

**State.** No step of the proof failed. The theorem is relative: it needs the hypotheses of section 6. One of them, (H5), has a **[warning]**; one, (H12), is in part taken for granted (N27). What the pages that supply them leave to reading or to hand stands on those pages. The proof below is by hand. The theorem is also proved in Lean: the theorem of section 5 is `Common.CellForm.leaves_below_form`, and each of the steps 1 to 12 has a theorem, named at its place. A Lean theorem is relative to its hypotheses in the same way: that the program and its data meet (H1) to (H12) is not proved in Lean (see "Open").
- *Readers* (29 December 2026, on an earlier version of the page). One reader did steps 0 to 6 again by hand, another one steps 7 to 13. A third one compared sections 1 to 6, 8 and 9 with the program and the other pages; he did not check the proof. None of them found a false inequality or a wrong constant in the proof, or a false statement in the theorem.
- *What they found has been corrected:* a wrong letter in the definition of δ𝒫; a sign claimed for A_ω, A_s, A_v that is false in general and not needed; missing sentences in steps 1, 4, 10 and 13; missing or wrong suppliers in (H5), (H9), (H10); the credits in section 10. The larger places are step 1(g) with the last sentence of (H2), the parts U^d in step 10, and (H5).
- *Last reading* (29 December 2026). Another reader then read the corrected page in one piece, did steps 0 to 13 again by hand, and compared the corrected places with the lines and pages named there. No step failed. He changed five small places: one bound for all labels in (H2); which fields are real in step 10; why o_ι ≥ 0 for |l| > top (section 10); the number of port columns, and the words on the cell numbers in o_ι (both section 5). In sections 1 and 2 he added only what L and L₀ mean.
- *Reader of the last corrections* (29 December 2026). One more reader checked every place that had been changed after an earlier version, these five among them: he did the arguments again, opened the lines and pages named there, and read the page once in one piece. No step failed, and no supplier was wrong. One sentence was wrong but harmless: U^d is real (step 10). He changed four small places, and **these have been read only by him**: that sentence; the second angle (section 1 and "Field" in section 5); where the formulas of the five functions stand (H2); what the two tests of `exterior_labels` use (section 5).
- *Test by numbers.* A separate program, written from this page, tested the inequality of section 5 on small problems, some of them made sharp by a search. It found no violation beyond rounding. Each of (H2) to (H12), broken alone, was seen in at least one problem. It is a test, not a proof: few labels, low degrees, (H1) put in with equality instead of the matrices of the program, constant weight functions, the same K₀ in all blocks, nothing of section 8. The version tested is the one that the first three readers had; the formulas of sections 4 and 5 are still the same. The test program and its report are not part of this repository. `nsorbit` itself was not run.

**One point differs from what one would expect.** The five numbers in a row of the weight table are not one by one lower bounds of the five weights. For a_ω and a_s the test of the program bounds only the two together, see (H2). That is enough for the proof (step 0).

**The coupling that is left out.** Amount 2 has no term between the unknowns y of two modes, and no amount has one between the y of two blocks. Steps 4, 5 and 7 show that the three weights A_ω, A_s, A_v of amount 1 pay for all of them. The proof uses the factor 2 at q[y](Y, Y) in amount 1, because step 7 compares two blocks with their full T, although the part between their y is already paid. With the factor 1 step 7 is false (seen in the test by numbers). Whether the theorem itself needs the factor 2 is not known; it is on the safe side.

## 1. The cell, the fields and the labels

**Cell.** K = [r₁, r₂] × [z₁, z₂], 0 ≤ r₁ < r₂, in distance to the axis and height. ∫_K f means ∫∫ f·r dr dz. *Axis cell* means r₁ = 0. r̂ = r, but r̂ = 1 on an axis cell. Let (r_low, r_up) = (r₁, r₂), or (1, 1) on an axis cell; so r_low ≤ r̂ ≤ r_up. (f, g) = ∫∫ f̄·g·(r/r̂) dr dz and ‖f‖² = (f, f). Hence ∫_K f̄·g = (f, r̂g).

**Projections.** P is the orthogonal projection, for (·,·), on the polynomials of degree ≤ Q in r and ≤ Q in z; P′ is the same with Q−1. P_⊥ = 1−P, P′_⊥ = 1−P′. They act on each component, so they commute with constant matrices.

**Labels.** A label is a pair ι = (n, l) of integers, k = n·m with m = 19. A label is *resolved* if |n| ≤ J and |l| ≤ top; "top" is the last block, called L on the pages `weights/tail.md` and `exterior/labels.md`. (On this page L is one of the free numbers, see section 6.) R_l is the set of the resolved labels of block l. A label that is not resolved is a *band label* if |l| ≤ top and some resolved label plus a harmonic (below) gives it. All others are *off*.

**The unknown field.** U is a real vector field with divergence 0. Like the profile it depends on the position and on a second angle, the time within one period; "both angles" are θ and this one. Its part (Fourier coefficient) with label ι is v_ι(r, z), three complex components along r, θ, z. For one label put
- N_k w = ikw + Jw with Jw = (−w₁, w₀, 0) for a vector; N_k s = iks + Js + sJᵀ for a matrix;
- the gradient s: columns ∂_r v, N_kv/r, ∂_z v; and |∇s|² = |∂_r s|² + |∂_z s|² + |N_ks|²/r²; the same for vectors;
- the curl ω = Cs, C the constant 3×9 matrix with ω₀ = s₂₁−s₁₂, ω₁ = s₀₂−s₂₀, ω₂ = s₁₀−s₀₁.

So v = N_k⁻¹(r·s_{·1}) if N_k is invertible, where s_{·1} is the column of the direction θ. A star means the adjoint, a bar the conjugate. |·| is the Euclidean norm (nine components for s). For the matrix fields S, G below and their differences, |·| is the operator norm.

**The profile.** W is the velocity of the true profile, O its curl, S the symmetric part of its gradient, G = ∇O. Here "true" means the second model of `models/stage.md`. On K the program uses polynomials instead (*the model*); they have finitely many harmonics a = (a₁, a₂), with a also −a, and f_{−a} is the conjugate of f_a. Below, W_a, O_a, S_a, G_a are the parts of the **model** (0 if a is no harmonic), and δW, δO, δS, δG are true minus model. The numbers |a₂| ≠ 0 are the *shifts*. A label i *sees* a label s if i−s is a harmonic.

**The potential.** For a vector c and a matrix G let 𝓛_G c = [Gc]_× − ½[c]_×Gᵀ (called L_G on the page of `cells/cell_form.py`), where [p]_× is the matrix of c ↦ p×c. It is linear in G and in c. For families A, B of triples (ω, s, v), one for each label, put

𝒫(A, B) = Re Σ_{i,j} ∫_K [ −ω̄_i^A·S_{i−j}ω_j^B + ½ s̄_i^A·𝓛_{i−j}v_j^B + ½ v̄_i^A·𝓛_{i−j}ᵀs_j^B ], 𝓛_a = 𝓛_{G_a}.

It is bilinear over ℝ and symmetric, since S_a is symmetric and the parts for −a are the conjugates. With means over both angles, 𝒫(A, A) = ∫_K mean Re(−ω̄·Sω + s̄·𝓛_Gv). 𝒫_tr is the same with the true S and G; there the double sum is meant as the integral of the mean over both angles. δ𝒫 = 𝒫_tr − 𝒫 is the form with δS and δG.

## 2. The exact form of the cell

Given are U, the scalar p of the pressure, real numbers κ_c, ζ_c (c = 1, 2, …; amplitudes of the holds), and the columns b_c (forces), g_c, Ξ_c (matrix fields). For a resolved label ι let ψ_c be the test fields of `CellGeometry._tests` (polynomials of degree ≤ q ≤ Q−2, divergence 0) and Γ_ι their Gram matrix for ∫_K. The *rows* are the numbers

f_{ι,c} = ∫_K ψ̄_c·( −Δv_ι + ½v_ι + ½(r∂_r+z∂_z)v_ι + iω_ι^tr v_ι + ∇p_ι + (ω×W + O×v)_ι + Σκ_{c′}b_{c′,ι} ),

with the true W and O and the true frequency ω_ι^tr = Ω₁(2l−n). For τ_ι > 0 put

**J_K** = Σ_ι own_ι(U_ι) + 𝒫_tr(U, U) + Σ_{ι resolved} τ_ι f_ι\*Γ_ι⁻¹f_ι + Re Σ_ι ∫_K s̄_ι·Σ_c(κ_c g_{c,ι} + 2ζ_cΞ_{c,ι}),

own_ι = ∫_K [ h°|∇s|² + e°|∇ω|² + a_ω°|ω|² + a_s°|s|² + a_v°|v|² ].

h°, e°, a_ω°, a_s° and a_v° are the functions of the position that `weights/tail.md` defines for the classes of ι. There a_v° = (ŝ²/L₀²)B° with ŝ = L₀/(√(r²+z²)+L₀), L₀ > 0 a fixed length of the data; that page writes s for ŝ. The sum of all J_K and one integral over the outside is the whole form 𝓕 (`ExteriorForm.md`, (a)). What 𝓕 has to do with the main theorem is not a matter of this page (section 10).

## 3. The numbers

Here are the numbers that enter the formula. What is assumed about them stands in section 6.
- *Weights of a mode:* e, e_ω and T_ω, T_s, T_v (from the table); a_ω, a_s, a_v (after the charges). In the program the last three are `a_om`, `a_s`, `a_v`.
- *Tail budgets:* A_ω, A_s, A_v (of any sign), a_vK ≥ 0, β_s, β_v, λ_s, λ_v > 0, γ ≥ 0.
- *Charges on X* (defined below): x = (x_ω, x_s, x_v), and υ_ι, the sum called `ups`.
- *Between blocks:* y = (y₀, y₁, y₂) of a mode, and its part y^near over the near shifts. "Near" is a symmetric relation between blocks. Without the splitting all pairs count as near and y^near = y.
- *Shares:* α_{s,l} ≥ 0, the share of block l in the target s. Weights w_s(a), w_v(a) > 0 for each harmonic a; block l has its own table.
- *Band:* Λ_b > 0 for a band label (`Lam_s`), and 0 < θ_B < 1.
- *Rows:* τ_i > 0, the model frequency ω_i = a₀·m(2l−n) with the stored speed a₀, and for each pair of blocks g ≠ l and each row label i of l a Hermitian matrix M_{ig} > 0.
- *Free matrices:* K₀ for each resolved label; port matrices w_j and ρ_i (0 if there are none).

**Unknowns.** By `_construct_theta`, conclusion 3, each resolved label of (U, p) has numbers (ỹ, ξ, x) such that the exact matrices S̃, Ṽ of the geometry give Ps and P′v. (Among the x are moments of p on the sides of K; S̃ and Ṽ do not use them, the rows do.) Put y = ỹ + K₀(ξ, x) and T = (y, ξ, x). For any vector T of this kind let s(T), v(T), ω(T) = Cs(T) be the polynomials with the coefficients of (ỹ, ξ, x), ỹ = y − K₀(ξ, x). So for a label of U: Ps = s(T), Pω = ω(T), P′v = v(T). X_j is the triple of (0, ξ_j, x_j) and Y_j that of (y_j, 0, 0), so T_j gives X_j + Y_j. X_l, Y_l, T_l are the families over j ∈ R_l.

**Rows.** u_i are the multipliers of the row label i and φ_i = Σ_c u_{i,c}ψ_c. For a label s seen by i, with a = i−s: W_{is}u_i = r̂(conj(W_a)×φ_i) and O_{is}u_i = r̂(φ_i×conj(O_a)). R_{ij} is the matrix with u_i\*R_{ij}T_j = (W_{ij}u_i, ω(T_j)) + (O_{ij}u_i, v(T_j)). G_i is the matrix y0 + z₁yZ + iω_iyV of `_own_rows` in the unknowns T_i.

**Short forms.** For three numbers c = (c_ω, c_s, c_v): q[c](A, B) = Re Σ_j ∫_K (c_ω ω̄_A·ω_B + c_s s̄_A·s_B + c_v v̄_A·v_B), where the numbers may depend on the label j. 𝐄, 𝐄_ω, 𝐓 are the matrices of `_energies`, taken in the unknowns T.

## 4. The formula 𝓔_l

𝓔_l(y, z, u) is the sum of these ten amounts, z = (all ξ, all x, κ, ζ, η). i and j run through R_l unless another set is named. Lines without a file belong to `cells/cell_form.py`; (A), (B), (AB) are the parts of the form in which a line runs.

1. **Own terms.** Σ_j { T_j\*(e𝐄 + e_ω𝐄_ω − a_vK𝐓)T_j + q[a](X_j, X_j) + 2q[a](X_j, Y_j) − A_ω‖ω_{Y_j}‖² − A_s‖s_{Y_j}‖² − A_v‖v_{Y_j}‖² − q[x](X_j, X_j) − q[y](X_j, X_j) − 2q[y](X_j, Y_j) − 2q[y](Y_j, Y_j) + 2q[y^near](T_j, w_jη) − q[y^near](w_jη, w_jη) }.
   *Lines 548-561, 574-578 (B); 585-593, 643-647 (AB); the matrices: 409-450.*
2. **Own modes with each other.** 𝒫(X_l, X_l) + 2𝒫(X_l, Y_l). *596-640 (A, AB).*
3. **Own modes with the ports of near blocks.** Σ_{h≠l, near} [ 2𝒫(T_l, w_hη) − 𝒫(w_lη, w_hη) ]. *566-573 with 649-690 (B); 605-616 (AB).*
4. **Minus the tails of the potentials.** Put A_a(X) = r̂(−C\*S_aω_X + ½𝓛_av_X) and D_a(X) = r̂𝓛_aᵀs_X. The amount is
   −Σ_jΣ_a [ c₁‖P_⊥A_a(X_j)‖² + c₂‖P′_⊥D_a(X_j)‖² + c₃‖P_⊥(rD_a(X_j))‖² ] − Σ_j [ (20𝐀_j/β_s)c(Q+1)‖s_{X_j}^{top}‖² + (20a_v²/β_v)c(Q)‖v_{X_j}^{top}‖² ].
   The factors depend on the target t = j+a:

   | t | c₁ | c₂ | c₃ |
   |---|---|---|---|
   | resolved | 1/(β_s(t)·w_s(a)) | 1/(4β_v(t)·w_v(a)) | 0 |
   | band label | 5/(4r_lowθ_BΛ_t·w_s(a)) | 0 | 5/(4r_lowθ_BΛ_t(abs(k_t)−1)²·w_v(a)) |
   | off | 0 | 0 | 0 |

   𝐀 = max(a_s², (a_s+2a_ω)²); c(i) = ((r₂−r₁)²/4)·i²/(4i²−1), but 0 on an axis cell; s^{top} is the part of s of degree exactly Q in r, v^{top} the part of v of degree exactly Q−1 in r. *839-851 (A, AB), factors 770-787; second sum 457-490, called at 562 (B) and 853 (AB).*
5. **Own rows.** Σ_i [ 2Re u_i\*G_iT_i − (1/τ_i+υ_i)u_i\*Γ_iu_i − Σ_{g≠l} u_i\*M_{ig}u_i ], g over the blocks with a resolved label seen by i. *1127 (A, B, AB); 1129-1133 (B, AB).*
6. **Own rows with own modes, and the tails of the rows.** Σ_{i,j} 2Re u_i\*R_{ij}T_j − Σ_{s resolved, seen from R_l} [ (2/(λ_s(s)α_{s,l}))‖P_⊥Σ_iW_{is}u_i‖² + (1/(λ_v(s)α_{s,l}))‖P′_⊥Σ_iO_{is}u_i‖² ]. *1022-1034 (A, AB).*
7. **Own rows with the ports of near blocks.** Σ_iΣ_g 2Re u_i\*( Σ_{j∈R_g}R_{ij}w_jη + M_{ig}ρ_iη ), g over the blocks of amount 5 that are near l. *1158-1166 (AB); 1199-1201, 1215-1218 (B).*
8. **Rows of other blocks with own modes.** −Σ_{g≠l}Σ_{i∈R_g sees R_l} z_i\*M_{il}⁻¹z_i with z_i = Σ_{j∈R_l}R_{ij}T_j − [ Σ_{j∈R_l}R_{ij}w_jη + M_{il}ρ_iη ]; the bracket stands there only if g and l are near. *1167-1180 (AB); 1203-1214 with `cells/band_closing.py:433-530` (B).*
9. **Minus the squares of the band.** −Σ_{b band label} [ (1/(r_lowΛ_bα_{b,l}))‖P(Π_b+𝑹_b)‖² + (1/(r_lowΛ_bα_{b,l}(1−θ_B)))‖P_⊥𝑹_b‖² ]. Here 𝒥z is the matrix whose column of the direction θ is (N_k⁻¹)\*z and whose other columns are 0, k = k_b, and with a = b−j
   Π_b = Σ_j [A_a(X_j) + ½r𝒥D_a(X_j)], 𝑹_b = Σ_i [C\*W_{ib}u_i + r𝒥O_{ib}u_i].
   Labels b that no label of R_l reaches give 0. *`cells/band_closing.py:73-197` (A, AB).*
10. **Holds.** Σ_j [ 2Re∫_K s̄(T_j)·Z_j − (1/γ_j)‖P_⊥(r̂Z_j)‖² + 2Re Σ_cκ_c∫_K φ̄_j·b_{j,c} ], Z_j = Σ_c(½κ_cX_{c,j}+ζ_cΞ_{c,j}), with the stored polynomials X_c, Ξ_c, b_c; terms without data are absent. *1084-1103 (B, AB).*

These are the ten amounts of the table in `cells/cell_form.md`, section `_CellFormPart4.assemble`, written out. "‖·‖" is a sum over coefficients, because the bases are orthonormal for the weight r/r̂.

## 5. The theorem

**Hypotheses:** (H1) to (H12) of section 6.

**Field.** U is real, divergence-free, with square-integrable derivatives up to order 2 on the solid of K (in the mean over the second angle; step 1(g) needs this), v₀ = v₁ = 0 on the axis for k = 0, and p ∈ H¹. κ, ζ, η are real vectors. (A port that is not real gives two entries of η, its real and its imaginary part. These are the columns of block 0. A leaf with l ≥ 1 has instead at most two complex columns for it, one for the amplitude and one for its conjugate; a column that no field of the leaf uses is left out: `cells/columns.md`, `column_data` 2, `port_matrices` 1 and 3. That leaf is 𝓔_l after this linear change of η.) K₀, w_j, ρ_i are any matrices, and M_{ig} > 0 are any Hermitian matrices, but one and the same matrix wherever the name occurs, in all blocks.

**Statement.**

J_K ≥ Σ_{|l| ≤ top} sup_{u_l} 𝓔_l(y_l, z_l, u_l) + Σ_{ι off} o_ι(U_ι) − (B_K + ¼Z_K)·|κ|²,

where (y_l, z_l) are the unknowns of the labels of R_l in (U, p) together with κ, ζ, η, and
- B_K = υ_be_b, Z_K = e_X/γ_o + x_D/γ_D (a term is absent if its bound e_b, e_X, x_D is 0);
- o_ι = ∫_K [ h°|∇s|² + e°|∇ω|² + (a_ω°−λ°−ch₀)|ω|² + (a_s°−½κ°g₁°ℓ−ch₁−γ_D[|l|≤l_b])|s|² + (a_v°−½κ°g₁°/ℓ−ch₂)|v|² − κ°g₀°|s||v| ];
- κ° = √(7/2), and λ°, g₀°, g₁° are measurable and bounded functions of the position (r, z) on K that bound the true field at this point for all angles: x·Sx ≤ λ°|x|², |G_(0,0)| ≤ g₀°, |G−G_(0,0)| ≤ g₁°. The cell numbers λ, g₀, g₁ of (H3) are such bounds too, and κ₇ ≥ κ°. So they may stand in their place; larger numbers only make o_ι smaller. The numbers S_d, G_d, W_d, O_d, κ_d in ch₀, ch₁, ch₂ are those of the cell;
- with sums over the shifts d > 0 with |l|−d ≤ top if |l| > top, and without these sums if |l| ≤ top:
  - ch₀ = Σ_d(S_d/β₀+2ΥW_d²) + e_S + 2υe_W² + H₀(n) + H₂(n),
  - ch₁ = Σ_dκ_dG_dℓ/(2β₀) + (g+H₁(n))L,
  - ch₂ = Σ_d(κ_dG_d/(2β₀ℓ)+2ΥO_d²) + (g+H₁(n))/ℓ + 2υe_O² + H₃(n).

Nothing is charged for ζ. The o_ι are what the condition (P) of `exterior/labels.md` and the tests of `weights/tail.md` treat. Both tests of `exterior_labels` give (P) for the values at the point and √(7/2). The first one uses numbers of the cell, the second one may use smaller numbers that hold on one mesh cell of the weights. Both are covered.

**Consequence for the leaves.** Taking the infimum over the inner unknowns gives, for each block, inf_y sup_u 𝓔_l ≥ sup_u inf_y 𝓔_l. The program bounds the right side from below.
- *Without `frequency_form`:* `cell_form`, conclusion 1, for the returned pair. It needs that the diagonal of the pair is finite; the next step, `eliminate_front`, refuses the pair otherwise (`arith/front.md`, first conclusion).
- *With `frequency_form`:* `cell_form`, conclusion 2, gives a matrix M(ω) with w\*M(ω)w ≤ inf_y 𝓔_l for all w = (z, u). Here u is still an unknown. The supremum over u is taken afterwards, by `FrequencyForm.block` and `FrequencyForm.blocks` (`cells/elimination.md`).

- **[Lean]** `Common.CellForm.leaves_below_form` (`Audit/Common/CellForm/ProofLeaves.lean`) is the statement above, with the existence of the sums and integrals of J_K and of the o_ι and both consequences for the leaves. It adds the theorems of the steps, as step 13 does. Its hypotheses (`CellHyps` in `Audit/Common/CellForm/Data.lean`) are (H1) to (H12) together with: a field as in `Fld.Good`, ∇p square-integrable, a measurable true profile, measurable weight functions, the bounds λ°, g₀°, g₁° at the point, a model as in section 1, τ > 0. That the true profile is bounded follows from (H4) and the model. `Fld.Good` asks of the field only measurability, square-integrability and the two relations of ∂_θ for each label, so the Lean theorem holds for more fields than the page needs. The statements stand in `Audit/Common/CellForm/Statements.lean`, the definitions in `Setting.lean`, `Data.lean` and `Formula.lean` of the same folder. `Audit/Common/CellForm/Check.lean` shows that the hypotheses can hold together on an example that is not zero.

## 6. The hypotheses and who supplies them

*Notation.* e_S, e_G, e_W, e_O bound the differences δ; g = (3/√8)e_G. ε_a bounds |Ω₁−a₀m|, and δ_f = ε_a·max|2l′−n| over the blocks l′ that share the numbers of the mode. [low] = 1 if |l| ≤ l_b, else 0. ℓ, L, υ, υ_f, υ_b, γ_o, γ_D, β′, υ_L, υ_H are the free numbers of `cells/charges.md`; β₀, Υ are β, Υ of `cells/suprema_stage.md`. κ₇ is `kappa`. H₀(n), …, H₄(n) are the numbers of the *long part*, as on the page of `cells/charges.py` (repeated in step 11). M(c) = max(r_low·c, r_up·c), which is the maximum of ρc for r_low ≤ ρ ≤ r_up.

**(H1) Box and geometry.** r₁ < r₂, z₁ < z₂, Q ≥ q+2, q ≥ 2, k = 0 for resolved labels of an axis cell. The unknowns (ỹ, ξ, x) give Ps, P′v exactly. Let λ_r(j), λ_z(j) be the eigenvalues of the page `cells/budgets.md`, `tail_budgets` (λ_j, μ_j in `cells/cell_geometry.md`). With Λ = r_low·min(λ_r(Q+1), λ_z(Q+1)) + (|k|−2)₊²/r₂, Λ_ω the same with (|k|−1)₊² in place of (|k|−2)₊², Λ_v = min(λ_r(Q), λ_z(Q)) (the terms with 1/r₂ only for r₁ > 0):
∫_K|∇s|² ≥ T\*𝐄T + Λ‖P_⊥s‖²; ∫_K|∇ω|² ≥ T\*𝐄_ωT + Λ_ω‖P_⊥ω‖²; ‖P′_⊥v‖² ≤ T\*𝐓T + ‖P_⊥s‖²/Λ_v. The rows G_iT_i are exact, and Γ_i > 0. The supplier writes these bounds with sums of squares of the coefficients of high degree (`cells/cell_geometry.md`, `_scalar_forms`, `_energies`); such a sum is ‖P_⊥·‖² or ‖P′_⊥·‖², because the polynomials are dense in L² of the cell for the weight r/r̂.
- *caller:* `cells/cell_geometry.md`: `_construct_theta` 3 and 4, `_energies` 1 to 3 (the smallest λ_j+μ_l with j or l above Q is min(λ_{Q+1}, μ_{Q+1})), `_own_rows` 2 to 5, `_tests` 2. The theorem stands on these sections. Their proofs are by hand (29 December 2026); a second reader compared them with the program on the same day. Of the functions named here `_tests` and `_energies` have theorems in Lean (that of `_energies` for fields with continuous first derivatives only, see there); for `_own_rows` Lean has a part, for `_construct_theta` nothing. Degrees: *test* `cells/cell_geometry.py:299`; k = 0: *data check* `cells/skeleton.py:31`.

**(H2) Weights.** For each resolved and each band label, at almost every point of K: h° ≥ e > 0, e° ≥ e_ω ≥ 0, a_v° ≥ T_v, and a_ω°|Cs|² + a_s°|s|² ≥ T_ω|Cs|² + T_s|s|² for all s ∈ ℂ⁹. The five functions are measurable and bounded on K, with one bound for all labels.
- *test* `weights/tail.py:415-422`, conclusion 1 of `tail_tests`: T_s ≤ a_s° + 2min(a_ω°−T_ω, 0). With |Cs|² ≤ 2|s|² the last inequality follows. That the leaves use these rows or smaller numbers: *caller* `cells/mode_weights.md`, `cells/leaf_setup.md` (`weights`). Signs: *data check* `checks/mode_rule.py:50-52`.
- *Bounded:* `weights/tail.md`. The formulas are in `tail_enclosures` (Computes) and `coefficient_bounds`, 1 to 5. There are finitely many classes and mesh cells, so one bound serves all labels. From below: `tail_enclosures` 6 and 7, and the held numbers are finite (*test* `weights/tail.py:224, 234`). From above: in these formulas the only terms with plus are constants and splines.

**(H3) Bounds of the profile on K.** *True field:* x·Sx ≤ λ|x|², |G_(0,0)| ≤ g₀, |G−G_(0,0)| ≤ g₁ at all points and angles; S real symmetric; G real with trace 0; κ₇ ≥ √(7/2). *Model, for each shift d > 0:* σ_d, γ_d bound |Σ_nS_(n,d)e^{inθ}| and |Σ_nG_(n,d)e^{inθ}|; S_d, G_d, W_d, O_d bound the real fields made of all harmonics with a₂ = ±d; κ_d ≥ 0 and κ_d² ≥ 7/2, or ≥ 9/2 if G of this part has a trace.
- *caller:* `cells/charges.md`, `field_constants` 1 and 2; `cells/leaf_data.md`, `cell_suprema`. The trace of ∇O is div O = 0, as O is a curl. κ₇: *data check* `checks/clauses.py:676-683`. The model is real and S_a symmetric: `count/models_check.md`, `check_cell`.

**(H4) Differences.** On K, for all angles: |δS| ≤ e_S, |δG| ≤ e_G, |δW| ≤ e_W, |δO| ≤ e_O. If there is a long part with the number N: δ is a sum of two parts, the first with these bounds, the second with the bounds e′_S, e′_G, e′_W, e′_O and only with harmonics |n′| > 2N.
- *caller:* `models/stage.md`, `merge` 1 to 3 (far cells: N = 0, all n′ ≠ 0). Nothing is known for z < 0. At most one long part, no other parts: *data check* `checks/clauses.py:917-923`, `checks/mode_rule.py:72`.

**(H5) Holds.** Σ_ι∫_KΣ_c|b_{c,ι}−(stored)|² ≤ e_b, Σ_ι∫_KΣ_c|g_{c,ι}−X_{c,ι}|² ≤ e_X, and the part of the latter with |n| > J′ is ≤ x_D, for a J′ ≤ J. Forces, g_c, X_c and Ξ_c have only labels with |l| ≤ l_b ≤ top; X_c and Ξ_c have only resolved labels, and Ξ_c is taken as stored. γ_j > 0 where X_c or Ξ_c exist.
- *caller:* `holds/merge.md`, `merge_parts` 1; `models/stage.md`, `_hold_checks` 4 and 5; `cells/columns.md`, `joined_columns` 1 (this gives also the labels of the stored X_c, Ξ_c). J′ ≤ J: *test* `holds/stage.py:62`. l_b ≤ top: *test* `exterior/labels.py:142`. γ: *data check* `checks/clauses.py:841-844`.
- *Labels of the exact b_c and g_c:* each of them, or its negative, stands in the list of modes of the hold splines (`holds/enclosures.md`, `read_true_fields`; *test* `holds/enclosures.py:218-231`). In this list l ≥ 0 (*data check* `checks/clauses.py:899-903`). The largest l of the list is `hold_lmax` (`holds/merge.md`, `merge_parts` 4), and `hold_lmax` ≤ l_b (`models/stage.md`, `_hold_checks` 2). Step 12 needs this: an error of g_c on a label with |l| > l_b would be paid by nobody.
- **Open for a cell at the edge of the support:** there the errors may be missing (row 3 of `LIMITS.md`; not on this data).

**(H6) Charges of a resolved label.** With numbers υ_f > 0 (its terms absent if δ_f = 0) and D = {shifts d > 0 : |l|+d > top}:
- a_ω ≤ T_ω − 2υe_W² − H₂; a_s ≤ T_s − γ_o[low]; a_v ≤ T_v − 2υe_O² − υ_fδ_f² − H₃;
- x_ω ≥ 2e_S + 2H₀ + Σ_Dβ₀S_d; x_s ≥ (g+H₁)(L+ℓ) + Σ_D½β₀κ_dG_dℓ; x_v ≥ 2(g+H₁)/L + Σ_D½β₀κ_dG_d/ℓ;
- υ_ι ≥ 1/υ + 1/υ_f + [low]/υ_b + H₄ + |D|/Υ.
- *caller:* `cells/charges.md`, `mode_charges` 2; `cells/leaf_data.md`, `_mode`.

**(H7) Budgets of a resolved label.** Put a_ω″ = a_ω−e_S−H₀, a_s″ = a_s−(g+H₁)L, a_v″ = a_v−(g+H₁)/ℓ. Then
- A_ω ≥ M(λ−a_ω″), A_s ≥ M(½κ₇(g₀+g₁)ℓ−a_s″), A_v ≥ M(½κ₇(g₀+g₁)/ℓ−a_v″);
- a_vK ≥ max(0, A_v+β_v+λ_v);
- eΛ ≥ A_s + 2max(0, M(λ−a_ω″)−e_ωΛ_ω) + β_s + λ_s + γ + a_vK/Λ_v.
- *caller:* `cells/budgets.md`, `tail_budgets` 1, 2, 4, with the numbers of `mode_charges` 2; lowered β, λ: `cells/leaf_data.md`, `lower`. Positive: conclusion 3 of `tail_budgets`, for the doubles of the leaf itself, with the shares > 0: *data checks* `checks/mode_rule.py:24` (β_s, λ_s) and `checks/clauses.py:835-838` (β_v, λ_v). (`checks/side_conditions.py:367` tests budgets that another process forms again.)

**(H8) Between blocks.** For each ordered pair (l, l+d) of blocks with |·| ≤ top there is η_{l,l+d} = η_{l+d,l} > 0, and with sums over all shifts d of both signs with |l+d| ≤ top: y₀ ≥ Σσ_|d|, y₁ ≥ (3/√8)Σγ_|d|η_{l,l+d}, y₂ ≥ (3/√8)Σγ_|d|/η_{l,l+d}. The same holds for y^near with the near shifts and for y−y^near with the others. "Near" is symmetric.
- *caller:* `cells/leaf_data.md`: `yg`, `yg_split`, `split_bounds_sums`; `cells/columns.md`, `_reach`. *Test:* `assembly/index_checks.py:1036-1047`.

**(H9) Shares.** α_{s,l} > 0 if a label of R_l reaches s, and Σ_lα_{s,l} ≤ 1 for each resolved and each band label s. For each kind, the sum over the harmonics a of the maximum of w(a) over all blocks is ≤ 19/20. 0 < θ_B < 1.
- *test* `assembly/index_checks.py:948-997, 1150-1168` (`check_summaries_shares` 4, `check_summaries_w_alpha`); smaller shares are allowed. *A cell without shifts* has no list of shares, and this test says nothing about it. There the share is 1 (`cells/leaf_data.py:95`, `cells/cell_form.py:1396-1397`), and a label s is reached only from its own block, so the sum is 1. θ_B: *data check* `checks/mode_rule.py:61`, equal in all runs `count/count.py:108`.

**(H10) Band.** For each band label, k = |n|m ≥ 2, 0 < Λ_b ≤ W_band, with (`cells/budgets.md` writes W for W_band)
W_band = e(k−2)²/r₂² + a′_s − ½κ₇g₁ℓ − 2max(0, λ−a′_ω−e_ω(k−1)²/r₂²) − κ₇g₀r₂/(k−1) − max(0, ½κ₇g₁/ℓ−a′_v)r₂²/(k−1)²,
a′_ω = T_ω−e_S−2υe_W²−H₀−H₂, a′_s = T_s−(g+H₁)L−γ_o[low], a′_v = T_v−(g+H₁)/ℓ−2υe_O²−H₃. The list of band labels is complete. No ports, no holds and no rows on band labels.
- *caller:* `cells/budgets.md`, `band_weights`; `cells/charges.md`, `band_charges`; `cells/leaf_data.md`, `band`, `band_of`. *Test* `assembly/index_checks.py:1056-1064`; ports: *data check* `checks/mode_rule.py:65`. Holds lie on resolved labels only: *test* `cells/columns.py:115-117`; a leaf gets only holds on its own labels (`cells/leaf_data.py:406`), and these are not in its band list (`cells/leaf_data.py:395-398`). (The *test* `cells/band_closing.py:90-91` shows this only for a cell without shifts. With shifts it passes for all data, because of `cells/leaf_data.py:216`. See `cells/band_closing.md`, `band_terms`.) Rows: J_K has them on resolved labels only.

**(H11) One set of numbers in the whole cell.** ℓ, L, υ, υ_b, γ_o, γ_D, β₀, Υ, the numbers of the long part, λ, g₀, g₁, κ₇, θ_B, r_low are > 0 (or the terms are absent) and are the same in all blocks; the numbers β, λ_s, λ_v, Λ, τ of one label are the same in all blocks. "The numbers of the long part" are β′, υ_L, υ_H.
- For λ, g₀, g₁, κ₇ this is more than the proof needs. For these, and for all bounds in (H3) and the bounds e_S, e_G, e_W, e_O, e′ in (H4), each label may use its own number, if it is not below the true bound: each estimate is made with the least bounds first, and then a number is raised for one label alone. ℓ and the other free numbers must be the same, because they split products of two labels or stand in B_K and Z_K.
- *caller:* `cells/charges.md`, `free_numbers` 1 and 3; `cells/leaf_data.md`, `mode`. β₀, Υ: *data check* `checks/mode_rule.py:59`. Equal: *by the way they are made*, one function of the cell, the mode, the files and options that all runs share: `cells/leaf_data.md`, `mode` ("One number for all leaves"); `assembly/index_checks.md`, `check_summaries_data_key` and `check_summaries_mode_keys`. The keys of 64 bits (`assembly/index_checks.py:936-946, 1066-1084`) are an extra check. That two processes get the same bits, for sums, products, quotients, roots and `math.hypot`: *specification*, `Assumptions.md`, section 8, L10. For the powers with a real exponent (`cells/leaf_data.md`, `mode`): *Fact of the certified run: one container image, so one C library, and all machines have the same model of processor, with FMA and AVX2; for another run look at it again* (`Assumptions.md`, section 8, L10; [Sources.md](Sources.md#l10)). No line of the program tests it; a difference would show in the keys, except for an accident.

**(H12) The same matrices on both sides.** M_{ig} > 0 in amounts 5, 7 of block l and in amount 8 of block g is one matrix. K₀, w_j, ρ_i of a label with ports are the same in all blocks that use them. **The theorem needs this:** if M is 1 in one block and 4 in the other, a coupling −2 is paid with only 1.25.
- M > 0: *test* `cells/band_closing.py:51, 493-496` (`cells/band_closing.md`, `closing_factor`). Ports: `cells/columns.md`, `column_data`, `port_matrices`; *test* `assembly/index_checks.py:1216-1222`. The names of M: *caller*, `assembly/index_checks.md`, `check_summaries_closings`, Why, steps 1 to 3. Each closing matrix of a cell has its name in the records of both leaves that use it, the two keys are compared, and inside one leaf a name stands for one matrix, also for a mode and its mirror image. **The equality of M and of K₀ rests in one point on the glue ([glue]):** equal keys of 64 bits are taken for equal matrices (`assembly/index_checks.py:1086-1148`). *Taken for granted: `Audit/Common/Assumptions.md`, section 8, N27 (a)*; no test and no proof supplies it. That the records belong to the stored matrices: *caller*, `check_summaries_complete`, (B), on the same page, with the contracts named there. This needs that no leaf is computed twice. On this data it is so; no line tests it (the same entry, N27 (d)).

## 7. The proof

### Step 0. From functions to numbers
By (H2) own_ι ≥ ∫_K[e|∇s|²+e_ω|∇ω|²+T_ω|ω|²+T_s|s|²+T_v|v|²] for resolved and band labels. From here on only the numbers are used for them. Off labels keep the functions.

### Step 1. Constants
(a) *|𝓛_Gc| ≤ (3/√2)|G||c|* for complex G, c. The nine entries of [p]_× have the square sum 2|p|², so |[Gc]_×| ≤ √2|G||c| and |[c]_×Gᵀ| ≤ √2|c||G|. Add √2 + ½√2. The same bound holds for the transpose 𝓛_Gᵀ.

(b) *|𝓛_Gc| ≤ √(7/2)|G||c|* for real G with trace 0 and complex c. Let |G| = |c| = 1, p = Gc, and g_j the rows of G. Then |𝓛_Gc|² = 2|p|² + ¼Σ_j|c×g_j|² + Re cᵀGp̄. (For the last term use [a]_×[b]_× = baᵀ−(a·b)1; the rest, (p̄·c)·tr G, is 0.) Σ_j|c×g_j|² = |G|_F²−|Gc̄|² ≤ 2, since a unit vector is taken out and the two other directions give at most 1 each. The last term is ≤ 1. Sum: 2+½+1. (The constant is the best one: if G exchanges the three axes in a circle and c = (1, 1, 1), then |𝓛_Gc|² = (7/2)|c|².) If G depends on the angles and has trace 0 at each angle, then the mean G_(0,0) and the rest G−G_(0,0) are also real with trace 0. So the bound holds for each of the two; step 4 uses this.

(c) CC\* = 2, so |Cs|² ≤ 2|s|², |C\*w|² = 2|w|². C\*C has the eigenvalues 0 and 2, so |(α+βC\*C)s|² ≤ max(α², (α+2β)²)|s|² for real α, β.

(d) N_k is a normal matrix, with eigenvalues ik, i(k±1) on vectors and ik, i(k±1), i(k±2) on matrices. So |N_kw| ≥ (|k|−1)|w| and |N_ks| ≥ (|k|−2)₊|s| for |k| ≥ 1, and |N_k⁻¹| ≤ 1/(|k|−1) for |k| ≥ 2.

(e) Let b_i be the polynomial of degree i in r from the orthonormal system on [r₁, r₂] with the weight 1. Then r·b_{i−1} has along b_i the coefficient c(i)^½, with c(i) as in amount 4, and no part of higher degree.

(f) (Parseval) Σ_ι∫_K f̄_ι·g_ι = ∫_K mean(f̄·g), the mean over both angles. With "≤ for each angle" one gets bounds for sums over labels. A bound for a real field made of the harmonics ±d is used in this form.

(g) (Convergence) All sums over labels below converge absolutely, so their terms may be put in another order. By the hypothesis on the field and Parseval the sum over ι of ∫_K(|v_ι|²+|s_ι|²+|ω_ι|²+|∇s_ι|²+|∇ω_ι|²) is finite. The five functions have one bound for all labels (H2). S, G, W, O are bounded on K, for the model and for the true field: the model has finitely many harmonics, each a polynomial, and the differences are bounded (H4). b_c and g_c are square-integrable (H5). Only sums with finitely many terms are taken apart into pairs of labels: there one side is X or a row, which has finitely many labels, and S, G, W, O are those of the model. Everything else with S and G is estimated as an integral of a mean, at each angle.

- **[Lean]** `Common.CellForm.constants` (`Audit/Common/CellForm/Constants.lean`) has (a) to (e); (e) is proved in `Audit/Common/CellForm/Legendre.lean`. It states (b) for real G, as here; the lemma `norm_Lpot_le_traceless` of the same file has it for complex G too. Of (d) it has the inequalities for N_k, for all integers k, and the inverse for |k| ≥ 2. The two remarks in (b) are the lemmas `sqrt_seven_halves_sharp` and `trace_mean_and_rest` of `Constants.lean`. (f) and (g) are in `splitting`, step 2.

### Step 2. The splitting
For a resolved label write U_ι = X_ι + Y_ι + U_ι^⊥ with s^⊥ = P_⊥s, ω^⊥ = P_⊥ω = Cs^⊥, v^⊥ = P′_⊥v. For the other labels X_ι = 0. X is the family of all X_ι, and 𝓡 = U − X. So 𝓡_ι = Y_ι + U_ι^⊥ if ι is resolved, and 𝓡_ι = U_ι otherwise. These are families of triples (ω, s, v) with ω = Cs; nothing else is needed of X and Y alone. Then

𝒫_tr(U,U) = 𝒫(X,X) + 2𝒫(X,𝓡) + [δ𝒫(X,X)+2δ𝒫(X,𝓡)] + 𝒫_tr(𝓡,𝓡).   (1)

𝒫(X,𝓡) is the sum of 𝒫(X,Y), 𝒫(X,U^⊥), 𝒫(X,U_band), 𝒫(X,U_off).

- **[Lean]** `Common.CellForm.splitting` (`Audit/Common/CellForm/ProofSplitting.lean`) has 1(f), the convergence on a cell (1(g)), identity (1), the formulas label by label and the labels of 𝓡. For (1) it asks that S is symmetric, as section 1 and (H3) say. On a cell, and in steps 3 to 12 except step 7, the hypotheses include `Standing`: the box and degrees of (H1), a field as in `Fld.Good`, a measurable and bounded true profile, a model as in section 1, and bounded weights.

### Step 3. The rows
For all u: τf\*Γ⁻¹f ≥ 2Re u\*f − (1/τ)u\*Γu (equality for u = τΓ⁻¹f). Fix any u. f is linear in U, p and κ. The moments of p on the sides of K stay in the rows; they are among the numbers x. Note u\*Γu = ∫_K|φ|². The rows give: the own part 2Re u_i\*G_iT_i (complete by (H1), since φ_i has degrees ≤ q); the field part with the model; the errors of W, O, of the frequency and of b (steps 11, 12); the stored b (amount 10). The field part is

2Re Σ_iΣ_s ∫_K φ̄_i·(ω_s×W_{i−s}+O_{i−s}×v_s) = 2Re Σ_iΣ_s [ (W_{is}u_i, ω_s) + (O_{is}u_i, v_s) ],   (2)

because φ̄·(ω×W) = conj(W̄×φ)·ω and φ̄·(O×v) = conj(φ×Ō)·v. For resolved s, ω_s = ω(T_s)+ω_s^⊥ and v_s = v(T_s)+v_s^⊥. So the pair (i, s) gives 2Re u_i\*R_{is}T_s plus a term with ω_s^⊥, v_s^⊥.

- **[Lean]** `Common.CellForm.rows` (`Audit/Common/CellForm/ProofRows.lean`) has the inequality of the rows with their couplings, under tests with Γ > 0, τ > 0 square-integrable ∇p and b_c, and the parts of (H1) that give Ps, P′v and the rows of the field. The equality for u = τΓ⁻¹f is not in it.

### Step 4. The quadratic part of 𝓡, all labels at once
By (H3) and step 1(b), at each point and angle −ω·Sω ≥ −λ|ω|² and |s·𝓛_Gv| ≤ κ₇|G||s||v|. (S and G are real at each angle, so this holds also for complex ω, s, v with Re ω̄·Sω.) Split G into its mean and the rest. The mean couples no two labels. With 2|s||v| ≤ ℓ|s|²+|v|²/ℓ and Parseval

𝒫_tr(𝓡,𝓡) ≥ −Σ_ι∫_K [ λ|ω|² + ½κ₇g₁(ℓ|s|²+|v|²/ℓ) + κ₇g₀|s||v| ]_{𝓡_ι}.   (3)

For resolved labels we also use κ₇g₀|s||v| ≤ ½κ₇g₀(ℓ|s|²+|v|²/ℓ).

*Values at the point.* Parseval is used here only over the two angles, at a fixed (r, z). So (3) holds before the integration over K, at each point, with λ°(r,z), g₀°(r,z), g₁°(r,z) (measurable and bounded on K, section 5) in place of λ, g₀, g₁. It also holds with √(7/2) in place of κ₇, because the true G is real with trace 0 at each angle, so 1(b) applies. A cell number may be smaller than the value at the point. So start at each point from the smaller of the two bounds, min(λ, λ°(r,z)), and the same for g₀ and g₁. Larger numbers may then be put in for each label by itself. We take the cell numbers and κ₇ for resolved and band labels, and keep the values at the point for off labels. **Only ℓ must be the same for all labels** (H11), because it splits the products between two labels.

**This one inequality contains every coupling between two parts of 𝓡:** between Y_i and Y_j in one block, between Y_g and Y_h of two blocks, between Y and the tails, and with band and off labels. This is why no such term has to stand in 𝓔_l.

- **[Lean]** `Common.CellForm.remainder` (`Audit/Common/CellForm/ProofRemainder.lean`) has (3) for every square-integrable pair (s, v): the cell numbers on resolved and band labels, the values at the point on off labels. It asks (H3) for the true field, the bounds at the point of section 5, and ℓ > 0.

### Step 5. The own terms of a resolved label
We collect what is charged to U_ι and to 𝓡_ι in the later steps and in (3).
- On the whole U_ι: 2υe_W²|ω|², 2υe_O²|v|², H₂|ω|², H₃|v|² and υ_fδ_f²|v|² (step 11), γ_o[low]|s|² (step 12). After this the weights are at least a_ω, a_s, a_v, by (H6).
- On 𝓡_ι: (e_S+H₀)|ω|²+(g+H₁)(L|s|²+|v|²/ℓ) (step 11) and (3). So on 𝓡_ι the pointwise terms are at least −c_ω|ω|²−c_s|s|²−c_v|v|² with c_ω = λ−a_ω″, c_s = ½κ₇(g₀+g₁)ℓ−a_s″, c_v = ½κ₇(g₀+g₁)/ℓ−a_v″.

∫_K c|f|² = (f, r̂cf) ≤ M(c)‖f‖². The parts Y and U^⊥ are orthogonal for (·,·), by degree. Therefore, with q[a](U,U) = q[a](X,X)+2q[a](X,Y)+2q[a](X,U^⊥)+q[a](𝓡,𝓡) and (H1),

own_ι − charges ≥ T\*(e𝐄+e_ω𝐄_ω)T + q[a](X,X) + 2q[a](X,Y) + 2q[a](X,U^⊥) − A_ω‖ω_Y‖² − A_s‖s_Y‖² − A_v‖v_Y‖² + 𝓣,

𝓣 = eΛ‖s^⊥‖² + (e_ωΛ_ω−M(c_ω))‖ω^⊥‖² − A_s‖s^⊥‖² − M(c_v)‖v^⊥‖².

‖ω^⊥‖² ≤ 2‖s^⊥‖². By (H7) −M(c_v) ≥ β_v+λ_v−a_vK, and −a_vK‖v^⊥‖² ≥ −a_vK(T\*𝐓T+‖s^⊥‖²/Λ_v). So by the last line of (H7)

𝓣 ≥ (β_s+λ_s+γ)‖s^⊥‖² + (β_v+λ_v)‖v^⊥‖² − a_vK·T\*𝐓T.   (4)

This gives all terms of amount 1 that have neither x nor y. The charges x on X_ι are not in this display; steps 10 and 11 take them off, as −q[x](X, X). The free squares in (4) pay steps 6 (β), 8 (λ) and 12 (γ).

- **[Lean]** `Common.CellForm.own_terms` (`Audit/Common/CellForm/ProofOwnTerms.lean`) has the inequality for a resolved label with all charges on it, under (H1) with its lower bounds of the energies, (H2), the three lines for a of (H6), (H7), ℓ > 0, κ₇ ≥ 0 and g₀ ≥ 0.

### Step 6. X against the tail of a resolved label t
In 2𝒫(X,U^⊥) + 2q[a](X,U^⊥) the part with t is

2Re [ (s_t^⊥, F) + (v_t^⊥, F′) ], F = r̂(a_s+a_ωC\*C)s_{X_t} + Σ_aA_a(X_{t−a}), F′ = r̂a_vv_{X_t} + ½Σ_aD_a(X_{t−a}).

(The sum runs over the harmonics with t−a resolved, in all blocks. To see this, take the conjugate of each term of 𝒫 that has X_j on the left; S_{−a} and 𝓛_{−a} are the conjugates of S_a and 𝓛_a.) s^⊥ sees only P_⊥F, v^⊥ only P′_⊥F′. So this is at least −β_s‖s^⊥‖²−β_v‖v^⊥‖² − (1/β_s)‖P_⊥F‖² − (1/β_v)‖P′_⊥F′‖².

Split F with the share 1/20 for the first term and w_s(a) for the term a, where w_s is the table of the block of the source t−a. For fixed t each a occurs once, so these shares sum to at most Σ_a max_blocks w_s(a) + 1/20 ≤ 1 (H9). Hence ‖P_⊥F‖² ≤ 20‖P_⊥r̂(a_s+a_ωC\*C)s_X‖² + Σ_a‖P_⊥A_a‖²/w_s(a). The same with F′ gives ¼‖P′_⊥D_a‖²/w_v(a). These are c₁, c₂ of the first row.

For the terms with 20: on an axis cell r̂ = 1 and they are 0. Otherwise r̂ = r, and s_X has degree ≤ Q, v_X degree ≤ Q−1. By 1(e) only the top coefficient in r leaves the range, with the factor c(Q+1) or c(Q). With 1(c) they are at most the second sum of amount 4.

Each term belongs to one source j and one a. So the sum over all t is the sum over all blocks of amount 4, first row and second sum.

- **[Lean]** `Common.CellForm.potential_tails` (`Audit/Common/CellForm/ProofPotentialTails.lean`) has the sum over the blocks, under (H7), (H9) and the part of (H1) that gives Ps and P′v.

### Step 7. Different blocks
𝒫(X,X)+2𝒫(X,Y) is the sum over l of amount 2 and, over the pairs g ≠ h (each once), of

2𝒫(X_g,X_h)+2𝒫(X_g,Y_h)+2𝒫(Y_g,X_h) = 2𝒫(T_g,T_h) − 2𝒫(Y_g,Y_h).

A pair is meant without order: {g, h} stands once in the sum. So the block l meets l+d and l−d once each; this is the sum over both signs of d in (H8).

**Bound of a pair.** Let h = g−d. Only the harmonics with a₂ = d enter, and the matrix fields Σ_nS_(n,d)e^{inθ}, Σ_nG_(n,d)e^{inθ}. These are complex, so 1(a) is used and not 1(b). For −d they are the conjugates, with the same bounds σ_|d|, γ_|d|. By 1(a) and Parseval in θ, for any triples A in block g and B in block h (η_{g,h} is the number of (H8), not the vector η of the ports)

|2𝒫(A,B)| ≤ ∫_K mean[ 2σ|ω_A||ω_B| + (3/√2)γ(|s_A||v_B|+|s_B||v_A|) ] ≤ Σ_{E=A,B}∫_K mean[ σ|ω_E|² + (3/√8)γ(η_{g,h}|s_E|²+|v_E|²/η_{g,h}) ], σ = σ_|d|, γ = γ_|d|.   (5)

*Pairs that are not near:* use (5) for (T_g,T_h). *Near pairs:* for any vectors w_jη

2𝒫(T_g,T_h) = 2𝒫(T_g−w_gη, T_h−w_hη) + 2𝒫(T_g,w_hη) + 2𝒫(w_gη,T_h) − 2𝒫(w_gη,w_hη),

and (5) is used for the first term only. *For −2𝒫(Y_g,Y_h):* use (5) in all pairs.

Sum over all pairs. By (H8) the block l pays at most q[y−y^near](T_l,T_l) + q[y^near](T_l−w_lη, T_l−w_lη) + q[y](Y_l,Y_l) = q[y](T_l,T_l) − 2q[y^near](T_l,w_lη) + q[y^near](w_lη,w_lη) + q[y](Y_l,Y_l). With T = X+Y these are the terms of amount 1 with y; the factor 2 at q[y](Y,Y) comes from the two uses. The terms 2𝒫(T_g,w_hη) go to block g and 2𝒫(w_gη,T_h) to block h; −2𝒫(w_gη,w_hη) is halved between them. This is amount 3.

- **[Lean]** `Common.CellForm.different_blocks` (`Audit/Common/CellForm/ProofDifferentBlocks.lean`) has the sum over all pairs of blocks, for arbitrary unknowns y, w, η. It takes (H1) for the box, a model as in section 1, the model part of (H3) and (H8).

### Step 8. Rows against resolved labels
*Tails.* For a resolved label s the terms of (2) with ω_s^⊥ = Cs^⊥ and v_s^⊥ are 2Re[(C\*P_⊥Σ_iW_{is}u_i, s^⊥)+(P′_⊥Σ_iO_{is}u_i, v^⊥)], i over all blocks. They are at least −λ_s‖s^⊥‖²−λ_v‖v^⊥‖²−(2/λ_s)‖P_⊥Σ_iW_{is}u_i‖²−(1/λ_v)‖P′_⊥Σ_iO_{is}u_i‖². The sums over i are split by blocks with the shares α_{s,g}. This is the second part of amount 6.

*Own block:* 2Re u_i\*R_{ij}T_j, first part of amount 6.

*Row i of block g against block h ≠ g.* Put χ = Σ_{j∈R_h}R_{ij}T_j, M = M_{ih}, and χ′ = Σ_{j∈R_h}R_{ij}w_jη + Mρ_iη if g, h are near, χ′ = 0 otherwise. Then z_i = χ−χ′ is the vector of amount 8, and

2Re u_i\*χ = 2Re u_i\*z_i + 2Re u_i\*χ′ ≥ −u_i\*Mu_i − z_i\*M⁻¹z_i + 2Re u_i\*χ′.

The first term stands in amount 5 of block g, the last in amount 7 of block g, the middle one in amount 8 of block h. This is where (H12) is needed.

- **[Lean]** `Common.CellForm.rows_and_blocks` (`Audit/Common/CellForm/ProofRowsAndBlocks.lean`) has amounts 5 to 8 against the resolved labels, under (H7), (H9), (H12), the tests and the part of (H1) that gives Ps and P′v.

### Step 9. Band labels
Let b be a band label, k = |n|m, and s, ω, v its complete field. It has |l| ≤ top and is not resolved, so |n| > J ≥ 0 and k ≥ 19. All its costs are: its share in (3), its share of the errors in steps 11 and 12, namely (e_S+H₀+2υe_W²+H₂)|ω|² + ((g+H₁)L+γ_o[low])|s|² + ((g+H₁)/ℓ+2υe_O²+H₃)|v|², and the linear terms below. Without the linear terms,

own_b − costs ≥ ∫_K [ e|∇s|²+e_ω|∇ω|²+(a′_ω−λ)|ω|²+(a′_s−½κ₇g₁ℓ)|s|²+(a′_v−½κ₇g₁/ℓ)|v|²−κ₇g₀|s||v| ] ≥ W_band∫_K|s|² ≥ Λ_b∫_K|s|² ≥ r_lowΛ_b‖s‖².

For W_band: r ≤ r₂ and 1(d) give |∇s|² ≥ (k−2)²|s|²/r₂², |∇ω|² ≥ (k−1)²|ω|²/r₂²; then |ω|² ≤ 2|s|² where the factor of |ω|² is negative; and v = N_k⁻¹(r s_{·1}) gives |v| ≤ r₂|s|/(k−1).

*Linear terms.* From 2𝒫(X,U_b) and from (2), written with s alone. For a vector z, z̄·v = conj(r𝒥z)·s, because v = N_k⁻¹(rs_{·1}). So they are 2Re(s, Π+𝑹), Π = Σ_lΠ_b, 𝑹 = Σ_l𝑹_b over all blocks. Completing the square leaves −(1/(r_lowΛ_b))‖Π+𝑹‖². Now ‖Π+𝑹‖² = ‖P(Π+𝑹)‖²+‖P_⊥(Π+𝑹)‖², and
- the first part is split by blocks with α_{b,l}: first part of amount 9;
- ‖P_⊥(Π+𝑹)‖² ≤ (1/θ_B)‖P_⊥Π‖²+(1/(1−θ_B))‖P_⊥𝑹‖², and 𝑹 is split by blocks with α_{b,l}: second part of amount 9;
- Π = Σ_a(A_a+½r𝒥D_a), and ‖A+B‖² ≤ (5/4)‖A‖²+5‖B‖². N_k⁻¹ is a constant matrix, so P_⊥𝒥 = 𝒥P_⊥; the factor r does not commute with P_⊥, so it stays inside. With the weights w_s, w_v (sum ≤ 1, as in step 6) and |𝒥| ≤ 1/(k−1): ‖P_⊥Π‖² ≤ Σ_a[ (5/4)‖P_⊥A_a‖²/w_s(a) + (5/4)‖P_⊥(rD_a)‖²/((k−1)²w_v(a)) ]. This is the second row of amount 4.

- **[Lean]** `Common.CellForm.band_labels` (`Audit/Common/CellForm/ProofBandLabels.lean`) has amounts 4 and 9 against the own terms of the band labels, under (H2), (H9), (H10), ℓ > 0, κ₇ ≥ 0 and g₀ ≥ 0. It also asks for the tests of (H1): continuous test fields and Γ > 0.

### Step 10. Off labels
If j is resolved and j+a is off, then |l_j+a₂| > top: with |l| ≤ top the label would be a band label. So with d = |a₂| > 0 the source lies in a block with d ∈ D, and the off label ι has |l_ι| > top, |l_ι|−d ≤ top.

For each d > 0 let X^d be the part of X in the blocks with |l|+d > top, and U^d the part of U on the off labels with |l| > top and |l|−d ≤ top. So the harmonics with a₂ = ±d join X to off labels only through X^d and U^d, and no other off label is charged for this d. This is the range of the sums over d in ch₀, ch₁, ch₂.

*Potential.* Take the real field made of all harmonics with a₂ = ±d. (U^d is real too, because U is real and the labels of U^d are chosen by |l| alone. X^d need not be real, since K₀ may be any matrices. This does no harm: the matrix fields are real, and 1(b) holds for complex s and v.) By Parseval and the bounds S_d, G_d, κ_d

|2𝒫^{±d}(X^d,U^d)| ≤ ∫_K mean[2S_d|ω_X||ω_U|+κ_dG_d(|s_X||v_U|+|s_U||v_X|)] ≤ β₀·∫_K mean[S_d|ω_X|²+½κ_dG_d(ℓ|s_X|²+|v_X|²/ℓ)] + (1/β₀)·(the same for U^d).

The first part is in x (H6), the second in ch₀, ch₁, ch₂. One charge for each d > 0 is enough, also for a block that has both l+d and l−d beyond top, because the two signs are taken together.

*Rows.* For each d the rows in the blocks with d ∈ D see U^d with the real fields of ±d: the terms are at least −(1/Υ)|φ|²−2Υ(W_d²|ω|²+O_d²|v|²), ω and v of U^d. The first is in υ_ι (|D|/Υ), the second in ch₀, ch₂.

Off labels with |l| ≤ top are not reached. They have only their share in (3) and the errors of steps 11, 12.

- **[Lean]** `Common.CellForm.off_labels` (`Audit/Common/CellForm/ProofOffLabels.lean`) has the charges on the off labels, under the model part of (H3), β₀ > 0, Υ > 0 and ℓ > 0. It also asks for the tests of (H1): continuous test fields and Γ > 0.

### Step 11. The errors of the model
*Without a long part.* By 1(a), |s̄·𝓛_{δG}v| ≤ 2g|s||v|. So
- δ𝒫(X,X) ≥ −∫_K mean[e_S|ω_X|²+g(L|s_X|²+|v_X|²/L)];
- 2δ𝒫(X,𝓡) ≥ −∫_K mean[e_S(|ω_X|²+|ω_𝓡|²)+g(ℓ|s_X|²+|v_𝓡|²/ℓ)+g(L|s_𝓡|²+|v_X|²/L)].

On X this is x_ω = 2e_S, x_s = g(L+ℓ), x_v = 2g/L. On 𝓡 it is e_S, gL, g/ℓ. The errors between 𝓡 and 𝓡 are in (3), since λ, g₀, g₁ are bounds of the true field.

*Rows:* 2Re φ̄·(ω×δW+δO×v) ≥ −(1/υ)|φ|²−2υ(e_W²|ω|²+e_O²|v|²), on the whole U, all labels. *Frequency:* 2Re φ̄·i(ω_ι^tr−ω_ι)v ≥ −(1/υ_f)|φ|²−υ_fδ_f²|v|², only on the label of the row.

*Long part.* It has only harmonics with |n′| > 2N. Split every family into the labels with |n| ≤ N (index 1) and |n| > N (index 2). The long part does not couple index 1 with index 1. If p₁, p₂ and q₁, q₂ are the norms over the angles of the two parts of the two factors, then

p₁q₂+p₂q₁+p₂q₂ ≤ ½[β′(p₁²+q₁²)+(1+1/β′)(p₂²+q₂²)].

Here the weights stand already in p and q: for S they are |ω| of the two factors, for G they are √L|s| and |v|/√L, or the same with ℓ. For δ𝒫(X,X) and S, p = q. So each estimate above holds for the long part with e′_S and g′ = (3/√8)e′_G, multiplied by f = β′ for |n| ≤ N and by f = 1+1/β′ for |n| > N. This gives H₀ = fe′_S and H₁ = fg′ next to e_S and g. For the rows with |n| > N use υ_H; they see all of U. Such a row is estimated against the whole U at once, not against its parts with index 1 and index 2 one by one: split in two, the estimate loses a factor 2. For the rows with |n| ≤ N use υ_L; they see only |n| > N. So the rows pay H₄ = 1/υ_H or 1/υ_L, and U pays 2w(e′_W²|ω|²+e′_O²|v|²) = H₂|ω|²+H₃|v|² with w = υ_L+υ_H for |n| > N and w = υ_H for |n| ≤ N. In (3) the long part is contained in λ and g₁.

If a bound is 0, its free number may be 0; then the term is absent.

- **[Lean]** `Common.CellForm.model_errors` (`Audit/Common/CellForm/ProofModelErrors.lean`) has the errors of the model, the long part included, under (H4), the frequency part of (H6), ℓ > 0 and positive free numbers where their terms are present. It also asks for the tests of (H1): continuous test fields and Γ > 0.

### Step 12. The holds
Σκ_cg_c+2Σζ_cΞ_c = 2Z + Σκ_cδg_c with δg_c = g_c−X_c. On a resolved label Re∫_K s̄·2Z = 2Re∫_K s̄(T)·Z + 2Re(s^⊥, P_⊥(r̂Z)) ≥ 2Re∫_K s̄(T)·Z − γ‖s^⊥‖² − (1/γ)‖P_⊥(r̂Z)‖². The square γ‖s^⊥‖² is in (4). Together with the stored b_c in the rows this is amount 10.

*Errors.* Re∫_K s̄·Σκ_cδg_c ≥ −γ_♯∫_K|s|² − (1/(4γ_♯))∫_K|Σκ_cδg_c|², with γ_♯ = γ_o on resolved and band labels and γ_D on off labels. |Σκ_cδg_c|² ≤ |κ|²Σ|δg_c|². An off label with |l| ≤ l_b ≤ top has |n| > J ≥ J′. So the sum of the last terms is ≤ ¼(e_X/γ_o+x_D/γ_D)|κ|². The error of b_c costs −(1/υ_b)|φ|² on the rows with |l| ≤ l_b and −υ_be_b|κ|². There is no error for ζ, since Ξ_c is taken as stored.

- **[Lean]** `Common.CellForm.holds` (`Audit/Common/CellForm/ProofHolds.lean`) has amount 10 and the errors of the holds, under (H5), γ_o, γ_D, υ_b positive where their terms are present, and the part of (H1) that gives Ps and P′v. It also asks for the tests of (H1): continuous test fields and Γ > 0.

### Step 13. The sum
Every term of J_K has been used once:

| term | where it goes |
|---|---|
| own terms of a resolved label | amount 1 and the squares (4), step 5 |
| own terms of a band label | W_band, step 9 |
| own terms of an off label | o_ι, whose charges come from steps 4, 10, 11, 12 |
| 𝒫(X,X), 𝒫(X,Y) in one block / in two blocks | amount 2 / amounts 1 and 3, step 7 |
| 𝒫(X,U^⊥) and the weights between X and U^⊥ | amount 4, paid by β, step 6 |
| 𝒫(X,U_band), rows on band labels | amounts 4 and 9, step 9 |
| 𝒫(X,U_off), rows on off labels | x, υ_ι and ch, step 10 |
| 𝒫_tr(𝓡,𝓡) | A_ω, A_s, A_v, (H7), W_band and o_ι, steps 4, 5, 9 |
| δ𝒫, δW, δO, frequency | a, x, υ_ι, A, W_band, ch, step 11 |
| rows on resolved labels | amounts 5 to 8, step 8 |
| holds | amount 10, γ_o, γ_D, B_K, Z_K, step 12 |

So for every u: J_K ≥ Σ_l𝓔_l(y_l,z_l,u_l) + Σ_{off}o_ι − (B_K+¼Z_K)|κ|². 𝓔_l contains only the multipliers of its own block (in amount 8 the rows of the other blocks are already gone). So the supremum can be taken in each block. ∎

## 8. What follows without new work

1. **Smaller numbers.** β_s, β_v, λ_s, λ_v, Λ_b and α occur in 𝓔_l only in −|·|²/(number·share). If a block uses smaller positive numbers, or additional targets, its 𝓔_l becomes smaller. This is what `merged`, `common_part` and `lower` need.
2. **Raised c.** Let the block use e+δc and a_s+δc·w₀, with the budgets of the unraised numbers. The theorem then holds with the functions h°, a_s° of the constant c−δc: these are larger by δc and δc·w₀, and (H7) and (H10) stay true: a larger e or a_s makes them easier. (0 ≤ δc < c: *test* `cells/leaf_setup.py:182`.) If the blocks have different δc, a smaller c is allowed for all, since |∇s|², |s|² ≥ 0 and w₀ > 0.
3. **Mirror image.** If all numbers of −ι are those of ι, α_{−s,−l} = α_{s,l}, the table of block −l is a ↦ w(−a) for the table w of block l, and K₀, w_j, ρ, M are conjugate, then 𝓔_{−l} at the conjugate unknowns equals 𝓔_l. So the sum over |l| ≤ top is 𝓔₀ + 2Σ_{l≥1}𝓔_l. *One exception does no harm:* y₀, y₁, y₂ and the near part of (−n,−l), if formed by the program, can differ from those of (n,l) in the last digits, because the terms are added in the opposite order. Both satisfy (H8). The leaf of −l is not computed, so its formula takes the y of (n,l) (`cells/leaf_data.md`, `CellBlock.mode`, "Mirror image"). *Equal numbers:* `cells/leaf_data.md`, `mode`; `cells/cell_form.md`, `K0_for` (b). Shares: `assembly/index_checks.md`, `check_summaries_shares`, last paragraph but one of Concludes. Tables: `check_summaries_w_alpha` on the same page takes the maximum over a and −a, so (H9) holds with the blocks −l included.
4. **Uncoupled cells.** If all harmonics have a₁ = 0, no term of 𝓔_l joins two values of n, except through the common columns κ, ζ, η. So 𝓔_l is the sum of the formulas for single n. The program also makes one member for each n, but it puts the whole block of the added columns with each other into one member (`hold_owner`, `cells/elimination.py:415-419`). So only the sum of the members is known to lie below 𝓔_l; a single member need not lie below the formula for its n.

## 9. Where the rounding meets the theorem

- **The matrices.** `cells/cell_form.md`, `assemble`, conclusion 4: the value of the stored balls is at most 𝓔_l, with the numbers that the caller gave, read as exact numbers. `cell_form`, conclusion 1: the returned pair lies below sup_u inf_y 𝓔_l, if its diagonal is finite. Conclusion 2, with `frequency_form`: w\*M(ω)w ≤ inf_y 𝓔_l for w = (z, u); the supremum over u follows in `cells/elimination.md`, `FrequencyForm.block` and `blocks` (end of section 5). Then `cells/block_leaves.md`, `CellLeaves.run`, and `cells/block_zero.md`, `complex_leaves` and `real_leaf`, go on to the leaves. The factors c₁ and c₃ of a band label are above 10⁻²⁰¹ in a run that ended with PASS, so their rounding upwards is not lost near 0 (`checks/underflow.md`, `cell_range`, conclusion 9; `cells/cell_form.md`, `_xk_diagonal`).
- **The numbers.** (H2) to (H11) are inequalities between held numbers, without rounding. The pages named there conclude them in this form. So a rounded budget needs no further margin here.
- **The geometry.** The exact matrices S̃, Ṽ, 𝐄, 𝐄_ω, 𝐓, G_i, Γ_i are enclosed by the balls of `cells/cell_geometry.md`. K₀, w, ρ, M are the stored matrices, taken as exact.

## 10. What is not covered

- *The whole form.* 𝓕 = Σ_KJ_K + the integral over the outside of the square, and this integral is ≥ 0: `ExteriorForm.md`, (a) to (c). Not shown on either page: that the form of the main theorem is 𝓕, with these five functions, for fields with equal traces on common sides; that the pressure moments cancel; what happens at z = 0; unknowns that are removed.
- *That o_ι ≥ 0* on a cell.
  - |l| ≤ top: then n ≠ 0, because all labels with n = 0 and |l| ≤ top are resolved. The integrand is ≥ 0 at each point where (P) holds (`exterior/labels.md`, Notation, "What (P) is for"). That (P) holds: `exterior_labels`, conclusion 1.
  - |l| > top, all n, also n = 0: `weights/tail.md`, `tail_tests`, conclusion 3 (for n = 0 with k₀ = 0), with the charges of `cells/suprema_stage.md`, `charges_table`, 3, and h° ≥ 0 (*data check* `checks/clauses.py:873`). That the integrand is then ≥ 0 at each point is step 3 of `ExteriorForm.md`, here with the ℓ of the cell and with ch₀, ch₁, ch₂ taken off. There is no γ_D, since |l| > top ≥ l_b.
  - That no label is forgotten: `assembly/label_cover.md`, `uncovered`, 1.
  - The inequality with the constant 2 for n = 0 is not used on a cell. It belongs to the outside (`ExteriorForm.md`, steps 4 and 5).
- *The credits at the plane z = 0* need more than o_ι ≥ 0. For some labels with |l| > top the last matrix uses that o_ι is at least the integral of b|v_ι|² over a rectangle in the cells, with a number b ≥ 0: `plane/admissible_charge.md`, `admissible_charges`, conclusions 2 and 2a; that no part is used twice: `assembly/index_checks.md`, `check_partner_credit` (*test* `assembly/index_checks.py:1443-1543`). The o_ι of section 5 is the right one for this: values at the point, κ°, and no γ_D, since |l| > top ≥ l_b.
- That the global leaf pays (B_K+¼Z_K)|κ|² for all cells: `cells/global_leaf.md`, `cells/charges.md` (`global_coefficients`).
- That the forms of the leaves are positive, how y, ξ, u are eliminated, and how the blocks l and −l are weighted in the final system.
- That the program forms the ten amounts with these signs and factors: `cells/cell_form.md`, `assemble`, conclusion 4, with a proof by hand. The program encloses the amounts 1, 2, 3 and the second sum of amount 4. It lies below the first sum of amount 4, because the factors are rounded upwards. The proof uses that with a harmonic a the list has −a, with the conjugate fields, and that S_a is symmetric (*tests* `cells/suprema.py:180-184`, *data check* `count/models_check.py:119-122, 140-141`). Section 4 was compared with that page and with the lines named there; the writer of that page compared the ten amounts once more and found the same terms.

## Open

- **[warning]** (H5): the errors of the holds can be missing on a cell at the edge of the support. By row 3 of `LIMITS.md` this does not occur on this data.
- The pages that supply (H1) to (H12) keep their own remarks. They are not repeated here. The stages `holds` and `cell_models` also rest on the standing assumption on the matrix products of cuBLAS (`Assumptions.md`, section 5; P4).
- The four small places changed at the very end (see State) have only one reader.
- The hypotheses (H1) to (H12) are assumptions of the Lean theorems. Where a function named in section 6 has a theorem in Lean, no theorem yet puts its conclusion into the form of the hypothesis here. This join stays by hand, by decision: each hypothesis collects conclusions of several of the 16 pages of the table about different arrays, and most of the work would be to say that the arrays of one stage are those of the next, which is a reading of the program and not mathematics. One theorem of moderate length does not do it. The functions, by `FUNCTIONS.md` on 31 December 2026:

| hypothesis | page | function has a theorem in Lean | no theorem in Lean |
|---|---|---|---|
| (H1) | `cells/cell_geometry.md` | `_tests`, `_energies` | `_construct_theta`, `_own_rows` (Lean has a part) |
| (H2) | `weights/tail.md`, `cells/leaf_setup.md`, `cells/mode_weights.md`, `checks/mode_rule.md` | `coefficient_bounds`, `tail_enclosures`, `tail_tests` | `weights`, `mode_rule_tests`, `ModeWeights` |
| (H3) | `cells/charges.md`, `cells/leaf_data.md`, `count/models_check.md` | `field_constants` | `cell_suprema`, `check_cell` |
| (H4) | `models/stage.md`, `checks/clauses.md`, `checks/mode_rule.md` | none of those used | `merge`, `side_conditions`, `mode_rule_tests` |
| (H5) | `holds/merge.md`, `models/stage.md`, `cells/columns.md`, `holds/enclosures.md` | none of those used | `merge_parts`, `_hold_checks`, `joined_columns`, `read_true_fields` |
| (H6) | `cells/charges.md`, `cells/leaf_data.md` | `mode_charges`, `_mode` | none |
| (H7) | `cells/budgets.md`, `cells/leaf_data.md` | `tail_budgets` | `lower` |
| (H8) | `cells/leaf_data.md`, `cells/columns.md` | `yg`, `yg_split` | `split_bounds_sums`, `_reach` |
| (H9) | `assembly/index_checks.md` | none of those used | `check_summaries_shares`, `check_summaries_w_alpha` |
| (H10) | `cells/budgets.md`, `cells/charges.md`, `cells/leaf_data.md` | `band_weights`, `band_charges` | `band`, `band_of` |
| (H11) | `cells/charges.md`, `cells/leaf_data.md` | none of those used | `free_numbers`, `mode` |
| (H12) | `cells/band_closing.md`, `cells/columns.md`, `assembly/index_checks.md` | `closing_factor` | `column_data`, `port_matrices`, the checks of the index |

- The example of the hypotheses in Lean (`Audit/Common/CellForm/Check.lean`) has no axis cell, no long part, no differences between the profile and the model, and no field with a gradient. So Lean does not show that the hypotheses can hold together in these cases. That a basis in r exists on an axis cell, as (H1) asks, is not shown in the Lean of this page. `Bases.exists_` (`Audit/cells/CellGeometryBases.lean`) gives polynomials that are orthonormal for the weight r; no theorem joins it to the hypothesis here.
