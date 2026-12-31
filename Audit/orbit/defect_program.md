# orbit/defect_program.py

A field of the program is a finite sum of modes in two angles. The amplitudes are given by stored scalars: on each cell of a grid they are polynomials times simple factors.
This file turns the scalars into the amplitudes that all integrals and suprema use: velocity, curl, gradient, curl curl and the linear part of the profile equation. Each such amplitude is called a *slot*.
It writes the formulas (`DefectFormulas`, `slot_program`), counts their polynomial degree (`slot_degrees`), and evaluates them as balls at the nodes of a Gauss rule (`evaluate_batch`).
The results go to `orbit/box.py`, `orbit/torus.py`, `orbit/suprema.py`, `defect/projected.py` and the folder `adjoint/`.
No range monitor runs here. Losses of very small numbers are paid by the radii of the balls.
All formulas were compared with the exact mathematics by hand. The jets, the divergence, curl, curl curl, gradient and the table of degrees were also compared by a separate calculation (symbolic, or with test functions at one point). That calculation does not use the program.
**State.** No proof is outstanding on this page. The copy to the card rests on documents (`Audit/Common/Assumptions.md`, section 8, L12; their limits: page `orbit/cell_grid.md`, `on_card`). Settled by sources: writing with a repeated place (N16 there), `float` of a fraction (L10) and `float` of an Arb number (L3, through the tables).

## Notation (used by all sections)

- u = 2⁻⁵³. RN is rounding to nearest. ":n" means line n of this file.
- A *ball* (h, l, r) *encloses* z as in `Audit/Common/Words.md`, section 2. In particular l is small, and nothing is claimed if r is not finite.
- *Caller* as supplier also stands for the contract of a function that is called.
- **Variables.** R = |y| = L₀t/(1−t) with 0 < t < 1, s = 1−t, x = cos θ, q = 1−x², d(t) = L₀²t² + r_c²s². D = R∂_R = ts∂_t, and ∂ is the derivative in x.
- **Keys.** A key is a pair (k₁,k₂) of whole numbers; k = m(k₁+k₂) is its azimuthal number, w = k₁−k₂ its frequency. The *type* is 1 if k ≠ 0 and 0 if k = 0.
- **Phase.** K = βR²/(R²+r_c²) and Z₀ = β−K. χ is the cut-off, κ the change of the rotation number. Θ is the function of R with DΘ = K + κχ, that is Θ = (β/2)·ln(1+R²/r_c²) + κ∫₀^R χ dR′/R′. A scalar f of a key stands for f(t,x)·e^{i(wΘ+kφ)}. All slots are given without this factor.
- **Vectors.** (A, B, C) stands for (A e_R + √q B e_θ + √q C e_φ)·e^{i(wΘ+kφ)}. So the squared length is |A|² + q(|B|²+|C|²).
- **Λ** is the linear part from scaling and time: Λf = ½(f + Df) − (i/2)w(β+κ)f for the full scalar f, and the same for each component of a vector. The last term is the time derivative of a mode. That the fields depend on time in this way belongs to their definition in the paper; it is not examined here.
- **Family.** All scalars with the same *signature*: name, basis in t, basis in x, exponents (e₀,e₁), powers (b₁,b₂), type. Its scalar for one field and one key is t^{e₀}s^{e₁}x^{b₁}q^{b₂}·P, where P = Σ c_{il}B_i(t)N_l(x) is a polynomial on each cell.
- **Valid tuple.** (n_t, p_t, p_s, p_d, n_x, p_y, p_v) is *valid* for g on a cell if g = G(t,x)·t^{p_t}s^{p_s}d(t)^{−p_d}(1−x)^{p_y}(1+x)^{p_v} with a polynomial G of degree at most n_t in t and n_x in x. Every tuple is valid for g = 0.
- **Class** of a cell: 0 if χ = 0 on it, 1 if χ = 1, otherwise 2. *Computed and tested at `orbit/cell_grid.py:125-131`.* Without a cut-off every cell has class 0 (`orbit/cell_grid.py:106`).
- A failed test means that the call gives no result and the stage stops.

## `DefectFormulas.__init__` (lines 73-100)

Exact. It makes the formal expressions that the other methods use: iw(K+κχ), iw·D(K+κχ), iw·D²(K+κχ), iw(Z₀+κ(1−χ)), further ik, 1/R and 1/q. For type 0 the number ik is the exact 0. The option `mv` says how κ enters. *False:* κ = 0. *True:* κ is a formal variable, and each expression is a polynomial in κ. *"ball":* κ is a ball, and every statement holds for each κ in it. The class of the cell decides about χ: for class 0 and 1 the four numbers (χ, Dχ, D²χ, 1−χ) are the exact numbers (0,0,0,1) and (1,0,0,0), for class 2 they are four symbols.

*Assumptions.* The balls that `evaluate_batch` puts in for the symbols enclose x, q, R, K, DK, D²K, Z₀ (*caller* `orbit/cell_grid.py:208-249` with `orbit/cell_grid.py:45-69`), χ, Dχ, D²χ, 1−χ (*caller* `orbit/cell_grid.py:230-238`), the allowed κ (*caller* `orbit/cell_grid.py:224-229`; the centre of this ball is 0, because no line of the program sets another one; its radius is the bound of the grid for κ, and 1 for the one call inside `adjoint/norms.py:182-191`), and w, k, 1/k (*caller* `number_keys`). `chi_class` is the class of the cell on which the formulas are used (*caller* `orbit/box.py:62`, `orbit/torus.py:186-188`, `adjoint/adjoint_defect.py:183`).

*Used by* :224, and by the derived class at `adjoint/adjoint_defect.py:155`. On a cell of class 0 the number κ occurs only in iw(Z₀+κ(1−χ)), so only in the time derivative; `orbit/box.py:250-252` tests this again for the tangents. Nothing is open.

## `DefectFormulas.jets` (lines 102-126)

Exact. For one name it returns a table with 7 rows and 4 columns of formal expressions. Let f be the **sum** of the scalars of all families with this name (one key, one field), whatever their bases, exponents and powers are. Let F = e^{iwΘ}f. The entry in row a and column b is e^{−iwΘ} times ∂^b of

| row a | function | largest power of κ |
|---|---|---|
| 0, 1, 2, 3 | F, DF, D²F, D³F | a |
| 4 | ΛF | 1 |
| 5 | D(ΛF) | 2 |
| 6 | R⁻¹Λ(RF) | 1 |

If no family has this name, every entry is the exact 0, which is then the right value. On a cell of class 0 the rows 0 to 3 do not contain κ.

*Assumptions.* The symbol with the numbers (n, a, b) stands for ∂^b of row a of the scalar of family n without phase; the rows are f, Df, D²f, D³f, (f+Df)/2, D(f+Df)/2, f+Df/2 (*caller* `evaluate_batch`, with the tables of `basis_table_on_cell`, `orbit/tables.py:163-180`, whose section concludes these rows). DΘ = K+κχ and K+Z₀ = β (*caller* `__init__`).

*Why.* Θ does not depend on x, so ∂^b passes through the phase. With p = iwDΘ one has e^{−iwΘ}D(e^{iwΘ}f) = Df + pf. This three times gives rows 1 to 3. In row 4 the two terms ½iw(K+κχ)f and −½iw(β+κ)f add up to −½iw(Z₀+κ(1−χ))f. Row 5 is D of row 4. Row 6 follows from D(RF) = R(F+DF).

*Used by* :139, 148, 210; `adjoint/adjoint_defect.py:53-56, 116`. Nothing is open.

## `DefectFormulas.dx_q` (lines 128-132)

Exact. For a table F of `jets` or of `spherical` it returns the expression ∂^b(q·F_a) = q∂^bF_a − 2bx∂^{b−1}F_a − b(b−1)∂^{b−2}F_a. This is the product rule for q = 1−x², whose third derivative is 0. *Assumption:* the table has a column b. The tables of `jets` have the columns 0 to 3, those of `spherical` only 0 to 2 (*caller:* tables of `jets` with 1 ≤ b ≤ 3 at :144, 149, 153; the table of C from `spherical` with b = 1 at :169 and b = 2 at :197, and the same at `adjoint/adjoint_defect.py:86, 102`). *Used by* :144, 149, 153, 169, 197; `adjoint/adjoint_defect.py:86, 102`. Nothing is open.

## `DefectFormulas.spherical` (lines 134-154)

Exact. It gives the velocity (A, B, C) of a mode from the stored scalars.

| type | A | B | C |
|---|---|---|---|
| 1 (k ≠ 0) | u_r | u_theta | (i/k)·((D+2)A − ∂(qB)) |
| 0 (k = 0) | −∂(q·psi) | −(D+2)psi | R·omega + swirl |

*Outputs.* Three tables with the entries D^a∂^b of A, B, C for a, b = 0, 1, 2, and the triple ΛA, ΛB, ΛC. All are without the phase factor, and with the phase in every derivative.

*The divergence is exactly 0.* It is R⁻¹ times (D+2)A − ∂(qB) + ikC. For type 1 this vanishes by the choice of C. For type 0 one has ik = 0, and (D+2)A − ∂(qB) = −(D+2)∂(q·psi) + ∂(q(D+2)psi) = 0. This holds for all stored coefficients, so no test of the data is needed for it.

*Assumptions.* Names and types fit together: "u_r" and "u_theta" only for type 1; "psi", "omega", "swirl" only for type 0 (*test* `data/read.py:378`). The type is 1 exactly if k₁+k₂ ≠ 0 (*caller* `data/read.py:388`), and m ≥ 3 (*test* `data/read.py:183`), so 1/k is formed only for k ≠ 0. The entries of the tables are those of `jets`. In the last row of type 0 the program uses Λ(R·omega) = R·(row 6 of `jets`).

*Used by* :168; `adjoint/adjoint_defect.py:84`. Nothing is open.

## The velocity as a field in space

This section belongs to no function. It is a theorem about the fields that the reader accepts, with its proof by hand (no Lean). The cells know a field by its amplitudes in (t, x). Other pages need the field on ℝ³: how smooth it is, how fast it decays, that its divergence is 0. The clauses of the tests that are needed are named; none is missing.

**Given.** A field read by `half_domain` (`data/read.py:343-355`) with `extra_decay` = δ ≥ 0, without its pressure: δ = 0 for the state, the second model and the tangents, 1 for the forces, 2 for the adjoints and pins. κ is a real number, and κ = 0 if there is no cut-off. F is the velocity of `spherical` at a fixed time, summed over all keys, also the keys −k. "Conclusion n" of the reader means `data/read.md`, `_half_families`.
- (g1) *Mesh.* In t the breaks go from 0 to 1. In x they go from −1 to 1, are symmetric, and 0 is one of them. On each closed cell each S is a polynomial in t and x. *Test `data/read.py:143-173`; `orbit/bases.md`, `hermite_values`.* The cells here are those of the common refinement of the breaks of all scalars and of the knots of χ.
- (g2) *Smooth amplitudes.* ∂_t^a∂^b S is continuous on 0 ≤ t ≤ 1, −1 ≤ x ≤ 1 for a ≤ a₀, b ≤ b₀, with (a₀,b₀) = (2,1) for u_r, (1,2) for u_theta, (2,2) for psi, (1,1) for omega and swirl. *Test :395 there: the depths are at least (3,2), (2,3), (3,3), (2,2), (2,2). A function of depth ν has ν−1 continuous derivatives (`orbit/bases.md`, `hermite_values`). Across x = 0: the scalar of a pair of different keys is one spline on −1 ≤ x ≤ 1; for the other keys the jets at x = 0 fit, conclusion 4 (test :405-414).* A term constant in x is g(t)·x in psi, with depth 3 or constant in t (*test* :390-392, 438).
- (g3) *Decay.* e₁ ≥ 1+δ, and e₁ ≥ 2+δ for omega. *Test :429-433; conclusion 8.* All exponents are whole numbers ≥ 0.
- (g4) *Origin.* On the first cell in t each S is t^v times a polynomial in t (`data/read.md`, `_Family.close`, 6), and e₀+v ≥ 2, except for omega and the term constant in x, where e₀+v ≥ 1. *Test :434-439; conclusion 9.*
- (g5) *Axis.* The power k_q of q is ≥ 2 for u_r and u_theta. *The same test.*
- (g6) *Constants.* m ≥ 3, L₀, r_c > 0, all finite. *Tests `data/read.py:183, 239`, `data/format.py:96`.*
- (g7) *Cut-off.* χ is a function of t of class C² with values in [0,1]; it is 0 on the first cell. *Test `orbit/cell_grid.py:113-131`.* (The test looks at the first cell of the grid, which can be shorter. But χ is one polynomial up to its first inner knot, so it is 0 up to there.)

The tests (g1) to (g5) run each time `half_domain` reads a field, so in the stage that uses it. Of (g6), m ≥ 3 and L₀, r_c > 0 are tested there too; that the constants are finite is tested in the stage `format`, not by the reader. The stage `format` tests (g2) to (g5) once more for δ = 0 (`data/read.py:469-537`, `data/field_guards.py:21-43`, `data/format.py:64-90`); it does not test all of (g1).

**Concludes.** Put F(0) = 0. M is a constant that depends on the data and κ, not on the time; it may change from line to line.
1. *First derivatives.* F is continuously differentiable on all of ℝ³, also on the breaks, on the axis and at the origin. ∇F is Lipschitz on every bounded set.
2. *Second derivatives.* The breaks, the axis and the origin have volume 0. At all other points F has second derivatives, and they are the ones that the formulas of the cell give. They are also the second derivatives of F in the sense of distributions: no part of these sits on a break, on the axis or at the origin.
3. *Decay.* |∇ⁿF| ≤ M(1+R)^{−1−δ−n} for n = 0, 1, 2 (for n = 2 at the points of 2).
4. *Divergence.* div F = 0 everywhere.
5. *Half turn.* Let H(y₁,y₂,y₃) = (y₁,−y₂,−y₃). Then F(Hy) = H F(y). In the coordinates H is (x, φ) → (−x, −φ).
6. *Norms.* ‖∇F‖₂ = ‖curl F‖₂ < ∞, and −ΔF = curl curl F at almost every point.
7. *Supremum.* Let v be any real vector field on ℝ³ in L⁶ with ∇v and Δv in L². After a change on a set of volume 0, v is continuous and tends to 0 at infinity, and (sup|v|)² ≤ ‖∇v‖₂‖Δv‖₂/(2π). F is such a field.

Conclusions 1 to 7 hold also for a finite sum of such fields with real factors, with the smallest δ in 3. So they hold for d = W₀ − W^s, and for W₀ + Σq_iW_i with any κ.

**Why.**
*Step 1. The amplitudes.* Call a function h(t,x) on 0 < t < 1, −1 ≤ x ≤ 1 *good* if
 (i) h, Dh, ∂h are continuous; (ii) on each closed cell (without t = 0 and t = 1) h has continuous derivatives up to order 2; (iii) |D^a∂^b h| ≤ M·t²s^{1+δ} on each cell for a+b ≤ 2.
Sums of good functions, and products with polynomials in x, are good.
- *The phase.* K = βL₀²t²/(L₀²t²+r_c²s²) is smooth on 0 ≤ t ≤ 1, because the denominator is > 0. So DΘ = K+κχ is of class C² and bounded, with its derivatives by D up to order 2 (g7). Hence e^{iwΘ} has three continuous derivatives by D, all bounded, and it does not depend on x.
- *The factors t, s.* D = ts∂_t gives Dt^e = e·s·t^e and Ds^e = −e·t·s^e. So D keeps a power of s as a factor, and on the first cell it keeps the factor t^{e₀+v}. On the other cells t is ≥ a number > 0. ∂ changes neither t nor s.
- *Type 1.* By (g5) write A·e^{iwΘ} = q²a, B·e^{iwΘ} = q²b. By (g2) D^i∂^j a is continuous for i ≤ 2, j ≤ 1, and D^i∂^j b for i ≤ 1, j ≤ 2. As ∂(q³b) = q²(q∂b − 6xb), one has C·e^{iwΘ} = q²c with c = (i/k)((D+2)a − q∂b + 6xb). For Dc and ∂c one needs D²a, D∂a, D∂b, ∂²b and lower ones: all are continuous. So a, b, c satisfy (i). (ii) holds since S and χ are polynomials on a cell. (iii) is (g3) and (g4).
- *Type 0, without the term constant in x.* A = −∂(q·psi) needs for DA, ∂A the derivatives D∂, ∂² of psi; B = −(D+2)psi needs for DB, ∂B the derivatives D², D∂. All are continuous by (g2). C = R·omega + swirl with R = L₀t/s: this gives omega one more factor t and takes one factor s, so (g3) and (g4) give t²s^{1+δ} here too. So A, B, C, with the phase, are good.
- *The term constant in x.* psi = x·g(t), g with the phase. A = −(1−3x²)g and B = −x(D+2)g. As D²g is continuous, (i) and (ii) hold for all t > 0, and Step 2 uses only these. (iii) holds for t ≥ t₁, the end of the first cell; for t < t₁ see Step 4.

*Step 2. Away from the origin.* On ℝ³ without the origin R, t = R/(R+L₀), x = y₃/R and e_R = y/R are smooth, also on the axis. And √q e_θ = x e_R − e_z, √q e_φ = e_z × e_R. So a mode is
 [A e_R + B(x e_R − e_z) + C e_z×e_R]·e^{iwΘ}·e^{ikφ}, times a number of modulus 1 that depends on the time.
For k = 0 the last factor is 1. For k ≠ 0 Step 1 leaves the factor q²e^{ikφ} = ρ⁴e^{ikφ}/R⁴ with ρ² = y₁²+y₂². The function ρ⁴e^{ikφ} of (y₁,y₂) is smooth for ρ > 0 and homogeneous of degree 4. Its derivatives of order j ≤ 3 are homogeneous of degree 4−j > 0, so they are continuous and 0 at ρ = 0. So it is of class C³, **for each whole number k**; more powers of q only give smooth factors. Together: F is a finite sum of terms
 (1) h(t,x)·P(y), h good, P of class C² away from the origin and homogeneous of degree 0.
- *First derivatives.* ∇h = R⁻¹[(Dh)e_R + (∂h)(e_z − x e_R)]. By (i) this is continuous, across a break in t, across a break in x, at x = 0 and on the axis x = ±1. Near x = ±1 each S is a polynomial in x, so h can be continued a little past x = ±1 with the same properties, and the chain rule holds on the axis too. So F is C¹ away from the origin.
- *Second derivatives.* On a line parallel to an axis of the (t,x)-plane Dh and ∂h are continuous, with a derivative that is continuous on each closed cell and bounded on 0 < t′ ≤ t ≤ t″ < 1. So the fundamental theorem of calculus holds across the breaks, and Dh, ∂h are Lipschitz there. Hence ∇F is Lipschitz on every compact set without the origin. By Rademacher's theorem a Lipschitz function has a derivative at almost every point, and this is its derivative in the sense of distributions. The breaks are finitely many spheres and cones (x = 0 is a plane), and the axis is a line: volume 0. At all other points the derivative is that of the cell.

*Step 3. Size.* An n-th derivative of P is homogeneous of degree −n, so it is ≤ M·R^{−n} for n ≤ 2. With the formula for ∇h, used twice, and (iii), for each term of (1), except the one constant in x where t < t₁:
 (2) |∇ⁿ(hP)| ≤ M·R^{−n}·t²s^{1+δ}, n = 0, 1, 2.
As s = L₀/(R+L₀) and t ≤ 1, this is conclusion 3 for R ≥ 1. As t ≤ R/L₀, it is ≤ M·R^{2−n} for R ≤ 1.

*Step 4. The origin.* Let R₁ be the radius of the first break in t. For R < R₁ one has χ = 0, so Θ = (β/2)ln(1+R²/r_c²). In the term psi = x·g the function g is there t·(a polynomial in t)·s^{e₁}·e^{iwΘ}, by (g4). So it is a smooth function of R up to R = 0 with g = c₁R + R²g₁(R), g₁ smooth. The part x·R²g₁ gives good A, B on this cell. The part psi = c₁xR gives A = −c₁R(1−3x²), B = −3c₁Rx, C = 0, that is
 −c₁R[(1−3x²)e_R + 3x(x e_R − e_z)] = −c₁(y − 3y₃e_z) = c₁(−y₁, −y₂, 2y₃).
This is linear in y (for a real field after adding the key −k). So F = Ly + G(y) for 0 < R < R₁, with a matrix L, and by (2) |G| ≤ MR², |∇G| ≤ MR, |∇²G| ≤ M. With G(0) = 0 the first bound gives that G has the derivative 0 at the origin, and the second one that ∇G is continuous there. By the third one and Step 2, ∇G is Lipschitz with one constant along almost every segment of a given direction that does not meet the origin; by continuity of ∇G it is so along every segment. This gives 1 and 2 at the origin, and 3 for R < R₁, where 1+R is bounded. For R ≥ R₁ the bound (2) holds for all terms and gives 3. A Lipschitz function has no part of its derivative at a point.

*Step 5. Divergence.* Off the breaks, the axis and the origin div F = 0 (section `DefectFormulas.spherical`). By 1 div F is continuous. So it is 0 everywhere.

*Step 6. Half turn.* At a fixed time the angles are α₁ = mφ+τ+Θ, α₂ = mφ−τ−Θ. H keeps R and gives (α₁,α₂) → (−α₂,−α₁). By conclusion 3 of the reader the full scalars satisfy f(Hy) = σf(y), with σ = 1 for u_r and σ = −1 for u_theta, psi, omega, swirl. D keeps this sign; ∂ and ∂_φ change it. So the full A has the sign 1 and B, C have the sign −1, in both types (in type 1 the number 1/(ik) in C stands for the inverse of ∂_φ). And e_R(Hy) = H e_R(y); x e_R − e_z and e_z × e_R go to −H of themselves, because He_z = −e_z and H is a rotation. The two signs cancel in each term.

*Step 7. Norms.* By 1 and 2 the vector field J = (F·∇)F is locally Lipschitz, and at almost every point |∇F|² − |curl F|² = Σ∂_iF_j∂_jF_i = div J − (F·∇)div F = div J. The divergence theorem for Lipschitz fields on the ball |y| ≤ R gives at most 4πR²·M(1+R)⁻¹(1+R)⁻², and this tends to 0. The norms are finite, since |∇F|² ≤ M(1+R)⁻⁴. The second formula is curl curl F = ∇div F − ΔF.

*Step 8. Supremum.* v̂, the Fourier transform of v, is a tempered distribution, and ξ₁v̂, ξ₂v̂, ξ₃v̂ and |ξ|²v̂ are in L² since ∇v and Δv are. So away from ξ = 0 it is a function V, and |ξ|V and |ξ|²V are in L². For a > 0 by Cauchy and Schwarz
 (∫|V|dξ)² ≤ ∫dξ/(|ξ|²(|ξ|²+a²)) · ∫|ξ|²(|ξ|²+a²)|V|²dξ = (2π²/a)(‖Δv‖² + a²‖∇v‖²).
So V is integrable, and u(y) = (2π)^{−3/2}∫V e^{iξ·y}dξ is continuous and tends to 0 at infinity (Riemann and Lebesgue). The transform of v−u lives at the point ξ = 0 only, so v−u is a polynomial. A polynomial that is not 0 has modulus ≥ ε for some ε > 0 on a set of infinite volume; there |v| ≥ ε/2 far out, against v ∈ L⁶. So v = u, and |v(y)|² ≤ (2π)⁻³(2π²/a)(‖Δv‖² + a²‖∇v‖²). With a = ‖Δv‖/‖∇v‖ this is ‖∇v‖‖Δv‖/(2π). If one of the two norms is 0, then V = 0 and v = 0. F is in L⁶ and ∇F, ΔF are in L² by 3. **Without "v in L⁶" the statement is false:** take v constant and not 0.

*Sums.* 1 to 5 are linear, and the proofs of 6 and 7 use only 1 to 4. ∎

*A trial by program.* For made-up scalars with exactly the least depths and exponents of (g2) to (g5), with a cut-off, F and its first derivatives were computed as a field in space with 50 digits. The divergence was 0, the gradient did not jump on breaks in t and x, on the axis and at the origin, R|F| and R²|∇F| stayed bounded up to R = 10⁸, and F(Hy) = HF(y). In a second trial the second differences stayed bounded near the axis and near the origin, and so did R³|∇²F| up to R = 10⁷. This is a check, not a proof.

*Used by* `adjoint/second_model.md` (`second_model_distance`), `adjoint/adjoint_defect.md` (`dual_norm_bounds`), `defect/defect.md`, `bounds/second_model_summary.md`, `final.md` (`last_inequalities`). Not in Lean.

## `DefectFormulas.slots` (lines 156-215)

No number is rounded here. Many contracts rest on the meaning of the slots, so the function is written like a contract function.

**Assumes.**
- The jets and the velocity are as in the sections above. *Caller: `jets`, `dx_q`, `spherical`.*
- The formulas are used only where R > 0 and q > 0. *Caller: a Gauss node lies inside its cell (`orbit/tables.py:85-91`), and the cells lie in [0,1]×[0,1] (`orbit/cell_grid.py:95-100`).* If a ball for R or q contained 0, the radius of 1/R or 1/q would not be finite and nothing would be claimed.
- `kind` is one of "v", "R", "RL", "CL", "G", "vG", "RA". *Caller: `orbit/box.py:237-239, 265, 633, 659, 675, 811, 815, 963, 964, 1009, 1106, 1126`; `orbit/suprema.py:51` with "v" or "vG" (`defect/defect.py:456, 459`, `adjoint/second_model.py:211`); `orbit/suprema.py:152`; `orbit/torus.py:185`; `adjoint/norms.py:74`; `adjoint/second_model.py:98`.* The letters "R" and "C" use the same slot numbers; no caller gives both.

**Concludes.** One output, a list of triples (slot, power of κ, expression); nothing is changed. The value of a slot is the sum over the powers p of κ^p times the expression. If κ is a ball or 0, the only power is 0, written as the empty tuple. **A slot, or a power, that is not in the list is exactly 0.** For each key and field, without the phase factor:

| letter in `kind` | slots | meaning |
|---|---|---|
| R or v | 0, 1, 2 | the velocity (A, B, C) |
| R | 3, 4, 5 | R·curl of the velocity, as a vector (·,·,·) of the notation |
| C | 0-8 | A, DA, ∂A, B, DB, ∂B, C, DC, ∂C |
| C | 9, 10, 11 | ikA, ikB, ikC |
| G | 20-28 | nine numbers g with R²·(squared length of the gradient) = Σ g̃, where g̃ = q·abs(g)² for 21, 22, 23, 24 and abs(g)² for the others |
| A | 15, 16, 17 | curl curl of the velocity, as a vector |
| L | 12, 13, 14 | Λ(velocity) + curl curl(velocity) + ∇(pressure), as a vector |

- The gradient numbers are in this order: DA, DB, DC, ∂A+B, ikA/q−C, xB+A−q∂B, xC−q∂C, ikB−xC, ikC+A+xB. The factor q for 21 to 24 is the one used at `orbit/suprema.py:34`.
- Since the divergence is 0, curl curl is minus the Laplacian.
- If a batch contains only the pressure, "L" gives ∇(pressure) alone, and no other slot is present. The pressure enters no slot except 12, 13, 14.
- Powers of κ: at most 1 for the velocity itself (slots 0, 1, 2 of the letters R and v), at most 2 for the other slots up to 11 and for 20 to 28, at most 3 for 12 to 17. (For the letter C the slots 0, 3, 6 and 9 to 11 also have at most 1.) So the product curl × velocity has at most κ³. On a cell of class 0 only 12, 13, 14 contain κ, at most to the first power.
- For type 0 the expressions with ik are left out, which is right because k = 0.

**Computes.** With c = R·curl: c = (−∂(qC) − ikB, ikA/q − DC − C, DB + B + ∂A). Then R²·curl curl = (−∂(qc₃) − ikc₂, ikc₁/q − Dc₃, Dc₂ + ∂c₁). R·∇P = (DP, −∂P, ikP/q).

**Why.** *Powers of κ:* row a of `jets` has at most κ^a for a ≤ 3. The velocity uses the rows 0 and 1, the curl and the first derivatives the rows up to 2, the second curl the rows up to 3; of the rows with Λ only 4, 5 and 6 occur, with at most κ². *Formulas:* these are the formulas of vector calculus in spherical coordinates, with ∂_θ = −√q∂ and the factor √q taken out of the second and third component. In the second curl the vector is c/R, and D(c/R) = (Dc − c)/R removes the terms without derivative.

**Used by.** `slot_program` (:224). The folder `adjoint/` replaces this method by its own (`adjoint/adjoint_defect.py:45-125`).

**Open.** Nothing.

## `slot_program` (lines 218-236)

Glue, but other pages name it as supplier of three properties.

**Assumes.**
- Two calls with the same type, names in the same order, kind, form of κ and class need the same formulas. *Caller: `jets` and `slots` read only the name and the position of a family (:108, :167).*
- *Global switch.* The formulas are compiled with the value that `keep_low_parts` has at the first call for these arguments; a later change of the switch does not change a stored entry. *Nothing is needed about its value, see `evaluate_batch`.*

**Concludes.** The output is an entry with four parts; it is also kept in a table for later calls.
1. The compiled formulas. Their outputs are the expressions of the list in part 2, in the same order, each turned into a complex number.
2. The list of `slots`. Each expression in it is complex. *Test :228.*
3. For each family n and each order b of ∂ the sorted rows a that occur in some formula. A jet that is not listed is not needed.
4. An empty table, which `slot_degrees` fills.

If the list were empty, part 1 would be missing. For the batches of `cell_batches` this does not happen: each has at least one family, and each name gives a slot that is not formally 0. In the other case `evaluate_batch` would stop with an error.

The table of entries is shared with `orbit/box.py` and `orbit/torus.py`. Their keys begin with a word, those made here with 0 or 1, so no entry is taken for another one.

**Computes.** Nothing numerical.

**Why.** Reading.

**Used by.** `orbit/box.py:62`; `orbit/torus.py:188`. The lists are read at `orbit/box.py:65, 86`, `orbit/torus.py:191`, `defect/projected.py:287`.

**Open.** Nothing.

## `slot_degrees` (lines 239-265)

It computes with whole numbers only. It decides how many nodes the Gauss rules have, and in several stages nothing would notice a degree that is too small. So it is written like a contract function.

**Assumes.**
- `entry` was made for these families: same names in the same order, same type, same class of the cell. *Caller: `orbit/box.py:62, 65`; `orbit/torus.py:188, 191`; `adjoint/adjoint_defect.py:183, 194`.*
- `fam_deg` has for each family three numbers (g, h, v). On the cell the polynomial P of each field and key has degree at most g in t and h in x. On the first cell in t it is divisible by t^v. *Caller: `cell_batches` (:353). For the potentials `adjoint/adjoint_defect.py:141-143, 186-193`; page `adjoint/adjoint_defect.md`: `potential_batches`, and `plan_slots` (Why of conclusion 3) for the changed exponents on the last cell in t. The last cell is never the first one (*test* `orbit/cell_grid.py:98`).*
- The powers b₁, b₂ of x and q are whole numbers ≥ 0. *Test: `data/read.py:195, 385, 629`.* The exponents e₀, e₁ may be any whole numbers.
- On a cell of class 2 the cut-off is a polynomial in t of degree at most `grid.chi_degree`. *Caller: `spline_pieces`, `orbit/polynomials.py:145-174`, from `orbit/cell_grid.py:108, 123-124`.*
- `count_degree` gives a valid tuple if the tuples of the symbols are valid. *Caller: `orbit/polynomials.py:109-137`.*

**Concludes.** One output: a list with one tuple for each expression of `entry`, in the same order. Each tuple is valid for this expression on the cell, for each field, each key and each allowed κ; for a formal κ it is valid for the coefficient of each power. The list is also kept in the fourth part of `entry`. A later call takes it from there only if the exponents, the powers, `fam_deg`, the position at the ends of [0,1] and the degree of χ agree, and nothing else enters.

**Computes.** The tuples of the symbols, then `count_degree`.

*Fixed symbols (:39-52).* Constant factors are left out.

| symbol | exact value | tuple |
|---|---|---|
| x | x | (0, 0, 0, 0, 1, 0, 0) |
| q | (1−x)(1+x) | (0, 0, 0, 0, 0, 1, 1) |
| r | R = L₀t/s | (0, 1, −1, 0, 0, 0, 0) |
| K | βL₀²t²/d | (0, 2, 0, 1, 0, 0, 0) |
| K1 | DK = 2βL₀²r_c²t²s²/d² | (0, 2, 2, 2, 0, 0, 0) |
| K2 | D²K = 4βL₀²r_c²(r_c²s²−L₀²t²)t²s²/d³ | (2, 2, 2, 3, 0, 0, 0) |
| Z0 | β−K = βr_c²s²/d | (0, 0, 2, 1, 0, 0, 0) |
| w, kk, ki, bb, co | constants on the cell | all 0 |

χ, Dχ, D²χ, 1−χ have degree d_χ, d_χ+1, d_χ+2, d_χ in t, where d_χ is the degree of χ.

*Jets.* Take v = 0 except on the first cell in t, and never v > g. For row a and order b the tuple is (g + (0,1,2,3,1,2,1)_a − j − v, e₀ + v, e₁ + j, 0, n_x, p, p). Here j = 1 if a is 4 or 5 and e₁ = 1, or if a = 6 and e₁ = 2; otherwise j = 0. If b ≤ b₂, then n_x = h + b₁ + b and p = b₂ − b. If b > b₂, then n_x = max(h + b₁ + 2b₂ − b, 0) and p = 0.

**Why.** *In t:* D(t^a s^c G) = t^a s^c·((as − ct)G + tsG′), so D raises the degree by at most 1 and keeps the powers. For c = 1: ½(1+D)(t^a sG) = ½t^a s²·((1+a)G + tG′), since 1 + as − t = s(1+a). For c = 2: (1+½D)(t^a s²G) = t^a s³·((1+½a)G + ½tG′). This is the gain j.
*In x:* ∂(q^c G) = q^{c−1}(−2cxG + qG′), so each ∂ takes one power of q and raises the degree by at most 1. If b > b₂, one differentiates the whole polynomial, of degree h + b₁ + 2b₂.

*Which tests could notice a degree that is too small:* the passes C, D, T, Q, L, N of `defect/defect.py` compute some cells again with a longer rule (`orbit/box.py:930-953`; `defect/defect.py:44, 119` demands at least one cell), and so does `adjoint/adjoint_defect.py:640-652`. For the pass Q the repetition compares only the pairings of second order on cells of class 0; the matrix B, which `cell_quadratic` returns as its second output, is not compared (`orbit/box.py:938-953`). This is a sample of the cells, and a difference is seen only if it is larger than the allowance (the radii, or 10⁻⁶ relative in `adjoint/`). So it supplies nothing for the other cells. The passes H, S, F, `adjoint/norms.py`, `adjoint/second_model.py` and `defect/projected.py` have no such test. There the count rests on this section and on the page `orbit/polynomials.md`.

**Used by.** `orbit/box.py:65`; `orbit/torus.py:191`; `adjoint/adjoint_defect.py:194`. The table of the fixed symbols is also read at `orbit/box.py:134, 255, 1109, 1129`, `orbit/suprema.py:158`, `orbit/torus.py:218`, `adjoint/adjoint_defect.py:285`, `adjoint/norms.py:94` and `adjoint/second_model.py:87, 89`.

**Open.** Nothing.

## `number_keys` (lines 268-282)

**Assumes.**
- The keys are pairs of whole numbers with |k₁|, |k₂| ≤ 100, and m is a whole number with 3 ≤ m ≤ 20. *Test: whole numbers `data/read.py:183, 195`. Data check of the sizes: `defect/ranges.py:74, 80`, called at `defect/ranges.py:302` for centre, second model, tangents, forces and adjoints; for the grids of the stages `adjoint` and `norms`, also with pins and potentials, `defect/ranges.py:244`.* Only |w|, |k| < 2⁵³ is needed.
- No family of these fields is still used together with another, older grid. *Caller: each caller makes one grid and numbers the keys once (`orbit/box.py:884-886`, `defect/projected.py:464-465`, `adjoint/adjoint_defect.py:589-590`, `adjoint/norms.py:267-268`). `adjoint/second_model.py:170, 210` uses the same field twice, but the first grid is finished before the second one begins.*
- `rational_to_ball` encloses the fraction 1/k. *Caller: `arith/balls.py:203-220`, which rests on `float` of a fraction (`Audit/Common/Assumptions.md`, section 8, L10; source of Python 3.13).*
- The copies to the card at :280-282 bring the numbers that stood in the memory of the host at the call. *Caller: `on_card`, `orbit/cell_grid.py:27-29`; by documents (`Audit/Common/Assumptions.md`, section 8, L12, case of ordinary memory; here the sources are temporary arrays).*

**Concludes.** It returns nothing. It changes the grid and the families:
1. `grid.keys` is the list of all keys of all fields, sorted, each once.
2. Each family gets `key_ids`: the place of each of its keys in this list. An older numbering is lost.
3. `grid.key_consts` has three balls for each key. "w" is k₁−k₂ and "kk" is k = m(k₁+k₂), both exact with l = r = 0. "ki" encloses 1/k. For k = 0 it is the number 0; it is then a mark without meaning, and no formula of type 0 contains it (:138-148).
4. The table that `families_of` uses is emptied.

The empty family that only carries the common mesh (`defect/defect.py:326-331`) has no keys and adds none.

**Computes.** Whole numbers are turned into doubles without rounding. For 1/k: h = RN(1/k), l = RN(1/k − h), and r is at least |1/k − h − l|.

**Why.** The keys are formed as a set and then sorted, so each stands once, and the table from key to place is right. k₁−k₂ and m(k₁+k₂) are whole numbers far below 2⁵³, so their doubles are exact. For 1/k it is the contract of `rational_to_ball` for one fraction. ∎

**Used by.** `orbit/box.py:886`; `defect/projected.py:465`; `adjoint/adjoint_defect.py:590`; `adjoint/norms.py:268`. "w" is also read alone, without l and r, at `orbit/box.py:844`; this is right because it is exact.

**Open.** Nothing.

## `families_of` (lines 285-310)

Exact. It joins the families of several fields that have the same signature. `cell_batches` and `adjoint/adjoint_defect.py:130` rely on its lists, so they are stated like a contract.

*Assumptions.* `number_keys` was called with these fields (*caller:* the four callers there; all later lists contain only fields from that call). Equal signature means equal scalars up to coefficients: the signature contains name, both bases, exponents, powers and type (`orbit/families.py:81-83`). In each family the mark "active" of a cell and a key is true whenever a basis function with a stored coefficient ≠ 0 lives on the cell; the degrees are upper bounds on the cell; `t_order` is a number v such that P is divisible by t^v on the first cell in t (*contract of `_Family.close`, conclusions 4, 5 and 6, page `data/read.md`; handed on unchanged by `ScalarFamily.from_entry`, page `orbit/families.md`*). A family has no key twice (*conclusion 1 there, test* `data/read.py:277`).

*Output.* A table from signatures to:
- `members`: which fields have this family, and on which cells;
- `active`: for each cell and key, true if it is true for at least one field;
- `degrees`: the maximum over the fields;
- `t_order`: the minimum over the fields.

So the degrees and the order are right for every field of the list. The table is ordered by name, basis and exponents. This order decides only in which order terms are added, hence only the rounding.

The result is kept and found again by the identity of the fields. The list of fields is kept with it, so Python cannot give the same identity to a new field. `number_keys` empties the store.

*Used by* :317; `adjoint/adjoint_defect.py:130`. Nothing is open.

## `cell_batches` (lines 313-355)

It computes with whole numbers and marks only. If it lost a key, a part of a field would be missing without a message. So it is written like a contract function.

**Assumes.**
- The grid stands on a cell. *Caller: `at_cell` at `orbit/box.py:888`, `defect/projected.py:480`, `adjoint/adjoint_defect.py:600`, `adjoint/norms.py:276`; all calls below lie inside the planners that are called there.*
- The cell lies in one cell of the basis of each family. *Test: `orbit/bases.py:71-83`, reached from `orbit/cell_grid.py:144-150`.*
- The lists of `families_of` are right. *Caller: that section.*

**Concludes.** One output, a list of batches; only stores of the grid are changed. On this cell:
1. **Each key with a stored scalar that is not 0 is in exactly one batch.** This holds for the velocity scalars, and for the pressure if `kind` contains "L". A key that is in no batch has the value 0 for all these scalars of all fields. Without "L" the pressure is left out, and no formula needs it then.
2. A batch has one type. It is marked *velocity* and contains the velocity families that are active on the cell, or it contains only the pressure.
3. A velocity batch also contains the pressure families, if some key has both. So for each of its keys the pressure is taken into account. The other keys of the pressure stand in the pressure batch of the same type.
4. `key_cols`: the places of the keys of the batch in `grid.keys`, increasing.
5. `signatures`, `members`, `fam_deg` have one entry for each family of the batch, in the same order: the signature, the fields that have it on this cell, and the numbers (g, h, v) that `slot_degrees` assumes.
6. The list is empty exactly if no velocity scalar is active on the cell and, for a `kind` with "L", no pressure either. *Used as a test at `defect/defect.py:425`:* with kind "v" an empty list means that the velocity of all forces vanishes on the cell. The forces carry no pressure (*test* `defect/defect.py:346`).

**Computes.** For each type: V is the set of keys active in a velocity family, Q the set of keys active in a pressure family. The batches are V and Q∖V, if not empty.

**Why.** The type of a key is fixed by k₁+k₂ (`data/read.py:388`), so a key occurs in the lists of one type only. For this type V and Q∖V are disjoint and their union is V∪Q. If a key is active in both, the pressure families join V. A key that is not active has only coefficients whose basis functions vanish on the cell.

**Used by.** `orbit/box.py:61`; `orbit/torus.py:187`; `defect/defect.py:425`; `adjoint/adjoint_defect.py:180`, where a further test (:199 there) checks that no key occurs twice. That test does not see a missing key.

**Open.** Nothing.

## `evaluate_batch` (lines 358-406)

**Assumes.**
- The grid stands on the cell for which the batch was made, with nt·nx nodes: the rule in x and a block of consecutive nodes of the rule in t. *Caller: `orbit/box.py:906, 922, 938`; `defect/projected.py:483, 591`; `adjoint/adjoint_defect.py:610, 617, 636, 644`; `adjoint/norms.py:290, 313`.*
- `bt` is a batch of `cell_batches`, or of `potential_batches` for the potentials. It may be restricted to some fields, if these are numbered again from 0. *Caller: `orbit/box.py:401-406`; `adjoint/adjoint_defect.py:206-216`.*
- `entry` was made for the names, the type and the class of this batch. *Caller: `slot_program` in the same plan (`orbit/box.py:84`, `defect/projected.py:279`); `_program` at `adjoint/adjoint_defect.py:183-184`.*
- `on_cell` gives exactly the stored coefficients whose basis functions live on the cell, each once, with its index in t, its index in x and the place of its key. *Contract of `ScalarFamily.on_cell`, page `orbit/families.md`.* It rests on the sorted arrays and on `ptr`. *Contract of `_Family.close`, conclusion 3, page `data/read.md`.* No triple (key, index in t, index in x) occurs twice in a family, and all values are finite. *Conclusion 2 there, tests `data/read.py:294, 309`.* All this holds for `potentials` too, which closes its families in the same way.
- *Sizes for `band_apply`.* The band kernel forms the number of a row with 32 bits, so the number of rows along the band must be below 2³¹. Here this is the number of basis functions that live on one cell (`orbit/bases.py:64-68`), and the tables begin at row 0 and end at this number (`orbit/cell_grid.py:189, 194`). *Test `arith/balls.py:772`: it is at most 4095.* The numbers of places in the coefficient matrix are formed with 64 bits (:386-387).
- The tables for t and x enclose the exact values: |T − h − l| ≤ 2⁻¹⁰⁴|h| + η₀ with one number η₀ for each table. In t these are the seven rows named in the section `jets`, for t^{e₀}s^{e₁}B_i. In x they are ∂^b(x^{b₁}q^{b₂}N_l). The points are the exact Gauss nodes. *Contracts of `CellGrid.table` (`orbit/cell_grid.py:173-206`), conclusions 1 and 2, and `basis_table_on_cell` (`orbit/tables.py:163-180`).*
- The balls for x, q, R, K, … and κ enclose these numbers at the nodes. *Caller: `orbit/cell_grid.py:208-249`.* The balls for w, k, 1/k do. *Caller: `number_keys`.*
- The copies to the card at :383 and :397 bring the numbers that stood in the memory of the host at the call. *Caller: `on_card`, `orbit/cell_grid.py:27-29`; by documents (`Audit/Common/Assumptions.md`, section 8, L12).*
- Writing at a list of places (:387) puts the right number at each place that occurs once in the list and changes no place outside the list, **also if another place occurs several times.** *Specification: `Audit/Common/Assumptions.md`, section 8, N16; for a list without repetition documents, with a repetition the source of PyTorch 2.9.1.*
- Memory of the card that Python gives up during the call is used again only by later work of the same stream. *Specification: N1 there.*
- `band_apply` and the compiled kernel give balls that enclose the exact matrix product and the exact value of the formula. *Caller: `arith/balls.py:767-790` and `arith/balls.py:510-674`.*

**Concludes.** Two ways to call it:
1. *Planning (`grid.dry` is true).* The result is `None`. The lists of the grid then contain every table in t and x that the later call needs, and the values at the nodes in t.
2. *Evaluation.* The result has one entry for each expression of the list in `entry`, in the same order. An entry is three arrays (h, l, r), indexed by node (first t, then x), field and key of the batch. **Each triple encloses the exact value of this expression at the exact Gauss node, for this field and this key.** If κ is a ball, this holds for each κ in it. If κ is a formal variable, the entry is the coefficient of its power. If the radius is not finite, nothing is claimed.
3. *Floor of the radius.* Every radius that is returned is ≥ 2⁻¹⁰⁰⁰ or not finite. This holds for each expression, node, field and key of the batch, also where all coefficients are 0. (`amplitudes` on the page `adjoint/adjoint_defect.md` uses it.)

A field that has no family on the cell gets balls that enclose 0. A batch has at least one key (`cell_batches`, :342; `adjoint/adjoint_defect.py:137`). If it were restricted to no field at all, the band kernel would be started with zero blocks; then the call stops or gives empty arrays (`band_apply`, conclusion 3), and nothing wrong is claimed. Changed are only stores: those of the grid, and in each family used here the part of its coefficients that lies on the card (`orbit/families.py:91-104`). This part is kept with the number of its t cell and is made anew when another t cell is asked for. The calls used here do not write into the fault word; trouble shows as a radius that is not finite. All work runs on one stream.

*Global switch.* The compiled formulas depend on the switch `keep_low_parts` (`arith/balls.py:45-53`). It is on in the stages of `defect/defect.py:497` and of the folder `adjoint/` (`adjoint/adjoint_stage.py:27`); `defect/projected.py` does not set it. It decides only whether a very small l is kept or set to 0 when a ball is multiplied by a power of 2 (`arith/kernels/balls.cuh:168-184`). The balls enclose in both cases.

*Stopped calls.* If the memory of the card ends inside this function, `adjoint/adjoint_defect.py:564-575` catches the error and calls again. The function returns nothing in that case, and the results of the failed call are not used. The stores of the grid are treated on the page `orbit/cell_grid.md` (`table`).

*Restriction.* A key that is active in a velocity family but not in the batch stops the call (*test* :384). For the pressure there is no such test: its coefficients at keys outside the batch are dropped without a message. This is right, because by `cell_batches`, conclusions 1 and 3, such a key is in the other batch of the same type: a key without velocity in the pressure batch, a key with velocity in the velocity batch, which then has the pressure families too.

**Computes.** For a family with coefficients c the exact object is J_{a,b} = Σ_{i,l} c_{il}·T_a(t,i)·X_b(x,l), and then the formulas of `slots`. The steps:
1. The coefficients are copied into a matrix with one place for each (l, i, field, key); the other places are 0. No rounding. Places outside the batch go to one extra entry, which is cut off afterwards.
2. Product with the table in x, for all b at once: balls with the error bound of `band_apply`.
3. Product of this result with the table in t, for the rows a that are needed: again balls, whose radius contains that of step 2.
4. The formulas are evaluated at each node, field and key with the operations of the page `arith/kernels/balls.md`. Each operation adds its rounding error to the radius.

**Why.** This function has no error constant of its own. Numbers are rounded only inside `band_apply` and the compiled kernel, and their contracts cover very small and infinite numbers and "not a number". So it has to be shown that each number stands at the right place, and that the contracts fit together.

*Notation.* F and G are the numbers of basis functions in t and x that live on the cell (`band_width`), i₀ and l₀ the first of them (`locate_cell`). Let n_f and n_k be the numbers of fields and keys, and C = n_f·n_k. Field φ and the key at place p of the batch have the column c = φ·n_k + p. As 0 ≤ p < n_k, each c below C belongs to one pair (φ, p).

*Planning.* The loop over the families asks for all tables before it looks at `grid.dry` (:369-374). What it asks for depends only on the cell, the numbers of nodes, `entry` and the signatures. The slab is not part of the request (page `orbit/cell_grid.md`, `table`). So the later call asks for the same tables. The values at the nodes in t are noted at :394-395. The other balls (x, q, χ and its derivatives, κ) are not planned; `node_ball` computes them when they are asked for.

*Step 1, the coefficients (:375-387).* Take one family.
- *Places.* `on_cell` gives the coefficients c_{il} whose functions live on the cell. These functions have the numbers i₀, …, i₀+F−1 and l₀, …, l₀+G−1 (page `orbit/bases.md`, `band_width`, `locate_cell`; for the constant function F = 1 and i = 0). So i′ = i−i₀ is in 0..F−1 and l′ = l−l₀ in 0..G−1. The coefficient goes to the place (l′F+i′)·C + c. The place gives back l′, i′ and c by division with remainder, and it is at most GFC−1.
- *Each place once.* A field has at most one family with this signature, and there each triple (key, i, l) is stored once. So different coefficients get different places.
- *Keys outside the batch.* `column` is −1 for them. Their coefficients all go to the place GFC, behind the matrix. Several numbers may be written there, and it is not known which one stays; but this place is cut off (:388), and by assumption the other places are not touched by this. For a velocity scalar or a potential the test :384 shows that there are none, since each key with a coefficient on the cell is marked active. For the pressure see *Restriction* above.
- *Result.* The matrix holds, bit for bit, the coefficient at each place that has one, and 0 elsewhere. As a ball without low word and radius it encloses exactly these numbers. A field without this family on the cell has only zeros.

*Step 2, the table in x (:388).* Let X_b(l, x_j) be the exact entries of the table, for the orders b that `entry` names. The matrix has G rows and FC columns, and the table has `stop` = G. So conclusion 1 of `band_apply` with axis 0 gives for each b a ball matrix that encloses Y_b(j; i, c) = Σ_l X_b(l, x_j)·c_{il}, with row j and column i′C+c. Its low words are small where the radius is finite (`band_apply`, conclusion 2).

*Step 3, the table in t (:389-392).* The three arrays are rearranged in the same way, so that row i′ and column jC+c hold the ball of Y_b(j; i, c) (contract of `Ball.view`). The second table has `stop` = F and one entry for each node of the block. So `band_apply` gives for each row a that `entry` names for this b a ball that encloses
 Σ_i T_a(t_ν, i)·Y_b(j; i, c) = Σ_{i,l} c_{il}·T_a(t_ν, i)·X_b(l, x_j) = J_{a,b}
at row ν and column jC+c, that is at place (ν, j, c) of the new shape. Tables, orders b and rows a are gone through in one order, that of `entry`, so the name ("J", n, a, b) gets the right ball.
*J_{a,b} is the jet.* On the cell the scalar is f = Σ c_{il}·t^{e₀}s^{e₁}B_i(t)·x^{b₁}q^{b₂}N_l(x). Row a acts only on t and ∂^b only on x, and both are linear. Functions that do not live on the cell are 0 on it. The nodes lie inside the cell, so there also all their derivatives are 0. Hence J_{a,b} is ∂^b of row a of f at the exact node.

*Step 4, the formulas (:397-406).*
- *Every symbol gets its ball.* The names that begin with "J" are those of step 3, because `entry` lists every jet that the kernel contains (`slot_program`, conclusion 3). They are complex, as the coefficients are. For w, k and 1/k the list `ix` repeats the keys of the batch once for each field, so column φ·n_k+p gets the number of key p. All other names come from `node_ball`: they depend on x only, on t only, or, for κ, on neither, and are repeated along the other axes. All these are real. `node_ball` and the two tables belong to the same exact nodes (page `orbit/cell_grid.md`, `node_ball`, conclusion 2).
- *The values exist.* The only divisors are R, q and k. At a Gauss node R > 0 and 0 < q < 1; and 1/k occurs only for type 1, where k ≠ 0.
- *Low words where a radius is not finite.* `band_apply` in step 3 and `FusedKernel.run` ask small low words of their inputs, and the results of the calls before them have this only where their radius is finite. A radius that is not finite makes the radius of each result that it enters not finite (`band_apply`, conclusion 2; `FusedKernel.run`, conclusion 2), whatever the low words are, and such a ball claims nothing. So the low words at these places may be taken as 0 in the argument: no result with a finite radius changes.
- So conclusion 1 of `FusedKernel.run` gives for each expression a triple that encloses its exact value at (ν, j, c). The last line only writes (ν, j) as one number νn_x+j and c as (φ, p).

*κ as a ball.* Fix one κ in the ball. All balls that go into the kernel then enclose the numbers that belong to this κ; the jets do not contain κ. So the same output encloses the value for this κ, and this holds for each κ in the ball. *κ as a variable:* the expressions of `entry` are the coefficients of its powers and do not contain κ.

*A field without a family on the cell* has jets 0. Every term of every formula has exactly one jet as a factor (`slots`; the same in `adjoint/adjoint_defect.py:45-125`), so the exact value is 0, and it is enclosed.

*Radius not finite.* An infinite number in a table (`eta`), in a ball of a node or in a product makes the radius of the result not finite, or the result is still an enclosure; both contracts say this. So a finite radius at the end always comes with a true enclosure. The high word need not be finite (`FusedKernel.run`).

*Conclusion 3.* The radius that `band_apply` writes is a sum of numbers ≥ 0, one of them 2⁻¹⁰⁰⁰, rounded upwards at each step (page `arith/balls.md`, `band_apply`, Computes). It writes this for each entry, whatever the coefficients are. So each jet has a radius ≥ 2⁻¹⁰⁰⁰ or not finite. The formulas keep this, step by step, for each part that contains a jet:
- a sum has at least the radius of each summand, since it is rounded upwards; minus, the factor i and the change to a complex number keep the radius;
- a product, and the scaling by a power of two, add 2⁻¹⁰⁰⁰ again (`FusedKernel.run`, conclusion 2);
- a factor that is exactly 1 or −1 changes nothing or only the sign, and a term with the exact factor 0 is left out when the formula is made.

An inverse is taken only of R and q, never of a part with a jet. A radius that is infinite or "not a number" stays not finite in all these steps. Every expression of `entry` contains a jet, as shown above. So the claim holds at the end.

*Nothing is read too early or too late.* All kernels and copies run on one stream in the order of the lines. Arrays that Python gives up in between, such as the coefficient matrix, are used again only by later work of this stream. Neither `band_apply` nor `FusedKernel.run` changes the fault word. ∎ (given N16 for the repeated place, and of the suppliers L12, L10 for 1/k, L3 for the tables)

*Where the repeated place of :387 occurs.* All coefficients of a key outside the batch get the same place. Each number is written only at its own place, so only the entry that is cut off is uncertain. This concerns only pressure families, because for all others the test :384 excludes such keys. It happens as soon as the pressure family of one field has two coefficients on the cell at keys outside the batch. This needs, for one type, a key with pressure and velocity and another key with pressure alone: then the velocity batch drops the second key and the pressure batch drops the first. Nothing forbids this. In the header of one state file (SHA-256 beginning f3711f5a), of the keys of type 1, partners included, 1637 have pressure and velocity and 492 have pressure alone, each of these with at least 8 stored coefficients. So a run with this file must be expected to reach the place, in both batches of type 1, with kind "RL": in the passes C and T of the stage defect (`orbit/box.py:237, 963`) and in the projected defect (`orbit/torus.py:185`). The marks of single cells were not looked at. No wrong number comes out of it.

Much here rests on `on_card` (page `orbit/cell_grid.md`; `Audit/Common/Assumptions.md`, section 8, L12, by documents): the places of the keys (:383, :397), the tables, the values at the nodes and the balls of `number_keys` all go to the card this way, partly from temporary arrays. The coefficients (`orbit/families.py:103`) also go with a copy that does not wait, but their source stays in memory (page `orbit/families.md`, `t_stripe`).

**Used by.** `orbit/box.py:85`, that is all calls of `slot_values` in `orbit/box.py`, `orbit/suprema.py:71, 172`, `adjoint/adjoint_defect.py:220, 343`, `adjoint/norms.py:199`, `adjoint/second_model.py:115`; `defect/projected.py:285`.

**In Lean.** `evaluate_batch.contract` (`defect_program.lean`) has conclusions 2 and 3, for lines 388-393 and 404. It assumes that the coefficients are finite and that the balls of the other symbols enclose their numbers, and two properties of the called functions that no Lean theorem supplies. `BandContract` is conclusions 1 and 4 of `band_apply`: `bandContract` (`orbit/BandJoin.lean`) proves it for `band_apply_run` (`arith/band_apply_run.lean`), which is `band_apply` with its launch of `band_kernel`, floor 2⁻¹⁰⁰⁰ included; `evaluate_batch.band_contract` there is the theorem without this hypothesis, under the accuracy of the tables (`TableFits`). `KernelContract` is conclusions 1 and 2 of `FusedKernel.run` for the kernel of `slot_program`; it asks only that the inputs enclose. `KernelContract` also says that the kernel returns for every input; only `evaluate_batch.exists_result` uses this. That every expression has a term with a jet, which the floor needs, is read in the program, not proved in Lean. Not in Lean: the placing of the coefficients (step 1), conclusion 1 (planning), the balls of the other symbols, that the formulas are the right ones, and that only stores change and the fault word is not written. `evaluate_batch.exists_result` shows that there is a result if every call of `band_apply` and of the kernel returns.

**Open.** Nothing.

## Other functions

| function | lines | kind | remark |
|---|---|---|---|
| `SHAPES`, `AXIS` | 26-29 | tables, no function | the formal shape of each symbol: t, x or key. `SHAPES` is also used at `adjoint/adjoint_defect.py:158`. They only let the shapes in a formula fit together. No value depends on them: `FusedKernel.run` gets the shape of the run from its caller and repeats each ball along the axes in which its own array has length 1 (`arith/balls.py:634-652`). So the axes of the arrays decide, and these are shown under `evaluate_batch`, step 4. For κ the two differ, without harm: the table says "key", the array has one entry |
| `degree` | 32-36 | part of `slot_degrees` | writes a tuple of the table of fixed symbols |
| `symbol` | 58-59 | glue | a named real symbol with its axis; also used at `adjoint/adjoint_defect.py:51` |
| `jet_symbol` | 62-63 | glue | the complex symbol with the numbers (n, a, b) |
| `DefectFormulas.spherical.azim` | 142-144 | part of `spherical` | the component C for type 1 |
| `DefectFormulas.slots.first_order` | 173-174 | part of `slots` | picks f, Df, ∂f |
| `slot_degrees.leaf` | 247-261 | part of `slot_degrees` | the tuple of one symbol |
| `families_of.rank` | 305-307 | part of `families_of` | order of the families |
