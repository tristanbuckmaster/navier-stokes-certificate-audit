# cells/cell_geometry.py

A cell is a rectangle K = [r₁, r₂] × [z₁, z₂] in the half plane r ≥ 0, with weight r. On K we look at one Fourier mode v(r, z)·e^(ikθ) of a divergence-free vector field. This file computes matrices of balls that belong to K and k alone, not to the model field: the maps from the unknowns of the cell to the polynomial parts of v, of its gradient and of its vorticity; a lower bound for two energies; the test fields and their pairing with the linear operator.
The entries are computed first with the interval library Arb at 256 bits, then turned into balls on the card. The results go to `cells/cell_form.py`, which builds the quadratic form of the cell, and as proposals to `cells/band_closing.py`.
The proofs under "Why" in the sections `geometry`, `CellGeometry._construct_theta`, `_scalar_forms`, `_energies`, `_tests` and `_own_rows` are by hand (29 December 2026). Lean (`cell_geometry.lean`) exists for `curl_of`, `on_r`, `on_z`, the Gram step of `geometry` and `_tests`. Later (30 December 2026) theorems for `_construct_theta` and `_own_rows` were added in helper files; see their sections. A second reader compared these five definitions and statements with the source and with this page (29 December 2026); for `curl_of` also with the order of the operands in the generated kernel, and for `_tests` with `scale` and `kron` of the ball arithmetic. After the stand-ins for `mm` and `hm` were replaced, a second reader compared `on_r`, `on_z` and the Gram step again (29 December 2026). `_construct_theta` has no Lean. For `_scalar_forms` and `_energies` there are theorems, with the inequalities for fields with continuous first derivatives and for finite sums. For `_own_rows` Lean has conclusions 1 to 5 (conclusion 5: `CellGeometry._own_rows.pairing_y0`, for fields with continuous first derivatives). A second reader compared the Lean text for these three with the source and with this page (30 December 2026). The sections say what is missing.
Read a second time on 29 December 2026: every section against the source, the proofs done again by hand, the suppliers and callers at their lines. The second reader also ran the file in ordinary doubles, with simple replacements for Arb and for the card. For eight choices of box, k, q, Q and xq (k = 0 with r₁ > 0, axis cells, k = 2 and −3) the three maps, `gram_S`, `Gamma` and the rows y0, yV, yZ were compared with one smooth mode each, by numerical integration: the relative differences were below 10⁻¹¹. The sides were compared too; for −3 this was done with k = 3. The two inequalities of `_scalar_forms` were tested on polynomials for four boxes with three pairs (q, Q) each, and the three of `_energies` on 15 modes; none failed beyond rounding. This is evidence, not proof, and it says nothing about radii.
Not checked: the contracts of `arith/backends.py` and `arith/balls.py`, that is assumption (B) below, are used as assumptions and were not proved again; the kernel for the conjugate was not opened; Arb is taken from its specification; what the remark at the end of section `geometry` says about `count/conformity_geometry.py` was not compared again, and the self-tests were only looked up by line.

**Notation.** A line number without a file always belongs to this file, `cells/cell_geometry.py`. u = 2⁻⁵³.
- *Ball.* A high word h, a low word l and a radius rad. "Encloses" and "small" have the meaning of `Common/Words.md`, section 2. A ball matrix encloses a matrix if this holds for each entry.
- *Axis cell* means r₁ = 0. Then k = 0. L(r) = r on an axis cell, L = 1 otherwise. r_low = 1 on an axis cell, r_low = r₁ otherwise.
- *Bases.* b₀, b₁, … are the polynomials of degree 0, 1, … in r, orthonormal on [r₁, r₂] for the weight L. W₀, W₁, … are the same for the weight 1. c₀, c₁, … are the same in z on [z₁, z₂] for the weight 1. All leading coefficients are positive. X = (2r−r₁−r₂)/(r₂−r₁) and Y = (2z−z₁−z₂)/(z₂−z₁).
- *Eigenvalues.* λ_j = j(j+1)·4/(r₂−r₁)², on an axis cell j(j+2)·4/(r₂−r₁)². μ_l = l(l+1)·4/(z₂−z₁)².
- *Degrees.* q for the tests and the sides, Q for the interior, q ≥ 2, Q ≥ q+2. Q' = Q+1, q' = q+1.
- *Coefficients.* f_jl = ∫∫ L·b_j·c_l·f dr dz. They stand in the order j·(number of l) + l.
- *Mode.* The components 0, 1, 2 of a vector are those along r, θ, z. N_k w = ikw + (−w₁, w₀, 0) for a vector. J is the 3×3 matrix with Jw = (−w₁, w₀, 0), and N_k s = iks + Js + sJᵀ for a matrix s.
- *Gradient.* s_a0 = ∂_r v_a, s_a1 = (N_k v)_a/r, s_a2 = ∂_z v_a. Divergence 0 means s₀₀+s₁₁+s₂₂ = 0. Vorticity: ω₀ = s₂₁−s₁₂, ω₁ = s₀₂−s₂₀, ω₂ = s₁₀−s₀₁.
- *Unknowns.* w = (y, ξ, x). x are 24q+42 numbers on the boundary of K (section `skeleton_layout`). y and ξ are numbers of the interior (section `CellGeometry._construct_theta`).
- *Cut-off.* The matrices of Arb are N×N corners of infinite matrices, N = Q+4. In a product of such corners column j is right if the polynomial that stands before the last factor has degree ≤ N−1. "Inverse" always means the inverse of the finite matrix.

**What every contract section below assumes.** It is named there only by its letter.
- **(A) Ball arithmetic.** `ar` is a `BallBackend`. *Caller: `cells/cell_form.py:377` with the objects made at `cells/block_leaves.py:276` and, for block 0, at `cells/block_zero.py:395`; `count/geometry_stage.py:52`.* With a `FloatBackend` **nothing is claimed about the numbers**. Such geometries give only proposals and sizes; see section `geometry`.
- **(B) The operations** `table`, `data`, `zeros`, `mm`, `hm`, `kron`, `cat`, `view`, `scale`, `add_into`, `evaluate` and sums of balls enclose the exact result if the operands enclose theirs and no fault is reported. *Contracts of the page of `arith/backends.py`, which must conclude this (`arith/backends.py:186-347`).* The large product does not test exactly that the two inner lengths agree (page of `arith/backends.py`, section `BallBackend.product_nt`). They must come from here. Both numbers were compared at each `mm` and `hm` of this file: they are equal, since both are the same expression in q and Q.
  *Small low words.* With more than 2,000,000 columns `mm` takes a one-pass sum, which needs them (`BallBackend.mm`; `short_product` on the page of `arith/balls.py`). Here only :267 and :275 can have so many columns: in all other products it is at most n_vars, the order of 𝐌 or the number of test fields, and square matrices of these orders are formed on the card; for the order 2,000,000 one would need about 10¹⁴ bytes. Both factors enclose, small low words included. For every ball matrix of this file is made in this file, from tables (`table_of`), selections with entries 0 and 1 (:360, low word and radius 0) and zeros, by the operations named above, and each of these gives "encloses". No stored pair (h, l) from elsewhere enters.
- **(C) No fault is reported.** *Test: the reading of the fault word before a result is recorded. The lines, and why no report is lost, stand in section `geometry`, "The fault report".*
- **(D) Arb** encloses the exact result of each operation, at any precision. `inv` and `solve` return only if the matrix is invertible, and then enclose the result. Its fractions and its polynomials with fractions as coefficients are exact. *Specification: `Common/Assumptions.md`, section 5 (Arb), and section 8, L16 (`inv` and `solve`, used at :413, :491, :506, :579, :631, :632, :635, :729, :762).*

## `table_of` (lines 31-35)

It turns a matrix of Arb balls into a ball matrix on the card. If the Arb matrix encloses a real matrix A entry by entry, the result encloses A and all its parts are finite. (The test there compares l with the rounded number u|h|. Near 0 this lets a tiny excess pass; the radius pays for it, so "encloses" holds: `BallBackend.table`, conclusions 1 to 3.) *Assumptions:* (A); the contract of `BallBackend.table` (`arith/backends.py:186-213`), called with 256 bits (:13, :34). Nothing has to be assumed about the size of the entries: an entry that is infinite or not a number makes the *test* at `arith/backends.py:208-211` false, because it asks for finite parts; then the call returns nothing. An entry that is exactly 0 is stored as (0, 0, 0). With a `FloatBackend` the function returns rounded midpoints, and nothing is claimed. *Callers:* :261, :575, :689, :690, :704, :792 and `cells/field_products.py:45, 46`. They use only the enclosure.

## `exact_float` (lines 38-40)

For a double v it returns an Arb ball that contains v. It forms the fraction v = n/2^m exactly and divides. For infinity or "not a number" Python stops with an error at the fraction. The argument goes through `float` first; so a number that is not a double would be rounded. *Assumption:* v is a double. *Callers:* :108, whose own callers supply it (section `IntervalBasis.__init__`), and `cells/suprema.py:206`, where v is a cell length that has passed the exact *test* at `cells/suprema.py:199-201`. The callers use only that the ball contains v.

## `_reference_tables` (lines 55-76)

It gives the basis on [−1, 1] for `axis` = 0 or 1 and a size N. Let P_j be the Legendre polynomials. For axis = 0 put B_j = P_j and weight 1. For axis = 1 put B_j = (P_j+P_{j+1})/(1+x) and weight ϖ = 1+x; the division leaves no remainder because P_j(−1) = (−1)^j. In both cases the B_j are orthogonal for the weight and have degree j. With s_j = (∫B_j²ϖ)^(−1/2), β_j = s_jB_j and the normalised Legendre polynomials p_i = ((2i+1)/2)^(1/2)·P_i the function returns, for i, j < N, Arb balls that contain
- X_ij = ∫ xβ_iβ_jϖ, D_ij = ∫ β_iβ_j'ϖ, C_ij = ∫ p_iβ_j;
- β_j(−1) and β_j(1).

The integrals are formed with exact fractions; only the root and the products are balls. Three groups of entries are set to 0 without computing: X for |i−j| > 1, D for i ≥ j, C for i > j. They are 0 by orthogonality and degree. *Assumptions:* (D); N ≥ 1 and axis in {0, 1}, *caller* :111 (from `reference_tables`, :79-81, the only caller, which sets 256 bits). The results are kept for the whole process and never changed. Another precision would still give enclosures. *Used by* `IntervalBasis.__init__` as described there.

## `IntervalBasis.__init__` (lines 106-120)

It moves the tables to [a, b] with h = b−a. Fields, all Arb balls that contain the exact numbers: `a`, `b`, `h`; the N×N corners `X` of multiplication by (2r−a−b)/h, `R` of multiplication by r, `D` of the derivative, D_ij = ∫ L·b_i·b_j', and `I`; the end values `val_lo`, `val_hi` = b_j(a), b_j(b); `C` with b_j = Σ_i C_ij W_i; `lam` with λ_j. Two more fields are whole numbers: `axis` and `N`, as given. The factor is 2/h for D, h/2 for X inside R, 2/h (axis) or (2/h)^(1/2) for the values, and (2/h)² for λ_j.

*Assumptions.*
- a and b are doubles. *Data check: `cells/skeleton.py:29-30` compares each box entry with a double (`cells/mesh.py:73-77`) and asks for equality; `data/read.py:841-844` asks it once more for the same file, in another stage (`defect/projected_stage.py:28`). For the height z₂−z₁ see the test at :208-210.*
- a < b, and a = 0 if axis = 1. *Data check: `cells/skeleton.py:29-30` asks that each box is that of a cell of the quadtree, i·η, (i+1)·η, j·η, (j+1)·η (`cells/mesh.py:73-77`), and `checks/side_conditions.py:672-674` asks that the root has the size 40960, so η > 0. Caller for the second part: :302, `cells/field_products.py:36-37`, `cells/cell_form.py:1053-1055` set axis exactly if r₁ = 0.* If a = b, the division gives no finite ball, and `table_of` stops.
- N ≥ 1. *Caller: Q+4 at :301; Q+2d+6 at `cells/field_products.py:35`; 2d+Q+6 at `cells/cell_form.py:1055`.*
- (D). The function sets 256 bits itself (:107).

*Callers:* :302 (r), :303 (z), :377 (r with weight 1); `cells/field_products.py:37, 38`; `cells/cell_form.py:1055`. They use the enclosures, and that columns of products are right as long as the degree stays below N (Notation, *Cut-off*). In this file the largest degree before a last factor is Q+1 ≤ N−2. `X`, `D`, `I`, `R` are not to be read as infinite matrices.

## `curl_of` (lines 123-126)

**Assumes.**
- M is a 3×3 list of ball matrices of equal size that enclose matrices M_ab; first index the component a, second index the direction. *Caller: :559 with the coefficients of s, :676 with the side moments of s.*
- `settle` is the function `evaluate` of the ball arithmetic and encloses the exact value of its argument. *Caller: :559 and :676 hand on `ar.evaluate`; contract (B).*
- (A), (C).

**Concludes.** The only output is a list of three ball matrices. They enclose M₂₁−M₁₂, M₀₂−M₂₀, M₁₀−M₀₁, in this order. If M_ab holds the same linear functionals of s_ab for all a, b, these are the functionals of ω₀, ω₁, ω₂. There is no branch.

**Computes.** For c = 0, 1, 2 the difference M_{c+2, c+1} − M_{c+1, c+2}, indices modulo 3, one ball subtraction each.

**Why.** With s_a0 = ∂_r v_a, s_a1 = (N_k v)_a/r, s_a2 = ∂_z v_a the curl in cylinder coordinates is ω₀ = (1/r)∂_θ v_z − ∂_z v_θ = s₂₁−s₁₂, ω₁ = ∂_z v_r − ∂_r v_z = s₀₂−s₂₀, ω₂ = ∂_r v_θ + v_θ/r − ikv_r/r = s₁₀−s₀₁, because s₀₁ = (ikv₀−v₁)/r. Putting c = 0, 1, 2 gives these three. The enclosure is (B). ∎

**In Lean.** `curl_of.contract`: the difference is that of the generated kernel (`ball_neg`, then `ball_add`); nothing is a placeholder. `curl_of.contract_curl` (`CurlCylinder.lean`): for one mode v(r,z)e^{ikθ} with ∂_r v_θ there for r ≠ 0, and linear functionals of functions on r ≠ 0 applied to the s_ab, the three results enclose these functionals of the three components of the curl in cylinder coordinates.

**Used by.** :559 (ω in the cell), :676 (ω on the four sides).

**Open.** Nothing.

## `skeleton_layout` (lines 129-140)

It numbers the unknowns x on the boundary of a cell with integers only. The sides come in the order L (r = r₁), R (r = r₂), B (z = z₁), T (z = z₂). Each r-side has 3(q+1) numbers for v₀, v₁, v₂, then 2(q+1) for two components of s, then q for the pressure: 6q+5. Each z-side has 3(q+2), 2(q+1) and q: 6q+8. Then come 16 numbers for the corners, in an array with index [z-end][r-end][0..3]; the last index means v₀, v₁, v₂, ψ. The third output is the total 2(6q+5)+2(6q+8)+16 = 24q+42. The numbers 0, …, 24q+41 are used once each: every block starts where the one before ends. *Assumption:* q ≥ 0 is an integer. *Test :299 (q ≥ 2), which runs before the call :306; `cells/cell_form.py:343` is reached after a geometry with the same q was made (`cells/cell_form.py:327`).* *Callers:* :306 uses all three outputs. `cells/cell_form.py:343` uses the four numbers of ψ, for a proposal only. `checks/selftest_stage.py:520` compares the total with an independent list. That the maps from the common unknowns of the mesh use the same order belongs to the page of `cells/skeleton_maps.py`.

## `ConjugateGeometry.__init__` (lines 156-174)

**Assumes.**
- g is the geometry for a wave number k > 0, and its matrices enclose the exact ones. *Caller: :190-194; section `geometry` for −k > 0.*
- The function `evaluate` applied to the conjugate of a ball encloses the conjugate. *(B); `arith/balls.py:353-354`.*
- (A), (C).

**Concludes.** The object stands for the wave number −k.
1. `k` = −k. The fields E, E_omega, top, gram_S, gram_Om, gram_V, yy_S, yy_V, yy_Om, S, V, Omega (list at :27-28) and the entries `phi`, `Gamma`, `y0`, `yV`, `yZ` of `rows` enclose the exact matrices for −k. Each is formed when it is first asked for and then kept.
2. All other fields are those of g: `R`, `Z`, `Rw`, `q`, `Q`, `axis`, `n_y`, `n_xi`, `n_x`, `n_vars`, `ar`, and the functions `on_r`, `on_z`, `resize`, which apply real matrices. They do not depend on the sign of k. The fields `strain`, `vel`, `face_strain`, `pres_cols`, `omega` would come back without conjugation, but they are empty by then (:244).
3. g is not changed.
4. The names `closing_basis` and `conj_view` count as missing (:177-178). So a proposal kept on g by `cells/band_closing.py:365` is not taken for −k.

Both branches at :158-161 are covered: balls as above; with a `FloatBackend` the same without a claim.

**Computes.** The complex conjugate of each matrix, entry by entry. High and low words change only the sign of their imaginary part.

**Why.** k enters the exact matrices only through the number ik: at :305 with :463-465, :520-522 in `_construct_theta`, at :654, :669, :678 in `_energies`, at :725 as i/k, and at :750, :767-769. All tables are real, the choice of free numbers and all column numbers depend only on "k = 0 or not". Each exact matrix is a rational expression with real coefficients in ik and conjugate transposes of such expressions. Conjugation turns ik into i(−k), so it gives the matrix for −k. ∎

**Used by.** `geometry` (:192 for balls, :194 for floats). The fields are read at `cells/cell_form.py:377-448`.

**Open.** Nothing.

## `geometry` (lines 186-211)

**Assumes.**
- (A), (B), (C), (D).
- `box` = (r₁, r₂, z₁, z₂) consists of doubles, 0 ≤ r₁ < r₂, z₁ < z₂. *Data check: `data/read.py:841-844`; `cells/skeleton.py:28-30` with `cells/mesh.py:73-77` and `checks/side_conditions.py:672-674`; once more for the final index `assembly/index_checks.py:239-241`.* At `count/geometry_stage.py:53` the box is (r₁, r₂, 0, height), made from the same entries.
- z₂−z₁ is a double. *Test :208-210: it compares exact fractions. For a value that is not finite the fraction raises an error.*
- k is an integer, and k = 0 if r₁ = 0; q ≥ 2; Q ≥ q+2. *Test :299 for each new geometry. The key contains r₁, k, q and Q, so a stored geometry has passed it. For the cells also `cells/skeleton.py:31`.* If a cell broke one of these rules, the program would stop. *That k is a whole number: k = n·m with whole n and the m of the file of the cells (`cells/leaf_setup.py:172`). A number read from this file is a whole number, a double or a fraction (`data/read.py:695-705`). A double: test :725 for k ≠ 0; it forms the fraction 1/k, and Python refuses this for a double. A fraction: it would pass :725; it is excluded by `check_models`, conclusion 2 (`count/models_check.py:278`), in the stage `input_checks`, which the leaves wait for (`driver/stages.py:50`).* (`data/read.py:182-183` tests the m of the field, not this one.)
- 0 ≤ xq. *Caller: `cells/block_leaves.py:452-460` uses xq = 0, 1, …, at most Q−q−2; `count/geometry_stage.py:53` and the block 0 use 0.*
- The module's store `CACHE_GEOM` contains only geometries made at :207 and not changed since. *Shown below, "The store".*

**Concludes.** The returned object g has the following fields. All statements are about the cell moved to z₁ = 0. Exact matrices are written with the same letter.
1. *Sizes.* `n_x` = 24q+42. `n_y`, `n_xi`, `n_vars` = n_y+n_xi+n_x and the number of test fields depend only on "r₁ = 0", "k = 0", q, Q and xq, not on `ar`. Also n_xi ≥ (q+1)² ≥ 1 for every mode: for k ≠ 0 the list of v₀ (:327), for k = 0 the list of s₀₁ (:333) has all places with j, l ≤ q free, and they are of the kind ξ since q+1 ≤ q+1+xq and q < Q. **This is all that is claimed for a `FloatBackend`.**
2. *Maps.* `S` (9Q'² rows), `V` (3Q² rows) and `Omega` (3Q'² rows) enclose the matrices of section `CellGeometry._construct_theta`: for each mode v of a field there are y, ξ such that, with its boundary numbers x, Sw, Vw and Ωw are the coefficients of its gradient, of v and of its vorticity.
3. *Energies.* `E`, `E_omega`, `top` as in section `CellGeometry._energies`.
4. *Gram matrices.* w\*`gram_S`w = ∫∫ r·|s^Q|², where s^Q is the polynomial with the coefficients Sw. `gram_Om` is the same for ω. `gram_V` is the same for v with degrees < Q. `yy_S`, `yy_Om`, `yy_V` are the n_y×n_y matrices with y\*(yy)y = the sum of |coefficients|² for w = (y, 0, 0), without the factor r.
5. *Rows.* `rows` holds phi, Gamma, y0, yV, yZ as in section `CellGeometry._own_rows`. The cell at its true place has y0 + z₁·yZ in place of y0. All other matrices are the same at each height.
6. *Other fields that are read:* `R`, `Z`, `axis`, `q`, `Q`, `k`.
7. *Changed:* `CACHE_GEOM`: the geometry is stored as the newest, and the oldest one of the same kind (balls or floats) is dropped as long as there are `CACHE_SIZE` of them. For k < 0 and floats the stored geometry for −k gets a new field `conj_view`, the conjugated object (:193-194).
8. For k < 0 all this holds for the object of section `ConjugateGeometry.__init__`.

E, E_omega, top, the Gram matrices and Gamma enclose Hermitian matrices. The stored high words need not be exactly Hermitian. No line tests that the radii are small or finite. A large radius claims little and can only make a later test fail.

**Computes.** For k < 0 the geometry for −k, conjugated. For k ≥ 0 the stored geometry if the key (rule of the products, r₁, r₂, z₂−z₁, k, q, Q, xq) is known. Otherwise a new one for the box (r₁, r₂, 0, z₂−z₁) at 256 bits: unknowns and maps, energies, rows; then gram_S = S\*(I₉⊗R_ρ⊗I)S and the same for Ω and V, with R_ρ the matrix of r in the basis b (it is I on an axis cell, where r is the weight already); yy = Y\*Y for the first n_y columns. Last, five large lists that are no longer needed are set to empty (:244).

**The store.** The key has everything on which the matrices depend: the box only through r₁, r₂ and the height, since the geometry is built at z₁ = 0. The rule of the products contains whether balls are used, the number of bits and the three switches of the product (:143-146). Old geometries are dropped before the new one is stored, so the one just made is never dropped by its own call. The size of the store must be at least 1, otherwise :205 finds nothing to drop and stops with an error; it is J+2 (`cells/block_leaves.py:272`), or 70 and 36 (:24) where nobody sets it. If :299 or a test in `table_of` fails, nothing is stored, because the assignment :207 is not reached. If the test of the height fails, the geometry is already stored; it is right for the box with that height, so it does no harm. Checked at all lines of `cells/cell_form.py`, `cells/band_closing.py` and `cells/elimination.py` that add into a ball matrix: their targets are the matrices of the form (F, Fy, W, C and local ones), never a field of a geometry. `cells/band_closing.py:365` adds a field `closing_basis`, and :194 a field `conj_view`, to a float geometry only.

**The fault report.** A geometry is kept over many products. So a geometry that was made while a fault was reported must not survive.
- *Which products report.* A short ball product tests that its operands are normalised and may set a bit (`arith/balls.py:1010-1020`, called at `arith/balls.py:1076`). A large product uses integer residues, whose kernels have bits of their own.
- *Streams.* All kernels run on the current stream of PyTorch. In the cells there is one more stream, made at `cells/block_leaves.py:277` and used only at `cells/block_leaves.py:82-102` to copy finished matrices to the host. It does not touch the word. Each process has its own word. So all changes stand in one queue, and none is lost.
- *Reading.* `raise_if_fault` (`arith/residue_product.py:252-259`) reads the word, sets it to 0 and raises an error. It is called at `cells/block_leaves.py:377, 435` before a leaf is recorded, at `cells/block_zero.py:423, 476` for block 0, and at `count/geometry_stage.py:61`.
- *Clearing the store.* `reset_after_fault` (`cells/block_leaves.py:282-292`) empties `CACHE_GEOM` if a bit was set or if the error is a fault. The catches at `cells/block_leaves.py:304, 339, 378, 394` call it.
- *The reading at `cells/block_leaves.py:435`* stands outside a try. Its error leaves the worker and ends the job (`driver/worker.py:401-409`). The same holds for `count/geometry_stage.py:61`. So no result is made with the old store.
- *The catch at `cells/block_leaves.py:249`* does not call `reset_after_fault`. **This is harmless for the geometry.** It guards `data` (`cells/block_leaves.py:237-250`), which works with numbers of the modes. It calls no function of this file, no ball product, and no function that reads the word. So it neither makes nor uses a geometry, and it cannot clear a report. A bit from before would still be there at the next reading, which leads to the reset. (Before `data` runs, the word is 0 anyway: each earlier run ended with a reading or a reset.)

**Why.** *Parts 1, 2, 3 and 5* are the sections below; part 6 is read off; for the store and the fault report see above.
*Part 4.* s^Q = Σ (Sw)_jl·b_j·c_l in each component, with j, l ≤ Q. The c_l are orthonormal. So ∫∫ r|s^Q|² = Σ_l Σ_ij conj((Sw)_il)·(R_ρ)_ij·(Sw)_jl with (R_ρ)_ij = ∫ r·b_i·b_j dr for i, j ≤ Q. For r₁ > 0 this is the corner of `R`; on an axis cell r is the weight of the basis, and it is I. The two rearrangements :225-231 bring the index j to the front and back again. The same holds for Ω, and for V with degrees < Q. Y\*Y is the sum of |coefficients|² by definition.
*The height.* If the cell moves by z₁, then b_j stay, c_l and all fields move with it, and every integral above is the same. Only a factor z in the equation sees the height, and that is y0 + z₁·yZ (section `CellGeometry._own_rows`).
*Hermitian.* The exact matrices are sums of terms X\*GX with Hermitian G. ∎

*Remark, not a supplier.* The stage "geometries" of the program (`count/geometry_stage.py`, `count/conformity_geometry.py:628-729`) makes the geometry of every cell and every k ≥ 0 of the run again, puts one random polynomial field of degree Q+3 through it, and compares S, V, Ω, the Gram matrices, `top` and the rows with a second computation; the energies are compared for three fields. `checks/clauses.py:925-926` asks that all geometries were tested, not only a sample. This is good evidence, but it tests one to three vectors for each matrix, and only xq = 0. Its balls are not always those of the leaves: the limit between short and large products is 4·10⁸ there (`arith/backends.py:172`) and 1.5·10⁸ in the blocks l ≠ 0 (`cells/leaf_setup.py:263`, `cells/block_leaves.py:276`).

**In Lean.** `geometry.contract` is the Gram step only (:223-243), that is conclusion 4 and the Hermitian property of these matrices. It uses `BallBackend.hm` and, inside `on_r`, `BallBackend.mm` of `arith/backends.lean`, and holds for all sizes. The bases enter as continuous functions with the two integrals that the step needs (the `c_l` orthonormal, the matrix of `r`). For (A) it assumes `BackendFits ar`: 24 to 124 bits, and tables of moduli that fit (`PlanFits`). *Supplier: the objects made at `cells/block_leaves.py:276`, `cells/block_zero.py:395` and `count/geometry_stage.py:52` have 100 bits (`arith/backends.py:172`). `arith.MatrixCallsLow.backendOf_fits` derives `BackendFits` for a Lean description of these tables; that `ModuliPlan.__init__` and `device_struct` make what it describes is by reading (`arith/residue_product.md`, `ModuliPlan.device_struct`, Open).* The switch `summation` is "two_pass", as at all three places. `geometry.exists_result` shows a run without report only if all nine products are short. With the dispatch "smw" this asks Q ≤ 14 and 9·(Q+1)²·n_vars² ≤ `smw`. **For larger cells no theorem shows a run without report**; `geometry.contract` holds for them, but says something only if there is such a run.

**Used by.** `cells/cell_form.py:377` (balls, the certified use); `count/geometry_stage.py:53` (balls, in a test stage of the program). Proposals with floats: `cells/cell_form.py:327` (the matrix K0, taken as an exact matrix afterwards, `cells/cell_form.py:389`) and `cells/band_closing.py:346` (the closing matrix). Sizes with floats: `cells/cell_form.py:1307`; the object is replaced in `cells/cell_form.py:374-403`, and only the sizes of part 1 are read before (`cells/cell_form.py:1344, 1364-1374, 1382`). Self-tests: `checks/selftest_stage.py:504, 522, 633, 1896`. Itself at :190.

**Open.** Nothing.

## `CellGeometry.on_r` (lines 263-268)

**Assumes.**
- The Arb matrix M (m×n) encloses a real matrix. *Caller: all calls hand on corners of the matrices of `IntervalBasis`, or products, sums and inverses of them; (D).*
- B encloses a matrix whose rows are numbered by pairs (j, l), j < n, in the order j·n_z + l. Its number of rows is a multiple of n. *Caller: at each call B is a list of coefficients in this order; The sizes were compared at all calls.* The program does not test it: the reshaping stops only if n does not divide (rows)·(columns). Example: n = 2 and B with 3 rows and 2 columns is read as 2×3 without an error.
- (A), (B), (C).

**Concludes.** The only output is a ball matrix that encloses (M⊗I)B: the row (i, l) is Σ_j M_ij·(row (j, l) of B). No branch. B is not changed.

**Computes.** B is read as a matrix with n rows, multiplied once by the table of M, and read back.

**Why.** Reading B with n rows puts row (j, l), column c of B at row j, column l·width+c. The product acts on j alone. Reading back is the inverse of the first step with m in place of n. ∎

**In Lean.** `CellGeometry.on_r.contract`, for all sizes, with `BallBackend.table` and `BallBackend.mm` of `arith/`. The number of rows of B is n·n_z by its type. For (A) it assumes `BackendFits ar` (supplier: section `geometry`, "In Lean"). `on_r.exists_result` shows a run without report only if the product is short, and with more than 2,000,000 columns only if also n < 2048 and m < 262144. Here n ≤ Q+4, and a product with a real table is short up to n = 160.

**Used by.** :233, :286, :411, :424, :425, :434, :435, :438, :439, :442, :443, :444, :660, :763, :764, :771, :778, :791; with floats `cells/band_closing.py:357, 359`.

**Open.** Nothing.

## `CellGeometry.on_z` (lines 270-277)

**Assumes.**
- The Arb matrix M (m×n) encloses a real matrix. *Caller: as for `on_r`.*
- B encloses a matrix whose rows are numbered by pairs (j, l), l < n, in the order j·n + l. *Caller: as for `on_r`.*
- (A), (B), (C).

**Concludes.** The only output is a ball matrix that encloses (I⊗M)B: the row (j, i) is Σ_l M_il·(row (j, l) of B). No branch. B is not changed.

**Computes.** B is read as an array [j, l, c], j and l change places, one product with the table of M, and back again.

**Why.** After the exchange the first index is l, and the columns are the pairs (j, c). The product acts on l alone. The last step undoes the exchange with m in place of n. ∎

**In Lean.** `CellGeometry.on_z.contract` and `on_z.exists_result`, as for `on_r`.

**Used by.** :286, :425, :426, :450, :451, :452, :507, :508, :509, :778, :792; with floats `cells/band_closing.py:359`.

**Open.** Nothing.

## `CellGeometry.resize` (lines 279-286)

**Assumes.**
- B encloses a matrix with n₀·n₁ rows, numbered (j, l), j < n₀, l < n₁. *Caller: the seven calls below; the sizes were compared.*
- n₀, n₁, m₀, m₁ ≤ N = Q+4. *Caller: all calls use q', Q or Q'.* Otherwise the entry of `I` does not exist, and Arb's package stops.
- (A), (B), (C).

**Concludes.** The only output is a ball matrix with m₀·m₁ rows. Row (j, l) encloses row (j, l) of B if j < n₀ and l < n₁, and 0 otherwise. So polynomials are cut off or filled up with zeros. If the sizes are equal, B itself is returned, not a copy; no caller writes into the result.

**Computes.** Two products with corners of the identity matrix, first in r, then in z.

**Why.** The m×n corner of I takes the first min(m, n) entries and sets the others to 0. The rest is `on_r` and `on_z`. ∎

**Used by.** :411, :424, :441, :449, :510, :757, :772.

**Open.** Nothing.

## `CellGeometry._construct_theta` (lines 288-560)

**Assumes.**
- (A), (B), (C), (D), and the contracts of `IntervalBasis.__init__`, `skeleton_layout`, `table_of`, `on_r`, `on_z`, `resize`, `curl_of`.
- q ≥ 2, Q ≥ q+2, and k = 0 if r₁ = 0. *Test :299. That k is a whole number: as in section `geometry`.*
- r₁ < r₂ and z₁ = 0 < z₂ are doubles. *Caller: `geometry`, by its own assumptions and :218.*
- xq ≥ 0. *Caller: as in `geometry`.*
- Three matrices are invertible: the corner of size Q of `R` (:413), a corner F of size q+1 (axis: q) (:491), a corner of size Q of the derivative in z (:506). *Test: Arb's inverse returns only then (D). Otherwise an error leaves the leaves altogether, since `cells/block_leaves.py:36` does not list it.* It is also true: the first is a Gram matrix for the weight r, the third is triangular with positive diagonal, F on the axis is triangular with diagonal −1, …, −q. For r₁ > 0 let y be a vector with yᵀF = 0 and p = Σ_j y_j b_j, j = 1 … q+1. This says that p − r·p' is orthogonal to all polynomials of degree ≤ q, so p − r·p' = c·b_{q+1}. The left side has no term with r¹. But b'_{q+1}(0) ≠ 0, since all zeros of b'_{q+1} lie between r₁ and r₂. So c = 0, p = α·r, and p orthogonal to b₀ gives α = 0.

**The boundary numbers x** of a mode v, in the order of `skeleton_layout`, are:
- on r = r₁ and r = r₂: ∫ c_l·v_a dz for a = 0, 1, 2 and l ≤ q; ∫ c_l·s₁₀ dz and ∫ c_l·s₂₀ dz, l ≤ q; ∫ c_l·p dz, l < q, p the scalar of the pressure;
- on z = z₁ and z = z₂: ∫ W_j·v_a dr for j ≤ q+1 (no factor r); ∫ r·W_j·s₀₂ dr and ∫ r·W_j·s₁₂ dr, j ≤ q; ∫ r·W_j·p dr, j < q;
- at the corners: v₀, v₁, v₂ and, for k = 0, the stream function ψ with r·v₂ = ∂_rψ, r·v₀ = −∂_zψ, ψ = 0 for r = 0.

**The free numbers** are coefficients of the interior and of the traces of v that the relations below leave free. Those with both degrees ≤ q+xq (for a trace: its one degree) are called ξ, the others y. (For s₁₁ the second bound is q+1+xq.) Numbers of the kinds "(j, Q)" and "(Q, l)" are always y.
- *k ≠ 0:* v₀ and v₂ for all j, l < Q; the traces of v on the r-sides, degrees q+1 … Q−1, and on the z-sides, degrees q+2 … Q−1; (s_a0)_jQ and (s_a2)_Ql for all a; (s₀₁) and (s₂₁) with j = Q or l = Q.
- *k = 0, r₁ > 0:* s₁₁ without (j, 0), j ≤ q; all of s₀₁; the same traces, but without v₂ on the top; (s_a0)_jQ for all a; (s_a2)_Ql for a = 0, 1.
- *Axis cell:* s₁₁ without (j, 0), 1 ≤ j ≤ q; all of s₀₁; the traces of v₀, v₁ on r = r₂, degrees q+1 … Q, of v₂ degrees q+1 … Q−1; on the z-sides degrees q+1 … Q−1, without v₂ on the top; s₂₀ with j = Q or l = Q; (s_a2)_Ql for a = 0, 1.

**Concludes.** The function returns nothing. It sets these fields; matrices have n_vars columns in the order y, ξ, x.
1. `ar`, `k`, `q`, `Q`; `axis` = 1 if r₁ = 0, otherwise 0; `R`, `Z` = the bases b, c with N = Q+4; `Rw` = the basis W; `n_y`, `n_xi`, `n_x`, `n_vars`, whole numbers that do not depend on `ar`.
2. `strain`, `vel`, `omega`: 3×3 and 3 ball matrices, each block with Q'² (s, ω) or Q² (v) rows. `S`, `V`, `Omega` are the same, stacked in the order a, then b.
3. **For each mode v of a field on K** (divergence-free, with square-integrable second derivatives; for r₁ = 0 with v₀ = v₁ = 0 on the axis) there is a pair (y, ξ) such that with w = (y, ξ, x) the exact matrices give Sw = the coefficients of s of degrees ≤ Q, Vw = those of v of degrees < Q, Ωw = those of ω of degrees ≤ Q.
4. For *every* w: the block s₀₀+s₁₁+s₂₂ is 0, and Ω is the curl of S as in `curl_of`. If k = 0, the block s₂₁ is 0.
5. `face_strain`[side][a][b], q' rows each: the moments ∫ c_l·s_ab dz on r-sides and ∫ r·W_j·s_ab dr on z-sides, l, j ≤ q, of the same mode. They depend on x alone. On an axis cell the side r = 0 holds zeros. `pres_cols`[side] picks the moments of p.
6. Some numbers of x are not used. Their exact columns are 0 in V, S, Omega and face_strain: on an axis cell those of the side r = 0 and of its two corners; for k = 0 the first moment of v₀ on r-sides and of v₂ on z-sides, which are computed from ψ; for k ≠ 0 the values ψ. ψ enters only through differences between corners of the cell; for r₁ > 0 the four columns of ψ add up to 0. `pres_cols` is not among these matrices: on an axis cell `pres_cols` of the side r = 0 picks the columns of that side (:555), so its entries there are 1; the callers multiply them by r₁ = 0.

The branches k ≠ 0, k = 0 and axis cell are all covered. The values y, ξ of conclusion 3 are the true coefficients that the list above names.

**Computes.** Exact relations, tested with b_j·c_l. D and R are the corners of the Arb matrices.
- *Traces* (:399-405). Moments of degree ≤ q (r-sides) or ≤ q+1 (z-sides) from x, the others free. On an axis cell ∫ r·b_j·v_a dr comes from the moments with W_i, since r·b_j is a combination of W₀ … W_{j+1}; so there only j ≤ q comes from x.
- *First moments for k = 0* (:383-394). r_side·∫v₀dz = ψ(z₁)−ψ(z₂), and ∫r·v₂dr = ψ(r₂)−ψ(r₁) with r = ρ₀W₀+ρ₁W₁, solved for ∫W₀v₂dr; ρ₀ > 0.
- *Derivative in r* (:431-445). r₁ > 0: (s_a0)_jl = b_j(r₂)·(trace R)_l − b_j(r₁)·(trace L)_l − Σ_i D_ij(v_a)_il for l < Q. Axis cell, a = 0, 1: the test function is r·b_j; v_a = r·σ with σ = s₁₁ or −s₀₁, so (s_a0)_jl = r₂b_j(r₂)(trace)_l − Σ_i(I+RD)_ij·σ_il. Axis cell, a = 2: the test function is r²·b_j, and Σ_m R_jm(s₂₀)_ml = r₂²b_j(r₂)(trace)_l − Σ_i(2I+RD)_ij(v₂)_il, j < Q.
- *Derivative in z* (:447-453). (s_a2)_jm = c_m(z₂)(trace T)_j − c_m(z₁)(trace B)_j − Σ_l(∫c_m'c_l)(v_a)_jl for j < Q.
- *k ≠ 0* (:455-469). s₀₀ and s₂₂ from the derivatives; s₁₁ = −s₀₀−s₂₂; v₁ = (r·s₁₁−v₀)/(ik); r·s₀₁ = ikv₀−v₁ and r·s₂₁ = ikv₂ are solved with the corner of size Q of R, the row j = Q being free; then the other four.
- *k = 0* (:470-514). v₁ = −r·s₀₁, s₂₁ = 0, v₀ = r·s₁₁. The missing (s₁₁)_j0 =: t_j come from the relation with c₀, for which ∂_z drops out: Σ_m F_jm·t_m + flux_j + dz_j = 0, with F = I−DᵀR (axis: −(RD)ᵀ), flux from the traces of v₀, dz = c₀·(trace T − trace B of v₂). The rows are 1 … q+1, the unknowns t₀ … t_q (axis: both 1 … q). Then s₀₀, s₂₂ = −s₀₀−s₁₁, the higher moments of v₂ on the top from (s₂₂)_j0, v₂ from (s₂₂)_jm, m = 1 … Q, and the other four.
- *Sides* (:524-552). Partial integration along the side gives ∂_z v_a or ∂_r v_a, N_k gives s_a1, two components are in x, and the last one is minus the sum of the other two of the diagonal.

Each step is one or more ball products and one `evaluate`. In all products of corners the degree before the last factor is ≤ Q+1. The exact matrices are defined by these formulas with exact tables; so the enclosure holds step by step.

**Why.** *Enclosure.* The exact matrices are defined by the formulas under "Computes" with exact tables. Each step is an operation of (B) with tables from (D). The corners lose nothing: D_ij = 0 for i ≥ j and R_ij = 0 for |i−j| > 1, so before a last factor the degree is at most Q+1 ≤ N−1.

*What is used of a mode v.* Its square-integrable second derivatives give on the solid: v is continuous and bounded; s has square-integrable first derivatives (all for the weight r); v and s have square-integrable traces on the sides; v on a side has a square-integrable derivative along the side, up to its corners. So one partial integration is allowed for v on almost every line, and for v along each side. At r = 0 the end terms are r·b_j·v, r²·b_j·v or r·W_j·v. They are 0, since v is bounded.

*Conclusion 3.* Give to y and ξ the true coefficients. We follow the formulas in their order; each one returns the true coefficients.
- *Traces.* On r-sides nothing is to be shown. On z-sides b_j = W_j for r₁ > 0. On an axis cell r·b_j = Σ_i(RC)_ij W_i with i ≤ j+1, here with R in the basis W; so for j ≤ q the moments with i ≤ q+1 are enough.
- *First moments for k = 0.* Divergence 0 is ∂_r(r·v₀)+∂_z(r·v₂) = 0, so ψ exists, up to a constant. On r = 0 it is constant, since r·v₀ = 0; there we take 0. Integrate r·v₀ = −∂_zψ over a side in z, with c₀ constant, and r·v₂ = ∂_rψ over a side in r, with r = ρ₀W₀+ρ₁W₁. Here ρ₀ is a positive multiple of r₁+r₂, so it is not 0.
- *Derivative in r.* Partial integration of ∂_r v_a against b_j, against r·b_j, and of r·∂_r v₂ against r·b_j. On an axis cell v₀ = r·s₁₁ and v₁ = −r·s₀₁, because k = 0. The derivatives are b_j' = Σ_i D_ij b_i, (r·b_j)' = b_j+r·b_j' and (r²·b_j)' = r(2b_j+r·b_j'). Only i ≤ j occurs, so all coefficients that are needed are there. Free numbers are: for r₁ > 0 the entries l = Q; on an axis cell the entries j = Q or l = Q of s₂₀. For s₀₀ and s₁₀ on an axis cell the formula gives all j, l ≤ Q.
- *Derivative in z.* The same against c_m. Only l < m occurs. The row j = Q is free. (For k = 0 this is not used for s₂₂; see below.)
- *Multiplication by r.* (r·g)_j for j < Q is Σ R_ji g_i with i ≤ Q. The other way round: these Q numbers and g_Q determine g₀, …, g_{Q−1}, because the corner of size Q of R is invertible. This is `solve_r`; its entries with j = Q or l = Q are free numbers.
- *k ≠ 0.* The column s_{·1} = N_kv/r reads r·s₀₁ = ikv₀−v₁, r·s₁₁ = ikv₁+v₀, r·s₂₁ = ikv₂. Divergence 0 is s₁₁ = −s₀₀−s₂₂. This gives v₁, s₀₁, s₂₁ as stated.
- *k = 0.* The same column gives v₁ = −r·s₀₁, v₀ = r·s₁₁, s₂₁ = 0. Test s₀₀+s₁₁+s₂₂ = 0 with b_j·c₀. For ∂_z v₂ the inner part drops out since c₀' = 0, so (s₂₂)_j0 = dz_j. For j ≤ q+1 (axis: q) the needed traces come from x. (s₀₀)_j0 is flux_j − (DᵀRt)_j, on an axis cell flux_j − t_j − ((RD)ᵀt)_j. This is F·t + flux + dz = 0. In row j only t_m with m ≤ j occurs. The known t_m go to the right side, and F with the rows and columns named is invertible (shown under "Assumes"). The row j = 0 is not used; it also holds for a true mode, so nothing is lost. Then s₀₀, s₂₂ follow. For q+1 < j < Q (axis: q < j) (s₂₂)_j0 = c₀·(T_j−B_j) gives the moment T_j of v₂ on the top. Last, (s₂₂)_jm for m = 1 … Q is a triangular system for (v₂)_jl, l < Q, with diagonal D_{m−1,m} > 0.

*Conclusion 4* holds by construction: one diagonal block is defined as minus the sum of the other two, s₂₁ is set to 0 for k = 0, and Ω is formed by `curl_of`.

*Conclusion 5.* On an r-side partial integration along the side gives ∫c_l·∂_z v_a = [c_l·v_a] − Σ_m D_ml∫c_m·v_a, m < l ≤ q. ∫c_l·s_a1 is N_k of the moments, divided by r. s₁₀ and s₂₀ are in x, and s₀₀ = −s₁₁−s₂₂. On a z-side ∫r·W_j·∂_r v_a dr = [r·W_j·v_a] − Σ_i(I+RD)_ij∫W_i·v_a with i ≤ j; ∫r·W_j·s_a1 dr = ∫W_j·(N_kv)_a dr; s₀₂ and s₁₂ are in x; s₂₂ = −s₀₀−s₁₁.

*Conclusion 6.* For an axis cell no formula uses the side r = 0, and the values at its corners are replaced by 0 (:373) or multiplied by r₁ = 0 (:543). For k = 0 the two first moments are replaced (:386-394). ψ is read only at :387 and :392, as a difference of two corners; so for r₁ > 0 equal values at all four corners give 0. ∎

**In Lean.** `CellGeometry._construct_theta.contract` (`Audit/cells/CellGeometryThetaContract.lean`; the statement is `Contract` in `CellGeometryThetaStatement.lean`). *Hypotheses:* the card's matrix products as in `BackendFits`; bases b, c, W that are orthonormal for the weights of the program (`Bases`), with b = W off the axis; q ≥ 2, Q ≥ q+2; k = 0 on an axis cell. The Arb matrices are the exact ones of these bases (`thetaData`). *Proved:* the three matrices that are inverted are invertible; a run without report encloses exact matrices S, V, Ω, the side strains and `pres_cols` (conclusion 2); and for every mode and every vector x of its boundary numbers there is (y, ξ) with which these matrices give the coefficients of s, v, the moments of s on the sides and of the pressure (conclusions 3 and 5), in the form that `_energies` and `_own_rows` take. Conclusion 4: `thetaIdentities`. Conclusion 6 and the second sentence of 5: `thetaUnused` (`CellGeometryThetaUnused.lean`). Behind the contract: `_construct_theta.energies` joins it to `_scalar_forms` and `_energies`, and `_construct_theta.own_rows` to `_own_rows`; there the test fields must still satisfy the hypotheses of `_own_rows` (independent, divergence 0, the form on the axis, two vanishing rows), which this function does not supply. The hypotheses hold together for the zero mode (`_construct_theta.exists_example`, Q = 4, q = 2).

**Narrower than this page.** A mode has a velocity v with continuous first derivatives s, and s has continuous first derivatives (`ModeFields`); the page asks square-integrable second derivatives, and the step by density is not in Lean. Not in Lean: conclusion 1 (which fields are set, `n_y`, `n_xi`, `n_x`, the bases and tables); that the tables of the program are those of `Bases` (`IntervalBasis.__init__`, `table_of`, `skeleton_layout`); that b and W are the same basis off the axis (the program builds both from the same arguments). No theorem shows a run of this function without report, for any tables, so conclusion 2 and the two composed theorems speak about runs that are not shown to exist.

**Read a second time** (30 December 2026). Source, page and the statement in Lean were compared, and the proof by hand was done again: they agree, no error.

**Used by.** `CellGeometry.__init__` (:257), which is called at :218. The fields are read at :219-243, by the next sections, and by the callers of `geometry`.

**Open.** In the proof by hand, nothing. In Lean: what is named under Narrower than this page.

## `CellGeometry._scalar_forms` (lines 569-640)

**Assumes.**
- (A), (B), (C), (D).
- `R`, `Z`, `q`, `Q`, `axis`, `ar` are set by `_construct_theta`. *Caller: :219 after :218.*
- The Gram matrices that are inverted are invertible: :579, :631, :632, :635. *Test: as in `_construct_theta`.* They are Gram matrices of independent polynomials for weights that are positive inside the cell.

**Concludes.** Two outputs.
1. M, a real ball matrix of order Q'²+4q'. Its exact matrix 𝐌 is symmetric and ≥ 0. Let f be a function on K with square-integrable first derivatives (weight r), and let x_f be the vector of f_jl, j, l ≤ Q, then ∫c_l·f dz on r = r₁ and on r = r₂, then ∫r·W_j·f dr on z = z₁ and on z = z₂, l, j ≤ q. Then

   ∫∫ r(|∂_r f|²+|∂_z f|²) ≥ x_f\*𝐌x_f + r_low·Σ' (λ_j+μ_l)|f_jl|²,

   where Σ' is the sum over all (j, l) with j > Q or l > Q. On an axis cell the entries for r = r₁ do not enter: their rows and columns are 0.
2. G_θ, an Arb matrix of order Q' that contains an exact symmetric matrix 𝐆 > 0 with

   ∫∫ |g|²/r ≥ Σ_{l≤Q} g_l\*𝐆g_l + [only for r₁ > 0] (1/r₂)·Σ' |g_jl|², where g_l = (g_jl)_{j≤Q}.

Both branches, axis cell or not, are covered.

**Computes.** 𝐌 is a sum of terms, each for its own part of the weight: r = r₁(1−X²) + (r−r₁)(1−X²) + rX², on an axis cell r = r(1−X²)+rX², and the same with Y.
- (a) r_low·(λ_j+μ_l) on the diagonal, for the weights r_low·L(1−X²) and r_low·L(1−Y²).
- (b), (c), only for r₁ > 0 (:594-601): test functions b_i·c_l, i ≤ Q−2, l ≤ Q, for (r−r₁)(1−X²)|∂_r f|², and b_i·c_m, i, m ≤ Q−1, for (r−r₁)(1−Y²)|∂_z f|².
- (d) (:607-622, :631): test functions L·b_i·c_l, i ≤ Q−1, l ≤ q, for r|X∂_r f|².
- (e) (:624-628, :632): test functions b_i·c_m, i ≤ q, m ≤ Q, for r|Y∂_z f|².

For test functions p_i with Gram matrix A for a weight ϖ, and β_i = ∫ϖ·p_i·g, the term is β\*A⁻¹β. β is written with f by partial integration. In (b) and (c) the weight is 0 at both ends, so there is no end term. In (d) and (e) both end terms have a plus sign, because X = −1 at r₁ and Y = −1 at z₁. On an axis cell there is no end term at r = 0.
𝐆 = (1/r₂)(I + Wᵀ(RW)⁻¹W) with W the matrix of r₂−r, for 1/r = 1/r₂+(r₂−r)/(r·r₂) and tests r·b_i, i < Q. On an axis cell 𝐆 = (R²)⁻¹, for the weight 1/r and tests r²·b_i, i ≤ Q.
All matrices are formed by Arb. They are turned into balls, then multiplied and added on the card. All degrees before a last factor are ≤ Q+1 ≤ N−2.

**Why.** *Tool.* Let p_i be independent functions with Gram matrix A for a weight ϖ ≥ 0, and β_i = ∫ϖ·p̄_i·g. Then β\*A⁻¹β is the square of the length of the projection of g on their span, so it is ≤ ∫ϖ|g|². With p_i·c_l and orthonormal c_l the sum over l may be taken.
*End terms.* f has square-integrable first derivatives, so on almost every line it is absolutely continuous, and near r = 0 it grows at most like the root of |log r|. So an end term with a factor r² at r = 0, or with 1−X² or 1−Y² at an end, is 0.

*The parts of the weight.* For r₁ > 0: r = r₁(1−X²)+(r−r₁)(1−X²)+rX². On an axis cell r = r(1−X²)+rX². So r ≥ r_low·L(1−X²) + [r₁ > 0]·(r−r₁)(1−X²) + rX², and the same with Y. All parts are ≥ 0, and the lower bounds for them may be added.
- *(a)* The equation of Legendre (axis: of Jacobi, weight 1+x) says −(L(1−X²)b_j')' = λ_j·L·b_j. So ∫L(1−X²)b_i'b_j' = λ_j for i = j and 0 otherwise, and ∫∫L(1−X²)b_j'c_l·∂_r f = λ_j·f_jl by partial integration. Bessel's inequality gives ∫∫L(1−X²)|∂_r f|² ≥ Σλ_j|f_jl|² over **all** j, l. In z the same with μ_l. The terms with j, l ≤ Q are in 𝐌, the others are Σ'.
- *(b)* β = −Σ_j [D(R−r₁)(1−X²)]_ji·f_jl. The derivative of (r−r₁)(1−X²)b_i has degree i+2 ≤ Q.
- *(c)* β = −Σ (R−r₁)_ji·[D(1−Y²)]_nm·f_jn, with degrees i+1 ≤ Q and m+1 ≤ Q. The Gram matrix is a Kronecker product, so its form is the product of the two forms.
- *(d)* r₁ > 0: β = r₂b_i(r₂)F_R + r₁b_i(r₁)F_L − Σ_j[DRX]_ji·f_jl, F the moments on the sides, since X = 1 and X = −1 there. Axis: the test function is r·b_i, its Gram matrix is that of r² in the basis, and (r²Xb_i)' = r·(X(2b_i+rb_i')+(2/h)·r·b_i), h = r₂−r₁. The degrees are ≤ i+1 ≤ Q.
- *(e)* β = c_m(z₂)∫r·b_i·f(·,z₂) + c_m(z₁)∫r·b_i·f(·,z₁) − Σ (R_ρ)_ji·[DY]_nm·f_jn, with R_ρ the coefficients of (r/L)·b_i. On the sides b_i = Σ_j C_ji W_j with j ≤ i ≤ q, so the moments ∫r·W_j·f are enough. The degrees are ≤ i+1 ≤ Q in r and ≤ m ≤ Q in z.

So all β are linear in x_f, and 𝐌 is a sum of forms ≥ 0.

*𝐆.* For r₁ > 0: 1/r = (1/r₂)(1 + (r₂−r)/r). The part 1 gives (1/r₂)Σ|g_jl|² over all j, l; the terms j, l ≤ Q are the unit matrix in 𝐆, the others the last sum. For the weight (r₂−r)/r and p_i = r·b_i, i < Q: β_i = ∫(r₂−r)b_i·g = Σ_j W_ji g_j with j ≤ i+1 ≤ Q, and A_ij = ∫r(r₂−r)b_ib_j. On an axis cell, with weight 1/r and p_i = r²·b_i: β_i = ∫r·b_i·g = g_i and A_ij = ∫r³b_ib_j, the matrix of r² in the basis. In both cases the parts with l > Q are left out where 𝐆 does not have them; they are ≥ 0. ∎

**In Lean.** `CellGeometry._scalar_forms.contract` (`Audit/cells/CellGeometryFormsScalar.lean`). The bases are any polynomials with the orthonormality of the Notation, and q ≥ 2, Q ≥ q+2. The Arb matrices contain the exact ones, which are integrals of these bases. It proves that without a fault report M encloses 𝐌 and G_θ contains 𝐆, that 𝐌 ≥ 0 and 𝐆 > 0, that on an axis cell the rows and columns for r = r₁ are 0, and both inequalities, with Σ' cut at any finite N ≥ Q+1 in place of the infinite sum. The first inequality is proved only for f with continuous first derivatives. The second is proved for every g with ∫∫|g|²/r finite.

Not in Lean: the first inequality for f with square-integrable derivatives only (the step by approximation), and the limit N → ∞. Hypotheses that no theorem supplies: that the bases and the Arb tables of the program are these (`IntervalBasis.__init__`), and the assumption on the card's matrix products (`BackendFits`). No theorem shows a run without report on the program's tables; `_scalar_forms.exists_result` is for matrices that are all 0. On an axis cell the definition in Lean also makes the balls for the forms (b) and (c), which the program leaves out there (:594-601). It does not use them. So a run of the program on an axis cell is covered if these balls exist, and no theorem says so.

**Used by.** `CellGeometry.scalar_forms` (:567), which is called at :653.

**Open.** In the proof by hand, nothing. In Lean, the step to fields with square-integrable derivatives and the hypotheses named under In Lean are missing.

## `CellGeometry._energies` (lines 648-691)

**Assumes.**
- (A), (B), (C), (D); the contracts of `_construct_theta`, `_scalar_forms`, `on_r`, `curl_of`.
- `strain`, `omega` and `face_strain` are still there. *Caller: :219; they are emptied only at :244.*

**Concludes.** Three ball matrices of order n_vars, `E`, `E_omega`, `top`. They enclose Hermitian matrices 𝐄, 𝐄_ω, 𝐓 ≥ 0. No field is changed.
1. Let w belong to a mode v as in conclusion 3 of `_construct_theta`, and let Σ' be as above. Then

   ∫∫ r(|∂_r s|²+|∂_z s|²) + ∫∫ |N_k s|²/r ≥ w\*𝐄w + Σ_ab [ r_low·Σ'(λ_j+μ_l)|(s_ab)_jl|² + (1/r₂)Σ'|(N_k s)_ab,jl|² ],

   the last sum only for r₁ > 0.
2. The same for the vector ω in place of s, with 𝐄_ω and with N_k for vectors.
3. Σ_a Σ_{j≥Q or l≥Q} |(v_a)_jl|² ≤ w\*𝐓w + (1/min(λ_Q, μ_Q))·Σ_ab Σ'|(s_ab)_jl|².

The enclosure alone is arithmetic. That 𝐄, 𝐄_ω and 𝐓 have these three properties is mathematics about the exact matrices; the callers need both.

**Computes.** For each (a, b) let x_ab be the coefficients of s_ab followed by its moments on L, R, B, T.
- 𝐄 = Σ_ab x_ab\*𝐌x_ab + Σ_ab (N_k s)_ab\*(𝐆⊗I)(N_k s)_ab, with N_k s = iks+Js+sJᵀ on coefficients.
- 𝐄_ω = the same with ω_a, its side moments (from `curl_of`), and N_k ω = ikω+Jω.
- 𝐓 = Σ_a [ λ_Q⁻¹·Σ_{j∈{Q−1,Q}, l≤Q} |(s_a0)_jl|² + μ_Q⁻¹·Σ_{j<Q, l∈{Q−1,Q}} |(s_a2)_jl|² ].

λ_Q and μ_Q are > 0 because Q ≥ 4. A sum whose factors are all 0 (third row of J) is replaced by zeros (:664-666).

**Why.** *1.* By `_construct_theta`, conclusions 3 and 5, x_ab(w) holds the true coefficients and side moments of s_ab. Put f = s_ab in the first inequality of `_scalar_forms` and g = (N_ks)_ab in the second one, and add over a, b. N_k is a constant matrix, so (N_ks)_jl = N_k(s_jl), also for j or l above Q. The integral ∫∫|N_ks|²/r is finite, since |N_ks|²/r² is a part of |∇s|².
*2.* The same for ω. It is a constant combination of s, so its coefficients and its side moments are the same combination of those of s (`curl_of`).
*3.* Fix a, and let g be ∂_r v_a = s_a0 without its part of degree ≤ Q−2 in r. For j ≥ Q part (a) of `_scalar_forms` gives λ_j(v_a)_jl = ∫∫L(1−X²)b_j'c_l·s_a0. The function (1−X²)b_j' is orthogonal, for L, to each polynomial p of degree ≤ j−2: with P' = p the integral is λ_j∫L·b_j·P = 0. So s_a0 may be replaced by g. Bessel's inequality and 1−X² ≤ 1 give

λ_Q·Σ_{j≥Q, all l}|(v_a)_jl|² ≤ Σ_{j≥Q}λ_j|(v_a)_jl|² ≤ ∫∫L|g|² = Σ_{j≥Q−1, all l}|(s_a0)_jl|².

In the same way μ_Q·Σ_{j<Q, l≥Q}|(v_a)_jl|² ≤ Σ_{j<Q, l≥Q−1}|(s_a2)_jl|²; j is a fixed index there. The terms on the right with j, l ≤ Q are those of 𝐓. All others belong to Σ'. The factors 1/λ_Q and 1/μ_Q are at most 1/min(λ_Q, μ_Q), and s_a0, s_a2 are different components.
The three matrices are sums of forms ≥ 0. The enclosure is (B). ∎

**In Lean.** `CellGeometry._energies.contract` (`Audit/cells/CellGeometryForms.lean`). It takes the result of `_scalar_forms` from the theorem above. It assumes that the balls of the strain, of the strain on the sides and of the vorticity enclose exact matrices S, FS and Ω. It proves that without a fault report `E`, `E_omega` and `top` enclose matrices that are ≥ 0, and conclusions 1, 2 and 3 for every mode whose s and ω have continuous first derivatives, with Σ' cut at any finite N (in conclusion 3 the sum on the right is cut at N+1).

Not in Lean: fields that are less smooth, and the limit N → ∞. Hypotheses that no theorem supplies, all from `_construct_theta`: that the balls enclose S, FS, Ω; that these matrices applied to the unknowns of a mode give the coefficients, side moments and curl of its fields (conclusions 3 and 5 there). Also assumed of the mode, and by no theorem: that the integrals of |N_ks|²/r and |N_kω|²/r are finite, and in conclusion 3 a velocity with the first derivatives s_a0 and s_a2. The bases, the Arb tables and the assumption on the card's matrix products (`BackendFits`) are taken as for `_scalar_forms`. No theorem shows a run without report on real tables; `_energies.exists_result` is for Q = 4, q = 2, one column, G_θ = 0 and λ_Q = μ_Q = 1.

**Used by.** `CellGeometry.energies` (:646), which is called at :219. The matrices are read at `cells/cell_form.py:428-432`. The sums Σ' in 1 to 3 are used by `cells/budgets.py:74-77`, which turns them into the constants Lambda, Lambda_omega and Lambda_v. Proposals: `cells/cell_form.py:329`, `cells/band_closing.py:406-407`.

**Open.** In the proof by hand, nothing. In Lean, the hypotheses named under In Lean are supplied by no theorem, and the fields must have continuous first derivatives.

## `CellGeometry._tests` (lines 699-738)

**Assumes.**
- (A), (B), (C), (D); `R`, `Z`, `q`, `k`, `axis` are set. *Caller: :756 through :697, in `_own_rows`, after :218.*
- q ≥ 2, k a whole number, k = 0 on an axis cell. *Test :299; for the whole number :725, see section `geometry`.*
- The corner of size q of the derivative in z that is inverted at :729 is invertible. *Test: Arb's inverse, (D).* It is triangular with positive diagonal.

**Concludes.** A list of three ball matrices φ₀, φ₁, φ₂. Each has q'² rows, the coefficients of b_i·c_m with i, m ≤ q, and one column for each test field. The exact columns have these properties:
1. Each column is a polynomial field φ with divergence 0: (1/r)∂_r(rφ₀)+(ik/r)φ₁+∂_zφ₂ = 0. All degrees are ≤ q. φ₀ has degree ≤ q−1 in z, φ₂ has degree ≤ q−1 in r. On an axis cell φ₀ and φ₁ are divisible by r.
2. The columns are linearly independent.
3. Their number is 2q(q+1) for k ≠ 0, q²+q+(q+1)² for k = 0 and r₁ > 0, and 2q²+2q on an axis cell.

All three branches are covered.

**Computes.**
- *k ≠ 0:* (b_ic_m, (i/k)(b_i+rb_i')c_m, 0) for i ≤ q, m < q, and (0, (i/k)·r·b_ic_m', b_ic_m) for i < q, m ≤ q. Here i in front of a fraction is the imaginary unit.
- *k = 0:* (r·b_ic_m, 0, −(2b_i+rb_i')·C_m) for i, m < q, where C_m' = c_m and C_m has no part along c₀; (0, 0, b_ic₀) for i < q; (0, b_ic_m, 0) for i, m ≤ q, on an axis cell (0, r·b_ic_m, 0) for i < q, m ≤ q.

The tables are made by Arb. The factor i/k is an exact fraction.

**Why.** *Divergence.*
- k ≠ 0, first group: (1/r)(r·b_i)'c_m + (ik/r)(i/k)(b_i+r·b_i')c_m = 0, since (r·b_i)' = b_i+r·b_i'. Second group: (ik/r)(i/k)·r·b_ic_m' + b_ic_m' = 0.
- k = 0, first group: (1/r)(r²b_i)'c_m = (2b_i+r·b_i')c_m, and ∂_zφ₂ is minus this, since C_m' = c_m. Second group: c₀' = 0. Third group: only φ₁, and k = 0.

*C_m.* The columns of :729 say c_i' = Σ_{l<q}D_li·c_l for i = 1 … q. With the inverse matrix, C_m = Σ_i(D⁻¹)_im·c_i has C_m' = c_m.
*Degrees.* In r: b_i with i ≤ q, r·b_i with i < q, and 2b_i+r·b_i' with i < q. In z: c_m with m < q beside φ₀ and in the first φ₁, c_m' and c_m with m ≤ q, C_m of degree m+1 ≤ q. So φ₀ has degree < q in z, φ₂ has degree < q in r. On an axis cell φ₀ = r·b_ic_m and φ₁ = r·b_ic_m.
*Independence.* Let a combination of the columns be 0. For k ≠ 0 only the first group has a φ₀, and these b_ic_m are independent; then the φ₂ = b_ic_m of the second group are. For k = 0 look at φ₀ = r·b_ic_m, then at φ₂ = b_ic₀, then at φ₁. *Number:* count the pairs (i, m). The enclosure is (B). ∎

**In Lean.** `CellGeometry._tests.contract`, all conclusions, with no placeholder. Its hypotheses on the bases: degrees, the matrices of the derivative and of the multiplication, and their zeros (`IsBasis`); Arb as in (D). It asks Q+4 ≥ q+2 and neither q ≥ 2 nor the rule for the axis.

**Used by.** `CellGeometry.tests` (:697), which is called at :756.

**Open.** Nothing.

## `CellGeometry._own_rows` (lines 746-798)

**Assumes.**
- (A), (B), (C), (D); the contracts of `_construct_theta`, `_tests`, `on_r`, `on_z`, `resize`.
- `strain`, `face_strain`, `pres_cols` are still there. *Caller: :220; they are emptied only at :244.*
- On an axis cell: φ₀ and φ₁ are divisible by r, with quotient of degree < Q. *Conclusion 1 of `_tests`.* The matrix inverted at :762 is a Gram matrix, so it is invertible.
- φ₀ has degree < q in z, and φ₂ has degree < q in r. *Conclusion 1 of `_tests`.* Without this the pressure moments of degrees < q would not be enough.

**Concludes.** A dictionary with five entries. Rows belong to the test fields φ_i. No field is changed. Let w belong to a mode v as in `_construct_theta`, conclusion 3, on the cell moved to z₁ = 0, and let p be the mode of a pressure with square-integrable first derivatives.
1. `phi`: three ball matrices with Q'² rows. They enclose the coefficients of φ₀, φ₁, φ₂, filled up with zeros.
2. `Gamma` encloses the matrix (∫∫ r·φ̄_i·φ_j)_ij. This matrix is Hermitian and positive definite.
3. `yV` encloses the matrix with (yV·w)_i = ∫∫ r·φ̄_i·v.
4. `yZ` encloses the matrix with (yZ·w)_i = ½∫∫ r·φ̄_i·∂_z v.
5. `y0` encloses the matrix with (y0·w)_i = ∫∫ r·φ̄_i·(−Δv + ½v + ½(r∂_r+z∂_z)v + ∇p), z measured from the lower side of the cell. In the cell at its true height, z = z₁ + this z. So there the pairing is y0 + z₁·yZ.

All terms are complete: no part of v or s beyond the degrees Q enters, because the test fields have degree ≤ q ≤ Q−2. The terms with the model field are not here.

**Computes.** With Green's formula, summed over a:
- y0·w = ∫∫ r·conj((∂_r+r/2)φ_a)·s_a0 + ∫∫ conj((N_kφ)_a)·s_a1 + ∫∫ r·conj((∂_z+z/2)φ_a)·s_a2 + ½·yV·w − Σ_sides ε·(∫ r·φ̄_a·s_ac − ∫ r·φ̄_c·p).
- c = 0 and ε = −1, +1 on r = r₁, r₂; c = 2 and ε = −1, +1 on z = z₁, z₂. The side r = 0 of an axis cell has no term.
- On the sides φ is written in the basis c_l or W_j (:782, :791-793). The moments of s have degrees ≤ q, those of p degrees < q. This is enough, since φ₀ has degree < q in z and φ₂ has degree < q in r.
- On an axis cell the weight r is in the basis already. So N_kφ is divided by r first (:760-765): the quotient is the solution of a least squares problem that has an exact solution.

**Why.** *Laplace.* Δv = (1/r)∂_r(r·s_{·0}) + (1/r)N_ks_{·1} + ∂_z s_{·2}, with N_k for vectors applied to the column s_{·1}. N_k is skew: ∫∫φ̄·N_kg = −∫∫conj(N_kφ)·g. Partial integration in r and z gives
∫∫r·φ̄·(−Δv) = ∫∫r·∂_rφ̄·s_{·0} + ∫∫conj(N_kφ)·s_{·1} + ∫∫r·∂_zφ̄·s_{·2} − Σ_sides ε∫r·φ̄·s_{·c}.
*Drift.* ½∫∫r·φ̄·(r∂_r+z∂_z)v is ½∫∫r·(rφ̄·s_{·0}+zφ̄·s_{·2}). These are the terms r/2 and z/2. The term ½v is ½·yV·w. At the true height z is replaced by z₁+z, which adds z₁·½∫∫r·φ̄·∂_zv = z₁·yZ·w.
*Pressure.* ∇p = (∂_rp, ikp/r, ∂_zp). Partial integration gives Σ_sides ε∫r·φ̄_c·p minus ∫∫p·conj(∂_r(rφ₀)+ikφ₁+r∂_zφ₂), and the bracket is 0 by `_tests`, conclusion 1.
*The side r = 0.* φ is bounded. S(r) = ∫(|s|+|p|)dz satisfies ∫S²·r dr < ∞, so r·S(r) cannot stay above a positive number as r → 0, since 1/r is not integrable there. So the end term, taken along suitable r → 0, is 0.

*Degrees.* Inside, s and v are paired with polynomials. Written as L times a polynomial, the factors have degree ≤ q+2 in r and ≤ q+1 in z beside s, and ≤ q+1 and ≤ q beside v (`yV`). These are ≤ Q and ≤ Q−1, so by orthogonality only the coefficients in S and V count.
*Sides.* On an r-side φ_a is written in c_l, l ≤ q, and the moments ∫c_l·s_a0 are in `face_strain`. φ₀ has degree < q in z, so the moments of p with l < q are enough. On a z-side φ_a = Σ_i(…)b_i with i ≤ q, and b_i = Σ_{j≤i}C_ji W_j; the moments are ∫r·W_j·s_a2. φ₂ has degree < q in r, so again j < q is enough for p.
*Axis cell.* φ₀ = r·g₀ and φ₁ = r·g₁ with degree of g < q. So R₀g = φ has an exact solution, R₀ (the columns j < Q of the corner of `R`) has independent columns, and the least squares formula returns g. Then ∫∫conj(N_kφ)·s_{·1} = ∫∫r·conj(N_kφ/r)·s_{·1} with the weight of the basis.
*Gamma.* r·φ_j has degree ≤ q+1 ≤ Q, so the sum over coefficients is the integral. It is positive definite, since the columns are independent (`_tests`, conclusion 2) and r > 0 inside. The enclosure is (B). ∎

**In Lean.** `CellGeometry._own_rows.contract` (`Audit/cells/CellGeometryRowsContract.lean`): without a fault report the five results enclose exact matrices (conclusion 1 and the arithmetic), Γ is positive definite and `yV`, `yZ` are the integrals of conclusions 3 and 4, for independent test columns, and `y0` is the pairing of conclusion 5 (`CellGeometry._own_rows.pairing_y0`, `CellGeometryRowsY0Join.lean`; Green's formula in `CellGeometryGreen.lean`). *Hypotheses:* orthonormal bases and the exact matrix of r in them; the balls of `V`, `strain`, `face_strain`, `pres_cols` and of the test fields enclose exact matrices; `BackendFits`. For conclusion 5: the test fields are divergence free on the cell, on an axis cell φ₀ and φ₁ are r times polynomials of degrees < Q and ≤ q, the two rows of the highest degree of φ₀ in z and of φ₂ in r are 0; and the matrices applied to the unknowns give the coefficients and side moments of v, s and p (`_construct_theta`, conclusions 3 and 5).

**Narrower than this page.** v, s and p have continuous first derivatives on the whole plane; the page asks square-integrable derivatives only. Conclusions 3 and 4 ask that ∫∫|v|² dr dz and ∫∫|∂_z v|² dr dz are finite, without the factor r; for fields with continuous derivatives this holds. `_construct_theta.own_rows` supplies the matrices of v, s and p, not the properties of the test fields (`_tests`, conclusion 1, is not joined). `_own_rows.exists_result` is a run without report for Q = 1, q = 0 and zero matrices, sizes that the program rejects; no theorem shows a run on real sizes.

**Read a second time** (30 December 2026). Source, page and the statement in Lean were compared, and the proof by hand was done again: they agree, no error.

**Used by.** `CellGeometry.own_rows` (:744), which is called at :220. Read in `cells/cell_form.py`: lines 445-450 (y0+z₁·yZ, and yV with the factor iω), 937 and 1100 (phi), 1130 (Gamma in the matrix of the rows), 1370 (the number of rows). Proposals: `cells/band_closing.py:347-366, 429-431`.

**Open.** In the proof by hand, nothing. In Lean: what is named under Narrower than this page.

## Other functions

| function | lines | what it is |
|---|---|---|
| `_integral` | 43-46 | part of `_reference_tables`: exact integral over [−1, 1] |
| `_square` | 49-51 | part of `_reference_tables`: N×N matrix with given zeros |
| `reference_tables` | 79-81 | part of `IntervalBasis.__init__`: sets 256 bits and calls `_reference_tables` |
| constants `J_ROT`, `LEVI_CIVITA` | 18-22 | the matrix J of the notation; the sign of each permutation of 0, 1, 2, used at `cells/field_products.py:69, 88`. Both checked entry by entry |
| `block`, `identity`, `tr`, `column` | 84-98 | glue: corner, identity, transpose, column in Arb |
| `product_rule` | 143-146 | glue: the first part of the key in `geometry` |
| `set_cache_size` | 149-150 | never called; `cells/block_leaves.py:272` sets the sizes itself |
| `ConjugateGeometry.__init__.Rows.__missing__` | 166-172 | part of `ConjugateGeometry.__init__`: conjugates an entry of `rows` when asked |
| `ConjugateGeometry.__getattr__` | 176-183 | part of `ConjugateGeometry.__init__`: conjugates a field when asked |
| `_new_geometry` | 214-245 | part of `geometry`: a new geometry and its Gram matrices |
| `_new_geometry.weighted` with `r_first`, `r_back` | 223-233 | part of `geometry`: multiplies the r-index of each block by the matrix of r |
| `_new_geometry.y_part` | 235-236 | part of `geometry`: the first n_y columns |
| `CellGeometry.__init__` | 255-257 | part of `_construct_theta`: sets 256 bits and calls it |
| `CellGeometry._tab` | 259-261 | part of `on_r` and `_construct_theta`: `table_of` at 256 bits |
| inner functions `act`, `free`, `selector`, `var`, `x_var`, `zero`, `corner`, `z_face`, `r_face`, `times_r`, `solve_r`, `strain_r`, `strain_z`, `lowest_l`, `N_of`, `radial_moment` | 292-544 | parts of `_construct_theta` |
| `CellGeometry.scalar_forms`, `CellGeometry.energies`, `CellGeometry.tests`, `CellGeometry.own_rows` | 562-567, 642-646, 693-697, 740-744 | glue: set 256 bits and call the function with the underscore |
| inner functions `kron`, `quad`, `diag` | 574-584 | parts of `_scalar_forms` |
| inner functions `form`, `combine`, `last_two_z` | 657-685 | parts of `_energies` |
| inner functions `kron`, `side_by_side`, `nil`, `I_r`, `I_z` | 703-716 | parts of `_tests` |
| inner function `square` | 753-754 | part of `_own_rows` |

There is no function that only makes a proposal. But whole geometries with a `FloatBackend` are proposals. What decides stands where they are used: the test of the factor of the closing matrix (`cells/band_closing.py:51`, and the bound returned at `cells/band_closing.py:65`); none is needed for K0, since any matrix may stand there, taken as exact.
