# holds/enclosures.py

The orbit data contain, for each of H "holds", a velocity field given by scalars on a mesh in polar coordinates: a force b_h (family b) or a generator X_h (family X). The program works with splines in their place. This file bounds the difference D_h = (true field) − (spline), cell by cell and azimuthal mode by mode.
For each cell K it gives an upper bound of ∫_K r Σ_h|D_h|² dr dz, for b also with ∇b_h − B′_h in place of D_h. Here B′_h is the matrix field with the stored coefficients Xb. They were rounded apart from the coefficients b, so B′_h is not exactly the gradient of the spline. For X it gives in addition the Gram matrix of the D_h and a remainder, for the norm of Σ c_h D_h.
Method: K is cut into pieces that lie in one mesh cell each; on a piece the integral is a Gauss sum, and what the Gauss sum misses is bounded by the size of D_h on ellipses in the complex plane.
`holds/stage.py` runs six parts (:52), `holds/merge.py` adds them (:80-157). The results are the errors eb, eX, xD of the cells and the bound eps_chi, read by `models/stage.py:152-178` and `final.py`.
**State.** Every contract has its proof. They rest on: 0 events of the range monitor; the data facts below; bounds of libraries (L1, L5, L6, L7, N11), settled in `Common/Assumptions.md`, section 8. Of a matrix product of cuBLAS the proofs assume only the statement (B) of `Common/CheckedProduct.lean` for each number (`Common/Assumptions.md`, section 5, row "Matrix products": for the certified run checked for every number of these products (`checks/cublas/`: script, proof by hand, result: passed); for another run assumed, supported by trials (P4)). `gram` needs one fact more, that a diagonal entry of a block at :741 is not below 0; (B) does not give it; it was tested on every such number of the certified run, and it follows for another run from the form of the sum (rounded squares, `Common.CheckedSigned.of_matmul` and `holds.enclosures.SquareSum.nonneg` in `Audit/holds/SquareSumSign.lean`). Two **[warning]**s, both kept by this data: a cell at the edge of the support can be left out (`family_part`), and a limit of `holds/splines.py` that no line tests (`cell_errors`).

**Notation.** A line number without a file belongs to the file named last before it in the same item, or else to this file. u = 2⁻⁵³, RN is rounding to nearest. *Held* means: the double that the program has. "Encloses", λ(X) (what is lost in very small numbers) and the kinds of supplier are those of `Common/Words.md`. L1, L5, L6, L7, L10, N11 are entries of `Common/Assumptions.md`, section 8.
Cylindrical coordinates (r, φ, z) with r, z ≥ 0; R = √(r²+z²), x = z/R, Q = r/R, q = 1−x² = Q², t = R/(R+L0), s = 1−t, y = (R/r_c)², w = 1+y, χ = y/w. A cell is K = [r1,r2]×[z1,z2], h_K = r2−r1. The mesh has knots t_0 = 0 < … < t_n = 1 and 0 = x_0 < … < x_{n'} = 1; R_i is the exact radius of t_i, *ring* i is R_i ≤ R ≤ R_{i+1}. ξ, η ∈ [−1,1] are the local coordinates of a mesh cell (i,j).
A *mode* is a label a = (n,l) from the list of the splines. Its azimuthal number is k_a = m·n, its twist is ω_a = n−2l. p is the order of the mesh basis, d = (order of the spline) + 1. mult(a) = 1 for (0,0), else 2.
**Settings** (`holds/stage.py:10-16`): N = 18, so 20 Gauss nodes per direction; tolerance 1.5·10⁻⁷ and chunk 800 for b, 5·10⁻⁸ and 1200 for X; cache 8; radius of support 135; 3 parts per family.

**Data facts (D).** They are tested in other stages, and all of these must pass (`checks/side_conditions.py:690, 704`; `final.py:157-162`). Every comparison there fails for "not a number" (NaN). They run after this stage: they are *later tests* in the sense of `Common/Words.md`, section 4.
- (D1) The t knots increase from 0 to 1, the x knots are symmetric and increase, all scales are > 0, L0 > 0, r_c > 0. *Data check: `data/read.py:143-157, 160-173, 239`, run for each force and generator by `defect/reader_check.py:86, 106-107`. L0, r_c, β are finite: `data/format.py:96`.*
- (D2) p+1 ≤ 48; half widths > 0 in the rings 3 ≤ i < last; there R_{i+1} ≤ 2R_i; r_c ≥ 10; held R_last ≤ 270; |ω_a|β/2 ≤ 1000; and the number S is ≤ 9·10⁻¹⁰. S bounds the relative error that the rounded position of a node makes in the polynomials of the true field; how 43, 4, 40, 4 and 12 arise stands under `cell_errors`, *Why*. *Data check: `checks/data_conditions.py:218-286`, for the first field of each family. All others have the same mesh and constants, tests :163-165, 187-190, 213-216.*
- (D3) d ≤ 12; the cells near the support are squares, at most 8000; their coordinates are ≤ 2000; with D = distance of the far corner one has d(d+1)(80·D/h_K + 6)u ≤ 9·10⁻¹⁰. The left side is S′, the same bound for the spline polynomials; 80 and 6 are derived there too. *Data check: `checks/data_conditions.py:302-346`.*
- (D4) For all pieces of all cells that are treated and reach beyond (1−10⁻⁹)R̂₃ (:560; other cells have no pieces): no polar piece; the outer variable is ≥ 0; the values of the sides are in modulus ≤ 2(1+10u)D, with D the exact distance of the far corner; radii of arcs are ≤ 2.05(1+4u)D; the exact value of an arc is ≥ 0.4899 of its radius. In the rings 3 ≤ i < last the held values of the sides are ≥ 0, and they, the outer variable and the radii of arcs are ≤ (1+10⁻⁹)R̂_{i+1}. *Data check: `checks/data_conditions.py:433-486`. It forms the pieces a second time in another process. That these are the same pieces rests there on N27; that `math.hypot` gives the same bits in both processes is L10; source of Python 3.13.*
- (D5) The stored columns of the forces are finite. *Data check: `checks/side_conditions.py:187-199, 599-600`.*
- (D6) The exponent γ of s in the scalars is a whole number with 1 ≤ γ ≤ 100, for each family that has a coefficient ≠ 0. *γ ≥ 1: `data/read.py:433`. Forces: γ ≤ 4, `defect/ranges.py:86`, called at :302. Generators: `Audit/adjoint/adjoint_defect.md`, `plan_cell`, conclusion 7: g+e₀+γ ≤ 100 on each cell where the scalar has a coefficient ≠ 0. It needs the data check `defect/ranges.py:238`, so a result of the stage `ranges`. A scalar with only zero coefficients is not covered, but it is 0, and its mode is not active.*
- (D7) Sizes. 10 ≤ L0 ≤ 100. t_1 ≥ 10⁻³, so R_3 > 0.01, and 1/R < 101 beyond R_3(1−10⁻⁶). A half width is ≤ 10.1 times the scale at each of its ends. For each ring min(t_{i+1}(1−t_i), ¼) ≤ 100.1·(t_{i+1}−t_i). For each mode with a coefficient ≠ 0: |k_a| ≤ 4000. *Data check, forces: `Audit/defect/ranges.md`, `field_data_size`, conclusions 1, 2, 5, 6, called at `defect/ranges.py:298-303`. The generators have the same knots and scales (`checks/data_conditions.py:148-153`) and the same m, L0, r_c, β (`data/format.py:156-159`); their keys: `defect/ranges.py:244`. k_a = m(j₁+j₂) with |j₁|, |j₂| ≤ 100 and m ≤ 20.*
- (D8) The number of holds is k ≤ 1000. *Later tests: the Gram matrix of this stage is k×k, both families use the same spline file, and `final.py:479-483` demands one row for each direction; the number of directions is 48 (`checks/clauses.py:344-349`), and ≤ 1000 also by `defect/ranges.py:260`.*
- (D9) Sizes that the Lean statements `BoundsFacts` and `CellFacts` add. 10 ≤ L0 ≤ 100 and 10 ≤ r_c ≤ 200 (`defect/ranges.py:75`, with (D7)). The box of a cell is a square with corners ≤ 2000 (D3), each 0 or ≥ 10⁻¹² in modulus (`holds/covers.py:78-79`), so its side is ≥ 2⁻⁹³. Mesh cells have width ≥ 2⁻⁷⁰ in t (t_{i+1} ≥ 10⁻³, 1−t_i ≥ 2⁻⁵³, (D7)) and ≥ 4·10⁻⁴ in x (`defect/ranges.py:62`). In all rings i < last, also 0, 1, 2, the half widths are ≥ 10⁻⁷ (t_{i+1} ≥ 10⁻³ by (D7); 1−t_i ≥ 10/280, since R_last ≤ 270 by (D2) and L0 ≥ 10; then (D7)). Half width / scale ≤ 10.1 (D7). `CellFacts` also asks half width / scale ≥ 2⁻⁴⁰⁰, an upper limit for the scales; no line tests one (`LIMITS.md`, row 40). *Fact of the certified run:* all force and generator fields have the breaks and scales of `force_01` (*later test* `checks/data_conditions.py:148-153`, `holds_keys_verdict`), and in the mesh of `force_01` half width / scale lies between 0.58 and 3.5 (`orbit/fields/force_01/index.json`).

**The range monitor (M).** It is on from :765 to :780, except in `raised_moduli`, at :320-322, :329-331, :677-751 and in the two wrapped functions (:277, :284). 0 events are demanded at `holds/merge.py:155` with `holds/stage.py:74`, and at `final.py:241`. It says nothing about infinity and NaN. It does not look at the modulus of a real number (`arith/range_monitor_torch.py:427-428`), so it gives no lower limit for one. No proof here takes such a limit from it: the table and the spline coefficients have their own tests (:264, :266), the moduli at :308 go into matrix products that are watched, and those at :522-523 are of whole numbers. The watched operations of this file have finite divisors, bases and exponents: the divisors are half widths, scales, h_K, k_a, ρ−1 and the height of an arc; the arguments in `_majorants` are finite because a row that is not finite is replaced by 1 before use (:491); the columns and coefficients are tested. An overflow can leave no event (page of `arith/range_monitor_torch.py`, `_product_like`), and each page has to say why this does no harm. Here: an overflow can occur only in `_majorants` (powers, exponential, and what follows them), and there it leads to +∞ or NaN, never to a small number.

**Failed tests.** Nothing in `holds/` catches a failed `require`: the unit has no result. All work runs on the one standard stream of a card.

## `raised_moduli` (lines 42-49)

**Assumes.**
- v is an array of real or complex doubles. Entries that are infinite or NaN are allowed. *Callers: at :317 the true coefficients are finite (test :265), at :336 the arguments are finite sums of products of tested numbers. At :592 and :598 v are spline columns. For b they are finite by (D5). For X nothing before this line shows it: the page of `holds/splines.py` concludes finite entries of the five tables, but not finite columns; a product can overflow if the bubble table is huge. Such an entry passes through this function and stops the program later: after :598 at the test :599; after :592 at `holds/merge.py:62`, because e2 is then not finite.*
- The modulus of a complex number is within 5u of the exact one if it is ≥ the floor. *Specification: L1 (5u+4u²); source of PyTorch 2.9.1 with the CUDA table for `hypot`.* That `clamp` and `max` hand on NaN (:49, :599): L6, the same source. The callers have allowances of 10⁻¹² or more, so an error of 10⁻¹³ would do no harm.
- The floor is a double ≥ 2⁻¹⁰²². *Caller: 10⁻⁸⁰, 10⁻¹⁰⁰, 10⁻⁶⁰.*

**Concludes.** One output, an array b of the shape of v; nothing is changed. b = 0 exactly where v = 0. Elsewhere b ≥ floor and b ≥ (1−5u−4u²)|v|. If |v| is at least the floor, also b ≤ (1+5u+4u²)|v|. (The counts further down write 5u; the term 4u² changes none of them.) A real entry NaN gives NaN, a real entry ±∞ gives +∞ (`clamp`: L6). An entry with a finite result is finite, so what is not finite stays not finite. A complex entry (∞, NaN) has the modulus +∞, not NaN. The two lower bounds hold for tiny v too, because the floor is far above 2⁻¹⁰²².

**Computes.** max(|v|, floor) where a part of v is not 0, else 0.

**Why.** The test "not 0" looks at the parts, not at the rounded modulus. So a modulus that is rounded to 0 is raised, too.

**Used by.** :317, :336, :592, :598.

**Open.** Nothing.

- **[Lean]** `raised_moduli.contract` and `raised_moduli.real_contract` (`Audit/holds/EnclosuresCellShort.lean`) are the conclusions above, for one entry, with the card's modulus of a complex number as the Lean definition assumes it.

## `gauss_rule` (lines 61-71)

**Assumes.**
- N is a whole number ≥ 0. *Caller: :249, N = 18 (`holds/stage.py:12`). Test :63: N ≤ 24.*
- Arb encloses the nodes and weights of the Legendre rule, in decreasing order of the nodes; a comparison is true only if it holds for the whole ball. *Specification: FLINT.*

**Concludes.** Three outputs: m = N+2, and two arrays of m doubles x̂_a, ŵ_a in increasing order of the nodes. Let x_a, w_a be the exact nodes and weights of the Gauss rule with m nodes on [−1,1]; it is exact up to degree 2m−1 = 39. Then |x̂_a−x_a| < 2·10⁻¹⁵(1+u) and |ŵ_a−w_a| < 2·10⁻¹⁵(1+u). *The test compares with the double written 2e-15, which lies 1.6·10⁻³¹ above 2·10⁻¹⁵.* For m = 20 each weight is > 0.0176, so ŵ_a = w_a(1+δ) with |δ| < 1.2·10⁻¹³.

**Computes.** The rule of NumPy, which is only a proposal, and then the two tests for each a with 100 bits (:69).

**Why.** The tests give the conclusion directly. A NaN in the proposal makes a comparison false.

**Used by.** :249.

**Open.** Nothing.

## `reflection` (lines 74-82)

Exact, whole numbers only. The basis in x on a mesh with c cells has two kinds of functions: *vertex functions*, the derivative of order δ < nl at a knot, and *bubbles* number κ inside a cell. The function with number l becomes, under x → −x, sign·(function with number image). The image is the function of the same kind at the mirrored knot or in the mirrored cell; the sign is (−1)^δ or (−1)^κ. This is right because the scales are symmetric (tested at :156) and because a bubble is (1−ξ²)^nl times a symmetric Jacobi polynomial of degree κ, which has the parity of κ (`holds/fields.py:43-54`). Assumption: the numbers l lie between 0 and c·stride+nl−1. *Caller: :198.* There c = n_x is only half of the cells. Then l is a number on the mesh of [0,1], and `image` is the number *on the whole mesh of [−1,1]* of the mirrored function: the function l of the half mesh has the number n_x·stride+l on the whole mesh, and mirroring in 2n_x cells gives (n_x−node)·stride+local, the same formula. The caller uses it in this way (:199, columns of the whole mesh). The reader has its own version (`data/read.py:444-461`), with the same rule. The caller uses both outputs, `image` and `sign`.

## `Mesh.__init__` (lines 88-98)

**Assumes.**
- (D1) for the knots in t, and x knots from 0 to 1. *At :149: (D1), test :150. At `checks/data_conditions.py:408` the knots come from the same files.*
- The products L0·t_i are 0 or not below 2⁻¹⁰²². *For the radii that are used: test `holds/covers.py:78-79` (0 or ≥ 10⁻¹², all but the last).*
- All mesh cells have a width of at least 2⁻¹⁰²¹, in t and in x. *(D9), a later test; (D1) alone gives only widths > 0.*
- L0 is below 10⁸, so that L0·10³⁰⁰ is finite. *Forces: L0 ≤ 100, `defect/ranges.py:75`. All holds have the same L0, test :163-165; the generators have the L0 of the state, `data/format.py:156-159`.*

**Concludes.** No returned value. The fields of the object:
- L0, r_c, β, the knots, and the numbers n_t, n_x of mesh cells, as given.
- `s_knots` = RN(1−t_i): exact for t_i ≥ ½, otherwise with relative error ≤ u. Last one 0.
- `half_t`: (t_{i+1}−t_i)/2 with relative error ≤ u; for t_i ≥ ½ formed from the exact s_i. `half_x`: the same with x.
- `r_knots`: the held radius R̂_i has |R̂_i−R_i| ≤ 3.01u·R_i for t_i < 1. For t_i = 1 it is a finite number ≥ 10²⁹⁹·L0. The sequence does not decrease.

**Computes.** R̂_i = RN(RN(L0·t_i)/ŝ_i), with 10⁻³⁰⁰ in place of ŝ_i = 0.

**Why.** For ½ ≤ t ≤ 1 the difference 1−t of doubles is a double. Halving is exact, as the differences are at least 2⁻¹⁰²¹. Each rounded step keeps the order, so R̂_i increases weakly with t_i. R̂_i can be smaller than R_i; see `family_part`.

**Used by.** :149; `checks/data_conditions.py:408`.

**Open.** Nothing.

- **[Lean]** `Mesh.__init__.contract` (`Audit/holds/EnclosuresCellMesh.lean`) gives the fields above. It asks 0 < L0 ≤ 10⁸, the widths of at least 2⁻¹⁰²¹ and the condition on the products L0·t_i for every knot; `Mesh.__init__.exists_example` shows that these can hold together.

## `read_true_fields` (lines 101-233)

**Assumes.**
- `data.full_domain`, `data.field_entries`, `data.field_index` give the content of the files: finite coefficients, no index twice. *Contract of `data/read.py:179-234, 469-537`.*
- `full_domain` (:121) asks in addition that each space in x has a break at 0. *Data check: `_x_half` through `half_domain` in the stage `reader_check`, for all forces and generators (page of `data/read.py`, `full_domain`, Assumes). The tests here say the same: by :150 and (D1) the knots x are increasing, symmetric and have 0 among them, and by :189, :214 each scalar has these knots.*
- (D1). In addition the tests in this function, below.
- `names` are the fields of one family, `modes` the labels of the splines, m their symmetry. *Caller: :250, after the test :241.*
- No label other than (0,0) stands in the list together with its negative. *Test `holds/splines.py:293-295` (`check_traces`), called at :244, before :250. Without this a field would be counted twice in the sum below.*
- The radius is 135. *Caller: `holds/stage.py:51`.*

**Concludes.** All results are exact copies of data; the only rounded numbers are those of `Mesh`. Outputs:
1. The mesh (x ≥ 0 only), the scales of the basis at the knots, the exponent γ, the order p.
2. `last`: the first index with R̂_last ≥ 135−10⁻⁶ (up to the rounding of this difference). It exists, because the last held radius is huge. (D2) then excludes last = n_t.
3. Two arrays G₀, G₁ (modes × holds × functions in t × functions in x). For a label (n,l) with n ≠ 0 they hold the coefficients of the scalars U = t²s^γq²·(…) of u_R and V of u_θ/Q. For n = 0 they hold those of Ψ = t s^γ·(…) and of the swirl u_φ/Q, with t s^γ. The scalars belong to the key (n−l, l). If the file has only the opposite key or the mirrored key, the coefficients are conjugated, or reflected with the sign of the scalar and conjugated. If the file has neither, they are 0.

For the fields the following is then true, as the later functions need it:
- *The true field is 0 for R ≤ R₃ and for R ≥ R_last, with the exact radii.*
- In x ≥ 0 the true field is the sum over the listed labels a, plus the complex conjugate for a ≠ (0,0). No key and no half of a key outside the labels has a coefficient ≠ 0. So the integral over z < 0 is the integral over z > 0 of the partner labels.

**Computes.** The tests that give this: symmetric x knots with ends 0 and 1 (:150), symmetric scales (:156); the same L0, r_c, β, m for all holds and β > 0 (:163-165); the field is not in the list of fields without R_m, and the stored R_m is above R̂_last (:166; this says less than it seems, see below); the scalars of a key (:181); the exponents, the mesh, the scales and the order p of each scalar (:185-191); no coefficient on the rings 0, 1, 2 and none from ring `last` on (:194); a key that is its own partner stores x ≥ 0 only (:201); all other scalars on the same mesh (:213-216); keys and halves that no label uses vanish (:218-231).

*What the test of R_m does not give.* R_m is read here from the file `field_constants.json`. No line compares it with the R_m of the parameters, and an infinite R_m passes here and at `data/field_guards.py:59`. So this test does not show that the cut-off is 0 up to the last radius. Nothing in this file uses that. Who needs it has it from conclusions 3 and 4 of `combine` (page of `data/format.py`): every force and generator is 0 from the radius on where the cut-off can be ≠ 0.

**Why.** *Support.* With stride functions per ring and nl vertex functions per knot, the numbers below 3·stride+nl are the bubbles of the rings 0, 1, 2 and the vertex functions of the knots 0 to 3. Only these are ≠ 0 somewhere in R ≤ R₃. In the same way only the numbers from last·stride on are ≠ 0 somewhere in R > R_last. *Signs of the reflection:* the table :36-37 agrees with `data/read.py:63-67`. A label that stood twice in the list would only add numbers ≥ 0 to the results.

**Used by.** :250.

**Open.** Nothing.

## `HoldErrors.__init__` (lines 239-284)

**Assumes.**
- `splines` satisfies its contract. *Tests :241-244: as many names as holds, no other field with this prefix, and the exact tests of the splines.*
- Family, N, tolerance, cache and chunk as under Settings. *Caller: `holds/stage.py:51`. The family is tested at :241.*
- The table of the basis (`hermite_legendre_table`) has entries with relative error ≤ 2u, and is 0 exactly where the exact entry is 0. *Contract of `holds/fields.py:58-76`, which gives 1.01u.*

**Concludes.** No returned value. The fields that later functions read:
- the outputs of `gauss_rule` and `read_true_fields`;
- the table of the basis in Legendre polynomials for the orders 2 and 3, filled with zeros to p+2 rows and columns. Each entry is 0 or > 10⁻²⁰ in modulus (:264);
- all true coefficients have a rounded modulus < 10²⁰ (:265 tests the held modulus); each part of a spline coefficient is 0 or lies between 10⁻³⁰ and 10²⁰ (:266). NaN and infinity fail these tests. The table of the bubbles of the splines is not tested here. The words of the message (:267) promise a lower bound for the true coefficients that is not tested and not needed;
- k_a, ω_a, the derivative matrix of Legendre series and the degrees: exact whole numbers. √(2i+1): one rounding;
- `lebesgue` Λ = 5.19. Needed: the operator that cuts a Chebyshev series after degree 18 has norm ≤ Λ in the maximum norm (it is 2.46);
- `mode_weights` ≥ 4π·mult(a), and ≤ that times (1+2·10⁻¹⁵);
- Gram matrix, tail and both counts are 0; the cache is empty;
- d = (order of the spline)+1; the number of kinds, 2 for b and 1 for X; the list of derivatives (up to order 2 for b, up to order 1 for X); the six numbers ρ;
- the columns of the splines and `_bounds` run with the range monitor off (:277, :284). NumPy's own stop at underflow stays on in them.

**Computes.** Tables and tests, before the monitor starts. Λ = 4 + (4/π²)·log 19, rounded; the weights are RN(4π·mult)·(1+10⁻¹⁵), rounded.

**Why.** The double nearest to π is below π by less than 0.4u·π, and the factor 1+10⁻¹⁵ pays this and two roundings.

**Used by.** `holds/stage.py:51`.

**Open.** Nothing.

- **[Lean]** `HoldErrors.__init__.contract` (`Audit/holds/EnclosuresCellShort.lean`) is one step only: the Legendre norms √(2i+1), Λ (between 5.19 and 5.2) and the mode weights, for N = 18 and d ≤ 12. The tables, the tests, the counts, the cache and the monitor settings are not in Lean.

## `HoldErrors.cell` (lines 286-342)

**Assumes.**
- 3 ≤ i < last, 0 ≤ j < n_x. *Caller: :503 (after :501), :694 (after :693). That i ≥ 3: for smaller i the coefficients are 0, and the function returns an empty list of modes; this is right too.*
- The limits of `__init__` for table and coefficients; p+2 ≤ 49 (D2); half widths and scales > 0 (D1); at most 1000 holds (D8).
- A power of NumPy with exponent 0, 1 or 2 has a relative error ≤ 8u; the quotient of an array on the card by a number has two roundings; the modulus of a complex number errs by ≤ 5u. *Specification: L7, L5, L1; source of NumPy 2.5.5 and of PyTorch 2.9.1. For the errors of the powers: L7; on processors with AVX512, as in the certified run, two trials (≤ 1.19u), otherwise the manual of the GNU C library.* `cell_errors` needs an error below 0.92·E, that is 828u·Π⁺. So about 350u are left for these.
- No tiny result in the watched products :298-300, :318, :327, :332, :336. *(M). The first call for (i,j) always comes from `_majorants` (:503), where the monitor is on. A later call after the cache was emptied repeats the same operations.*
- A matrix product of cuBLAS: of a real number C of the result, with J real products a_k b_k, sum Σ = Σa_k b_k and S = Σ|a_k b_k|, only this is assumed. If C is finite, all factors are finite, |C−Σ| ≤ (J+1/20)u·S (plus at most J(1+u)^J·η/2 where a loss is allowed), and C = 0 if S = 0. C = −∞ only if some product is < 0; where no product is < 0 in a product of moduli, C is not below 0. C is not finite only if a factor is not finite or S ≥ (1−2⁻²⁸)·2¹⁰²². A complex product with N terms has J = 2N in each part. In Lean these statements are `Checked`, `CheckedSigned`, `CheckedC` (`Common/CheckedProduct.lean`). The Lean definitions of `cell`, `_majorants` and `gram` on this page assume them, each the weaker or the signed form that it needs. *Specification: `Common/Assumptions.md`, section 5, row "Matrix products": for the certified run checked for every number of these products (`checks/cublas/`: script, proof by hand, result: passed); for another run assumed, supported by trials (P4).*

**Concludes.** Three outputs, stored also in the cache (at most 8 entries, the oldest goes first). Let f be one of the two scalars of a mode and a hold, without its prefactor, on mesh cell (i,j): a polynomial in ξ, η of degree ≤ p+1 in each. Let ∂_t^α∂_x^β f = Σ c_{μν}P_μ(ξ)P_ν(η), for (α,β) = (0,0), (1,0), (0,1), and for b also (2,0), (1,1), (0,2).
1. `active`: the modes that have a coefficient ≠ 0 on this mesh cell. For all others f = 0 for every hold.
2. V (real and imaginary parts, laid out for a product with the values P_μP_ν): |V−c| ≤ 0.81·E for each entry (the count under Why gives even 0.54·E), where E is the array of :332. V is 0 where all contributions are 0.
3. B, for each (α,β), scalar, mode, (μ,ν): B ≥ (Σ_h(|V|+10⁹E)²)^{1/2}. So B ≥ (Σ_h|c|²)^{1/2}, and B is also at least 10⁹ times the error of V in l² over the holds.

**Computes.** Exactly c = D_αᵀ-transform of T_t·g·T_xᵀ: g the block of coefficients of the cell, T the table with the scaling (h/σ)^δ of the vertex functions, D the matrix of the derivative divided by the half width. Rounded: V by matrix products, with the monitor off; A the same with moduli; E = 10⁻¹³ × (the same with moduli); B = (Σ_h max(|V|+10⁹E, 10⁻¹⁰⁰)²)^{1/2}(1+10⁻¹²).

**Why.**
*Layout.* Let nl be the number of vertex functions at a knot. The numbers i·stride+m with 0 ≤ m < p+2 are read (:316), stride = p−1. For m < nl they are the vertex functions of t_i, for nl ≤ m < p−1 the bubbles of the cell, for p−1 ≤ m < p−1+nl the vertex functions of t_{i+1}. These p+nl−1 functions, and no others, are ≠ 0 on the cell. For nl = 2 one more number is read; it belongs to the next cell, and its factor is 0 (:296-298). On the cell a vertex function of order δ is (h/σ)^δ times the function of the table, σ its scale; a bubble has the factor 1 (`orbit/bases.py:195-211`). So c = D^α·T·g·T′ᵀ·(D^β)ᵀ with exact T, T′, and D = (derivative of Legendre series)/h. All matrices have ≤ 49 rows, D and |T| have entries ≥ 0. Let Π = D^α|T||g||T′|ᵀ(D^β)ᵀ, and Π⁺ the same with the raised moduli of :317 in place of |g|. These are ≥ (1−5u)|g|, so Π⁺ ≥ (1−5u)Π.

*Errors of the factors.* In (h/σ)^δ the half width errs by u, the quotient by u, the power doubles this and adds 8u: together 12.1u. With the table (1.01u) and the product (u) the held T is right up to 14.1u in each entry, and a zero is exact. The held D/h is right up to 3.01u (half width, two roundings of the quotient). Its square is a sum of ≤ 49 products ≥ 0: 6.02u+49u ≤ 55.1u. As α+β ≤ 2, the two matrices D^α and D^β err together by ≤ 55.1u.

*V.* The real matrices are written as complex ones. So each part of an entry of a product has J ≤ 98 real products, half of them with a factor 0, and errs by ≤ (J+1/20)u ≤ 98.1u times the sum of the moduli, plus the loss. For the modulus of the entry the same follows by Minkowski's inequality for the two parts. There are four products. So |V−c| ≤ (2·14.1+4·98.1+55.1)u·Π + loss ≤ 476u·Π + loss.

*E.* Here the chain of Π⁺ runs with real numbers ≥ 0. It loses 2·14.1u for T and T′, 4·49.1u in the four products, 55.1u for D, and 2u for the factor 10⁻¹³ and its product: together ≤ 282u. As 10⁻¹³ = 900.7u, E ≥ 900.4u·Π⁺ ≥ 900u·Π.

*Lost small numbers.* The products behind V are not watched. Each part of an entry of a complex product has J ≤ 98 real products, and (B) allows a loss of at most J(1+u)^J·η/2 in it, so the entry loses ≤ 2⁻¹⁰⁶⁶. A loss needs S > 0, that is a product of two numbers ≠ 0. Then both factors of the term are ≠ 0, and the product at the same place in the chain for A and E is ≠ 0 as well, because there nothing cancels, and by (M) it is ≥ 2⁻¹⁰⁰³. So the loss is ≤ 2⁻⁶³ times the entry of that chain, and the later factors act on both. After four products the loss is ≤ 2⁻⁶⁰Π⁺ < u·Π⁺. So |V−c| ≤ 476u·Π+u·Π⁺ ≤ 478u·Π⁺ ≤ 0.54·E, because 478/900.4 < 0.54. If no product of two numbers ≠ 0 occurs, the entry of V is exactly 0, and so is c.

*`active`.* A is a sum of products ≥ 0 without loss, by (M). Its factors are finite: every entry of a scaled table is, as the vertex columns of the exact tables are ≤ 1 in modulus and the factor (h/σ)^δ is ≤ 2⁸⁰⁰ within the ranges of `CellFacts` (`Audit/holds/EnclosuresCellVertex.lean`). This is needed, as nothing is assumed of a product with a factor that is not finite. The columns of T for the functions of the cell are not 0, and their entries ≠ 0 are > 10⁻²⁰ before the factor > 0. So A ≠ 0 for a mode exactly if one of its coefficients for a function of the cell is ≠ 0. For the other modes f = 0.

*B.* The held modulus of V is ≥ (1−5u)|V|, the product 10⁹E and the sum lose 2u, the square u, the k−1 additions (k−1)u, root and last product 2u. The root halves what stands under it. So B loses ≤ (9+k/2)u ≤ 509u, and 10⁻¹² = 9007u pays it. The two raisings only enlarge. And |c| ≤ |V|+E.

*A later call,* after the entry was dropped from the cache, may add in another order. `active` is the same, only V is used (:694), and |V−c| ≤ 0.81·E holds for each order, with the E of the first call.

*Not finite.* If B is finite at a place, then E is, and so all sums behind V are finite there, since they are bounded by 1.01 times the sums behind E. An entry of B that is not finite makes the M of `_majorants` not finite, and then the piece is not kept (:615).

**Read a second time** (30 December 2026). Source, page and the statement in Lean were compared, and the proof by hand was done again: they agree, no error.

**Used by.** :503, :694.

**Open.** Nothing in the proof. (B) for the products of cuBLAS of this function: for the certified run it was checked for every number of these products (`checks/cublas/`: script, proof by hand, result: passed) (`Assumptions.md`, section 5, row "Matrix products"; [P4](../Common/Sources.md#p4)).

- **[Lean]** `HoldErrors.cell.contract` (`Audit/holds/EnclosuresCellProof.lean`; the statement is `HoldErrors.cell.Contract` in `EnclosuresCellRun.lean`). *Hypotheses* (`CellFacts`): 4 ≤ p, p+1 ≤ 48, at most 1000 holds; the held matrix of the derivative is exact; the held table has a relative error ≤ 2u, its entries are 0 or above 10⁻²⁰ in size, and its columns are the Legendre coefficients of the functions of `hermite_legendre_table`; coefficients at most 10²¹; half widths with relative error u; ranges: half widths in [2⁻⁶⁰, 1] and half width over scale in [2⁻⁴⁰⁰, 2⁴⁰⁰]. *Suppliers:* (D9) for the ranges, where only the limit 2⁻⁴⁰⁰ is tested by no line; for 4 ≤ p the test p > nl (`data/read.py:149`), since each key has a scalar with nl = 3 (:36-37) and all scalars share one p (:188). No event in the watched products (`NoEvents`). *Proved:* conclusions 1 to 3 for a run without events, and |V′−c| ≤ 0.81·E for a later call, with the E of the first. The conclusion on a mode that is not active asks that all majorants are finite; so they are if the table and the quotients are at most 2¹⁰⁰. `HoldErrors.cell.active_again` (`EnclosuresCellLater.lean`): under the last two bounds, a mode that is active in a first call without events is active in every later call.
  **Narrower than this page.** c is given as a product of matrices (`coefficientExact`); that these are the Legendre coefficients of the derivatives of the spline is not in Lean, and the hypotheses on the table are not joined to the theorems of `hermite_legendre_table` and `derivative_matrix`. The layout of `coefficients` and `bounds`, the slice of G and the cache are not in the statement. V, E and B are bounded only where B is finite, and in a later call where V′ is finite too. The compiled examples have all coefficients 0, so none has an active mode.

## `HoldErrors.form` (lines 344-433)

**Assumes.**
- *Values* (majorant 0): J holds the derivatives of the two scalars at real points, with t, s, x, Q, 1/R, χ, 1/w at these points. *Caller: :728.*
- *Bounds* (majorant 1): all arguments are numbers ≥ 0 that dominate the moduli of these quantities. *Caller: :520, from `_bounds` and `cell`.*
- γ ≥ 0, β > 0. *β: test :164. γ ≥ 1: `data/read.py:433`, through `defect/reader_check.py:86`.*
- 1 ≤ |k_a| ≤ 4000 if `mean` is false. *Caller: the split by n = 0 (:515, :723) and m ≥ 3 (`data/read.py:183`); the upper limit: (D7), for the modes of `active`.*
- For real or complex arrays a product errs by ≤ 3u times the moduli, a sum by u; a power of an array by ≤ 5u; 1/k_a and i/k_a by ≤ 16u. *Specification: `Common/Assumptions.md`, sections 5 and 8, L1, L5; source of PyTorch 2.9.1.* An error of 10⁻¹² would do no harm (`cell_errors`, "Samples").
- No loss of very small numbers: in *bounds* the monitor is on, *(M)*; in *values* it is off, and the loss is counted under `cell_errors`, "Very small numbers".

**Concludes.** Two outputs: U = [u_R, u_θ, u_φ], and for family b the 3×3 matrix ∇u with row = component and column = direction of the derivative, both in the order R, θ, φ; for X the second output is `None`. Nothing is changed.
- *Values:* the exact formulas below, evaluated with rounding, **without** the factor e^{½iωβ log w}. Let |·|₊ be the result of the same formulas with moduli and plus signs (the call with *bounds*, exact). Suppose that each of t, s, x, Q, 1/R, χ, 1/w has an error ≤ η_a times its bound, and that the jets have errors ≤ η_J times their bounds. Then the error of each entry is ≤ (90u + 14η_a + γη_a + η_J)·|·|₊, up to products of these small numbers. This contains the change of frame `to_cyl` and the product with the phase factor in `_quadrature` (:731-737).
- *Bounds:* let t, s, x, Q, 1/R, χ, 1/w and the jets be complex numbers whose moduli are at most the arguments, the jets in l² over the holds. Then each output is ≥ (1−100u) times the l² norm over the holds of the exact entry.

**Computes.** Let Θ be what R∂_R becomes after the phase factor is split off: Θ = R∂_R + iωβχ. One has R∂_Rχ = 2χ/w.
- a scalar is t^e s^γ q^κ f, with e = κ = 2 for n ≠ 0 and e = 1, κ = 0 for n = 0. Then Θ acts as t s ∂_t + λ, λ = e·s − γt + iωβχ, and Θ² as (ts)²∂_t² + ts(s−t+2λ)∂_t + λ² − (e+γ)ts + 2iωβχ/w;
- n ≠ 0: u_R = U, u_θ = QV, u_φ = Q·(i/k_a)(ΘU + 2U − q∂ₓV + 2xV). The last is div u = 0;
- n = 0: u_R = −q∂ₓΨ + 2xΨ, u_θ = −Q(ΘΨ + 2Ψ), u_φ = Q·(swirl);
- ∇u: ∂_R in the first column, (1/R)∂_θ = −(Q/R)∂ₓ in the second, (1/(RQ))∂_φ in the third, with the terms from the moving frame. The factor 1/Q never appears: u_R/Q is written with q² = Q⁴ for n ≠ 0.

The entries of R·∇u, with u_θ = Q·a, u_φ = Q·b and K = i·k_a (0 for n = 0):

| | ∂_R | ∂_θ | ∂_φ |
|---|---|---|---|
| u_R | Θu_R | −Q(∂ₓu_R + a) | K·u_R/Q − Q·b |
| u_θ | Q·Θa | x·a − q∂ₓa + u_R | K·a − x·b |
| u_φ | Q·Θb | x·b − q∂ₓb | K·b + u_R + x·a |

In *bounds* each minus sign becomes plus and i becomes 1.

**Why.**
*The formulas.*
- *Θ.* dt/d(ln R) = ts, and R∂_R ln w = 2y/w = 2χ. So R∂_R acts on e^{½iωβ ln w}·F as (R∂_R+iωβχ) on F. With ts∂_t(t^e s^γ f) = t^e s^γ(ts∂_t+es−γt)f this gives λ.
- *Θ².* (ts∂_t+λ)² = (ts)²∂_t² + ts(s−t)∂_t + 2λts∂_t + λ² + R∂_Rλ, because ∂_t(ts) = s−t. Here ts∂_t(es−γt) = −(e+γ)ts, and R∂_Rχ = −R∂_R(1/w) = 2y/w² = 2χ/w.
- *∂ₓ.* As ∂ₓq = −2x: ∂ₓ(q²f) = q²∂ₓf − 4xqf, and ∂ₓ²(q²f) = q²∂ₓ²f − 8xq∂ₓf + (8x²−4q)f. These are c₀, c₁, c₂ (:366-368, :381).
- *n ≠ 0.* R·div u = ΘU + 2U + (1/Q)∂_θ(Q·QV) + K·u_φ/Q, and ∂_θ = −Q∂ₓ, so the third term is −∂ₓ(qV) = −q∂ₓV + 2xV. Div u = 0 gives u_φ.
- *n = 0.* u_R = −∂ₓ(qΨ) and u_θ = −Q(ΘΨ+2Ψ) have R·div u = −(Θ+2)∂ₓ(qΨ) + ∂ₓ(q(ΘΨ+2Ψ)) = 0.
- *The gradient.* In spherical coordinates R∇u has the columns R∂_R u; (∂_θu_R−u_θ, ∂_θu_θ+u_R, ∂_θu_φ); (∂_φu_R/Q−u_φ, ∂_φu_θ/Q−(x/Q)u_φ, ∂_φu_φ/Q+u_R+(x/Q)u_θ). With ∂_θQ = x this is the table. The derivatives of a and b in ∂ₓ and Θ follow from the formulas for a and b by one more ∂ₓ or Θ, which commute; :412-417 and :420-425 are these, term by term. For n ≠ 0, u_R/Q = Q³·t²s^γf (:427).

`orbit/defect_program.py:137-154` has the same formulas. As a check they were compared with difference quotients of a random field in Cartesian coordinates, 40 digits, one point for each case: all twelve entries agreed to 10⁻²⁰.

*Bounds.* Each entry is a sum of monomials in the arguments, linear in the jets, with coefficients whose sizes are the numbers that the call with bounds uses. So its modulus is ≤ Σ(coefficient with moduli)·|jet|, and Minkowski's inequality in l² over the holds gives the claim. All terms are ≥ 0, so the count below is a relative error.

*The count.* Write (a|n) for an expression in which each monomial has at most a factors out of t, s, x, Q, 1/R, χ, 1/w, and whose rounding error is ≤ n·u·|·|₊. A product adds a and n, and 3 to n; a sum takes the larger of each, and 1 more in n; factors 2, 4, 8 are free. Start: arguments (1|0), jets (0|0), ωβ (0|3), i/k_a (0|16), s^γ (0|5) for a given s; its dependence on s is the summand γη_a.

| expression | n ≠ 0 | n = 0 |
|---|---|---|
| q; ts; λ | (2,3); (2,3); (1,7) | the same |
| t^e s^γ; c₀; c₁; c₂ | (2,11); (6,23); (5,20); (4,18) | (1,8); (1,8); 0; 0 |
| ∂ₓ^b for b = 0, 1, 2 | (6,26); (6,27); (6,28) | (1,11) |
| Θ; Θ∂ₓ | (8,37); (8,38) | (3,22) |
| Θ² | (10,49) | (5,34) |
| u_R; a; b | (6,26); (6,26); (8,59) | (3,18); (3,23); (1,11) |
| Θ of them | (8,37); (8,37); (10,71) | (5,29); (5,35); (3,22) |
| ∂ₓ of them | (6,27); (6,27); (8,61) | (3,19); (3,23); (1,11) |
| largest entry of u; of ∇u | (9,62); (12,77) | (4,26); (7,41) |
| the same after `to_cyl` | (9,62); (13,81) | (5,30); (9,49) |

The phase factor adds 3: at most 84 ≤ 90, and 13 ≤ 14 factors. The count was made by a small script that runs through the lines :357-432 with these rules.

**Used by.** :520, :728.

**Open.** Nothing.

- **[Lean]** `HoldErrors.form.contract` (`Audit/holds/EnclosuresErrors.lean`) has both conclusions: *values* with 83u in place of 90u, for the call of `form` alone, and *bounds* with 1−100u; `HoldErrors.form.exists_result` shows that a result exists. It does **not** contain `to_cyl` or the product with the phase factor in `_quadrature`, so that part of the 90u is by hand. That the formulas are the right derivatives is by hand, too. In *bounds* the held s^γ is asked to be at least (1−u)⁶ times the exact one.

## `HoldErrors._bounds` (lines 435-483)

**Assumes.**
- The arc sine of a real number errs by ≤ 5u, the angle of a complex number by ≤ 16u, its modulus by ≤ 5u; `amax` hands on NaN. *Specification: `Common/Assumptions.md`, section 8, N11, L1, L6; source of PyTorch 2.9.1 with the CUDA table.* The factor 1+10⁻¹² pays 9000u. (That `amax` hands on NaN is not needed, see 4.)
- Each row of P is a piece in the form of `covers.pieces`: mesh cell, kind, interval of the outer variable, two sides, interval of the inner variable. *Caller: :489 only (through the wrapped name :284), from :610, with rows of :561 or their halves.*
- No polar piece. *Test :448; (D4) says the same.*
- `param_map`, `Disc` and `grids` satisfy their contracts: for discs that contain s₁, s₂ the results contain the values of the map; `grids` covers what is named below. *Contract of `holds/covers.py:165-340`; the grids are tested in exact numbers at `models/exact_checks.py`, called at `models/stage.py:254`.*
- The tests of size for discs (centres ≥ 2⁻³⁰⁰ or 0, divisors ≤ 2²⁰⁰) count events, also with the monitor off. *(M).*
- Half widths and h_K are > 0. *(D1), (D3).*
- Real numbers that are combined with discs are as `Disc` demands them. *Here:* the summands L0, 1, the knots t_i and x_j and the sides of the box are exact; s_{i+1} is exact where `select` keeps it (t_{i+1} > ½). The factors are L0, exact; 1/r_c², Python's power and a quotient, ≤ 3.1u; ±1/(half width), with the error u of the half width and a number divided by an array, ≤ 3.1u (`Common/Assumptions.md`, section 5); 2/h_K, ≤ 2.1u. `Disc.__mul__` allows 20u.

**Concludes.** One output, an array (2 axes) × (6 ellipses) × (pieces) × (12 numbers). The six ellipses E_ρ have foci ±1 and sum of half axes ρ = 1.6, 2.2, 3.2, 5, 8, 14. Fix a piece, an axis and ρ. Let one of the two variables s₁, s₂ (the one of the axis) run through E_ρ, the other through [−1,1]. If one of the 12 numbers is finite, all are, and then:
- the map (s₁,s₂) → (r,z) and R, 1/R, 1/(R+L0), 1/w, log w are holomorphic in the variable of the axis, on a neighbourhood of the full closed ellipse, and Re w > 0 there;
- on the closed ellipse, the points inside included, and so also for real s₁, s₂ ∈ [−1,1], the 12 numbers are upper bounds for: the sum of half axes of the ellipse with foci ±1 through ξ, η, and through the local coordinates of r and z in K (four numbers); |t|, |s|, |x|, |Q|, |1/R|, |χ|, |1/w|; and ½|arg w|.

If the row is +∞, nothing is claimed.

**Computes.** Two passes. The first covers the upper half of the full ellipse with discs, times discs that cover [−1,1]; it only asks whether all 12 numbers are finite for all discs. The second covers the upper half of the boundary and takes the maxima. The lower half follows by complex conjugation. ξ is formed from t if t_{i+1} ≤ ½ and from s otherwise. ½|arg w| ≤ ½(|arg c| + arcsin(ϱ/|c|)) for a disc with centre c and radius ϱ that lies in Re w > 0; otherwise +∞.

**Why.** Let s₁ be the variable of the axis; for the other axis exchange s₁ and s₂. All constants of the map are real.

*1. The filled ellipse.* The first pass takes pairs of discs that cover (closed upper half of the filled ellipse)×[−1,1] (`grids`). Suppose all 12 numbers are finite for all pairs. A result with a finite radius has operands with finite radii (contracts of `Disc`), and each of r, z, R, 1/R, 1/(R+L0), w, 1/w enters one of the 12 numbers. So on all these discs every root was taken of numbers with positive real part, every reciprocal of numbers ≠ 0 (`param_map`, mode "discs"), and Re w > 0 by :470. The radii that `Disc.__init__` stores are larger than the given ones, so this holds on a neighbourhood of the covered set. There r, z, R, 1/R, 1/(R+L0), 1/w and log w are holomorphic in s₁. Complex conjugation of s₁ gives the conjugate values, so the same holds for the lower half.

*2. The boundary.* The second pass covers (closed upper arc)×[−1,1]. By `Disc.upper` and `Disc.ellipse` the first eleven numbers of a disc are bounds at each of its points, with t = R/(R+L0), s = L0/(R+L0), x = z/R, Q = r/R, χ = 1−1/w. Both forms of ξ are exact: (t−t_i)/h−1 = 1−(s−s_{i+1})/h, because s−s_{i+1} = t_{i+1}−t and t_{i+1}−t_i = 2h. *The angle:* in a disc with centre c and radius ϱ < Re c one has |arg w−arg c| ≤ arcsin(ϱ/|c|). The held quotient errs by ≤ 7u, against 10⁻¹⁴ = 90u; if it is cut to 1, the arc sine is π/2, which is enough. Arc sine, angle, sum and product err by ≤ 20u, against 10⁻¹² = 9007u. Nothing is lost in small numbers: ϱ ≥ 10⁻¹⁴⁰ and |c| ≤ 2²⁰¹. The maximum over the discs is a bound on the arc, and by conjugation on the lower arc.

*3. Inside.* For t, s, x, Q, 1/R, χ, 1/w this is the maximum principle. arg w = Im log w is harmonic, so its maximum and minimum are on the boundary. *Ellipse numbers:* let E(ζ) ≥ 1 be the sum of half axes of the ellipse with foci ±1 through ζ. For the Chebyshev polynomial T_k one has (E^k−E^{−k})/2 ≤ |T_k(ζ)| ≤ E^k. If E(ξ) ≤ A on the boundary, then |T_k(ξ)| ≤ A^k there, hence inside; so E^k ≤ 2A^k+1 for all k, and with k → ∞ E ≤ A. The same for η and the coordinates in K.

*4. Infinite values and NaN.* If one of the numbers of the first pass is not finite, :480 fills the row with +∞. In the second pass `amax` hands on NaN and +∞ (L6), and :481 fills the row. Even a maximum that skipped NaN would do. The centres are finite. If the disc of r or z is not finite, neither is that of R. Suppose the disc of R, or that of 1/(R+L0), has a radius that is infinite or NaN. The centre of R+L0 is ≠ 0, because the principal root has real part ≥ 0. So the inverse has the radius +∞ and a finite centre, and the bound of |s| is +∞. If the disc of R is finite, its centre is a root with a finite radius, so it is not 0; if then 1/R fails, the bound of |1/R| is +∞. If 1/w fails, its radius is +∞. For c ≠ 0 its centre is finite, so the bound of |1/w| is +∞; for c = 0 the comparison Re c > ϱ is false, and the twelfth number is +∞. So one column has +∞, and :481 fills the row.

**Read a second time** (30 December 2026). Source, page and the statement in Lean were compared, and the proof by hand was done again: they agree, no error.

**Used by.** :489.

**Open.** Nothing.

- **[Lean]** `HoldErrors._bounds.contract` (`Audit/holds/EnclosuresCellBoundsProof.lean`; the statement is `HoldErrors._bounds.Contract` in `EnclosuresCellBounds.lean`), for one piece, one axis and one ρ. *Hypotheses* (`BoundsFacts`): no polar piece; the sizes of `param_map`; knots and half widths as the program holds them. Ranges, all supplied by (D9): L0 in [2⁻¹⁰⁰, 10⁸], r_c in [2⁻¹⁰⁰, 2¹⁰⁰], the sides of the box at most 10⁸ in size, and the widths of the box and of the mesh cell at least 2⁻¹⁰⁰. *Proved:* no number is below 0; if one of the twelve is finite, all are, the map is analytic on an open set around the filled ellipse, and the twelve numbers bound the exact quantities on the filled ellipse (`BoundsAt`).
  **Narrower than this page.** Holomorphy is stated as conditions at each point of the open set (`BoundsAt`: the roots are of numbers with positive real part, the divisors are not 0, Re w > 0), not as differentiability of t, s and the rest. The array and its indexing are not stated. No compiled example shows that a result without report exists whose numbers are finite, or one without event at all (`HoldErrors._bounds.exists_result` shows only that there is a result).

## `HoldErrors._majorants` (lines 485-528)

**Assumes.**
- The contracts of `_bounds`, `cell` and `form`.
- Sa ≥ (Σ_h Σ_comp|C|²)^{1/2}·√((2i+1)(2j+1))/h_K for each mode, kind and pair of degrees (i,j) ≤ d, where C are the spline columns. *Caller: :610, from :598-603; the rounding is counted under `cell_errors`, Why, "The bound of the columns".*
- No tiny result in the products and powers. *(M): the monitor is on here, except inside `_bounds` and in the parts of `cell` named there.*
- exp has a relative error ≤ 3u, a power of an array ≤ 5u. *Specification: `Common/Assumptions.md`, section 8, N11 and L5; source of PyTorch 2.9.1 with the CUDA table.* These bounds hold for results from 2⁻¹⁰²² on. In `_majorants` the powers have bases ≥ 1 and exponents ≥ 0: the bases are the four ellipse numbers (`holds/covers.py:217-222`), or 1 where a row is not finite (:491). At :612 the bases are 1.6 to 14 with the exponent −18, so the powers are above 14⁻¹⁸ > 2⁻⁶⁹. (The Lean model `torch_pow` asks the bound for bases ≥ 1 only.) The base of the power s^γ in `form` can be below 1. A power is a watched operation, so with 0 events (M) the held s^γ is 0 or at least 2⁻¹⁰²² (by reading of the monitor). A relative error of 10⁻¹⁰ would do no harm, because the factor 1+10⁻⁹ in this function pays it.
- p+2 ≤ 49, |ω_a|β/2 ≤ 1000, γ ≤ 100. *(D2), (D6).*
- The products of cuBLAS at :496 and :509: (B), as under `cell`. *Specification: `Common/Assumptions.md`, section 5, row "Matrix products": for the certified run checked for every number of these products (`checks/cublas/`: script, proof by hand, result: passed); for another run assumed, supported by trials (P4).*

**Concludes.** One output M (axis, ellipse, piece, mode, kind). Kind 0 is the vector D_h, kind 1 the matrix ∇b_h − B′_h (b only). No other change than the cache of `cell`. If M is finite, then on the ellipse of `_bounds` times [−1,1]
- M ≥ (1+0.99·10⁻⁹)·M°, where M° is the formula under *Computes* without its first factor, in exact arithmetic with the held bounds, Sa and B;
- M° ≥ (Σ_h Σ_comp|D_h,comp|²)^{1/2}, in kind 1 with the matrix in place of D_h, for the components in the cylindrical frame, with the phase factor;
- M is also ≥ 10⁹ times the part of the sample error that comes from the coefficients V, and M dominates all intermediate sums of `form` at the real points s₁, s₂ ∈ [−1,1], for the use in `cell_errors`. (The 12 numbers are bounds there too.)

M is +∞ where a bound is not finite. It can also be +∞ or NaN by overflow (NaN from ∞·0): the exponent |ω|β·½|arg w| goes up to about 1571 by (D2), and e^710 is already too large. The caller handles this.

**Computes.** M = (1+10⁻⁹)·[Σ_{ij} A_r^i A_z^j Sa_{ij} + F·max(1,|x|+|Q|)^g·e^{|ω|β·½|arg w|}]. A_r, A_z are the ellipse numbers of r, z; F is the root of the sum of squares of `form` in the version for bounds; its J is Σ A_ξ^μA_η^ν B_{μν}; g = 1 for the vector, 2 for the gradient. Pieces in rings i ≥ last have only the first part, because the true field is 0 there.

**Why.** Fix a point of the ellipse times [−1,1] and a mode.

*Spline.* With the local coordinates ζ, ζ′ in K the spline has the components ΣC_ij·√((2i+1)(2j+1))/h_K·P_i(ζ)P_j(ζ′), because P̃_i = √(2i+1)/√h_K·P_i is orthonormal on an interval of length h_K. |P_i(ζ)| ≤ A_r^i, since P_i = Σc_kT_k with c_k ≥ 0, Σc_k = P_i(1) = 1 and |T_k| ≤ A^k. Minkowski's inequality in l² over holds and components gives ≤ ΣA_r^iA_z^jSa_ij.

*True field.* In the same way each jet has an l² norm over the holds ≤ ΣA_ξ^μA_η^νB_μν (`cell`, conclusion 3). `form` with bounds gives ≥ (1−100u) times the l² norm over the holds of each spherical component; the root of the sum of the squares is the norm over components and holds. The components in the frame (r, φ, z) come by the matrix with rows (Q,x), (x,−Q) for (R,θ), and by 1 for φ. This matrix is Q·diag(1,−1)+x·(exchange), so its norm is ≤ |Q|+|x|, also for complex Q, x. For the gradient it acts on rows and on columns: the square. The same bound holds if all entries are replaced by their moduli, as `cell_errors` needs it. The phase has the modulus |e^{½iωβ log w}| = e^{−½ωβ arg w} ≤ e^{|ω|β·½|arg w|}. For i ≥ last, or without an active mode, the true field is 0. The frame and the order 3·(component)+(direction) are those of the columns.

*Rounding,* relative, all terms ≥ 0, no loss by (M). Powers and their product 11u; the sum of ≤ 49² products 2402u; `form` 100u and 5u for s^γ; squares, sum of 9, root 12u; |x|+|Q| and the three products 8u; the exponent has ≤ 3 roundings and is ≤ 2000·π/4 < 1571, so ≤ 4720u; exp 3u; the last sum, the factor 1+10⁻⁹ and its product 3u. Together < 8000u < 10⁻¹², so 0.99·10⁻⁹ remain. Conclusion 2 on V: |V|+10⁹E stands in B.

*Not finite.* The numbers here are ≥ 0, and only sums, products, roots, powers with exponents ≥ 0 and exp are formed. ∞ gives ∞ or, as 0·∞, NaN; none of them becomes a finite number again, except by an exponent 0. For the ellipse numbers this does not occur: a row that is not finite was replaced by 1 at :491, and gets +∞ at :528. The clamp at :514 meets only finite numbers. The places (`idx`, `ac`) in :524, :526 are all different, so each sum is added once.

**Read a second time** (30 December 2026). Source, page and the statement in Lean were compared, and the proof by hand was done again: they agree, no error.

**Used by.** :610.

**Open.** Nothing.

- **[Lean]** `HoldErrors._majorants.contract` (`Audit/holds/EnclosuresCellMajProof.lean`), for one piece and one entry: if a number of `_bounds` is not finite, M = +∞; if M is finite, the finite jets of line 516 are at least 1−10⁴u times the exact ones, and M ≥ (1+0.99·10⁻⁹)·M°, with M° made from the exact jets. `_majorants.nonneg` and `_majorants.exists_result` belong to it. It assumes the data limits above and the conditions on the range monitor (`MajorantQuiet`), among them that the held s^γ is 0 or at least 2⁻¹⁰²². **Not** in Lean: that M° bounds the length of D_h (the second conclusion above), the last one (sample error and intermediate sums of `form`), and the loops over pieces, ellipses and modes.

## `HoldErrors.weights_of_pieces` (lines 530-554)

**Assumes.**
- `boundary_value` at a held v ≤ 0.8718c: a constant is exact, a line has one rounding, an arc √(c²−v²) = l errs by ≤ (1.005c²/l+l)u. *Contract of `holds/covers.py:26-31`.*
- The pieces are those of `covers.pieces` or halves of them, not polar. *Caller: :653. Test :448 has seen the same rows.*
- All values of the sides, and the radii of the arcs, are ≤ 5800 in modulus, and the exact value of an arc of radius c is ≥ 0.4899c. *(D3) and (D4), for the pieces of `covers.pieces`: 2.05(1+4u)·D ≤ 2.05(1+4u)·√2·2000 < 5799. For their halves too, because each side is monotone in v.* The test :548 only gives 10⁹; it fails for NaN and for −∞ (a point outside the arc).
- The lower side is ≥ 0, and the radius of an arc is ≥ 2⁻⁵⁰⁰. *`holds/covers.py:90-107`: all constants, slopes and roots are ≥ 0; the constants r₁ and z₁ are sides of the box, and that they are ≥ 0 is the data check of `covers.md`, `pieces`, Assumes (`models/exact_checks.py:236-238`). Circles have radius ≥ 9·10⁻¹³ (:78, :86).* Without the first, T is false: if all four values are negative, the factor 1+10⁻¹² lowers them.

**Concludes.** One output, an array with three numbers (A, B, T) per piece. Let v = v(s₁) be the outer variable, lo(v), hi(v) the exact sides for the held parameters. For all s₁ ∈ [−1,1]: A + B·s₁ ≥ max(hi(v)−lo(v), 0), and T ≥ each point between lo(v) and hi(v). Also |B| < A for the held numbers, so A + B·s₁ ≥ (1−|s₁|)·A > 0; `cell_errors`, *Why*, step 3, uses this for the rounding of the held factor.

**Computes.** The values of the sides at both ends. An upper arc √(c²−v²) is replaced by its tangent at the middle: apex ± (mid/apex)·(half width). gap_± = max(hi−lo, 0) + 10⁻¹¹ at the ends; A, B from their half sum and half difference; T = (largest of the four values)(1+10⁻¹²)+10⁻¹¹.

**Why.**
*Without rounding.* An arc is concave. A lower side (constant, line or arc) lies above its chord, so lo(v) ≥ the linear function through lo(a), lo(b). An upper side is linear, or lies below its tangent at any point; the tangent is taken at the *held* middle m, so its point of contact is exact. So hi−lo ≤ L, a linear function of s₁, and max(L,0) ≤ the linear function through max(L(−1),0) and max(L(1),0), which is what A+B·s₁ is.

*Rounding.* Let c be the radius of an upper arc, λ = √(1−m²/c²) ≥ 0.4899, g = (b−a)/2. In units of c·u:
- an arc value errs by ≤ 1.005/λ+λ ≤ 2.55 (convex in λ, largest at 0.4899);
- f = m·g/(λc²) ≤ 0.215: as a ≥ 0, g ≤ m and g ≤ b−m up to rounding; with b ≤ 0.8718c, m ≤ b/2 gives f ≤ m²/λ ≤ 0.212, and m ≥ b/2 gives m(b−m)/λ ≤ 0.215 (here c = 1). In the same way f/λ ≤ 0.256;
- the value of the tangent at an end is apex ± f. The apex errs by 2.55; its error changes f by ≤ 2.55·0.256 = 0.66; half width, quotient and product change it by 3·0.215 = 0.65; the held middle is off by ≤ 0.872, with the slope 0.8718/0.4899 ≤ 1.78 this is 1.56; the last sum, with a value ≤ 1.12, gives 1.12. Together ≤ 6.6.

All lengths are ≤ 1.12·5800. So in units of 5800u: hi 6.6, lo 2.55, their difference 1.12, the sum with 10⁻¹¹ 1.13, the two roundings in A and B together 2.3: 13.7 units = 8.9·10⁻¹² < 10⁻¹¹. The added 10⁻¹¹ in each gap pays this for all |s₁| ≤ 1. T: each point between lo and hi is ≤ one of the four exact end values, since lo and the tangent are monotone; the held ones err by ≤ 6.6 units, and two roundings add 2.3; 8.9 units < 10⁻¹¹.

*|B| < A.* Each gap is ≥ 10⁻¹¹, and the roundings move A∓B away from the gap at that end by less than 1.4·5800u < 10⁻¹¹. So A−B > 0 and A+B > 0.

*Not finite.* `boundary_value` gives −∞ if m or an end is outside the circle, and −∞ fails :548. NaN fails :548 too. The divisor `apex` is > 0 or −∞, never 0, because the held number under the root is > 0 for v < 0.8718c. Tiny products are events (M).

**Used by.** :653.

**Open.** Nothing.

## `HoldErrors.cell_errors` (lines 556-643)

**Assumes.**
- `box` is a square cell with corners that are multiples of its side; (D3). *Caller: :767 with the boxes of the cells (`holds/stage.py:52`).*
- For b: `stored` holds the columns that the other stages use, or `None` if there is no file; then the spline counts as 0 on K, and it is 0 there (`rounding_of_columns`, conclusion 2). The arrays have the right shape (hold, component, i, j). *Test `holds/columns.py:75`, in the unit `columns` of this stage: the stored columns equal the recomputed ones in shape and in every bit. This matters, because :584-585 would silently repeat an array with only one hold.* *Caller: :767 with `data.hold` (`holds/stage.py:52`). A listed mode without column counts as 0. A stored mode that is not listed must be the conjugate of a listed one, test :569-571. b and its gradient have the same modes, test :572. Finite: (D5).*
- `covers.pieces` returns rows, at least one, each with a mesh cell (i,j), such that the rows with (i,j) cover K ∩ (mesh cell (i,j)). A piece may stick out of both. *Contract of `holds/covers.py:70-125`.*
- For X: the columns that `holds/splines.py:380-456` gives are the Legendre coefficients of the exact spline up to an error that `err2` bounds. If it gives nothing, or is not asked because r1 or z1 is at least the spline radius (:575), the spline is 0 on K. *Its contract, conclusions 1 to 3.*
- The contracts of `_majorants` and `_quadrature`. No tiny result in the products of :592-594, 598-603 and :612-621. *(M).*
- No piece of K lies in a ring i ≥ `last`+999. (With spline columns, :597 drops such pieces without a message.) *(D3), (D7): in each ring ln(R_{i+1}/R_i) = ∫dt/(t(1−t)) ≥ (t_{i+1}−t_i)/max t(1−t) ≥ 1/100.1, because max t(1−t) ≤ min(t_{i+1}(1−t_i), ¼). A piece lies in a ring that K reaches, up to 10⁻¹³, so R_i ≤ 2000√2·(1+10⁻¹²) < 2829; and R_last ≥ 134.99. So i ≤ `last` + 100.1·ln(2829/134.99) < `last`+306.*
- k ≤ 1000. *(D8).* The degree is d ≤ 12, 1 ≤ γ ≤ 100. *(D3), (D6).*
- The columns are the coefficients of the spline in the products of orthonormal Legendre polynomials on K, degree ≤ d in each variable, in the frame (r, φ, z), the gradient with components in the order 3·(component)+(direction). *The same contracts.*

**Concludes.** Four outputs. S_h is the spline whose coefficients are the held columns, D_h = (true field)_h − S_h, both for one mode a without its conjugate. For b let B′_h be the matrix field with the held columns Xb (:585), and D′_h = ∇(true field)_h − B′_h. The columns b and Xb were rounded separately. So B′_h is close to ∇S_h but not equal to it, and D′_h is not ∇D_h.
1. **e2 (mode, kind): e2 ≥ ∫_K r Σ_h|D_h|² dr dz**, for kind 0; for kind 1 the same with D′_h (b only). The leaves use the same two fields S_h and B′_h. There is no factor 4π and no factor mult(a) in it. With 0 events (M), each number of e2 is 0 or > 10⁻²⁰¹ ("Least size" under *Why*).
2. `quadrature`: the Gauss sum alone. It is stored and read by nobody.
3. The number of pieces. The caller drops it.
4. `err2`: for X the numbers that came with the columns, unchanged. By conclusion 3 of `HoldSplines.columns` one has (4π·r2·Σ|(held column) − (exact one)|²)^{1/2} ≤ 0.97·err2^{1/2} + 10⁻²⁶⁶Λ_K + 10⁻¹⁵⁰, both signs of the modes included, where Λ_K is the largest entry of the spline tables on K. So they bound the distance of S_h from the exact spline only if Λ_K is not huge, see Open. For b it is 0, because the unit `columns` handles that error (`holds/stage.py:34-41`).

Changed fields, for X: `gram`, `gram_length`, `gram_additions`, `tail`; for b only `tail`, which nobody reads. What they mean is under `_quadrature`.

There are three ways out:
- *K inside R₃* (:595): the true field is 0. e2 is r2·Σ|C|², and e2 times the held weight μ_a ≥ 4π·mult(a) of the mode goes to the tail.
- *No piece left* (:641): zeros. This occurs only if K lies in rings i ≥ last and there is no spline column. Then both fields are 0. The fourth output 0 is right, too.
- *Otherwise* (:643) the result of `_quadrature`.

On a piece of the mesh cell (i,j) let D_h (in kind 1 D′_h) be formed with the polynomials of that cell, also where the piece sticks out. For the pieces that go to `_quadrature`, with a bound `rem` per mode and kind: let p be the polynomial of degree ≤ 18 in s₁ and in s₂ that comes from D_h by cutting the Chebyshev series in both variables, ε = sup|D_h − p| in l² over holds and components, and σ the largest error of a computed sample, also in l². Then rem ≥ 2ε + σ, rem = 0 only if D_h and all its samples are 0 on the piece, and rem < 3·10⁵¹.

**Computes.** δ₀, δ₁ = min over ρ of 2M/((ρ−1)ρ¹⁸) for the two axes; rem = 2(δ₀+Λδ₁) + 10⁻⁹·min M, plus 10⁻¹⁰⁰ if this last term is not 0. A piece is halved along an axis while δ₀ > tol/2, or Λδ₁ > tol/2, or a number is not finite, for some mode. The loop has 14 rounds, and it must find the list empty at the *beginning* of a round; otherwise the program stops with an error, even if the last round kept all pieces. So all pieces are kept in the first 13 rounds, and a kept piece was halved at most 12 times along each axis. Rings i ≥ last are kept only if there is a spline column, and then up to `last`+998.

**Why.**
- *Inside R₃.* The held corner distance is below R̂₃(1−10⁻⁹), so K lies in R < R₃, and D_h = −S_h. Let p be a polynomial of degree ≤ d with ∫|p|² = 1 over [−1,1]. Then |p|² ≤ Σ(2i+1)/2 = (d+1)²/2, so with ε = (d+1)⁻² the part 1−x < ε contributes ≤ ½ to the integral, and ∫(1−x)|p|² ≥ ε/2. For r = r2−h_K(1−x)/2 this gives ∫_K r|S|² ≤ (r2−h_K/(4(d+1)²))·Σ|C|², also summed over holds and components. By (D3), D/h_K ≤ 101332/(d(d+1)), so the room is ≥ d/(405328(d+1)) ≥ 1.2·10⁻⁶ of r2Σ|C|². The held sum has ≤ 1000·9·169 terms and loses ≤ 1.6·10⁶u < 2·10⁻¹⁰. So e2 ≥ ∫_K rΣ|S_h|².
- *Least size.* Three ways out. *Inside R₃:* a raised modulus is 0 or ≥ 10⁻⁶⁰ (:592), and r2 ≥ 1.25, because half sides are ≥ 0.625 (data check `defect/projected.py:423`, for all cells). So a sum of these terms is 0 or > 10⁻¹²¹. *No piece left:* 0. *`_quadrature`:* take one mode and kind; if rem > 0 for one piece, its Gauss sum is raised to at least the double next to 10⁻²⁰⁰ (:749), and what follows only adds numbers ≥ 0 and multiplies by 1+5·10⁻⁴, with a few roundings: > 10⁻²⁰¹. If rem = 0 for all pieces, all Gauss sums are 0 (test :750), and so is e2.
- *The bound of the columns, Sa* (:598-603). Take one mode, one kind and one pair of degrees. The raised modulus loses 5u. The square, the sum of ≤ 9k ≤ 9000 terms and the root lose ≤ 4501u, because the root halves what stands under it. The two numbers √(2i+1), their product and the product with the sum lose 4u, the quotient by h_K 2u, the last factor and its product 2u. Together ≤ 4515u, and 10⁻¹² = 9007u pays it. So Sa is as large as `_majorants` needs. A column that is not finite stops the program at :599.
- *Cutting the series.* Let F be holomorphic near the closed ellipse E_ρ with values in l², |F| ≤ M there. Its Chebyshev coefficients are ≤ 2Mρ^{−k}, so cutting after degree 18 errs by ≤ 2M/((ρ−1)ρ¹⁸) on [−1,1]. The cut itself has the norm (1/π)∫₀^π|sin(18.5θ)|/sin(θ/2)dθ in the maximum norm. As sin(θ/2) ≥ θ/π, this is ≤ ∫₀^{18.5π}|sin v|/v dv ≤ 1+ln(18.5π) = 5.06… < Λ = 5.19. Let P₁, P₂ be the cuts in s₁, s₂, and p = P₁P₂D. Then |D−p| ≤ |D−P₁D|+|P₁(D−P₂D)| ≤ δ₀+Λδ₁, by `_majorants` for the axes 0 and 1. The held δ, Λδ₁, sums and products err by ≤ 12u; the factor 1+0.99·10⁻⁹ in M pays it. So 2(δ₀+Λδ₁) ≥ 2ε as held. *In Lean (`Common/ChebyshevCut.lean`): the norm of the cut is `ChebyshevCut.lebesgue_eighteen`, the bound for one variable `ChebyshevCut.cut_error` (the coefficients from `sup_46a`), and |D−p| ≤ δ₀+5.19·δ₁ is `ChebyshevCut.cut_holds`. It asks D to be continuous and, in each variable on [−1,1], the restriction of an F as above. Λ of the program is 4+(4/π²)·log 19 = 5.1933 ≥ 5.19.*
- *The loop.* Two halves share the held middle, so they cover the piece without a gap, whatever the rounding. A kept piece passed all tests with its own M.
- *NaN and infinity.* A value of δ that is not finite forces a halving (:615). If the minimum over ρ skipped a NaN, the other ellipses would still give a true bound. The comparison with tol/2 is false for NaN, but :615 catches it. A NaN in the last term fails :619. If the test holds, eps_s < 10⁵¹, and 2(δ₀+Λδ₁) ≤ 2·tol. So rem is finite and < 3·10⁵¹.
- *rem = 0.* The last term is 0 only if min M = 0, since M·10⁻⁹ is watched (M). Then on one ellipse all summands of M are 0. As each number of `_bounds` is > 0 (a disc has a radius ≥ 10⁻¹⁴⁰), all spline columns of the mode and kind and all B are 0 (the raisings give a number > 0 where an entry is not 0). For n ≠ 0 the summands of |u_R|, |u_θ| in `form`, for n = 0 those of |u_φ| and |u_R|, contain each of the two scalars with a factor > 0. In kind 1 the entry (u_R, ∂_θ) does so for n ≠ 0, and the entries (u_R, ∂_φ) and (u_φ, ∂_φ) for n = 0. So all coefficients are 0, the held samples are 0 exactly, and D_h = 0.
- *Samples.* σ is the l² norm over holds and components of the difference between the held sample at the held node and D_h at the exact node. Claim: σ ≤ 9.3·10⁻¹⁰·M for each of the ellipses and both axes, so σ ≤ the held last term of rem. Write M₁ for the part of M that comes from the true field and M₃ for the part from the spline columns.
  Let 𝔽(·) be the call of `form` with bounds, followed by the frame with moduli, as a function of the moduli of the jet coefficients; it is linear and grows with each of them. Let V′ be the V of the call at :694, while V and E are those of the first call, which stand in B. By `cell`, conclusion 2, |V−c| and |V′−c| are ≤ 0.81·E, so |c| and |V′| are ≤ |V|+2E. For one hold the error of the true part is then ≤ 0.81·𝔽(E) + (S+ϑ)·𝔽(|V|+2E), where S is the shift of the nodes in the polynomials (below) and ϑ all other roundings. As S+ϑ ≤ 9.2·10⁻¹⁰ (below) and 0.81+2·9.2·10⁻¹⁰ < 0.92, this is ≤ 9.2·10⁻¹⁰·𝔽(|V|+10⁹E). With the l² norm over the holds taken inside, by B, it is ≤ 9.2·10⁻¹⁰·M₁. The phase has modulus 1 here and ≥ 1 in M.
  *ϑ, in units of u.* The recurrence for degrees ≤ 48: 2·4.1·48·47 = 18500 (`legendre_values`, conclusion 1, with T_k(A) ≤ the power of the ellipse number). The sum of ≤ 49² products: 2403. The arguments, against their bounds in M (conclusion of `_bounds` for real points): t 37+2.1, s 37+3.1, 1/R 37+2.1; y = (R/r_c)²: 2·39.1+1 = 79.2, so χ ≤ 82 and 1/w ≤ 83; x and Q ≤ 93 (after step 5). So η_a ≤ 100u, 14 factors: 1400. The operations: 90. s^γ: 40.1·100 = 4010. The phase ½ωβ·ln(1+y), with |½ωβ| ≤ 1000 and y ≤ 729.1 by (D2), ln ≤ 6.6: y changes the logarithm by ≤ 79.2, `log1p` errs by 4·6.6, two complex products by 6·6.6: ≤ 145200; e^{iy} 16. The sum is ≤ 1.73·10⁵u ≤ 0.2·10⁻¹⁰. With S ≤ 9·10⁻¹⁰ (D2): S+ϑ ≤ 9.2·10⁻¹⁰.
  *The spline part.* The shift of the nodes costs S′ ≤ 9·10⁻¹⁰ of M₃ (D3). The recurrence, degree ≤ 12: 2·4.1·12·11 = 1083; for each variable the factors √(2i+1), 1/√h_K and their products 7; the product of the two 1; the sum of ≤ 169 products 169: together ≤ 1268u = 1.5·10⁻¹³. So ≤ 9.01·10⁻¹⁰·M₃.
  The sum of the two parts is rounded once, u(M₁+M₃). Together ≤ 9.3·10⁻¹⁰·M < 10⁻⁹·M.
- *Where S and S′ come from* (the numbers in (D2), (D3)). *(In Lean, in part: `Audit/Common/HoldNodes.lean`, `HoldSides.lean`, `HoldAngles.lean`, `HoldLocalCoords.lean` and `HoldPieceNode.lean`, namespace `holds.enclosures.HoldQuotients`; `node_chain` gives the radius and the two quotients of one node, with the facts about the piece as hypotheses (`NodeFacts`). `HoldNodeCoordinates.lean` adds: `inner_node_sharp` (the inner variable of step 2 as `node_chain` asks it, node error 18.015u); `ring_t`, `ring_s`, `near_ring`, the cases of step 6; `coordinate_t`, `coordinate_s` from the held radius to ξ and `coordinate_eta` from the quotients to η; `box_local`, the sum S′ of step 3. By hand: `NodeFacts` from steps 4 and 5 (they need the conclusions (c), (d) of `pieces`, which have no Lean proof); t_{i+1}−t_i ≤ M_i from (D2); that a node which passes the test of :707 lies within 10⁻⁵ of a half width of the ring; Legendre's derivative bound of step 1 joined to `box_local`.)* An earlier derivation was gone through step by step. In two steps it used facts about `pieces` that no page concludes; here they are replaced. A second reader went through steps 1 to 6 before steps 4 and 5 were written out. Another one went through the written text of all six steps and calculated the constants of steps 2 to 6 again. Neither found a mistake.
  1. *Polynomials.* Let ζ be real, ζ⁺ = max(|ζ|,1) and a = ζ⁺+√(ζ⁺²−1). Then |P_m(ζ)| ≤ a^m and |P_m′(ζ)| ≤ ½m(m+1)·a^{m−1}, because P_m = Σc_kT_k with c_k ≥ 0, Σc_k = 1, Σc_kk² = P_m′(1) = ½m(m+1), and |T_k′| ≤ k²a^{k−1}. The ellipse numbers of `_bounds` are ≥ a at the exact node. So it does not matter how far a node lies outside K or its mesh cell. If the two coordinates of a node are shifted by δ₁u and δ₂u, then P_mP_n changes by at most ½D₀(D₀+1)(δ₁+δ₂)u·1.0002·A_r^mA_z^n for all degrees m, n ≤ D₀, and in the same way with A_ξ, A_η. The factor 1.0002 pays that a can be a little larger at the shifted point: ln a = arccosh ζ⁺ grows by ≤ √(2δ) if ζ⁺ grows by δ. Here ½D₀(D₀+1)δ ≤ 9.1·10⁻¹⁰ by (D2), (D3), so (m+n)√(2δ) ≤ 2D₀√(2δ) ≤ 1.3·10⁻⁴.
  2. *The held node.* The outer variable runs over [a,b] with a ≥ 0, the inner one over [c′,d′] ⊂ [0,1]; c′, d′ are multiples of 2⁻¹² and d′−c′ is a power of 2, held without error. At the exact node let v, k be the two variables, l, h the two sides at v, and w = (1−k)l+kh. The nodes err by < 2·10⁻¹⁵ < 18.02u. *Outer:* the node gives 9.01(b−a), half width and product b−a, the sum a+b gives ½(a+b), the last sum v. So |v̂−v| ≤ A·u with A = 10.51b−9.50a+v ≤ 11.52b. *Inner:* the product with ½(d′−c′) is exact, so |k̂−k| ≤ (9.01(d′−c′)+k)u. *At fixed v̂* the held ŵ errs by ≤ d·u, d = (1−k)e_l+ke_h+9.01(d′−c′)|h−l|+3k|h−l|+w; here e = c²/l+l for an arc of radius c (`param_map`), l for a line through 0, 0 for a constant; of the 3k|h−l| one part is the rounding of k̂, two are the difference h−l and its product with k; w is the last sum. Products of two errors are far below the digits that were rounded up.
  3. *S′.* All sides lie in [0,2D]: ≥ 0 because all constants, slopes and roots are (`holds/covers.py:90-107`), ≤ 2D by (D4); its factor 1+10u changes nothing in the digits given here. Further b ≤ D (`holds/covers.py:99, 104`), and the slope of a side times b is ≤ 2D (for an arc ≤ 1.78D). So the shift of v moves w by ≤ 23.05Du. For an arc e ≤ 2.5312·2.05D ≤ 5.19D. So d ≤ (5.19+18.02+6+2)D = 31.21D, and |r̂−r|+|ẑ−z| ≤ (11.52+23.05+31.21)Du ≤ 65.8Du. The local coordinate is 2(r−r1)/h_K−1; its own roundings cost ≤ 9u for each axis, or ≤ 9u·a if the node lies outside K (then a^{m−1} stands in the bound of P_m′, so the result is the same). With ϱ = D/h_K ≥ 1 and the degree d₀ the relative error is ≤ 1.0002·½d₀(d₀+1)(2·65.8ϱ+18)u = 1.0002·d₀(d₀+1)(65.8ϱ+9)u ≤ d₀(d₀+1)(80ϱ+6)u = S′. (In (D3) d₀ is called d.)
  4. *S, radius.* Rings 3 ≤ i < last; lengths in units of the exact R_i; K₀ = R_{i+1}/R_i ≤ 2 by (D2). S is needed only where the true field has a coefficient ≠ 0. There :707 tests every node of every kept piece of the mesh cell, and all halves of a row of `pieces` are kept in the end.
     *Where the nodes lie.* t_{i+1}−t_i = (K₀−1)t_i(1−t_{i+1}) ≤ t(1−t) on the ring, as K₀ ≤ 2. So 2h_i ≤ t(1−t). As dR/R = dt/(t(1−t)), a node that passes :707 has 1−0.51·10⁻⁶ ≤ r ≤ K₀(1+0.51·10⁻⁶) (0.01·10⁻⁶ pays two errors, and neither bound needs this step, so there is no circle: the error of ξ̂ for the held point itself, which is step 6 with 2.01u in place of 37u, so ≤ 9·10⁻¹⁰; and the distance of the held node from the exact one, < 100u by step 2 with the sizes of (D4) alone; in the same way for η̂). By `holds/covers.py:105` v/r is ≤ 0.87 or ≤ √(1−0.5²), up to 10⁻⁶; so v ≤ 0.8701r and w ≥ 0.4928r, w ≥ 0.5664v. Put s₀ = 0.9931286 (the outermost node) and e = (1−s₀)/2 = 0.0034357. The node with v = b−e(b−a) gives (1−e)b ≤ 0.8701·2.00001, so b ≤ 1.7464. By (D4) all sides lie in [0, 2.00001], and an arc of radius c has l ≥ 0.4899c, so v/l ≤ 1.7796. A lower arc has the radius 1, an upper arc K₀, up to 10⁻¹² (`holds/covers.py:86, 98, 103, 107`).
     *If a side is a line, y = cv, then b ≤ 2.05a.* It is enough to show it for the whole row. Let P_a, P_b be the points of the line at a and b; b/a = |P_b|/|P_a|. The piece at this corner of the row has a node at a distance ≤ e(|P_b|−|P_a|)+e·2.00001 from the corner. At b: |P_b| ≤ 2.00001+e|P_b|+0.0069, so |P_b| ≤ 2.0139. At a: |P_a| ≥ 0.999999−0.0069−e(|P_b|−|P_a|), so |P_a| ≥ 0.9895. The ratio is ≤ 2.036.
     *Shift of v.* Let l′, h′ be the slopes and W = (1−k)l′+kh′. If v moves by dv, ln r moves by N·dv/r², N = v+wW. For a constant l′ = 0, for a line l′ = l/v, for an arc l′ = −v/l. So vW ≤ w and W ≥ −vM, M = (1−k)σ_l/l+kσ_h/h, with σ = 1 for an arc and 0 otherwise. *0 ≤ wM ≤ 1.583:* if only lo is an arc, put q = h/l ≤ 2.00001/0.4899 ≤ 4.0826; wM = (1−k)(1+(q−1)k) ≤ max(1, q²/(4(q−1))) ≤ 1.353. If only hi is one, put q = l/h ≤ 2.00001K₀/(2·0.4899K₀) ≤ 2.0414 (by (D4) the sides are ≤ K₀(1+10⁻⁹)); wM = k(q−(q−1)k) ≤ 1.001. If both are, q = h/l, wM = 1+k(1−k)(q+1/q−2) ≤ 1+(q+1/q−2)/4 ≤ 1.582.
       No line: W = −vM, |N| = v|1−wM| ≤ v, and |N|A/r² ≤ (10.51·v·b+v²)/r² ≤ 10.51·0.8701·1.7464·1.00001+0.7571 ≤ 16.8.
       With a line: vN = v²+w·vW lies between v²(1−1.583) and v²+w², so |vN| ≤ r² and |N|A/r² ≤ A/v. With a ≥ b/2.05 and v ≥ a: A/v ≤ (10.51−9.50/2.05)·2.05+1 ≤ 13.1.
     *Part d.* It moves ln r by w·d/r². (i) (1−k)e_l+ke_h ≤ 2w+v²M, because e = 2l+v²/l for an arc; times w this is ≤ 2w²+1.583v² ≤ 2r². (ii) k|h−l| = |w−l|. If w ≥ l, w(3|w−l|+w) ≤ 4w². If w < l, it is ≤ 3w(2.00001−w)+w² ≤ 3.0001+w² ≤ 4.001r². (iii) Let G = (d′−c′)|h−l|. The 20 nodes with this s₁ have the same v, and their w fill a range of length s₀G; let l₁, h₁ be its ends. They pass :707, so v²+l₁² ≥ 1 and v²+h₁² ≤ 4 (both up to 2·10⁻⁶), and l₁ ≥ 0.5664v. *Claim: w(h₁−l₁) ≤ v²+w²* for w ≥ l₁, that is h₁−l₁ ≤ w+v²/w. If l₁ ≥ v, the right side is least at w = l₁, and (2l₁+v²/l₁)² ≥ 4(l₁²+v²) ≥ 4 ≥ h₁². If l₁ < v, then v ≥ 0.7071 and w+v²/w ≥ 2v ≥ 1.414. Here h₁−l₁ ≤ √(4−v²)−√(1−v²), which grows with v, so ≤ 1.3080 for v ≤ 0.8701; for larger v it is ≤ √(4−v²)−0.5664v, which falls, so again ≤ 1.3080. The claim gives wG ≤ 1.008r² (1/s₀ = 1.00692). Together w·d ≤ (2+9.01·1.008+4.001)r² ≤ 15.1r².
     *Sum.* 16.8+15.1, and 2.01 for R̂: |R̂/R−1| ≤ 33.92u. The page goes on with the larger number 37u.
  5. *S, angle.* One of v/r, w/r is x, the other is Q. If v moves by dv and w by W·dv+δw, then v/r moves by (w/r)·(S_g·dv−v·δw)/r² and w/r by −(v/r) times the same number, with S_g = w−vW. So |x̂−x| ≤ (Q·P+3.01)u with P = (S_g·A+v·d)/r²; 3.01 is R̂ and the quotient. A constant contributes l to S_g, a line 0, an arc l+v²/l; so 0 ≤ S_g ≤ w+v²M.
     *Part d.* v(2w+v²M) ≤ 2vw+1.7796v² ≤ (0.8898+√(1+0.8898²))r² ≤ 2.23r². v(3|w−l|+w) ≤ 4vw ≤ 2r² if l ≤ w, and otherwise ≤ 3·0.8701·(2.00002−0.4928)r²+½r² ≤ 4.44r². *vG ≤ 1.148r²:* for v ≤ 0.8701, v(h₁−l₁) ≤ v(√(4−v²)−√(1−v²)) ≤ 0.8701·1.3080 = 1.1381, and v²+w² ≥ 1. For larger v, v(h₁−l₁)/(v²+w²) ≤ (√(4/v²−1)−0.5664)/(1+0.5664²) ≤ (2.0697−0.5664)/1.3208 = 1.1382. Divide by s₀. So v·d ≤ (2.23+9.01·1.148+4.44)r² ≤ 17.14r², and ≤ 14.70r² if l ≤ w(1+2·10⁻⁵).
     *(i) lo is an arc.* If hi is one too, h ≥ l; so S_g ≤ w+v²/l. All nodes have r ≥ 1−0.51·10⁻⁶ = √(v²+l²) up to 10⁻⁶, so w ≥ (1−10⁻⁵)l. There (w+v²/l)/(v²+w²) falls with w, so it is ≤ 1.0001/l ≤ 2.0415. And b ≤ 0.8718, A ≤ 11.51b ≤ 10.035. So P ≤ 20.49+14.70 = 35.19.
     *(ii) Only hi is an arc.* Then S_g ≤ w+kv²/h ≤ w·K₀²/h², because kh ≤ w. Put y = v/K₀, h² = K₀²(1−y²), b ≤ 0.8718K₀, A ≤ K₀(9.163+y). If h ≤ v: w ≤ h(1+10⁻⁵), and w/(v²+w²) grows with w up to v, so S_gA/r² ≤ 1.0001·K₀(9.163+y)/h ≤ 1.0001·10.035/0.4899 = 20.49. If h > v, y ≤ 0.7072. For y ≤ ¼ use w/r² ≤ 1.00001: ≤ 1.00001·2·9.413/0.9375 = 20.09. For y ≥ ¼ use w/r² ≤ 1/(2v): ≤ (9.163+y)/(2y(1−y²)); y(1−y²) is concave, so it is ≥ its smaller end value 0.234375; ≤ 9.8702/0.46875 = 21.06. So P ≤ 21.06+17.14 = 38.20.
     *(iii) No arc.* S_g ≤ w, and wA/r² ≤ 10.51·b/r+vw/r² ≤ 18.36+0.5 = 18.86. So P ≤ 36.00.
     On the cell Q² = 1−x² ≤ q_j²(1+1.1·10⁻⁶) with q_j = (1−x_j²)^{1/2}, because x ≥ x_j−10⁻⁶g_j and 1−x_j² ≥ 2g_j. So |x̂−x| ≤ (38.4q_j+3.01)u.
     *For "Samples".* The other quotient changes by the same P. So w/r, with w/r ≥ 0.4928 and v/w ≤ 1.7656, is off by ≤ (1.7656·38.2+3.01)u ≤ 71u of its value. v/r is off by ≤ ((w/r)P+3.01v/r)u. Here w·S_g ≤ w²+1.583v² ≤ 1.4414r², A ≤ 11.52b and w·d ≤ 15.1r², so this is ≤ (16.61+15.1+3.01)(b/r)u = 34.8(b/r)u. The point with v = b and the same k is a real point of the piece, so the bound of `_bounds` for v/r is ≥ b/√(1.7464²+2.00001²) ≥ b/2.6553. As r ≥ 1, v/r is off by ≤ 34.8·2.6553u ≤ 93u of its bound.
  6. *S, local coordinates.* With M_i = max t(1−t) and N_i = max min(t,1−t) on the ring, and the half widths h_i, g_j. The shift of R moves t by ≤ 37t(1−t)u. t̂ has 2 more roundings, ŝ 3. In the form with t, t ≤ ½, so t̂ errs by ≤ (37M_i+2.01N_i)u; in the form with s and t_i ≥ ½, ŝ errs by ≤ (37M_i+3.01N_i)u. If t_i < ½ < t_{i+1}, then t_i ≥ ⅓ by K₀ ≤ 2, M_i = ¼, N_i = ½, s ≤ ⅔, and 9.25+3.01·⅔ = 11.26 ≤ 37.1/4+2. So the error is always ≤ (37.1M_i+4N_i)u. *The coordinate:* the difference 2u, the half width 2u, the quotient by a number 4u, the last difference u: 9.01u. So |ξ̂−ξ| ≤ ((37.1M_i+4N_i)/h_i+9.01)u and |η̂−η| ≤ ((38.4q_j+3.01)/g_j+9.01)u. The data check has 43M_i, 4N_i, 40q_j, 4 and 12. By step 1 the error is ≤ 1.0002·½D₀(D₀+1)(sum)u with D₀ ≤ p+1. Against 12 stands 18.02·1.0002 = 18.03; the missing 6.03 is paid by (43−37.11)M_i/h_i ≥ 11.7, because 2h_i ≤ M_i; the factor 1.0002 costs ≤ 0.0008N_i/h_i ≤ 0.0008·2M_i/h_i, which is paid too. So the error is ≤ S for all degrees ≤ p+1.

  A trial of the writer with 7 million random pieces of a ring gave at most 25.8 for the radius and 32.5 for the angle, where 37 and 38.2 are used. A trial of the second reader with 14 million others gave 25.9 and 33.0. A third reader derived steps 4 and 5 again, and searched for the largest values under the conditions used there: 26.7 and 33.0. These trials prove nothing.
- *Very small numbers.* Between :677 and :751 the monitor is off. A real product, quotient or power loses ≤ 2⁻¹⁰⁷⁴, a complex one ≤ 2⁻¹⁰⁷². *Spline part:* the values of P_i are 0 or ≥ 2⁻⁴⁰⁰, so nothing is lost before the last product (:692), and nothing is multiplied after it. *True part:* behind a loss stand at most 10⁵ further operations, with these factors: t, s, x, Q, χ, 1/w, |P_μ| ≤ 1.01; 1/R < 101, |k_a| ≤ 4000, 1/|k_a| ≤ 1, |λ| ≤ 2+100+2000 (D2), (D6), (D7); and the jets. These are bounded by the coefficients, < 2·10²⁰ in modulus (:265), the table, < 7 (by Cauchy's inequality the coefficient of P_i in β is ≤ √((2i+1)/2)·(∫β²)^{1/2}; a bubble has ∫β² = 1 and i ≤ 48, a vertex function has |β| ≤ 1 and i ≤ 5), (h/σ)^δ ≤ 103 (D7), two derivatives with matrix entries ≤ 95 divided by half widths, and sums of length 49. The half widths are ≥ 10⁻⁸: in x because 4u·½(p+1)(p+2)/g_j ≤ 9·10⁻¹⁰ (D2), in t by (D7) with t ≥ 10⁻³ and 1−t ≥ 10/280. So |V| ≤ 2·10²⁰·(7·103)²·49⁴·95²·10¹⁶ < 10⁵⁴ and the jets are < 10⁵⁸. All together stays below 10⁹⁰, so λ(D̂) < 10⁹⁰·10⁵·2⁻¹⁰⁷² < 10⁻²⁰⁰. The amount 10⁻¹⁰⁰ in rem pays it. If this amount is missing, all coefficients are 0 and nothing is lost.

**Used by.** :767.

**Open.**
- **[warning]** For family X the number `err2` bounds the error of the spline columns only if the data table of the bubbles is not extreme (Λ_K ≤ 10²⁰⁰ is enough). No line tests this. It is the limit of `HoldSplines.columns` (`holds/splines.py:124-126, 380-456`), not a new one. This data keeps it: `LIMITS.md`, section 0 and row 29 (the entries that are not 0 have moduli between 0.94 and 37.9). The program does not test it.
- **[Lean]** One step only. `HoldErrors.cell_errors.contract` (`Audit/holds/EnclosuresErrorsStored.lean`) is about lines 592-594 (the number stored), 598-603 (the bound of the columns) and 612-621 and 629-634 (the Chebyshev remainder, the acceptance and the halving), each for the entries it names; `stored_tail.contract` (`EnclosuresErrorsTail.lean`) is about line 594. The least size of e2: `stored_sq.contract` (`EnclosuresErrorsStored.lean`) gives 0 or ≥ 10⁻¹²¹ for the sum inside R₃, and `e2_least.contract` (`EnclosuresErrorsLeast.lean`) 0 or ≥ 10⁻²⁰¹ for the sum of the pieces; both have ≥ where the text says >. The statements have rem ≤ 3·10⁵¹ where the text has <. They assume the facts on the Legendre basis for the degrees 2 to 12 (only degree 1 has a witness in Lean). No theorem joins them with `raised_moduli`, and the other conclusions are by hand.

## `HoldErrors._quadrature` (lines 645-754)

**Assumes.**
- `kept` is a list, not empty, of pieces with their `rem` as concluded in `cell_errors`; K, C, width, `err2` as there. *Caller: :643, after the test :640.*
- The contracts of `weights_of_pieces`, `cell`, `form`, `gauss_rule` and of `legendre_values` (`holds/fields.py:87-98`: the recurrence up to degree ≤ 48; values that are 0 or ≥ 2⁻⁴⁰⁰, tested also with the monitor off).
- No tiny result in the products of :653-670 (weights), :752 (tail) and :753 (e2). *(M): the monitor is on there. Between :677 and :751 it is off; there the floor :749 and the test :750 take its place.*
- The nodes lie in the mesh cell. *Test :707: |ξ|, |η| < 1+10⁻⁶; NaN fails.*
- At most 10¹⁰ pieces in a cell. *Memory: one array has 3200 bytes per piece (:666); that would be 32 terabytes on one card.*
- At most 180 modes and 8000 cells, for the sums in `tail`. *Data check: `gram_length` ≤ 432000, `checks/side_conditions.py:645`; a block has at least one piece, that is 2400 columns per mode. For the cells: (D3).*
- k ≤ 1000. *(D8).*
- h_K > 0, R > 0 at the nodes. *(D3); R ≥ R₃(1−10⁻¹²) for i ≥ 3, and only there R is a divisor.*
- The products of cuBLAS at :692, :709-711 and :741: (B), as under `cell`. *Specification: `Common/Assumptions.md`, section 5, row "Matrix products": for the certified run checked for every number of these products (`checks/cublas/`: script, proof by hand, result: passed); for another run assumed, supported by trials (P4).*
- No diagonal entry of a block Ŷ·Ŷᵀ at :741 is below 0. *(B) does not give it, as this line allows a loss. For the certified run it was tested on each of these numbers and passed (`checks/cublas/`). For another run: Y is real, so the entry is a sum of rounded squares in some order, fused or not, and rounding to nearest keeps numbers ≥ 0 at ≥ 0 (in Lean `Common.CheckedSigned.of_matmul` and `holds.enclosures.SquareSum.nonneg` in `Audit/holds/SquareSumSign.lean`; assumption P4 on the form of the sum).*

**Concludes.** Four outputs:
1. **e2 ≥ ∫_K r Σ_h|D_h|² dr dz** for each mode, in kind 1 with D′_h, as under `cell_errors`.
2. The Gauss sum, 3. the number of pieces, 4. `err2` unchanged.

Changed fields. Let J_ν ≥ 0 be the held weight of the node ν of a piece, μ_a the held `mode_weights`, ω the held root of μ_aJ_ν (:739), D̂_h the held sample. Put Y_h = D̂_h·ω. (μ_a is larger than 4π·mult(a) by between 8u and 11u. With 4π·mult(a) in the definition of Y_h, the last 8u in the bound for `gram` below could not be shown.)
- X only: `gram` grows by the matrix Σ Y_h·Y_h' over all pieces, nodes, modes, components and both parts of the complex numbers. `gram_additions` grows by the number of blocks (at most 3 pieces each), `gram_length` becomes at least the number of columns of each block, that is (nodes)·(modes)·6.
- `tail` grows by Σ_P Σ_a rem²·μ_a·ΣJ_ν. With 0 events (M), `tail` is always 0 or ≥ 2⁻¹⁰⁰⁰: the monitor is on at :594 and :752, the last product there is watched, so each summand is 0 or ≥ 2⁻¹⁰⁰⁰, and all are ≥ 0.

**What `holds/merge.py` needs of them.** Start from zeros and let a set of cells be treated. Let G be the exact Gram matrix Σ Y_h·Y_h′ with the exact products Y_h = D̂_h·ω, T the exact value of the tail sum with the held rem, μ_a, J_ν, n₁ = `gram_length`, n₂ = `gram_additions`. For the lines on `gram` let (n₁+n₂)u ≤ 10⁻⁹ (test `holds/merge.py:102`; data check `checks/side_conditions.py:645`). For each real vector c with length |c|:
- (4π Σ_K Σ_a mult(a) ∫_K r|Σ_h c_h D_h|² dr dz)^{1/2} ≤ (cᵀGc)^{1/2} + |c|·T^{1/2};
- |cᵀ(G − gram)c| ≤ Σ_ij|c_i||c_j||(G − gram)_ij| ≤ ((n₁+n₂+8)u·tr G + 10⁻²⁹⁰)·|c|²;
- Σ_ij|c_i||c_j||gram_ij| ≤ (1.001·tr G + 10⁻²⁹⁰)·|c|². For a single entry: |gram_ij| ≤ 1.001·(G_ii·G_jj)^{1/2} + 10⁻³¹⁴(G_ii^{1/2}+G_jj^{1/2}) + 10⁻³⁰⁰;
- `tail` ≥ (1−10⁻³)·T. (With 10¹⁰ pieces and 180 modes the number of additions is ≤ 1.9·10¹², and times u this is 2.1·10⁻⁴.)

The caller has room for this: 10⁻⁹·trace, and the factor 1.001 on the root of `tail` (`holds/merge.py:102, 120`, `final.py:485-492`).

**Computes.** Nodes (s₁,s₂) on a 20×20 grid. Weight J = (A+B·s₁)·(r or T)·(quarter of the product of the two interval lengths)·ŵ·ŵ·(1+10⁻¹⁰): r = v if the outer variable is r, else its bound T. Sample D̂ = (`form`, turned into the cylindrical frame)·e^{½iωβ·log(1+y)} − Σ C_{ij}P̃_iP̃_j. Then with Q_P = Σ_ν J_ν|D̂|², raised to 10⁻²⁰⁰ where rem > 0:
e2 = (1+5·10⁻⁴)·Σ_P(√Q_P + rem·√(Σ_νJ_ν))².

**Branches.** Rings i ≥ last, or no active mode: only the spline part (:695-697). Modes with n = 0 and n ≠ 0 are treated apart. For b nothing is added to `gram`. If rem = 0, the Gauss sum must be exactly 0, test :750.

**Why.** One mode and one kind; |·| is the l² norm over holds and components.

*1. The integral.* Every point of K ∩ (mesh cell (i,j)) lies in the image of a kept piece with this (i,j): (v,w) with v = v(s₁), lo(v) ≤ w ≤ hi(v) (`pieces`, conclusion (a), halves included). There D_h, formed with the polynomials of the cell, is the true D_h; a spline is one polynomial on K. On such a piece dr dz = |hi−lo|·¼(b−a)(d′−c′)ds₁ds₂. Let J\*(s₁) = (A+B·s₁)·ρ·¼(b−a)(d′−c′), with ρ = v if the outer variable is r, and ρ = T if it is z. By `weights_of_pieces`, A+B·s₁ ≥ max(hi−lo,0) and T ≥ w. So J\* ≥ 0 on [−1,1], and J\* ≥ r·|hi−lo|·¼(b−a)(d′−c′) where hi ≥ lo. Therefore ∫_K r|D|² ≤ Σ_P ∫∫J\*|D|²ds₁ds₂. Points that are counted twice, or lie outside K, only add numbers ≥ 0. Pieces that were dropped (:597) have D_h = 0. (In Lean: `PieceIntegrals.integral_pieces` and `PieceIntegrals.dom_of_weights` in `Audit/Common/PieceIntegrals.lean`. The cover, conclusion (a) of `pieces`, is a hypothesis there, and so are the facts from `weights_of_pieces` that `dom_of_weights` names (the line A+Bs, the bound T, lower side ≥ 0).)

*2. The Gauss rule.* J\* has degree ≤ 2 in s₁, p has degree ≤ 18 in each variable. So J\*|p|² has degrees ≤ 38 and ≤ 36, and the exact rule, right up to degree 39, gives ∫∫J\*|p|² = Σ_ν J\*w_νw_ν′|p|² at the exact nodes. Suppose J_ν ≥ J\*w_νw_ν′ (item 3), and put W = ΣJ_ν, Q = ΣJ_ν|D̂|². At a node |p| ≤ |D|+ε ≤ |D̂|+σ+ε. So the norm ‖p‖ with the weight J\* is ≤ √Q+(σ+ε)√W, and ‖D‖ ≤ ‖p‖+ε√W ≤ √Q+(2ε+σ)√W ≤ √Q+rem·√W.

*3. The held weights.* The nodes err by < 18.02u, all |s₁| ≤ 0.9931286. Let g be the larger gap; A+B·s₁ ≥ ½(1−0.9931286)g = 0.0034357g and |B| ≤ ½g. Node and product change B·s₁ by ≤ 9.01gu+0.5gu, so the held factor errs by ≤ 9.51u/0.0034357+u ≤ 2770u = 3.1·10⁻¹³ of its value. For v: |v̂−v| ≤ 11.52bu (`cell_errors`, step 2) and v ≥ 0.0034357b, so ≤ 3354u = 3.8·10⁻¹³; the clamp changes nothing, because v̂ ≥ 0. T needs no correction. The two weights: 2·1.2·10⁻¹³. The other products ≤ 12u. Together < 1.1·10⁻¹². The factor 1+10⁻¹⁰ pays it: J_ν ≥ (1+0.98·10⁻¹⁰)·J\*w_νw_ν′.

*4. The sums.* All terms are ≥ 0. |D̂|² has ≤ 2·9000 terms, Q 400 more, then roots, products and the sum over ≤ 10¹⁰ pieces: a loss ≤ (10¹⁰+2·10⁴)u < 1.2·10⁻⁶, paid by 1+5·10⁻⁴.

*5. Small numbers.* The squares and products between :744 and :747 can vanish. They lose together < 10⁻²⁹⁰, as J_ν < 10¹². For rem > 0, Q is raised to ≥ 10⁻²⁰⁰, and the factor 1+5·10⁻⁴ pays the loss. If rem = 0, then D_h = 0 and D̂ = 0 (`cell_errors`), and Q = 0 exactly.

*6. The test :750* stops if rem is 0 or NaN and Q ≠ 0; by `cell_errors` rem is finite. A NaN or +∞ in Q would stand in e2 and stop the program at `holds/merge.py:62`. This gives conclusion 1.

*7. The combination Σc_hD_h.* By Cauchy's inequality |Σ_hc_h(D_h−p_h)| ≤ |c|ε, and the same with σ, in l² over the components. So items 1 and 2 hold for Σc_hD_h with |c|·rem. ω² ≥ (1−3.1u)μ_aJ_ν ≥ 4π·mult(a)·J\*w_νw_ν′ by item 3. (The monitor is off at :739, but nothing is lost there: J_ν is 0 or ≥ 2⁻¹⁰⁰⁰ by (M), because its last product is watched, and μ_a > 12.) So for one piece and mode the root of 4π·mult(a)∫∫J\*|Σc_hD_h|² is ≤ X+|c|·rem·(μ_aW)^{1/2}, where X² is the part of cᵀGc that belongs to them. Minkowski's inequality over pieces, modes and cells gives (cᵀGc)^{1/2}+|c|T^{1/2}. A cell inside R₃ gives only a term in T; it is right by `cell_errors`, "Inside R₃", and Cauchy's inequality.

*8. `gram`.* Let N ≤ n₁n₂ be the number of all columns, |Y_h| the length of the row h, so G_hh = |Y_h|². Nothing overflows: by :619 min M < 10⁶¹, so at each node the samples of a mode are < 1.1·10⁶¹ in l² (`cell_errors`, "Samples"); with J_ν < 10¹² this gives tr G < 10¹⁵⁰. The held Ŷ_h is a complex times a real number: |Ŷ_h−Y_h| ≤ 3u|Y_h|+x, x = 2⁻¹⁰⁷²√N < 10⁻³¹⁵. An entry of `gram` is a sum over the blocks of entries of Ŷ·Ŷᵀ. By (B) an entry of a block with N_b ≤ n₁ columns errs by ≤ (N_b+1/20)u times the sum of the moduli of its products, plus the loss; then come ≤ n₂ additions at :741. So |gram_ij−G_ij| ≤ (n₁+n₂+6.1)u·|Y_i||Y_j| + 1.1x(|Y_i|+|Y_j|) + 10⁻³⁰⁰; the last part contains x² and the lost products, ≤ N·2⁻¹⁰⁷⁵. Products of errors are paid by 0.1u, as (n₁+n₂)u ≤ 10⁻⁹. Now Σ_ij|c_i||c_j||Y_i||Y_j| = (Σ_i|c_i||Y_i|)² ≤ |c|²·tr G. And Σ_ij|c_i||c_j|·1.1x(|Y_i|+|Y_j|) ≤ 2.2x√k·(tr G)^{1/2}|c|² ≤ (u·tr G+1.3kx²/u)|c|². So the second line follows, and with |G_ij| ≤ |Y_i||Y_j| the third.

*9. `tail`.* Each product rem²·W·μ_a has ≤ 410 roundings, then come ≤ 10¹⁰·180 additions in the cell and ≤ 8000 over the cells: ≤ 1.81·10¹²u = 2.1·10⁻⁴ < 10⁻³. A cell inside R₃ has fewer terms. No loss of small numbers, by (M).

*Layout.* `kept` is sorted by mesh cell, so a block (:680-682) has one (i,j). `rows`, `rem`, `jac`, the nodes and `lin_major` keep the order of `kept`; the node number is 20·(number of s₁)+(number of s₂) in :655-657 and :669. The columns are read as (i, j) of the degrees first in :673 and :691. In :735 the gradient is written as 3·(component)+(direction), like the columns.

*How much more would do.* The complex exponential and complex products (:737, :740) are L1, log1p of real numbers (:737) is N11, powers of arrays (:716, :361) are L5, all from the source of PyTorch 2.9.1 with the CUDA table. With the errors assumed here 8·10⁻¹¹ is left in "Samples". The phase ½ωβ·log(1+y) can be as large as 6600, and it enlarges relative errors. So for log1p 100u would still be paid, for each of the two products before the exponential 50u, for y 700u; an error of 10⁻¹² in one of them would not be paid. In the exponential itself and in the products after it 10⁻¹² would do no harm. For `gram` the product :740 needs 3u.

**Used by.** :643.

**Open.** Nothing in the proof.

- **[Lean]** `HoldErrors._quadrature.contract` (`Audit/holds/EnclosuresErrorsRun.lean`) is about **one call** without range events: the weights dominate the true ones, e2 is at least the sum over the pieces of the integrals of J\*|D|² over the square (that this bounds the integral over the cell is item 1 of *Why*), the count and `err2` are unchanged, the lower bound of the tail, the combination of the holds with G and T, and the lines on `gram` from a zero matrix. `tail.chain_cells` composes the tail over several cells. It assumes the Gauss nodes and weights (`GaussFacts`), takes the sample values and the bounds on the samples and on the cut as inputs (`Assumed`; the rounding of lines 671-743 is **not** in Lean), and does not show that the returned `gram` is finite. `gram` and the norm bound over the cells of a part are composed in `part_fields` (`PartFields.lean`, see `holds/merge.md`). **Not** in Lean: that the counters `gram_length` and `gram_additions` are its n₁ and n₂.

## `family_part` (lines 757-786)

**Assumes.**
- `errors` is new: Gram matrix, tail and counts are 0, no cell was treated. *Caller: `holds/stage.py:51-52`.*
- `cells` contains each cell of the count with its box; the parts are 0, 1, 2 of 3. *Caller: `holds/stage.py:52`. That all three parts together give each cell once is tested at `holds/merge.py:44-50`; equal boxes at :51-56.*
- `stored_columns` is given for b. *Caller: `holds/stage.py:52`.*
- The module runs in the form that the monitor has rewritten. *Test: `holds/stage.py:46-48`.*

**Concludes.** One output, a table. Changed besides: the fields of `errors` (Gram matrix, tail, counts, cache), and the state of the monitor (on at :765, off at :780; NumPy's stop at underflow stays on afterwards). The caller reads none of this again.
- `radius` ϱ = max(R̂_last, spline radius). `keys`: each third cell, in sorted order, among those whose held corner distance hypot(r1,z1) is < ϱ. `boxes`: their boxes. `modes`: the list of labels.
- `e2` (cell, mode, kind): as concluded by `cell_errors`, for each cell of `keys`. A NaN or infinity would stop the merge (`holds/merge.py:62`). So does a part without cells.
- `gram`, `gram_length`, `gram_additions`, `tail`: as concluded by `_quadrature`, for all cells of the part.
- `rounding2`: for X the sum of the `err2` of the columns, first the field, then its gradient; two zeros for b. What it bounds: see output 4 of `cell_errors`, with the **[warning]** there. The second number is read by nobody. The merge multiplies the sum of the errors by no factor of its own except 1+10⁻¹² (`holds/merge.py:119-122`); the factor 1.001 at `holds/splines.py:442` pays the additions here.
- `range_ops`, `range_events`: the sums of all reports from :768 and :777. If all six are 0 events, (M) holds.
- `quadrature`: read by nobody.

**What the callers need beyond this:** a cell that is *not* in the table has D_h = 0. This is true in each of these cases:
- the exact radius R_last ≤ 135;
- ϱ > 135 and R_last ≤ 135+2·10⁻⁵;
- R_last ≤ ϱ(1−2u), because a cell that is left out has an exact distance ≥ ϱ(1−2u).

It is not true in general, see Open. For the splines it is true: the far corner of a tree square lies inside the spline radius, up to rounding (`holds/splines.py:146`; conclusion 3 of `SplineTree.__init__` on the page of that file, which also says why no cell of the tree is left out).

**Computes.** A list of cells by a comparison of two held distances, and a loop.

**Why.** The corners are multiples of h_K = 40960/2^L (`assembly/index_checks.py:228-241`, `checks/side_conditions.py:672-674`), and near the support h_K ≥ 5/64 by (D3), because d ≥ 6 (`holds/splines.py:395`, and six vertex functions). For h_K ≤ 5 the number 135² is a multiple of h_K², so the corner distance is 135 (this happens only at (135,0) and (0,135), because 27·2^k has no other form as root of a sum of two squares), or it differs from 135 by more than 2·10⁻⁵; for larger h_K by more than 0.09. Since R̂_last ≥ 135−10⁻⁶, each corner distance below 135 is found. A corner at distance exactly 135 is found if ϱ > 135.

**Used by.** `holds/stage.py:52`. The table is read at `holds/merge.py:42-65, 86-106, 131`, `checks/clauses.py:930-943`, `checks/side_conditions.py:207-211, 641-646`.

**Open.**
- **[warning]** *The comparison with the edge of the support has no margin* (:760-761). The merge repeats it at `holds/merge.py:45-47`, and the data check `holdPieces` at `checks/data_conditions.py:413, 419`. So neither notices a cell that was left out. The held radius can be smaller than the exact one. Example: L0 = 20, t = (27·2⁵³+1)/(31·2⁵³), which is a double. The exact radius is 135+4.3·10⁻¹⁵, the held one is 135. The cell with lower corner (135, 0) has distance 135 and is left out, if the spline radius is ≤ 135. But the true field may be ≠ 0 in a tiny part of it. Then this cell has no error number, and e2 of the family is too small by this part. This arithmetic was done by a small separate script.
  Who relies on it: `merge_parts`, and through it the errors of the cells and eps_chi. Can the certified run reach it? **No, on this data** (`LIMITS.md`, section 0 and row 3): in all six parts ϱ = 165, so R̂_last ≤ 165, and no corner of a cell is nearer than 0.0758 to the radius 165. So a cell that is left out has a distance ≥ 165.07 and lies beyond R_last. (The nearest knot below 165 has the radius 163. If it is a knot of the forces and generators, then R_last ≤ 163, and the third good case above holds too; `LIMITS.md` does not say of which mesh it is.) The program does not test it. For other data a factor 1+10⁻¹³ on ϱ at :760 and at `checks/data_conditions.py:413` would settle it.

- **[Lean]** One step only: `family_part.contract` (`Audit/holds/EnclosuresErrors.lean`) is about the running sum `rounding2` (line 774). The rest, also that a cell outside the table has D_h = 0, is by hand.

## Other functions

| function | what it is |
|---|---|
| `matrix_power` (52-58) | part of `HoldErrors.cell`, used at :327 with exponents 0, 1, 2: unit matrix, A, or the rounded product A·A |
| `same` (110-112), `single` (114-117), `stored_left_half` (124-135), `stored_nonzero` (137-142) | parts of `read_true_fields`; exact comparisons of data. In `same` NaN is unequal, so it fails the tests |
| `nonzero_moduli` (259-261) | part of `HoldErrors.__init__`; moduli of real numbers, exact |
| `scaled` (294-301), `legendre_of` (303-305), `modulus` (307-308), `identity` (310-311), `power` (326-327) | parts of `HoldErrors.cell`. `scaled` gives the columns that belong to no basis function the factor 0 |
| `Pd` (372-382), `lift0` (384-385), `lift1` (387-388), `lift2` (390-393) | parts of `HoldErrors.form`: ∂ₓ-derivatives with the prefactor, and Θ⁰, Θ¹, Θ² of them |
| `as_col` (444-445) | glue in `HoldErrors._bounds` |
| `bnd_at` (511-512) | glue in `HoldErrors._majorants` |
| `as_col` (661-662), `lift` (713-714) | glue in `HoldErrors._quadrature` |
| `to_cyl` (719-721) | part of `HoldErrors._quadrature`: (u_R, u_θ, u_φ) → (u_r, u_φ, u_z) = (Qu_R+xu_θ, u_φ, xu_R−Qu_θ); for a gradient applied to rows and to columns |

No function of this file is never called. The one proposal is the Gauss rule of NumPy inside `gauss_rule`; the test :69 decides.
