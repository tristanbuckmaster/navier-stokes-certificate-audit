# orbit/torus.py

A velocity field on a cell is a finite sum over pairs of whole numbers j = (j₁,j₂), the *keys*: Σ_j mult_j·Re(z_j(t,x)·e^{ij·a}), a = (a₁,a₂) two angles, mult = 1 for j = (0,0), else 2. This file has the common tools for the passes over the cells: roots of unity, the values of such sums at the points a_s = (2πs₁/N₁, 2πs₂/N₂), the formula for the nonlinear term, the exact addition of partial sums, and the plan of a cell for F₀, the residual of the centre W₀.
The results go to `orbit/box.py`, `orbit/suprema.py`, `defect/projected.py`, `defect/defect.py` and `adjoint/`.
**Coordinates.** t = R/(L₀+R), x = cos θ ∈ [0,1], q = 1−x². A vector is written U·e_R + √q·V·e_θ + √q·W·e_φ, so |v|² = U² + q(V²+W²). *Slots* are numbers for functions: 0-2 are U, V, W of the velocity; 12-14 the linear part of the equation, with the pressure. A *power* () means "without the parameter κ". A *degree tuple* is *valid* for G if G is a polynomial of these degrees in t and x, times the stated powers.
**Numbers.** u = 2⁻⁵³, η = 2⁻¹⁰⁷⁴, RN is rounding to nearest. "The ball (h, l, r) *encloses* z" and "the low word is *small*" are meant as in `Audit/Common/Words.md`, section 2. *Caller* as supplier also stands for the contract of a function that is called.
**Card.** All kernels here run on the one current stream, and so does everything in `orbit/`, `defect/` and `adjoint/`. So no bit of the fault word is lost. In these folders the word is set back to 0 only by `raise_if_fault`, which then raises an error (`arith/residue_product.py:252-259`); `clear_faults` is called only in `cells/`. A line number without a file belongs to this file. A failed test ends the unit; nothing here is used after that.

## `roots_of_unity` (lines 28-35)

**Assumes.**
- N is a whole number ≥ 1. *Caller: :60 with N₁ or N₂. These are 2M+1 (:230, `orbit/box.py:263, 1008`), 4M+1 (`orbit/box.py:656`), 1, 4M+1 or 4l with l ≥ 1 (`orbit/suprema.py:204-212`), or larger numbers (`orbit/box.py:218-220, 937`). And `adjoint/adjoint_defect.py:233` with a number of samples ≥ 1.*
- Arb balls contain the exact values of cos and sin. *Specification (standing assumption).*
- `arb_to_ball` gives (h, l, r) with r ≥ |v−h−l| for every v in the Arb ball. *Contract of `orbit/tables.py:66-72`; its last term 10⁻³²⁰ also pays the losses near 0.*
- float() of an Arb number has a relative error of at most 2u. *Specification: `Audit/Common/Assumptions.md`, section 8, L3; source of python-flint 0.9.0 and documents of FLINT.* Needed for conclusion 1.
- float() of an Arb number rounds to nearest. *`Audit/Common/Assumptions.md`, section 8, L3; source of python-flint 0.9.0 and documents of FLINT.* This is more; it is needed for conclusions 2 and 3. (With a relative error of 2u only, l could be 2u|h|, and the contract of the product of two complex balls, :66, does not cover that.)
- The radius of the Arb ball is below 10⁻²⁰. *L4 there; a count in the source of FLINT 3.6.0 gives 2⁻²⁵⁵.* Needed only for conclusion 3, for `adjoint/adjoint_defect.py:233`, which drops r. A wide ball would be harmless where r is used.

**Concludes.** Outputs: three arrays on the card of length N, and an entry in the memory of the function. For a = 0, …, N−1 entry a is (H, L, r), H and L complex, r real.
1. If r is finite, |e^{2πia/N} − (H+L)| ≤ r.
2. The low word is small: |Re L| ≤ u|Re H|, |Im L| ≤ u|Im H|.
3. Each part of H is within 1.01u of cos or sin. (Only `adjoint/` uses this. It takes H alone and drops L and r.)

The same arrays are given to every later call with this N. Nobody may write into them. *By reading: :60 and `adjoint/adjoint_defect.py:233` only read entries by a list of places, which makes a copy.*

**Computes.** Exact: cos(2πa/N) + i·sin(2πa/N).
- the angle 2a/N, then cos and sin of π times it, in Arb with 300 bits
- (h₁,l₁,r₁) and (h₂,l₂,r₂) by `arb_to_ball`
- H = h₁+ih₂, L = l₁+il₂, without rounding for finite numbers
- r = RN(RN(r₁+r₂)(1+8u))

**Why.** r ≥ r₁+r₂ ≥ √(r₁²+r₂²): one sum loses at most the factor 1−u, one product again, and 1+8u pays; below 2⁻¹⁰²² the sum is exact and the product is not below it. For 2: let m be the middle, with 300 bits, and h = RN(m). Then m−h is exact in Arb. With 2^k the largest power of two ≤ |m| we have |m−h| ≤ u·2^k ≤ u|h|, and u·2^k is a double, so RN(m−h) obeys the bound too. (Below 2⁻¹⁰²², |m−h| ≤ η/2 and l = 0.) For 3: the error of a part of H is at most |l| plus the radius of that part, at most u + u² + 10⁻²⁰ up to rounding. ∎

**Used by.** :60 (all three arrays); `adjoint/adjoint_defect.py:233` (`twiddle`, only H).

**Open.** Nothing.

## `small_program` (lines 43-48)

It returns one of two programs for the card, made once and then kept. Both are formulas; the rounding is that of `FusedKernel.run` (`arith/balls.py:634-674`).
- Argument 0: at each place (s₁,s₂,j) the ball of conj(a·c)·m, with a = a(s₁,j) and c = c(s₂,j) complex and m = m(j) real. So the program conjugates; `torus_matrix` relies on it. The switch `keep_low_parts` (`arith/balls.py:45-53`) has no effect here: it changes only the product with a power of 2, and this formula has none.
- Any other argument: the sum over all places (y,s) of a(y,s)²·c(s)·w(y), all real.

*Assumption:* the arrays bound at the call have these shapes and types. *Caller: :66 for 0. For 1 `orbit/box.py:481, 1076`, only if a list of rows is given; the only calls give none (`defect/defect.py:432, 437-438`). So the second program never runs in a certified run, and nothing more is said about it.*

## `torus_matrix` (lines 51-68)

**Assumes.**
- `keys` is an array of whole numbers with two columns and K ≥ 1 rows; N₁, N₂ ≥ 1. *Caller:* :106 with keys of the grid; there is at least one, since there is a piece. `orbit/suprema.py:215` with keys of a group that is not empty (:202 there). `orbit/box.py:513` with the keys of the test fields, not empty by :266, 660, 1010 there. `defect/projected.py:314` with a list that always contains (0,0) (:595-596 there). `orbit/box.py:113` only for a list of rows, never in a certified run. An empty list gives no result: the launch of an empty kernel is refused, or the type of the index is wrong.
- s·j stays below 2⁶³. *Memory: s is below the number of samples; and |j| ≤ 100 for the fields (data check `defect/ranges.py:80`).*
- The remainder of a whole number by N > 0 lies in [0,N), also for negative numbers. *Specification: `Audit/Common/Assumptions.md`, section 8, N16. PyTorch documents it for its function `remainder`; that `%` is this function: source of PyTorch 2.9.1.*
- `roots_of_unity` has its conclusions 1 and 2. *Section above.*
- `FusedKernel.run` returns balls that enclose the formula of `small_program(0)`. *Contract of `arith/balls.py:634-674`.*
- `mu` is a double or absent; `n2` is a whole number ≥ 1 or absent. *Caller: `mu` = 1 at `orbit/box.py:113, 513` and `defect/projected.py:314`, absent at :106 and `orbit/suprema.py:215`. `n2` is given only at `orbit/suprema.py:215`, 1, N₂ or 2.*

**Concludes.** One output, a new ball matrix without gaps, with (number of samples) rows and K columns. Let n₂ be the given number of second samples, or N₂. Row s₁·n₂+s₂ belongs to (s₁,s₂), 0 ≤ s₁ < N₁, 0 ≤ s₂ < n₂. Column k belongs to key j.
1. The entry encloses m_j·exp(−2πi(j₁s₁/N₁ + j₂s₂/N₂)).
2. m_j = mult_j, that is 1 for j = (0,0) and 2 else, if `mu` is absent; m_j = `mu` otherwise.
3. All low words are small. No argument is changed, and no bit of the fault word is set.

All three uses of `n2` at `orbit/suprema.py:208-212` are covered: the second angle is 2πs₂/N₂ with N₂ = 1, or all N₂ samples, or N₂ = 4l and only s₂ = 0, 1.
Not claimed: a size of the radius. `orbit/box.py:514` tests it for its own use.

**Computes.** Exact: the entry in 1.
- phase numbers (s₁j₁ mod N₁), (s₂j₂ mod N₂), whole numbers without rounding
- the balls a, c of the two roots of unity at these places
- the ball of conj(a·c)·m, with the rounding of `FusedKernel.run`; m has low word 0 and radius 0

**Why.** exp(2πi·n/N) depends only on n mod N. The product a·c encloses exp(2πi(…)), the conjugate changes one sign, and the factor m is exact. ∎

**Used by.** :106, for sums (absent `mu`); there the matrix is conjugated once more by the real product, which gives e^{+ij·a}. `orbit/suprema.py:215`, the same. `orbit/box.py:513` and `defect/projected.py:314` with `mu` = 1, as matrix for Fourier coefficients. `orbit/box.py:113`, never in a certified run.

**Open.** Nothing.

## `nonlinear_terms` (lines 75-93)

The function forms three formulas F₁, F₂, F₃ from formulas f(0), f(1), …; nothing is rounded here. F_i = f(11+i) + (1/R)·N_i for i = 1, 2, 3. The option `rot` chooses the form. D means R∂_R.
- **`rot` true.** f(0..2) = U, V, W and f(3..5) = a, b, c with R·curl v = a·e_R + √q·b·e_θ + √q·c·e_φ. Then N = (q(bW−cV), cU−aW, aV−bU). In the frame with √q this is R·(curl v)×v.
- **`rot` false.** f(0..8) = U, DU, U_x, V, DV, V_x, W, DW, W_x and f(9..11) = the derivatives of U, V, W in φ. With T(g) = U·Dg − qV·g_x + W·g_φ: N = (T(U)−q(V²+W²), T(V)+x(V²−W²)+UV, T(W)+UW+2xVW). This is R·(v·∇)v.

Both forms were compared with the formulas of vector analysis in spherical coordinates, using √q·∂_x(·) = −∂_θ(·) and ∂_θ√q = x. The two differ by R·∇|v|²/2. So the pressure in the slots 12-14 must fit the form: with `rot` true it is the pressure plus |v|²/2.
*Assumptions:* the slots have the stated meaning. *Contract of `DefectFormulas.slots`, `orbit/defect_program.py:156-215`; its numbers agree with these: kinds R (0-5), C (0-11), L (12-14).* f(i) is a formula or the formal 0. *Caller: :203; `orbit/box.py:165, 979`, both with `rot` true.* The form fits the pressure. *Caller: at :203 the option comes from `defect/projected_stage.py:74`, which takes it from the data; the reader always writes the rotational form (`data/read.py:354`). So the other form is not reached in a certified run.* That the stored pressure is the one with |v|²/2 is a statement about the certificate, not about this function. (The residual F₀ is computed, whatever the pressure is; a wrong pressure would only make it large.)
Callers use: F₁ is the part of the residual along e_R; F₂ and F₃ are its parts along e_θ and e_φ, divided by √q.

## `torus_samples` (lines 96-116)

**Assumes.** Let n be the number of nodes of the present piece of the cell, and K the length of `kcols`.
- `pieces` has for each name a list of (c₀, (h, l, r)): balls that enclose the amplitudes at the n nodes, for the keys `kcols`[c₀], …, `kcols`[c₀+w−1]. *Caller: `evaluate_batch` (`orbit/defect_program.py:358-406`) through `select_field` at `orbit/box.py:362, 429, 705, 723, 1040` and through `defect/projected.py:284-289`; `forcing_mix` (`orbit/box.py:227-231`) at :438 and :1049 there. The enclosure is conclusion 2 of `evaluate_batch`, conclusion 1 of `slot_values` (`orbit/box.py:80-89`), and what `forcing_mix` concludes if no fault is reported.*
- `names` is not empty, n ≥ 1 and K ≥ 1. *Caller: `orbit/box.py:360, 428, 434, 1041, 1045` and `defect/projected.py:299` ask first; `orbit/box.py:704, 722` build the names from slots and fields that are there. The names come from pieces, and a piece has at least one key. n ≥ 1: a rule has at least one node in each direction (`orbit/box.py:198-201`, :223 here), and a slab is not empty (`orbit/box.py:920-922`).*
- A row of 2K real numbers has fewer than 2³¹ entries. *Data check `defect/ranges.py:80` (for the fields listed there at :302): |j₁|, |j₂| ≤ 100, and no key stands twice, so K ≤ 201².*
- The columns of the pieces of one name do not overlap and end at K or before. *Caller, by reading.* The places c₀ count the keys of all groups, the groups with velocity first (`orbit/box.py:61, 84-88`, `defect/projected.py:279-289`). Where `kcols` holds only the velocity keys, the names are slots below 12, or slots with κ on an inner ring; these come only from groups with velocity. This holds for `orbit/box.py:357-362, 427-429, 438, 705, 723, 1038-1041, 1049` and `defect/projected.py:298-300`. No line tests it. PyTorch would refuse a piece that is cut by the end, except perhaps one of width 1, which could be dropped without a word.
- An amplitude without piece is exactly 0. *Caller: slots that are formally 0, `orbit/defect_program.py:213-215`.*
- `kcols` are places in `grid.keys` without repetition. *Caller: conclusion of `plan_families` (`orbit/box.py:59-77`) and `cell_batches` (`orbit/defect_program.py:313-355`).* If a key stood twice, the sum would still be the one stated below, taken over the list.
- `residues` is made for 2·`bits` bits and real numbers. *Test `arith/residue_product.py:373-374, 419-420`; caller `orbit/box.py:330, 691, 1026`, `defect/projected.py:278`.*
- `torus_n` has two whole numbers ≥ 1. *Caller, all eight. A third number would be passed on as `n2`; no caller gives one.*
- `IntegerOperand` and `ball_product` have their contracts (`arith/balls.py:797-816, 831-842`). The two row lengths are equal: *both are* K *(:106, :111).* `ball_product` has no exact test for this.
- For the returned function: 0 ≤ a < e ≤ n. *Caller: `orbit/box.py:314-316, 734, 1059` and `defect/projected.py:328` take the minimum with n.* This is needed: with e > n the rows would belong to other nodes, and the shape might still fit.
- The fault word is read before a result is used. *Test, later: :145 (from `orbit/box.py:926, 940` and `defect/projected.py:608`), and `orbit/box.py:1187`.*

**Concludes.** Output: a function `at`. It keeps the array of amplitudes and the matrix T on the card, and nobody else writes to them. No argument is changed. Making it, and each call of it, can set the bits 1, 2 and 4 of the fault word. `at`(a, e) returns for each name a ball matrix with e−a rows and N₁N₂ columns. If no bit is set, then for each node ν with a ≤ ν < e and each sample s = (s₁,s₂), the entry (ν−a, s₁N₂+s₂) encloses the real number

Σ_k mult_k·Re(A_k(ν)·e^{ik·a_s}), k over the keys in `kcols`, a_s = (2πs₁/N₁, 2πs₂/N₂), A_k = 0 where no piece is.

- If its radius is finite, all amplitudes of the row and their radii are finite. All low words are small.
- If a high word of an amplitude is infinite or not a number, bit 1 is set. If only a radius is, the radius of the result is not finite, and :152 stops later.
- The sum is the value of the field only if `kcols` holds every key with an amplitude that is not 0, and only one of k, −k. *The first is the callers' matter; the second is a data check, `data/read.py:376-377`.*

**Computes.** T = `torus_matrix` with the factor mult. Both matrices are read as real matrices with 2K columns. Then the product of rows of A with rows of T by `ball_product`: a product in whole numbers, turned into a pair (h, l), with a radius for all errors.

**Why.** Σ over the 2K real parts of A_k and T_k is Re Σ A_k·conj(T_k), and conj(T_k) = mult_k·e^{ik·a_s} by `torus_matrix`. The amplitudes are copied without rounding, and zeros have radius 0. Everything else is the contract of `ball_product`. ∎

**Used by.** `orbit/box.py:362, 429, 438` (`cell_tangent`), `:705, 723` (`cell_quadratic`), `:1040, 1049` (`cell_centre`); `defect/projected.py:300` (`centre_harmonics`).

**Open.** Nothing.

## `exact_sums` (lines 119-137)

For an array of finite doubles x_i it returns three whole numbers (Σ, S, p) with Σx_i = Σ·2^p and Σ|x_i| = S·2^p, exactly. For an empty array, or if all x_i are 0, it returns (0,0,0). Each double is a whole number below 2⁵³ in size times a power of two; the numbers with one power are added as whole numbers of Python, which have no limit, and shifted to the smallest power. This is also right for doubles below 2⁻¹⁰²². *Assumptions:* the x_i are finite, *test* :152 (for infinity or "not a number" the result would be meaningless). `frexp` of NumPy splits x without error into m·2^e with ½ ≤ |m| < 1, or m = 0. *`Audit/Common/Assumptions.md`, section 8, N6 and L11; source of NumPy 2.5.5 and C11, 7.12.6.4.* With |m| ≥ ½ the number m·2⁵³ is whole, so :123 drops nothing. Used at :161 for the high and low words of a partial sum and at :162 for the radii. S is not used by anyone. **Open.** Nothing.

## `add_sums` (lines 140-169)

**Assumes.**
- `items` is a list of (key, rows, d). The rows (h_k, l_k, r_k) belong to a sum X = X₁+…+X_n, and row k encloses X_k. *Caller: conclusion 3 of `FusedKernel.run` (`arith/balls.py:634-674`), the only source of such rows. The items are made at `orbit/box.py:422, 465, 482, 764, 1068, 1076, 1095` and `defect/projected.py:334`.*
- This holds only if no kernel before has reported a fault. *Test :145. `raise_if_fault` waits for the current stream and reads the word (`arith/residue_product.py:252-259`).* There is only this stream.
- d is a whole number ≥ 1. *Caller: 1 or the product N₁N₂, at the lines above.*
- `acc` has for each key nothing or a pair of fractions. *Caller: new dictionaries at `orbit/box.py:911, 939` and `defect/projected.py:607`; only this function writes to them.*
- Fractions of Python are exact, also when made from a double. *Specification.*
- The number of rows of an item is below 10⁶. *Test :151; `FusedKernel.run` gives at most 2112.* Only the proposal c uses it; the test :165 does not need it.

**Concludes.** One output, the changed `acc`; nothing is returned. If the call returns, then:
1. The fault word was 0 when the call began. So it is the test for all products made since the last reading.
2. For each key let [M, P] be the pair before (or [0,0]) and [M′, P′] after. If |S−M| ≤ P, then |S + Σ X/d − M′| ≤ P′, the sum over the items with this key, also if a key stands twice.
3. M′ and P′ are exact fractions, and P′ grows by at least RN(10⁻³⁰⁰)/d for each item. So an entry is there if and only if an item was given.

Every row was finite (*test* :152; infinity and "not a number" fail). An empty list gives only 1. If a test fails after some groups have been added, `acc` is half changed; nobody uses it then, since nothing in `orbit/`, `defect/` and `adjoint/` catches such a failure.

**Computes.** Items with equally many rows are treated together. For each item:
- a = the sum of all h_k and l_k in doubles, in an unknown order
- c = RN of (Σr_k + (Σ|h_k|+|l_k|)·(2n+2)u)·(1+(2n+8)·2u) + 10⁻³⁰⁰

Both are proposals. The test :165 decides, in exact fractions: |Σ(h_k+l_k) − a| + Σr_k ≤ c. Then [M′,P′] = [M + a/d, P + c/d] in exact fractions. If a or c overflows, the change to a fraction raises an error and there is no result.

**Why.** |X − a| ≤ Σ|X_k−(h_k+l_k)| + |Σ(h_k+l_k)−a| ≤ c by the test. The two sums in it are exact by `exact_sums`. The division by d is exact. ∎

**Used by.** `orbit/box.py:926` (all sums of a pass; passes that keep their results elsewhere give an empty list and use only 1) and `:940` (the repeated computation); `defect/projected.py:608`, where the pair is only recorded, and 1 is what counts.

**Open.** Nothing.

## `up_double` (lines 172-174)

**Assumes.**
- v is an Arb ball that contains a number z ≥ 0. *Caller: `orbit/suprema.py:88, 92, 94`, `defect/projected.py:889`.*
- `upper` returns a number that is not below any number of the ball. *Specification: Arb (standing assumption).*
- float() of an Arb number has a relative error of at most 6u. *`Audit/Common/Assumptions.md`, section 8, L3 (to nearest, so u); source of python-flint 0.9.0 and documents of FLINT.*
- The working precision of Arb is a global value. Any precision is allowed here; it is 300 bits at all calls (`orbit/suprema.py:75`, `defect/projected.py:458`).
- The upper end is 0 or at least 2⁻¹⁰²². *Caller:*
  - `orbit/suprema.py:88`: the number is (d(t)/min d)^p·(L₀t/(1−t))^r with p ≥ 0 and r = 0 or 1 (`defect/defect.py:456, 459`, `adjoint/second_model.py:211`). The first factor is ≥ 1. For r = 1 the second is the radius R = L₀t/(1−t) ≥ L₀t of a node on a ring where the cut-off is not 0 (`defect/defect.py:459`). The first cell in t is not such a ring (*test `orbit/cell_grid.py:126-131`*), so t is above the first break after 0, which is at least 10⁻³ (*conclusion 2 of `refine_breaks`, `orbit/polynomials.py:184-197`, from the data checks `defect/ranges.py:57, 170` and the clause `cutoffKnots`, `checks/side_conditions.py:636`*). With L₀ ≥ 10 (*data check `defect/ranges.py:75`*) we get R ≥ 0.01.
  - `orbit/suprema.py:92`: 1/(cos·cos) ≥ 1, with arguments below 1.5 by the test in line 91 there.
  - `orbit/suprema.py:94`: 1−x² with a double x < 1, so at least u.
  - `defect/projected.py:889`: the number is only recorded.

**Concludes.** One double w. If w is finite, then w ≥ z. If the ball is infinite or "not a number", w is not finite. It is not refused here; the suprema that use it are tested at `orbit/box.py:1164` and `adjoint/second_model.py:219` (that they hand on "not a number" is a matter of `cell_suprema`). Without the assumption 2⁻¹⁰²² w could be too small by at most η.

**Computes.** w = RN(float(upper end of v)·(1+8u)).

**Why.** (1−6u)(1+8u)(1−u) ≥ 1. ∎

**Used by.** `orbit/suprema.py:88, 92, 94` in `cell_suprema`, as factors ≥ 0 of an upper bound (called from `defect/defect.py:457, 460` and `adjoint/second_model.py:213`); `defect/projected.py:889`.

**Open.** Nothing.

## `norm_from_square` (lines 177-180)

The function returns an Arb ball that contains √(4π·max(v,0)). It is computed with 300 bits: π, the exact fraction v (or 0), product, root. The factor 4π = 2·2π turns a sum over the half x ≥ 0, with the mean over the torus, into the integral over the whole sphere of directions. *Assumptions:* v is a fraction or a finite double, *caller: `orbit/box.py:1203`, `defect/defect.py:150, 197, 198`, `defect/projected.py:889`, all fractions.* Arb contains the exact value; *standing assumption.* If v ≤ 0, the result is exactly 0. If v > 0, the ball under the root contains only positive numbers as long as its relative radius is below 1; otherwise the root is "not a number", and nothing is claimed. Callers use: the ball contains the L² norm, or an upper or lower bound of it, if v contains the sum with its radius added or taken off. That a sum v ≥ 0 really bounds the integral is the matter of the caller. For the lower bound at `defect/defect.py:197` it matters that a negative v gives 0, which is still a lower bound.

## `plan_centre_cell` (lines 183-234)

It computes with whole numbers and formulas only. But the integral of |F₀|² rests on it, so it is written like a contract.

**Assumes.**
- The grid stands on a cell c, and its keys are numbered from F₀. *Caller: `defect/projected.py:480` (the only one), numbered at :465 there.*
- `mv` is false and the grid has no cut-off. *Caller: the same line, and `defect/projected.py:464`.* So κ does not occur, and the only power is (). Other values are not covered here; no call has them.
- `rot` is true. *Caller: see `nonlinear_terms`.* With `rot` false the reasoning is the same, but no certified run takes it.
- `cell_batches` returns groups of keys such that each coefficient of F₀ that is not 0 on c has its key in exactly one group, marked "velocity" if the velocity has this key. *Contract of `orbit/defect_program.py:313-355`.*
- `slot_program` lists all (slot, power) that are not formally 0, and `slot_degrees` gives a valid tuple for each. *Contracts of `orbit/defect_program.py:218-236, 239-265`.*
- `join_degrees` and `count_degree` keep tuples valid under sum and product. *Contracts of `orbit/polynomials.py:88-103, 109-137`.*
- `weight_rule` returns the degrees that a Gauss rule must integrate exactly, and stops if the integrand has a pole on c. *Contract of `orbit/cell_grid.py:256-278`.*
- `nonlinear_terms` has its meaning. *Section above.*

**Concludes.** Outputs: nothing or a dictionary; new entries in the common table of programs (`orbit/defect_program.py:55`) and in the tables of the grid. The grid stays on c.
1. It returns nothing only if no slot has a formula; then F₀ = 0 on c.
2. `key_groups` and `programs`: the groups and the program of each, in the same order, *not* sorted by "velocity" (the caller sorts, `defect/projected.py:279`).
3. `integrands`, for the power (): the formula G = F₁²+q(F₂²+F₃²) = |F₀|²; a kernel that returns the balls of the F_i that are not formally 0 and the sum of G times the weight; and the list of the numbers i−1 of these F_i, in the same order. A component that is not in the list is 0.
4. `int_deg`, for the power (): a valid tuple of G. `slot_deg`: a valid tuple for each slot.
5. `nodes` = (n₁,n₂), each a multiple of 4, with 2nᵢ−1 ≥ the degree that is needed. So a Gauss rule with these nodes and the weights of `orbit/cell_grid.py:280-300` is long enough; that function tests it again (:284-287 there).
6. `torus` = (2M₁+1, 2M₂+1), and |k| ≤ M in both directions for each key k that occurs in F₀(ν,·) at a node ν. So for each node the mean of |F₀|² over the samples is the mean over the torus. The Fourier coefficients for |h| ≤ M are exact means, and those for other h are 0.
7. `cost` > 0. The caller does not use it.

If the call finds a slot but no integrand, the maximum of an empty list stops the program.

**Computes.** vᵢ = the needed degree; nᵢ = the smallest multiple of 4 that is ≥ ⌊vᵢ/2⌋+1. M = max(2·(largest |k| in the velocity groups), largest |k| in all groups), for each direction.

**Why.** *5.* 2(⌊v/2⌋+1)−1 ≥ v. *6.* F₀ is a sum of products of two slots below 12 and of a slot 12-14. The first have only velocity keys. So each key of F₀ is a sum of at most two velocity keys, or one key of any group: |k| ≤ M. Then |F₀|² has keys up to 2M < 2M+1, and two keys of F₀ that agree modulo 2M+1 are equal. *Table:* the key ("nonlinear", form, slots) fixes the formulas, and the tuples are stored for each list of slot degrees; no other user of the table has keys that begin with this word (`orbit/box.py:151, 568, 967`, `orbit/defect_program.py:221`). ∎
*No later check in this pass.* In this pass nothing tests the tuples or the number of samples afterwards. The repeated computation with more nodes and samples (`orbit/box.py:930-953`) is made only for passes that go through `sweep`. If `slot_degrees` gave too small a tuple, no line of the stage `defect_projected` would notice it. So the contracts of `slot_degrees` and `count_degree` carry conclusions 4 and 5 alone.

**Used by.** `defect/projected.py:480`; the dictionary at :279-335, 481-484, 590-593 there.

**Open.** Nothing.

## `deal_cells` (lines 237-245)

It shares keys among n parts: each key, the most costly first and equal costs in the order of the keys, goes to the part with the least load so far. The result gives each key exactly one number in 0, …, n−1. *This is all that callers use, together with:* the result depends only on the arguments, so all processes that call it with the same costs get the same sharing. The costs decide only about time. *Assumptions:* n ≥ 1, and all processes have the same n and the same costs. *Caller: `orbit/box.py:899`, `adjoint/adjoint_defect.py:605`, `adjoint/norms.py:286`; the costs come from plans that do not depend on the number of the part; n is the number of parts, the same for all.* That the shares fit together is also tested in its effect: when the parts are joined, each cell must occur once (`orbit/box.py:1154-1159`, `adjoint/adjoint_defect.py:553-561`, called at :664 there and at `adjoint/norms.py:333`).

## Other functions

| function | lines | kind | remark |
|---|---|---|---|
| `_symbol` | 38-39 | glue | a named placeholder with shape and type; used at :46-48 |
| `shaped_symbol` | 71-72 | glue | the same, real, with a name of several parts; used here at :198-210, in `orbit/box.py`, `adjoint/adjoint_defect.py`, `adjoint/norms.py` |
| `nonlinear_terms.transport` | 87-88 | part of `nonlinear_terms` | T(g) = U·Dg − qV·g_x + W·g_φ |
| `torus_samples.at` | 110-114 | part of `torus_samples` | the returned function; its contract is there |
| `plan_centre_cell.slot` | 200-201 | part of `plan_centre_cell` | the placeholder of a slot, or 0 if it is not planned |
| `plan_centre_cell.kmax` | 225-226 | part of `plan_centre_cell` | the largest index in size in each direction; 0 for no groups |

No function of this file is a proposal by itself; the two proposals in `add_sums` are named there. None is never called.
