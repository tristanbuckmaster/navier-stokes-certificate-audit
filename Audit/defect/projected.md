# defect/projected.py

F₀ is the error of the equation for the stored state, taken at the centre κ = 0 and without forcing fields. The file bounds a weighted norm of F₀, but on each cell K of the mesh it counts only the part that acts on test fields without divergence.
Steps: Fourier coefficients of F₀ at Gauss points; a polynomial fit G to them (a proposal); a bound for F₀ − G; integrals ("moments") of G against Legendre polynomials on each K, each with an error number; a linear problem on each K that takes out the part that divergence-free fields do not see.
The result `xN` becomes `x_pi` in `defect/projected_stage.py:117`. `final.py:573` adds 10⁻²⁰, and `final.py:581` uses it.

**Words.** *Encloses*, *test*, *later test*, *specification* and *loss* are meant as in `Audit/Common/Words.md`. *Caller* as supplier also stands for the contract of a function that is called. "L5" is row L5 in section 8 of `Audit/Common/Assumptions.md`; the rows cited here are settled there, mostly from the source of the library and not from a document.

**Notation.** A line number without a file belongs to this file. u = 2⁻⁵³, η = 2⁻¹⁰⁷⁴, RN is rounding to nearest, TOL = 10⁻¹², UP is the double next to 1+10⁻⁹.

*Space.* R is the distance to the origin, θ the angle to the axis, ρ = R sin θ, z = R cos θ, x = cos θ, t = R/(R+L₀). A *polar cell* c = (i, j) is the set t_i ≤ t ≤ t_(i+1), x_j ≤ x ≤ x_(j+1); all c with the same i form a ring. A *cell* K is a rectangle ρ₀ ≤ ρ ≤ ρ₁, z₀ ≤ z ≤ z₁. Its half sides are ρ_h, z_h, and far = |(ρ₁, z₁)|. For each of t, x, ρ, z the index m means the middle of the interval and h its half length.

*Pieces.* A *side* is a function of θ: kind 0 is a constant v, kind 1 is v/sin θ, kind 2 is v/cos θ. A *piece* is a cell K, a polar cell c, two angles θ₀ < θ₁, a lower side lo and an upper side hi. It stands for the set θ₀ ≤ θ ≤ θ₁, lo(θ) ≤ R ≤ hi(θ). half = (θ₁−θ₀)/2.

*Labels.* A label (j, l) counts the Fourier modes of F₀; n = j+l is the azimuthal number, w = j−l the *phase number*. A mode carries the factor e^(iwΦ), Φ(R) = (β/2)·log(1+R²/r_c²), β = |β_c|. The fit on c has degrees D_t, D_x and coefficients C; S is the largest of Σ|C_ab| over the three components. q is the degree of the Legendre polynomials on K.

*Sizes of one piece.* cf = L₀²(2q+1)/(2√(ρ_h z_h)); t_max = t_m+t_h; ℓ = the smaller of the width of the ring and the diagonal of K; B = 2·cf·t_max·(θ₁−θ₀)·ℓ·S. T₁ = 1 + ¼ tan θ₁ (if a side has kind 2) + ¼ cot θ₀ (if a side has kind 1).

**Limits.** Several sections use these tests, called (L):
- :546 with :410-416: κ ≤ 4·10⁻⁸ for the number κ of `rounding_per_bound`, T₁ ≤ 10³, q ≤ 10, at most 2300 pieces on a cell K;
- :547: θ₁−θ₀ ≥ 4·10⁻¹³ on every piece;
- :558 with :421-426: all box numbers ≤ 6·10⁴, half sides ≥ 0.625, D_t, D_x ≤ 60; the numbers ≠ 0 among the breaks, the box numbers, θ₀ and RN(π/2)−θ₁ lie in [10⁻¹², 10¹²];
- `defect/ranges.py:74-76`, called at `defect/ranges.py:302` for the state: 10 ≤ L₀ ≤ 100, 10 ≤ r_c ≤ 200, 0 < β_c ≤ 40.

"Not a number" fails each comparison. The tests at :546-558 stand after the first calls. They are *later tests*: the sections below speak only of runs in which all of them passed. If one fails, the part gives no result, and nothing in `defect/` catches the failure. They compare the numbers that the computation itself uses, and they do not rest on what they supply. The stage `ranges` comes later, but `final` needs its result (`driver/stages.py:76-81`), and all stages read the same files (test `final.py:322-323`).

There is **no range monitor** in this stage.

## `twice_off_mean` (lines 36-38)

The function returns 1 for the label (0, 0) and 2 for every other label. No rounding. F₀ is real, so the coefficients of (j, l) and (−j, −l) are conjugate and have the same modulus. A sum over all labels is therefore the sum over one label of each pair, with this factor. It assumes that the list holds exactly one of (j, l) and (−j, −l), and that j and l are whole numbers. *Caller:* both lists take n = j+l > 0 with every l, and n = 0 only with l ≤ 0 (:487-488 for :873, and :595-596 for :614). At :873 the labels come back from the store as tuples (`defect/projected_stage.py:89`). Used at :614 and :873, where the factor enters the weight of a label.

## `legendre` (lines 41-46)

**Assumes.**
- 1 ≤ n ≤ 60. *Test:* for the degrees of the fit :508 (at least 1) and :558 with :424 (at most 60; the option is 52, `defect/projected_stage.py:20`); for q `defect/projected_stage.py:39` (at least 2) and :394 (at most 10).
- z is a real array of doubles with |z| ≤ 1+δ and n·(δ+√(2δ+δ²)) ≤ 1/150. *Caller:* at :624-625 z holds the nodes of `gauss_on_card`, so δ = 0. At :716, :717, :739, :740 `piece_moments` concludes it (end of its *Concludes*): n²δ ≤ 1.2·10⁻⁵, which gives 0.0050.
- An array divided by a number of Python has at most two roundings, as if it were multiplied by the rounded reciprocal. *Specification: L5; source of PyTorch 2.9.1 (2u+u²).* Needed here: at most 3u.

**Concludes.** One output: the array with one more axis of length n+1. Its entry k is a number p_k with

|p_k − P_k(z)| ≤ 5.7·k(k−1)·u and |P_k(z)| ≤ 1.0067 for k ≤ n,

where P_k is the Legendre polynomial at the held number z. This includes losses by underflow. If z is not finite, nothing is claimed; the entries for k ≥ 1 are then not finite either, and the final test `defect/projected_stage.py:115` refuses such a result.

**Computes.** P_0 = 1, P_1 = z, (k+1)P_(k+1) = (2k+1)zP_k − kP_(k−1). Rounded: a = RN(RN((2k+1)z)·p_k), b = RN(k·p_(k−1)), then RN(a−b), then the division by k+1. That is six roundings in a step.

**Why.** Let z be finite, write P_k for P_k(z), and let y_n be the exact answer of the recurrence at step n to an error 1 in the equation of step k, which is an error 1/(k+1) in p_(k+1): y_k = 0, y_(k+1) = 1/(k+1), then (j+1)y_(j+1) = (2j+1)z·y_j − j·y_(j−1).
1. *The answer, |z| < 1.* Put s = √(1−z²) and b_j = (z·y_j − y_(j−1))/s. The recurrence says: (y_(j+1), b_(j+1)) is the vector (y_j, (j/(j+1))·b_j), turned by the rotation (y, b) → (zy+sb, zb−sy). So y²+b² does not grow. For j = k+1 it is (1+z²/s²)/(k+1)² = 1/(s(k+1))². So |z·y_j − y_(j−1)| = s|b_j| ≤ 1/(k+1). As y_(j+1) = z·y_j + (j/(j+1))(z·y_j − y_(j−1)), this gives |y_(j+1)| ≤ |y_j| + 1/(k+1). So |y_n| ≤ (n−k)/(k+1). By continuity this holds for z = ±1, too.
2. *Outside [−1, 1].* A polynomial of degree ≤ n that is at most A on [−1, 1] is at most A·(1+δ+√(2δ+δ²))^n at |z| ≤ 1+δ (Chebyshev). By assumption the factor is ≤ e^(1/150) < 1.0067, and for n ≥ 2 also δ ≤ 10⁻⁵. So |P_n| ≤ 1.0067, and |y_n| ≤ 1.0067·(n−k)/(k+1).
3. *One step.* Let s_k = (k+1)p_(k+1) − (2k+1)z·p_k + k·p_(k−1), for the stored p. Then p_n − P_n = Σ s_k·y_n over 1 ≤ k < n, each y_n taken for its k; P_0 and P_1 are exact. Suppose |p_j| ≤ M = 1.0068 for j ≤ k. The product a has two roundings, b one, the difference one, the quotient two (L5). The first three errors are ≤ (2k+1)(1+δ)M·2.01u, kMu and u|a−b|, where |a−b| ≤ (3k+1)(1+δ)M(1+3u). The quotient errs by ≤ 2.01u|a−b|. All this is ≤ (14.1k+5.1)Mu. By steps 1, 2 and Σ_(k<n) (14.1k+5.1)(n−k)/(k+1) ≤ 14.1·n(n−1)/2 the error of p_n is ≤ 7.2·n(n−1)u ≤ 7.2·3540u < 3·10⁻¹². So |p_n| ≤ 1.0067 + 3·10⁻¹² < M, and the supposition holds for all n ≤ 60 by induction.
4. *The step again.* Now a−b is (k+1)p_(k+1) up to 3u, so the difference and the quotient err by ≤ (k+1)M·3.01u. Together |s_k| ≤ [(2k+1)(1+δ)·2.01 + k + 3.01(k+1)]Mu ≤ (8.1k+5.1)Mu. A product that is too small for a double, or the quotient, loses ≤ η/2 more; in s_k this is ≤ (k+3)η < 10⁻³⁰⁰·u. So |s_k| ≤ (8.1k+5.2)Mu.
5. *Sum.* (8.1k+5.2)/(k+1) ≤ 8.1. So |p_n − P_n| ≤ 8.1·M·1.0067u·Σ_(k=1)^(n−1)(n−k) ≤ 8.21u·n(n−1)/2 ≤ 4.2·n(n−1)u. The conclusion allows 5.7.
6. *Not finite.* If z is ±∞ or "not a number", so is p_1. If p_k is not finite, k ≥ 1, then a is a product of two such numbers and is not finite. Then a−b and the quotient are not finite. So no p_k with k ≥ 1 is finite. ∎ (given L5)

**In Lean** (`Audit/defect/projected.lean`). `legendre.contract`: the conclusion, for each entry of the array, under the assumptions above; P_k is defined by the recurrence, and L5 is the model of the division. `legendre.exists_result`: there is a result. *Left out:* the shape of the array.

**Used by.** `projected_defect` (:624, :625); `piece_moments` (:716, :717, :739, :740).

**Open.** Nothing.

## `gauss_on_card` (lines 52-60)

**Assumes.**
- N ≥ 2 is an even whole number. *Caller:* the numbers of nodes of a polar cell, multiples of 4 (`orbit/torus.py:223` with the 4 of :464), and those of `piece_rules`, multiples of 8.
- `gauss_legendre_01` returns Arb numbers that contain the nodes (1+x_k)/2, increasing, and the weights c_k/2 of the same nodes in the same order. *Caller: contract of `gauss_legendre_01`, `orbit/tables.py:75-82`.*
- These Arb numbers are narrow: the radius of 2v−1 and of 2v is below 2⁻⁶⁰ of the number. The radius is thrown away here, and no line tests it. *Specification: L4; a count in the source of FLINT 3.6.0, by two readers, gives 2⁻²⁸⁹ for N ≤ 200. The page `orbit/tables.md` (`gauss_legendre_01`) concludes nothing about the radius.*
- A midpoint of Arb becomes a double with relative error at most 1.01u. *Specification: L3; source of python-flint 0.9.0 and documents of FLINT (to nearest).*
- N ≤ 200. *For a polar cell N ≤ 132: `fit_residual`, Why, 2. For a piece: test `:267` in `piece_rules`.* Then the exact nodes x_k are at least 8u apart, 2⁻¹⁰⁰⁰ ≤ |x_k| ≤ 1−8u, and 2⁻¹⁰⁰⁰ ≤ c_k ≤ 2. *Proof under Why, "The exact rule". `Audit/defect/projected.lean` has it as a hypothesis.*

**Concludes.** The output is a pair of arrays on the card, each with N doubles: x̂_1 < … < x̂_N and ĉ_k, with
- |x̂_k − x_k| ≤ 2u·|x_k| and |x̂_k| < 1,
- |ĉ_k − c_k| ≤ 2u·c_k and ĉ_k > 0,

where x_k, c_k are the exact Gauss nodes on [−1, 1] and their weights. The list `_GAUSS_RULES` keeps the pair, and later calls return the same arrays. No caller changes them. Odd N is not covered: the middle node is then 0, and a relative bound would not follow.

**Computes.** x̂ = RN(mid(2v−1)), ĉ = RN(mid(2v)) with 300 bits before the last rounding.

**Why.** 2v−1 contains x_k, and x_k ≠ 0 for even N. So the midpoint is off by at most 1.01·2⁻⁶⁰·|x_k| < 0.01u·|x_k|. The conversion adds 1.01u. The same for 2v and c_k. The largest node stays below 1 by more than 1/N², far more than its rounding.

*The exact rule, for even N, 2 ≤ N ≤ 200.* Let P be the Legendre polynomial of degree N, M₁ = N(N+1)/2 and M₂ = (N−1)N(N+1)(N+2)/8. Known (*mathematics; textbooks on orthogonal polynomials; NIST Digital Library of Mathematical Functions, 3.5(v)*): P has N simple zeros x_k in (−1, 1), P(1) = 1, and the weights c_k = 2/((1−x_k²)P′(x_k)²) are > 0 with sum 2. From P′_(j+1) − P′_(j−1) = (2j+1)P_j one sees that P′, and then P″, is a sum of Legendre polynomials P_j with coefficients ≥ 0. Since |P_j| ≤ 1 = P_j(1) on [−1, 1], |P′| ≤ P′(1) = M₁ and |P″| ≤ P″(1) = M₂ there.
1. *Weights.* c_k ≤ 2, and c_k ≥ 2/M₁² = 8/(N²(N+1)²) ≥ 4.9·10⁻⁹.
2. *Distance from ±1.* 1 = P(1)−P(x_k) ≤ (1−x_k)M₁. So 1−|x_k| ≥ 2/(N(N+1)) ≥ 4.9·10⁻⁵, by symmetry also at −1.
3. *Distance from 0.* |P(0)| = binom(N, N/2)/2^N ≥ 1/(N+1), since it is the largest of N+1 terms with sum 1. So |x_k| ≥ 1/((N+1)M₁) = 2/(N(N+1)²) ≥ 2.4·10⁻⁷.
4. *Gaps.* c_k ≤ 2 gives |P′(x_k)| ≥ 1. Between two neighbours P′ has a zero z, so 1 ≤ |P′(x_k)| ≤ M₂|x_k−z|, and the same for the other neighbour. So the gap is ≥ 2/M₂ = 16/((N−1)N(N+1)(N+2)) ≥ 9.9·10⁻⁹.

All this is far above 8u < 9·10⁻¹⁶. ∎ (A second reader did this part again.)

**In Lean** (`Audit/defect/projected.lean`). `gauss_on_card.contract`: the conclusions for the two arrays. `gauss_on_card.exists_result`: there is a result. *Assumed, as hypotheses:* the Arb numbers contain the exact nodes and weights, each with a radius of at most 1.01·2⁻⁶⁰ of the number; the three facts of the exact rule, which are proved here by hand only; a midpoint becomes a double as in L3. *Left out:* the list `_GAUSS_RULES`.

**Used by.** `projected_defect` (:619, :620 for the nodes of the fit; :665, :666 for the rules on the pieces).

**Open.** Nothing.

## `ring_pieces` (lines 76-131)

One call treats one ring between two radii and all cells K. It contains `edge` (:65-73), the value of a side at an angle.

**Assumes.**
- The box numbers are finite, ≥ 0, with ρ₀ < ρ₁ and z₀ < z₁. *Test `defect/projected_stage.py:34-35`, for the same array.*
- 0 ≤ inner < outer, and outer may be +∞. *Test :143 in the caller.*
- `angles` holds the rounded values of arccos x_j for the breaks 0 = x_0 < … < x_N = 1. *Caller: :137, with the test `orbit/cell_grid.py:95-100`; the breaks are sorted without repetition there (:92).*
- Half sides ≥ 0.625 and box numbers ≤ 6·10⁴. *Test, later: (L).*
- For the pieces that are used: T₁ ≤ 10³, θ₁ ≤ RN(π/2), and θ₀ = 0 or θ₀ ≥ 10⁻¹². *Test, later: (L).*
- Only for the last sentence of conclusion 3: the ring is not extremely thin, outer−inner ≥ 10⁻⁷·inner. *Test, later:* κ ≤ 4·10⁻⁸ gives t_h ≥ 3.5·10⁻⁷(μ+0.1) for a ring with a used piece (section `rounding_per_bound`), so its width is at least 7·10⁻⁷ of its radius. A ring that is cut into parts has parts of at least 1/50 of their radius, by the choice at :471-474 and β ≤ 40. For a ring without any used piece nobody supplies this, since two breaks can lie next to each other (`orbit/polynomials.md`, `refine_breaks`). The caller then does without it: what the program pays at :657 is enough for such a ring, too (`projected_defect`, Why, *Very thin rings*).
- `found`, `touch` and `drop` are the values left by the calls before; `drop` ≥ 0. *Caller: :139, :146.*
- The functions sin, cos, tan, asin, acos, atan2 of Python and hypot, arctan2, arccos of NumPy have a relative error of at most 4u. *Specification: L10 for Python, manual and source of the GNU C library (≤ 3u); L7 for NumPy (≤ 3u): for `hypot` the manual of the GNU C library; for `arccos` and `arctan2`, on processors with AVX512, as in the certified run, two trials (≤ 1.55u and ≤ 1.54u), otherwise that manual.*

**Concludes.** Outputs: the returned number `drop`, new rows in the list `found`, changed entries `touch[(ring, j)]`. Everything else is unchanged. Let inner′, outer′ be numbers within 3.1u (relative) of inner, outer, and θ′_j within 6.3u of the held angles. For a cell K let E be the set of all (R, θ) with inner′ ≤ R ≤ outer′, θ′_(j+1) ≤ θ ≤ θ′_j, whose point lies in K. Put Lo(θ) = max(inner′, ρ₀/sin θ, z₀/cos θ) without the sides of value 0, and Hi(θ) = min(outer′, ρ₁/sin θ, z₁/cos θ). For a fixed θ the set E is the interval from Lo to Hi, or empty if Hi < Lo. Let ℓ′ be the smaller of outer−inner and the diagonal of K.
1. *No cell is lost.* `touch[(ring, j)]` contains every K for which E has positive area, and the cells that stood there before. It may contain more. Each j gets an entry, possibly empty.
2. *Kept pieces.* Each new row (ring, j, K, θ₀, θ₁, kind and value of lo, kind and value of hi) satisfies, for all θ in [θ₀, θ₁]: |lo−Lo| ≤ e, |hi−Hi| ≤ e, lo ≤ hi+e, and lo, hi ≤ far·(1+1.1·10⁻¹²), with e = (10⁻¹²+16u)·1.001·far. The angles satisfy RN(θ₁−θ₀) ≥ 10⁻¹⁴. Values of kinds 1 and 2 are > 0. For one K and one j there are at most 11 rows, and their angle intervals do not overlap. (For a lower side of kind 2 the proof of lo ≤ far·(1+1.1·10⁻¹²), step 3 of *Why*, uses T₁ ≤ 10³, which *Assumes* gives for the pieces that are used; Lean states conclusion 2 under further limits, see *In Lean*.)
3. *What is left out.* Let Z be the set of all (R, θ) with Lo(θ) ≤ R ≤ Hi(θ), for the angles of the rows. Take the part of E over angles that belong to no row, and the part of Z over angles outside [θ′_(j+1), θ′_j]. Together they have an area, in dR dθ, of at most 1.1141·10⁻¹³·ℓ″ + 11.27·D·ℓ′, where D is the returned number and ℓ″ is the smaller of outer−inner+6.2u·outer and the diagonal of K (the diagonal if outer = +∞). If outer−inner ≥ 10⁻⁷·inner, this is at most ℓ′·(1.15·10⁻¹³ + 11.27·D). For one K and one j with at most s intervals shorter than 10⁻¹⁴ between neighbouring marks, the number 1.1141·10⁻¹³ can be replaced by s·10⁻¹⁴·(1+u) + 12.6u.
4. The returned number is at least the given one.

If a side chosen in the middle of an interval is not the right one at an end, the call stops with an error (:117, :129), and there is no result.

"Not a number": a difference ∞ − ∞ at :118 would be lost by the comparison at :122. It does not occur. Both sides would have to be infinite at one end. An infinite side of kind 1 needs θ = 0, but a lower side of kind 1 exists only if ρ₀ > 0, and then θ ≥ the angle of (ρ₀, z₁) > 0. Upper and lower side of kind 2 at once cannot make an empty interval, because z₁ > z₀.

**Computes.** Two of the six functions in Lo and Hi cross only where a corner of K or an intersection of the circle inner or outer with a side of K lies. The angles of all these points are the *marks*:
- the two angles of the polar cell, and the angles of the four corners of K;
- asin(ρ_a/r) and acos(z_a/r) for r = inner, outer and a = 0, 1, if 0 < ρ_a < r < ∞, or 0 < z_a < r < ∞.

Marks outside [start, stop] are dropped, where start and stop are the limits common to K and the polar cell. Cells are chosen with a margin of 10⁻¹² (:86-87). At most 12 marks remain, so at most 11 intervals. Between two neighbours θ₀ < θ₁ among the marks:
- closer than 10⁻¹⁴: left out;
- otherwise lo and hi are the largest lower and the smallest upper side at the rounded middle. `edge` gives +∞ for kind 1 if the held sine is not > 0, and for kind 2 if the held cosine is not > 10⁻¹⁵;
- if held hi ≤ held lo there: left out as empty. At both ends hi ≤ lo + TOL·far is tested. Then D becomes at least (g + 64u·far·T)(θ₁−θ₀)/span, where g is the larger positive part of hi−lo at the two ends, T = 1 + |tan θ₁| (kind 2) + |cot θ₀| (kind 1), and span is the smaller of outer−inner and twice the longer side of K;
- otherwise the piece is kept, after a test at both ends that lo and hi are the largest and the smallest side up to TOL·far.

**Why.** A held side at a held angle has a relative error ≤ 5.01u: 4u for sine or cosine, u for the quotient. An angle from arctan2, arcsin or arccos is ≤ π/2, so its error is ≤ 4u·π/2 ≤ 6.3u. ρ₁−ρ₀ and z₁−z₀ are ≥ 1.25 up to one rounding, far² ≤ 7.2·10⁹. So |(ρ₀,z₁)|² = far² − (ρ₁²−ρ₀²) ≤ far²−1.56, and (*): |(ρ₀,z₁)| ≤ far·(1−1.08·10⁻¹⁰). The same holds for |(ρ₁,z₀)|.
*Main point.* On (0, π/2) the difference of any two sides is monotone in θ: v/sin θ falls, v/cos θ rises, and v/sin θ − v′/sin θ has a fixed sign times 1/sin θ (in the same way for the cosine). So its largest value on an interval stands at an end.
1. *Conclusion 1.* If E has positive area, some (R, θ) in E lies inside K. Then |(ρ₀,z₀)| ≤ R ≤ outer′, inner′ ≤ R ≤ far, and θ lies between the exact first and last angle of K and between θ′_(j+1) and θ′_j. With all errors the held numbers violate the four comparisons at :86-87 by at most 4u+3.1u+3u (relative) or 12.6u+2u (angles). The margin 10⁻¹² is 9007u. So K is chosen. The union at :88 keeps the older entries and gives each j an entry.
2. *Number of marks.* Of lo_c and the first angle of K only the larger can stay, of hi_c and the last angle only the smaller. Two corners, four arcsines and four arccosines are left. So there are at most 12 marks, 11 intervals, and they do not overlap. start and stop are marks, unless start > stop, and then there is no interval.
3. *Conclusion 2, lower side ≤ far·(1+1.1·10⁻¹²) at both ends.* Kind 0: inner passed the test at :86. Kind 1 is largest at θ₀ ≥ held first angle ≥ (1−4u)·(first angle), so by the concavity of the sine it is ≤ |(ρ₀,z₁)|(1+4.1u) < far. Kind 2 is largest at θ₁ ≤ (last angle)+6.3u. The rate of log(1/cos θ) is tan θ ≤ 4(T₁−1) ≤ 3996 (used pieces, T₁ ≤ 10³), so it is ≤ |(ρ₁,z₀)|·(1+2.9·10⁻¹²) < far by (*).
*Upper side.* At each θ in [0, π/2] one of ρ₁/sin θ and z₁/cos θ is ≤ far, and both are candidates. The test :126 gives hi ≤ far·(1+5.1u) + TOL·far·(1+6u) at both ends. Between the ends both sides are monotone or constant, so the bound holds there, too.
*Tests.* At the ends :125 gives s − lo ≤ TOL·far + 12u·far for each other lower side s (two held sides 10.1u, `far` and the subtraction 1.1u); if a held s were +∞, the test would fail, since lo is finite. :126 gives hi − s ≤ the same for each other upper side s, and :127 gives lo − hi ≤ the same. By the main point all three hold on [θ₀, θ₁]. In Lo and Hi stand inner′, outer′ in place of inner, outer. This moves the largest and the smallest by ≤ 3.1u·far(1+10⁻¹¹), because both are ≤ far(1+10⁻¹¹) there. The sum is ≤ (10⁻¹²+15.2u)·far·(1+10⁻¹¹) ≤ e. The other statements stand in the source: :107, and the conditions v > 0 at :103.
4. *Conclusion 3, no row because of the limits or the width.* The angles of E lie between max(θ′_(j+1), first) and min(θ′_j, last). start and stop differ from these by ≤ 6.3u each. So E outside [start, stop], and Z over the angles of rows outside [θ′_(j+1), θ′_j], take up angles of total length ≤ 12.6u. The s ≤ 11 intervals left out at :107 add ≤ s·10⁻¹⁴·(1+u). Together ≤ 1.1141·10⁻¹³. For fixed θ the length Hi−Lo is at most outer′−inner′ ≤ outer−inner+6.2u·outer, and at most the diagonal of K, so at most ℓ″. This gives the first summand. If outer−inner ≥ 10⁻⁷·inner, then 6.2u·outer ≤ 7·10⁻⁹·(outer−inner), so ℓ″ ≤ ℓ′·(1+7·10⁻⁹): if ℓ′ is the diagonal, ℓ″ is at most ℓ′, and otherwise ℓ′ = outer−inner. And 1.1141·(1+7·10⁻⁹) ≤ 1.15.
5. *Conclusion 3, an interval that is empty at its middle.* c is the rounded middle. θ₁−θ₀ ≥ 90u, so c has a distance ≥ 44u from both ends. The held θ₁ is at most π/2+6.3u (it can lie above RN(π/2), if the interval is not used). Hence c ≤ π/2−37u, cos c ≥ 36u > 3.9·10⁻¹⁵, and both held sides are finite at c. Angles above π/2 do not occur in E. Put d = hi − lo for the chosen sides. held hi ≤ held lo at c gives d(c) ≤ 10.1u·hi(c) ≤ 10.2u·far, since the smallest upper side is ≤ far(1+11u).
*Two kinds that do not occur together.* If both sides had kind 2, then z₁ ≤ z₀(1+10.1u), against z₁ ≥ z₀+1.25 up to one rounding. In the same way not both have kind 1.
*Size at the end where d is larger; call it a.* lo(a) ≤ far(1+4.1u) or inner: kinds 0 and 1 as in step 3; kind 2 at θ₀ < c, because c < last angle; and kind 2 at a = θ₁ is impossible, since then hi has kind 0 or 1 and d falls. The test :116 then gives hi(a) ≤ far·(1+2.3·10⁻¹²), or the call stops. So d(a) ≤ g + 10.2u·far with the g of the program.
*Area.* d is monotone. Between c and a it is ≤ d(a), on the other part ≤ d(c). Replacing inner, outer by inner′, outer′ adds ≤ 6.3u·far. Each part has a length ≤ (½+1/90)(θ₁−θ₀), as 1u of 90u is 1/90. So the area of E over the interval is ≤ (½+1/90)(θ₁−θ₀)(g+33u·far). The program forms (g+64u·far·T)(θ₁−θ₀)/span with T ≥ 1; its rounding, < 20u, is covered by 33 against 64 and by the last digit below. span ≤ 2ℓ′: it is ≤ outer−inner, and ≤ twice the longer side, hence ≤ twice the diagonal. So one interval has an area ≤ 1.0224·D·ℓ′, and 11 of them ≤ 11.25·D·ℓ′ ≤ 11.27·D·ℓ′.
6. *Conclusion 4.* `drop` changes only by a maximum with itself (:122).
7. *Infinite, "not a number".* ∞−∞ at :118 is excluded by the paragraph above *Computes*, with step 5 for the two sides of kind 2. An angle 0 with an upper side of kind 1 gives +∞ at θ₀, and :116 stops the call before :120 divides by tan 0. If θ₁ ≥ RN(π/2), a side of kind 2 is held as +∞ there, since the held cosine is not > 10⁻¹⁵: an upper one stops the call at :116, a lower one makes d fall, and only D becomes large. In a kept piece only comparisons are made. ∎ (given L7 and L10)

*How much more would do.* For Python's sin, cos, tan, asin, acos, atan2 an error of 10u would still be paid by the 64u at :122 (step 5). In conclusion 2 the number e would then grow by about 2u·far; the 2.02·10⁻¹² of `cell_pieces` has room for this. For NumPy 8u for `hypot` would be enough, since `far` and `near` are used only with margins of 10⁻¹² or in the 64u at :122. For `arccos` (:137) and `arctan2` (:82-83) 100u would do: the limits of the angles then move by at most 157u = 1.8·10⁻¹⁴ each. In step 4 of *Why* 1.1141·10⁻¹³ becomes 1.45·10⁻¹³, and at :657, where the program pays 5·10⁻¹³, about 1.8·10⁻¹³ is needed instead of 1.41·10⁻¹³. This is an estimate; the other steps were not written out for 100u, and not for very thin rings.

**In Lean**, for one ring, one cell K and one polar cell. The function is `defect.projected.ring_pieces` (`ProjectedPiecesArea.lean`): the four comparisons of :86-87 and then the step of :108-130 on each pair of neighbouring marks. The marks are an argument of it.
- Conclusion 1: `ring_pieces.touch_complete` (`ProjectedPiecesTouch.lean`): if some point of E exists, the four comparisons are true.
- Conclusions 2 and 4: `ring_pieces.contract` (`ProjectedPiecesContract.lean`). Conclusion 2 is stated for θ > 0, θ₁ < π/2 and, if the lower side has kind 2, tan θ₁ ≤ 4000.
- Conclusion 3: `ring_pieces.left_out` (`ProjectedPiecesOutside.lean`), the two areas with the constants 1.1141·10⁻¹³ and 11.27; the last sentence but one follows with `Pieces.ellL_le_ellH` (`ProjectedPiecesLen.lean`), which is not joined with it into one theorem; the last sentence is `ring_pieces.left_out_short` (`ProjectedPiecesReader.lean`).
- A cell that passes the four comparisons and has no mark (start > stop): `ring_pieces.left_out_none`, at most 12.6u·ℓ″.
- A run that keeps a row exists: `ring_pieces.exists_row` (`ProjectedPiecesReaderRuns.lean`).

*Assumed there:* `hypot`, `arctan2`, `sin` and `cos` of the host within 4u (and η = 2⁻¹⁰⁷⁴ near 0), sin 0 = 0, `tan` finite. ρ₀, z₀, inner and outer are each 0 or ≥ 10⁻¹², and ≤ 10¹⁰⁰: for the box numbers this is (L); for the two radii it follows from (L), since a break that is not 0 is ≥ 10⁻¹², L₀ lies between 10 and 100, and the cuts of a ring increase (:143). Sides of K ≥ 6/5 and box numbers ≤ 6·10⁴ (L). *Assumed about the marks*, as *Computes* and step 2 of *Why* give them, not proved in Lean: they are sorted, lie in [start, stop], begin with start and end with stop, are at most 12, and each is 0 or ≥ 10⁻¹⁰⁰ and ≤ π/2+6.3u.

*Not in Lean:* the set of marks and its sorting (:93-103), and that an empty list comes from start > stop; the loops over the polar cells and the cells; the dictionary `touch` with its union (:88); the arrays.

**Used by.** `cell_pieces` (:146).

**Open.**
- **Not in Lean.** *The marks are not in Lean.* The set of :93-103, the filter and the sorting are by hand (*Computes*, and step 2 of *Why*). The theorems take a list of marks with the properties above.
- **Not in Lean.** The loops over polar cells and cells, the union in `touch` (:88) and the arrays are not in Lean.
- **Not in Lean.** Conclusion 2 is not in Lean at the angle θ = 0 itself (which occurs if θ₀ = 0); there it is by hand (*Why*, step 3). It is also not in Lean for rows with θ₁ ≥ π/2, or for a lower side of kind 2 with tan θ₁ > 4000. Neither is a piece that is used (θ₁ ≤ RN(π/2), T₁ ≤ 10³), and the hand proof of lo ≤ far·(1+1.1·10⁻¹²) covers only the used pieces. No integral needs these places: θ = 0 and θ = π/2 are single lines of area 0 in dR dθ, and the area theorems (`left_out`, `cell_pieces.contract`) are integrals over θ.

## `cell_pieces` (lines 134-147)

**Assumes.**
- `t_breaks` are doubles 0 = t_0 < … < t_N = 1, `x_breaks` doubles 0 = x_0 < … < x_N = 1. *Caller: :475 with the test `orbit/cell_grid.py:95-100`; both lists are sorted without repetition (`orbit/polynomials.py:197`, `orbit/cell_grid.py:92`).*
- 10 ≤ L₀ ≤ 100. *(L).*
- `splits` holds one whole number n_i ≥ 1 for each ring, and n_i = 1 if the ring begins at R = 0. *Caller: :473-474; more than 1 only where the inner radius exceeds r_c.* The array of log1p of :472, which also enters w_cap (:518), has no bound for its error, and no bound rests on it.
- The boxes and the library functions satisfy the assumptions of `ring_pieces`. *As there.* Its assumption on the width of a ring is used only where conclusion 3 names it.

**Concludes.** Three outputs: the pieces P, the dictionary `touch`, the number `drop`; no argument is changed. Let R_i = L₀t_i/(1−t_i) and arccos x_j be the exact limits of the polar cells c = (i, j).
1. P has one row for each piece, with nine doubles as in `ring_pieces`; the numbers i, j, K are exact. If no piece was found for the whole mesh, P has only one axis, and the caller stops at :514.
2. `touch` has a key for each (i, j). `touch[(i, j)]` contains every K that meets the polar cell in a set of positive area.
3. Let g be a function with |g| ≤ G in the measure dR dθ, on K∩c and up to a distance e of it. Then the integral of g over K∩c differs from the sum over the pieces with these i, j, K of ∫∫ g dR dθ (θ₀ ≤ θ ≤ θ₁, R from lo to hi, negative where hi < lo) by at most

   G·( n_i·ℓ·(1.15·10⁻¹³ + 11.27·`drop`) + Σ_pieces (θ₁−θ₀)·2.02·10⁻¹²·far ),

   if outer−inner ≥ 10⁻⁷·inner for each part of the ring. This holds for a ring that is cut (n_i > 1) and for a ring with a used piece (`ring_pieces`, Assumes). For any other ring n_i = 1, and n_i·ℓ·1.15·10⁻¹³ has to be replaced by 1.1141·10⁻¹³·(ℓ + 6.2u·outer).

*What the caller adds:* for the moments G = 1.22·cf·t_max·S (`projected_defect`, Why (o)). The first part is paid at :657 with 5·10⁻¹³ + 17·`drop` for each of the n_i parts; needed are 1.41·10⁻¹³ + 13.75·`drop`, and for a very thin ring at most what the program pays (`projected_defect`, Why, *Very thin rings*). The second part is paid at :569 with 4·TOL·far in place of 1.24·TOL·far.

**Computes.** Radii RN(RN(L₀t)/RN(1−t)), and +∞ for t = 1; three roundings, so a relative error of at most 3.01u. Ring i from a to b is cut into n_i parts at a·(min(b, 1.5·max box)/a)^(k/n_i). The cuts may be any numbers: :143 tests that they increase strictly. `ring_pieces` then treats each part.

**Why.** The parts fill the held ring without gap, and each inner cut is one and the same number for its two neighbours. So only the outer limits are rounded, by 3.01u and 6.3u, as `ring_pieces` allows. For a kept piece the lengths hi−lo and max(Hi−Lo, 0) differ by at most 2e. Sum over the n_i parts, and use that each width ℓ′ is at most ℓ.

**In Lean** (`ProjectedPiecesCellsArea.lean`, namespace `defect.projected.cell_pieces`). `contract`: conclusion 3 for the area, for one ring, one cell and one polar cell. The loop over the parts is the hypothesis `run`, one call of `ring_pieces` for each part, with `drop` going through them. The area of K in the ring is the sum over the parts, and what of it is in no row, plus what of the rows lies outside the polar cell, is at most Σ (11141·10⁻¹⁷·ℓ_L + 11.27·`drop`·ℓ_H) over the parts. A part that fails the touch test has no area there (`no_area`, from `ring_pieces.touch_complete`). `contract_thick` puts the sum in the form n_i·ℓ·(1.15·10⁻¹³ + 11.27·`drop`) for parts with outer−inner ≥ 10⁻⁷·inner. The marks are hypotheses (`MarkFacts`), as in `ring_pieces`. The other parts are in `ProjectedPiecesCells.lean`: `radius_spec`: a held radius is within 3.01u. `parts`: the length of K in a ring is the sum of the lengths in its parts. `parts_area`: the bounds of the parts, which it takes as hypotheses, add up to a bound of this kind for the lengths. `row_length`: on a kept piece hi−lo and the length differ by at most 2e. *Not in Lean:* conclusion 1; conclusion 2 as one statement; the step from the area to the integral of a function g (by `row_length` and |g| ≤ G, by hand in *Why*); the angles, `reach`, the test of the cuts and the loop (:137-147).

**Used by.** `projected_defect` (:475). `touch` is read at :478, :592 and :678, `drop` at :657.

**Open.** Nothing.

## `centre_half` (lines 152-153)

**Assumes.** lo < hi are finite doubles of size between 10⁻¹² and 10¹² or 0. *Caller:* at :234 the angles of a piece, θ₀ < θ₁ by `ring_pieces`; at :366 neighbouring breaks (`orbit/cell_grid.py:89-100`) and the sides of a cell (`defect/projected_stage.py:34-35`). The sizes: (L).

**Concludes.** Two outputs m̂, ĥ, for single numbers or arrays: |m̂ − (lo+hi)/2| ≤ u·|lo+hi|/2, |ĥ − (hi−lo)/2| ≤ u·(hi−lo)/2, and ĥ > 0.

**Computes.** m̂ = RN(lo+hi)/2, ĥ = RN(hi−lo)/2. The halving is exact.

**Why.** One rounding each. The rounded difference of two different doubles is not 0. Differences of numbers in this range are at least 10⁻²⁸, so halving stays in the normal range. ∎

**In Lean** (`Audit/defect/projected.lean`). `centre_half.contract`, for one interval: all conclusions under the assumption above. An example meets it. *Left out:* arrays.

**Used by.** `piece_rules` (:234), `polar_geometry` (:366).

**Open.** Nothing.

## `log_majorant` (lines 174-225)

It bounds the integrand of one moment for complex arguments. It contains `reciprocal` (:156-159), `bernstein_log` (:162-166), `disc_product` (:169-171) and the inner function `side` (:184-188).

**The integrand.** Fix a piece, a component, two degrees k, k′ ≤ q, a phase number w, and coefficients with Σ|C_ab| ≤ 1 for each of the three components. For an angle θ and a number λ (λ from 0 to 1 runs from the lower to the upper side) put R = lo(θ) + (hi(θ)−lo(θ))λ and t = 1 − L₀/(R+L₀), and

J(θ, λ) = t·sin θ·½(hi−lo)·g·P_k((R sin θ−ρ_m)/ρ_h)·P_k′((R cos θ−z_m)/z_h)·e^(iwΦ(R)).

g is one of sin θ·(a₀+a₁ cos θ), sin θ·a₂, a₀ cos θ − a₁ sin²θ, where a₀, a₁, a₂ are the fitted polynomials of degrees D_t, D_x in (t−t_m)/t_h and (cos θ−x_m)/x_h. The integral of a moment over the piece is at most cf·S·half times such an integral of J in the variables λ′ = 2λ−1 and v, both from −1 to 1, with θ = middle + half·v.

**Assumes.**
- `P` and `geo` describe pieces as in `cell_pieces` and `polar_geometry`. *Caller: :514-516, handed on at :528, :249, :252.*
- (L) holds for these pieces, and κ is formed with the numbers of nodes that come out in the end. *Tests at :546-558, after the call.*
- `angle` = (â, α) and `lam` = (l̂, λ_r) are the held centres and radii of 192 pairs of discs; α and λ_r depend only on the piece. *Caller: `piece_rules`, :249-253.*
- `phase_cap` = W ≥ 0, one number for each piece; `constants` = (L₀, r_c, β) with β = |β_c|. *Caller: :519, :528, :462.*
- Functions of the card, for complex arrays: a product errs by at most 3u times the product of the moduli; quotient and exponential have a relative error of at most 16u, the modulus 5u, sine and cosine an error of at most 16u·cosh(Im), the argument a relative error of at most 16u, so at most 50u. Where all imaginary parts are 0: sine and cosine 5u, quotient 8u, and the results again have the imaginary part 0. Real functions (cosh, log, root): 4u. A number divided by a complex array: 16u, by a real one 8u. *Specification: L1, and N11 for cosh and log; source of PyTorch 2.9.1 with the CUDA table.* The exact value for the real sine and cosine is 5u+4u²; the narrowest place is `piece_rules`, step 6, where about 9u would still do.
- An array divided by a number of Python has at most two roundings, and `clamp` hands on "not a number". *Specification: L5 and L6; source of PyTorch 2.9.1.*
- The first break in t after 0 is ≥ 10⁻³. *Data check `defect/ranges.py:57`, made in a later stage, see (L); the refinement keeps it (`refine_breaks`).*
- If θ is the complex variable and a side has kind 1 or 2, then half·H ≤ 1.54, where H is the longer half axis of the ellipse. *Caller:* `piece_rules` replaces M by +∞ at :255-259 for all other pieces, so nothing is needed for them. So |ŝ|, |x̂| ≤ 2.8 for these pieces.
- lo and hi are as in conclusion 2 of `ring_pieces`.

**Concludes.** One output: a number M for each piece, either finite or +∞, never "not a number". No argument is changed. Let M be finite and M ≤ 2300, and let |w| ≤ W. (A finite E of `piece_rules` belongs to an M ≤ 2257.) Take one of the 192 pairs of discs, and complex θ′, λ′ with |λ′−l̂| ≤ λ_r(1−0.9·10⁻⁹) and one of these:
- (i) α < 6.5·10⁻⁶, θ′ and â are real, |θ′−â| ≤ α−17u;
- (ii) α ≥ 6.5·10⁻⁶, |θ′−â| ≤ α(1−0.9·10⁻⁹)+5u;
- (iii) α < 6.5·10⁻⁶, half > 10⁻⁹, λ′ is real in [0, 1], |θ′−â| ≤ α+2.1u.

Then:
- no denominator of J vanishes at (θ′, λ′), and Re R > −0.51·L₀. Over all 192 pairs either always |Im R| < 0.901·r_c, or always Re R > 0. So R is never on ±i·[r_c, ∞), and Φ is the branch that is real for real R;
- |J(θ′, λ′)| ≤ exp(M + 0.06). (The proof gives 0.005 in place of 0.06.)

Nothing is claimed for complex θ with half ≤ 10⁻⁹; `piece_rules` treats these pieces without M.

**Computes.** For each pair, with discs as centre and radius:
- ŝ = sin â, x̂ = cos â, both with radius σ = α·cosh(|Im â|+α);
- a side of kind 1: centre v/ŝ, radius v·σ/(|ŝ|(|ŝ|−σ)); kind 2 with x̂; kind 0: v, radius 0 (a quotient by x̂ is formed here too and multiplied by 0; if it is infinite, "not a number" arises and M = +∞, which is harmless);
- R: centre r = lo + d·l̂ with d = hi−lo, radius r_e = lo_e + (lo_e+hi_e)(|l̂|+λ_r) + |d|·λ_r, where lo_e, hi_e are the radii of the two sides;
- t from the disc of 1/(R+L₀), radius t_e; ρ and z as products of discs.

The bound is the sum of
- D_t·A(t) + D_x·A(x) + q·(A(ρ)+A(z)). For a variable y with moved value ξ = (y−y_m)/y_h and radius e, A(y) = arccosh of the larger of 1 and ½(|ξ−1|+|ξ+1|)+e;
- W·(β/2)·|arg(1+ir/r_c)+arg(1−ir/r_c)| + W·β·r_e(|r|+r_e)/((|r−ir_c|−r_e)(|r+ir_c|−r_e));
- log of (|t|+t_e)·m²·(|ŝ|+σ)·(|d|+lo_e+hi_e), where m is the largest of 1, |ŝ|+σ, |x̂|+σ;
- 10⁻⁶.

M is the largest of the 192 sums. It is +∞ if in one pair a denominator disc contains 0, or Re r − r_e > −L₀/2 fails, or a disc contains ±i·r_c, or the sum is not finite. It is also +∞ if some pair has |Im r|+r_e ≥ 0.9r_c and some pair has Re r − r_e ≤ 0. All comparisons are written so that "not a number" gives +∞ (:198-201, :225).

*The 10⁻⁶ does not pay all roundings.* Take D_x = 52, θ₁−θ₀ = 4·10⁻¹³ and x_h = 2·10⁻⁴. The limits (L) and `defect/ranges.py:60` allow this. At the end of the x-interval, with λ complex, a rounding error of 7u in cos θ then moves D_x·A(x) by about 1.3·10⁻⁵. Therefore the conclusion has 0.06. `piece_rules` pays it with a constant that is 6 % larger than needed.

**Why.** *Notation.* A pair of discs is fixed. ŝ, x̂, σ are held; s′ = sin θ′. v is the value of a side; c₁, c₂ and e₁, e₂ are the held centres and radii of the lower and the upper side; r, d, r_e as in *Computes*. Ch = cosh(|Im â|+α). For complex θ let H be the longer half axis of the ellipse of `piece_rules`, 1.034 ≤ H ≤ 24.02; then |â−middle| ≤ half·H(1+10⁻¹⁴)+2u and α = half·H·π/48·UP, rounded. half ≤ π/4 gives |Im â|+α ≤ 20.1. With 4u for cosh, u for the sum in it and u for the product, σ ≥ α·Ch·(1−26u). |ŝ|, |x̂| ≤ Ch(1+16u). For (iii): α ≥ 10⁻⁹·1.034·π/48 ≥ 6.76·10⁻¹¹.
*Limits from κ* (`rounding_per_bound`): T₁D_t(D_t+1)(μ+0.1)/t_h ≤ 5.63·10⁶, so D_t²/t_h ≤ 5.63·10⁷; D_x²/x_h ≤ 2.26·10⁷; T₁q(q+1)far/h ≤ 5.46·10⁶; T₁Wβ(ν+1+log(1+far/r_c)) ≤ 5.63·10⁶. If a side has kind 1, cot θ₀ ≤ 4(T₁−1) ≤ 3996, so sin θ ≥ 2.5·10⁻⁴ on the piece; for kind 2 the same with cos θ.
1. *The exact bound.* P_d = Σ c_j T_j with c_j ≥ 0, Σ c_j = 1, and |T_j(ξ)| ≤ e^(j·a) with cosh a = A(ξ) = ½(|ξ−1|+|ξ+1|). So |P_d(ξ)| ≤ e^(d·arccosh A(ξ)). |e^(iwΦ)| ≤ e^(W|Im Φ|), and Im Φ = (β/2)(arg(1+iR/r_c)+arg(1−iR/r_c)). With m′ the largest of 1, |sin θ′|, |cos θ′|, each g is ≤ 2m′² times the bound of the a_i, because |s|+|s||c| ≤ m′+m′² and |c|+|s|² ≤ m′+m′². So log|J| is at most the exact sum with the terms of *Computes*, at the point (θ′, λ′) and with radii 0.
2. *A side.* Let a kind be 1 (kind 2 is the same with x̂). Let N = 11.2 if all imaginary parts are 0, otherwise 19.2; the held centre v·(1/ŝ) then errs by ≤ (N−0.1)u·v/|ŝ| (8u or 16u, and 3u). Claim: if the pole is not reported and |s′−ŝ| ≤ σ−Nu|ŝ|, then s′ ≠ 0 and v/s′ lies in the held disc. Put a = |ŝ|, a′ = a(1+5u). Not reported means σ < a′. So |s′−ŝ| < a, and |v/s′−v/ŝ| ≤ (v/a)·(σ−Nua)/(a′−σ), since a−σ+Nua ≥ a′−σ. The held radius is ≥ (v/a)·(1−9.1u)σ/(a′−σ) (modulus 5u, four operations). The difference of the two, times a/v, is ≥ u[(Na−9.1a′)/(a′−σ)+9.1] ≥ u[(Na−9.1a′)/a′+9.1] ≥ (N−0.1)u. ∎ of the claim.
 *(i)* σ ≥ α−0.5u, |s′−ŝ| ≤ α−17u+5u. So the claim applies.
 *(ii)* |s′−ŝ| ≤ (α(1−0.9·10⁻⁹)+5u)Ch+16u·Ch. As 0.8·10⁻⁹·α ≥ 46u, this is ≤ σ(1−10⁻¹⁰)−19.3u·Ch. So the claim applies, and v/s′ is even in the disc with radius e(1−0.9·10⁻¹⁰).
 *(iii)* Here Ch ≤ 1+10⁻⁸ and |s′−ŝ| ≤ σ+18.3u. So on the segment from ŝ to s′ there is a point s″ with |s″−s′| ≤ 39u to which the claim applies. Let R″ be formed with s″ (and x″ for the cosine) in place of s′; in (i) and (ii) R″ = R′, where R′ = R(θ′, λ′). *How far R′ is from R″.* |θ′−middle| ≤ 16.28α+5u ≤ 1.06·10⁻⁴. So s′, s″ and ŝ are s_m(1+ζ) with s_m = sin(middle) ≥ 2.5·10⁻⁴ and |ζ| ≤ 0.424; for ŝ even |ζ| ≤ 0.3975, by |â−middle| ≤ 15.28α+2u. Then v/s′ = (v/s_m)/(1+ζ) has |arg| ≤ 0.438, real part ≥ 0.702·v/s_m and modulus ≤ 1.737·v/s_m. The two sides move by ≤ (v/s_m)(1/s_m)·39u/0.576² ≤ far·(4T₁−3)·117.6u ≤ 480T₁u·far, as 1/s_m ≤ 1+cot θ₀. λ′ is real in [0, 1], so |R′−R″| ≤ 480T₁u·far, and also ≤ 10⁻¹⁰·|R″| (39u/(0.576·2.5·10⁻⁴)·1.737/0.702). R′ and R″ have |arg| ≤ 0.438 and real part ≥ 0.702·(a value between lo and hi at the middle).
3. *R″ and r.* |l̂| ≤ 30.1λ_r. With exact numbers R″−(c₁+(c₂−c₁)l̂) is the sum of three terms ≤ e₁, (e₁+e₂)(|l̂|+λ_r), |c₂−c₁|·λ_r(1−0.9·10⁻⁹). r_e has these with rounding ≤ 10.2u. r itself errs by ≤ 1.01u|c₁|+152u|d|λ_r (4u for d·l̂, u for the sum). So
 (a) |R″−r| ≤ r_e(1+10.2u) − 0.89·10⁻⁹·|d|λ_r + 1.01u|c₁|, and in (ii) ≤ r_e(1−0.89·10⁻¹⁰) + 1.01u|c₁|.
 Also |c₁| ≤ (|r|+30.2r_e)(1+2u). Below |r|+31.1r_e stands for it: it is used only in products with u, and there a relative 2u is covered by the last digits.
4. *Im r is small.* |Im r| ≤ 31.2r_e+2u|r|. For λ complex: v/sin â is real and lies in the disc of the side by step 2, so |Im c₁| ≤ e₁, and |Im(d·l̂)| ≤ |d|·30.1λ_r. For θ complex: |Im â| ≤ (48/π)α, so |Im ŝ| ≤ 15.3σ and |Im c| ≤ 15.4e for each side, and l̂ is real in [0, 1].
 *Consequences.* Let Y be |r−ir_c| or |r+ir_c|. at_pole is false, so r_e < Y(1+7u), and |r|+r_c ≤ |Re r|+2|Im r|+Y ≤ 67Y. If Re r > r_e, then |r| ≤ 32.3·Re r. If Re r > −L₀/2, then |r| ≤ |r+L₀|.
5. *Distance.* Let Y be |r−ir_c|, |r+ir_c|, |r+L₀|, or Re r if Re r > r_e, and G = Y(1+7u)−r_e > 0; the held difference is ≤ G(1+u). Claim: Y−|R″−r| ≥ (1−1200u)·G. By step 4 |r| ≤ 67Y in each case.
 *r_e ≤ 0.9Y.* Then G ≥ 0.1Y, and by (a) the loss is ≤ uY(7+9.2+1.01·(67+28)) ≤ 112.3uY ≤ 1200u·G.
 *r_e > 0.9Y.* Without the reserve in (a) the loss is ≤ u·r_e(7.8+10.2+1.01·(74.5+31.1)) ≤ 125u·r_e. In (ii) the reserve 0.89·10⁻¹⁰·r_e is larger. In (i), (iii) it is larger if |d|λ_r ≥ 1.6·10⁻⁵·r_e. Otherwise the case does not occur: for each side e ≤ k|c| with k = σ/(|ŝ|−σ), so r_e ≤ k|c₁|(1+2Λ)+(kΛ+λ_r)|d|(1+10⁻¹²) with Λ = |l̂|+λ_r, and |d| ≤ 4.8·10⁻⁴·r_e. (i): |ŝ| ≥ 2.5·10⁻⁴, k ≤ 0.0267, Λ ≤ 13.3, so r_e ≤ 0.74|c₁|, and Re r ≥ 0.999|c₁|. (iii): |ŝ| ≥ 2.5·10⁻⁴·0.6025, k ≤ 0.0452, Λ ≤ 1+10⁻⁹, so r_e ≤ 0.14|c₁|, and Re r ≥ 0.91|c₁|. Every Y is ≥ Re r > r_e/0.9, a contradiction. (For sides of kind 0, k = 0.)
 In the second case the loss is ≤ 0, so |R″−r| ≤ r_e.
6. *No pole.* |c₁| ≤ 9.3·10⁹: in (ii) by |ŝ| > σ ≥ 6.5·10⁻⁶, else by step 2. So by (a) |R″−r| ≤ r_e+2·10⁻⁶ (outside (ii) r_e ≤ 10⁶); |R′−R″| ≤ 5·10⁻⁶. left_half is false, so Re R′ ≥ −L₀/2−10⁻⁵ > −0.51L₀, and |R′+L₀| ≥ 0.49L₀. off_strip is false: either all pairs have |Im r|+r_e < 0.9r_c (rounded), then |Im R′| < 0.901r_c; or all have Re r > r_e, then Re R″ > 0 by step 5, and Re R′ > 0 by the cone in step 2.
7. *Rule for one logarithm.* If A₁ ≥ 1, then arccosh(A₁(1+h)+Δ) ≤ arccosh A₁+√(2h)+√(2Δ), because cosh(p+r) ≥ cosh p·cosh r and arccosh(1+x) ≤ √(2x). If A₁ ≥ 1+e, then arccosh(A₁+he) ≤ arccosh A₁+h, because the slope of arccosh at cosh p is 1/sinh p and (cosh p−1)/sinh p < 1. So a factor 1+h of a radius costs h for each degree. The held argument ½(|ξ−1|+|ξ+1|)+e errs by ≤ 8.1u, and log(a+√(a²−1)) loses ≤ 1.1√u for a² and 5u of its value. In ξ = (y−y_m)/y_h the difference, the quotient (16u), y_h and the product r·ŝ change ξ by ≤ 25u|ξ|. So with h ≤ 25u, and at most 140 degrees in all, these errors cost ≤ 140(√(50u)+√(16.2u)+1.1√u) < 2·10⁻⁵. What remains is Δ, a change of y_h·Δ in y.
 *x.* |cos θ′−x̂| ≤ σ+18.3u, middle u: Δ ≤ 20u/x_h. Cost D_x√(2Δ) ≤ √(40u·2.26·10⁷) ≤ 3.2·10⁻⁴.
 *t.* 1/(R″+L₀) differs from 1/(r+L₀) by |R″−r|/(Y·(Y−|R″−r|)), Y = |r+L₀| ≥ L₀/2. By step 5 and |c₁| ≤ Y+31.1r_e the difference of the t is ≤ t_e(1+1250u)+21u. The held t errs by ≤ 45u, t_m by u. So Δ ≤ 67u/t_h, cost ≤ √(134u·5.63·10⁷) ≤ 9.2·10⁻⁴; the factor 1250u costs ≤ 60·1250u. In (iii) R′−R″ changes t by ≤ L₀·480T₁u·far/(0.7·0.699·(R_n+L₀)²) ≤ 982T₁uμ, cost ≤ √(1964u·5.63·10⁶) ≤ 1.2·10⁻³.
 *ρ, z.* |R′s′−rŝ| ≤ |R″−r||ŝ|+|r||s′−ŝ|+|R″−r||s′−ŝ|+|R′−R″||s′|. With (a) and |c₁| ≤ |r|+31.1r_e this is ≤ ρ_e(1+60u)+1.1u|rŝ|, and in (iii) 18.3u(|r|+r_e)+481T₁u·far more, where |r|+r_e ≤ 2.1·far. |rŝ| ≤ |ξ|ρ_h+ρ_m(1+10⁻¹⁵). So Δ ≤ 555T₁u·far/h. Cost for both ≤ 2√(1110u·5.46·10⁶) ≤ 1.7·10⁻³.
8. *Phase.* The segment from r to R″ avoids ±i[r_c, ∞) (step 6), Φ′ = βR/((R−ir_c)(R+ir_c)). So W|Im Φ(R″)−Im Φ(r)| ≤ Wβ·|R″−r|(|r|+|R″−r|)/((Y₁−|R″−r|)(Y₂−|R″−r|)). By step 5 each denominator is ≥ (1−1200u)G. If r_e > 0.9Y for one of them, |R″−r| ≤ r_e, and the held second part covers this up to a factor 1+2700u. Otherwise |R″−r| ≤ r_e(1+42u)+1.01u|r|, and the last term adds ≤ Wβ·1.01u·67·67.9/0.1² ≤ 4.6·10⁵u·Wβ ≤ 2.9·10⁻⁴. The held first part: 1±ir/r_c = ±i(r∓ir_c)/r_c errs relatively by ≤ 6u·|r|/Y+u ≤ 403u, its angle by ≤ 403u+50u. The angle does not jump: where Re(1±ir/r_c) ≤ 0, |r| ≥ r_c and Re r > r_e, so |r| ≤ 32.3·Re r, and the imaginary part is ≥ 1/65 of the modulus. Cost ≤ Wβ·470u < 10⁻⁶. In (iii) |Φ′| ≤ β/(0.905(|R|+r_c²/|R|)) ≤ 2βν/far between R″ and R′, cost ≤ 960T₁uWβν < 10⁻⁶. The factor 1+2700u costs < 10⁻⁸, because no summand exceeds 3100: M ≤ 2300, all are ≥ 0 except the logarithm of the size, and that is ≥ −745.
9. *Size.* In (i), (ii) |s′| ≤ |ŝ|+σ and |hi−lo| ≤ |d|+e₁+e₂ up to 10u. In (iii) add 18.3u to σ ≥ 6.76·10⁻¹¹: a factor 1+4.2·10⁻⁵ with the rounding. And the sides move by ≤ 39u·v/|s′s″|, against e ≥ vσ(1−10u)/|ŝ|²: a factor 1+(39u/σ)(1.3975/0.576)² ≤ 1+3.8·10⁻⁴. *The factor t.* The first break in t is ≥ 10⁻³, so an upper side of kind 0 is ≥ 10⁻²; one of kind 1 or 2 has |c₂| ≥ 1.25/2.8, up to one rounding. As c₂ = r+d(1−l̂) and |1−l̂| ≤ 30.1λ_r, |r|+r_e ≥ 10⁻²/30.2. If |r| ≥ 2L₀, the held |t| is ≥ 0.66. Otherwise |t|+t_e ≥ (|r|+r_e)/(9L₀) ≥ 3·10⁻⁷. So the errors 66u and 45u of step 7 are a factor 1+10⁻⁷. In (iii) t(R′) and t(R″) differ by a relative |R′−R″|·L₀/(|R″||R′+L₀|) ≤ 10⁻¹⁰. The held size has a relative error < 30u. It is 0 (then M = +∞) or ≥ 10⁻⁵⁰, so its logarithm errs by < 10⁻¹².
10. *Sum.* 2·10⁻⁵+3.2·10⁻⁴+9.2·10⁻⁴+1.2·10⁻³+1.7·10⁻³+3·10⁻⁴+4.3·10⁻⁴ < 0.005 ≤ 0.06.
11. *Not finite.* All comparisons are negated, so "not a number" sets a flag; `clamp` at :165 and :216 hands it on (L6); a sum that is not finite gives +∞ at :225. The maximum of numbers that are finite or +∞ is one of these. ∎ (given L1, L5, L6, N11)

**In Lean, one step:** the whole bound in exact arithmetic (`ProjectedMajorantExact.lean`; its helpers `recip_disc`, `product_disc`, `bernstein_disc` are in `ProjectedPiecesMajorant.lean`). `defect.projected.log_majorant` is lines 174-225 without rounding and without the 10⁻⁶ of :224, for one piece and any number of pairs of discs; the result is a real number or +∞. `log_majorant.contract`: if it is a number M, then for complex θ, λ in one pair of discs no denominator of J vanishes, Re R > −½L₀, |Im R| < 0.9r_c or Re R > 0, and |J(θ, λ)| ≤ e^M for all coefficients with Σ|C_ab| ≤ 1 for each component, all degrees ≤ q and |w| ≤ W. J is written out as at the top of this section. So steps 1 to 9 of *Why* are proved with all rounding errors 0: the discs of sine and cosine, of the sides, of R, t, ρ and z, the bound of the Legendre polynomials off [−1,1], the phase with its cuts, and the size. `legendreC_real`: for real arguments these polynomials are those of `legendre`. *Assumed:* side values, β, W and the radii α are ≥ 0; the half widths, L₀ and r_c are > 0. No example meets the hypotheses. *By hand:* that the held numbers lose at most 0.06 against this, that is the rounding parts of steps 2 to 10, with the smaller discs (i), (ii), (iii) of *Concludes* and the limits (L), and step 11.

**Read a second time** (30 December 2026). The proof by hand was done again step by step against the source, and its constants were calculated again with exact fractions or many digits: all hold, no error.

**Used by.** `piece_rules` (:249, :252).

**Open.** Nothing.

## `piece_rules` (lines 228-271)

**Assumes.**
- As in `log_majorant`: the pieces, (L), the constants, the functions of the card. At least one piece. *Caller: :526-528.*
- `phase_cap` = W. The conclusion speaks only of labels with |w| ≤ W. *Caller: :519 gives W = min(J(K)+2·l_proj, w_cap). A label with n ≤ J(K), |l| ≤ l_proj and |w| ≤ w_cap has |w| = |n−2l| ≤ W. All other labels must not matter: with |w| > w_cap the fit is 0 (:628, :632), with n > J(K) the weight on K is 0 (:858, :873). The section of `projected_defect` must say so.*
- `log_target` may be any numbers. It is a wish that only chooses among valid rules. +∞ can only lead to small counts with a large or infinite E; −∞ and "not a number" lead to a stop.
- The options are 24 arcs and 8 intervals. *The only call uses the default values.*

**Concludes.** Three outputs, one entry for each piece: whole numbers N_u, N_v and a double E ≥ 0. No argument is changed.
1. N_u and N_v are multiples of 8 between 8 and 200. If this is impossible for one piece, the call stops (:268). E is never "not a number". It is finite if `log_target` ≤ 700; the caller's values are below 26 by (L) and :523. An infinite E claims nothing and goes on into the error number.
2. For a fixed component, two degrees ≤ q and a label with |w| ≤ W, let I be the exact integral over the piece (θ₀ ≤ θ ≤ θ₁, R from lo to hi, negative where hi < lo) of the integrand of the moment. Let Q be the value of the exact product rule with N_u Gauss nodes in λ′ and N_v in v, for the exact integrand. Then

   |I − Q| ≤ cf·S·E + (0.21·κ + 17u·T₁·far/ℓ)·B.

The second summand is not part of E. It belongs to angles that the held discs miss by at most 19.2u, and to pieces with half ≤ 10⁻⁹, see *Why*, steps 6 and 7. (The proof needs only 0.14 and 8.1 in place of 0.21 and 17.) *Paid by the caller* at :569-570, together with the rounding in `piece_moments`: there stand κ + (4·TOL+64u·T₁)·far/ℓ in units of B.

**Computes.** For each of the two variables: let the variable run over the ellipse with foci ±1 and half axes ½(r+1/r), ½(r−1/r), and the other variable over [−1, 1]. If |J| ≤ e^M there, a Gauss rule with N nodes errs by at most (64/15)·e^M·r^(−2(N−1))/(r²−1).
- Cover of the upper half ellipse: 24 discs around the points with parameter (k+½)π/24, radius ½(r+1/r)·π/48. Cover of [−1, 1]: 8 intervals of half length 1/8. Both radii times UP. This gives 192 pairs.
- r runs through the twelve numbers 1.3 to 48 (:28). M comes from `log_majorant`. If θ is complex, M = +∞ when the region could contain a zero of a sine or cosine in a denominator (:255-259).
- For each r the count is the smallest multiple of 8 from 8 on that reaches `log_target`. The smallest count over all r is kept, with the exponent M + log(2·(64/15)/(r²−1)) − 2(N−1)·log r of the same r.
- E = (UP·exp of the exponent for λ′ + the same for v)·half. The factor 2 is the length of the other interval.

**Why.** r is the parameter of an ellipse, H = ½(r+1/r) its longer half axis, 1.034 ≤ H ≤ 24.02. By `log_majorant`, *The integrand*, I−Q is at most cf·S·half times the error of the rule for J on [−1,1]² (one S pays Σ|C_ab|).
1. *One variable.* Let f be analytic on the closed ellipse and |f| ≤ B₀ on it. Then f = Σ a_jT_j with |a_j| ≤ 2B₀r^(−j). A Gauss rule with N nodes is exact up to the degree 2N−1, and both rule and integral give 0 for odd j. For even j the integral of T_j is −2/(j²−1), the rule gives at most 2. For N ≥ 8 the error is ≤ Σ_(j=2N, 2N+2, …) 2B₀r^(−j)(2+2/255) = B₀·4.0157·r^(−2(N−1))/(r²−1). The program has 64/15 = 1.0625·4.0157 and 1.0625 = e^0.0606. So its number is an upper bound for B₀ = e^(M+0.06), with a factor e^0.0006 left. The exponent has numbers ≤ 4000 and < 10 roundings, which is < 10⁻¹¹; exp, two products and the sum are paid by UP. All this belongs to the factor left.
2. *Two variables.* With e₁(v) the error of the rule in λ′ for fixed v, and e₂(λ′) the error in v, I−Q for J is ∫e₁(v)dv + Σ(weights in λ′)·e₂(node). The length and the sum of the weights are 2. This is the factor 2 in the exponent. So it is enough: |e₁(v)| ≤ the first number for all v in [−1, 1], |e₂| ≤ the second, both without the factor 2; the exceptions are counted in steps 6 and 7.
3. *Counts, conclusion 1.* M is finite or +∞. If `log_target` and M are finite, `need` lies in [4, 10⁸], and the count is a multiple of 8, from 8 on. M = +∞ gives 10⁸ or, with `log_target` = +∞, "not a number"; `clamp` hands that on (L6), the comparison at :264 is then false, and nothing changes. `log_target` = +∞ with a finite M gives the count 8, −∞ gives 10⁸, and "not a number" changes nothing. The start is 10⁹. So a final count ≤ 200 comes from a finite M, and the exponent kept is that of the same r; otherwise :268 stops. An exponent that is too large gives exp = +∞, and E = +∞: a sum of two numbers ≥ 0 times half > 0 is never "not a number". By `need` the exponent is ≤ `log_target`+10⁻⁹ (a larger count only lowers it), so for `log_target` ≤ 700 E is finite. *Size of M:* if E is finite, the exponent is ≤ 709.8, so M ≤ 709.8+2·199·log 48+log(2303·15/128) ≤ 2257. This is what `log_majorant` needs.
4. *The discs cover.* The point of the ellipse with parameter φ moves with speed ≤ H. Each φ in [0, π] is within π/48 of one (k+½)π/24. So each point of the upper half has a distance ≤ H·π/48 from an exact centre. The held centre ζ_k errs by ≤ 42uH (parameter 11u, times i 10u, exponential 16u, then products, quotient and sum). The lower half needs nothing: J at the conjugate arguments is the conjugate of J with the coefficients C̄ and −w in place of w, and the bound holds for these, too.
 *λ complex:* l̂ = (1+ζ_k)/2 errs by ≤ 700uλ_r, λ_r ≥ H·π/96·(1+10⁻⁹−8u). So |λ′−l̂| ≤ λ_r(1−0.9·10⁻⁹). *λ real:* the centres (2k+1)/16 are exact, λ_r = UP/16.
 *θ real:* |v−centre| ≤ 1/8. The middle errs by ≤ u, half·centre by ≤ 4.01u·half·7/8 ≤ 2.8u (half u, product 3u), the sum by ≤ u: 4.8u in all, and 2.01u if half ≤ 10⁻⁴. α ≥ (half/8)(1+10⁻⁹−3u). *θ complex:* â errs by ≤ 2.01u+750uα (middle u, sum u+16uα, 42uH·half ≤ 642uα, product and half 62uα), and α ≥ half·H·(π/48)(1+10⁻⁹−8u).
 So for α ≥ 6.5·10⁻⁶ every θ′ needed satisfies (ii) of `log_majorant`: |θ′−â| ≤ α(1−0.99·10⁻⁹)+4.8u+750uα ≤ α(1−0.9·10⁻⁹)+5u. For θ complex, half > 10⁻⁹ and α < 6.5·10⁻⁶ it satisfies (iii): ≤ α+2.1u, since 750uα < 0.006u; the factor UP is not needed.
5. *J is analytic.* Let M be finite and the discs cover, for all values needed of the other variable. *Sines and cosines in a denominator:* by :255-259 the region has Re θ in (0, 3) or in (−1.5, π/2). (The error of the held limits is ≤ 3u+20u·half·H. The factor UP pays it if half·H ≥ 5·10⁻⁷. Otherwise T₁ ≤ 10³ keeps the region 2·10⁻⁴ away from 0; the limits 3, −1.5 and (π/2)(1−10⁻¹²) have room.) There sin θ, cos θ are not 0. The tests also give half·H < 1.54. *R:* it is analytic in the region. On its boundary Re R > −0.51L₀, and everywhere |Im R| < 0.901r_c or everywhere Re R > 0 (`log_majorant`). Re R and Im R are harmonic, so by the maximum principle the same holds inside. (If λ is the variable, R is affine, and the inside is the convex hull.) So 1/(R+L₀) and Φ are analytic, and |J| ≤ e^(M+0.06) on the boundary is what step 1 uses.
 So step 1 gives both numbers for α ≥ 6.5·10⁻⁶, and the second one for half > 10⁻⁹.
6. *θ real, α < 6.5·10⁻⁶ (variable λ).* Then (i) holds only for |θ−â| ≤ α−17u, and each of the 8 intervals reaches half/8+2.01u from â. So at each of its 16 ends angles of length ≤ 19.1u are not covered; 19.2u is used. Together they are ≤ 307.2u, a part ≤ 307.2u/(4·10⁻¹³(1−2u)) ≤ 0.0853 of the piece (test :547). For such a θ take the nearest covered θ″, |θ−θ″| ≤ 19.2u. |e₁(θ)| ≤ |e₁(θ″)|+4·sup|J(θ,λ)−J(θ″,λ)| over real λ in [0, 1], because length and weights are 2 each. The first is the number of step 1.
 *Size.* As in `piece_moments`, steps 4 and 6: the polynomials are ≤ 1.0067, so |J| ≤ 1.2174·t_max·½(hi−lo), and hi−lo ≤ ℓ(1+5·10⁻⁴). The exceptional part is ≤ cf·S·half·(2·0.0853·4)·1.2174·½ℓ·1.0005·t_max·(relative change) = 0.1039·(relative change)·B, since B = 4·cf·S·half·t_max·ℓ.
 *Relative change by 19.2u in θ.* R moves by ≤ 19.2u·4(T₁−1)far ≤ 76.8T₁u·far, R sin θ and R cos θ by ≤ 19.2u·(4(T₁−1)+1)far ≤ 76.8T₁u·far. With |P_d′| ≤ 1.0067·d(d+1)/2:

 | factor | change | part of κ | quotient times 0.1039 |
 |---|---|---|---|
 | polynomials in x | 19.4u·D_x²/x_h | 16u·D_x²/x_h | 0.127 |
 | polynomials in t, and t | (38.7+19.2)T₁μ·D_t(D_t+1)u/t_h | 64 | 0.095 |
 | the two P_k | 77.4T₁·q(q+1)u·far/h | 66 | 0.122 |
 | phase, by R/(R²+r_c²) ≤ ν/far | 76.9T₁ν·Wβu | 64 | 0.125 |
 | sin θ and g (derivative ≤ 3) | 58u | 1888u | 0.004 |

 (t: relative to t_max ≥ 2t_h, and D_t(D_t+1) ≥ 2. The last part of κ is ≥ 4u(64+8+400) = 1888u.) So the sum is ≤ 0.13κB. The width hi−lo changes by ≤ 76.8T₁u·far; this adds ≤ 0.6825·1.2174·76.8/8·T₁u(far/ℓ)B ≤ 8.0u·T₁(far/ℓ)B.
7. *half ≤ 10⁻⁹ (variable θ).* No held number is used. Take the ellipse r = 10, H = 5.05. θ is within 5.06·10⁻⁹ of the middle of the piece, λ real in [0, 1]. T₁ ≤ 10³ keeps the sines and cosines in denominators ≥ 2.4·10⁻⁴. A side changes by ≤ 2.03·10⁻⁸·T₁far, so t by ≤ 2.031·10⁻⁸·T₁μ, R sin θ and R cos θ by ≤ 2.54·10⁻⁸·T₁far, and R stays near the real axis: Re R ≥ 0, no pole. By step 7 of `log_majorant` and the limits there the polynomials grow at most by the exponents √(2·5.06·10⁻⁹·2.26·10⁷) = 0.479 (x), √(2·2.031·10⁻⁸·5.63·10⁶) = 0.479 (t), 2√(2·2.54·10⁻⁸·5.46·10⁶) = 1.054 (ρ and z), and 4·0.005 because the real arguments leave [−1, 1] by n²δ ≤ 1.2·10⁻⁵. The phase adds 2.03·10⁻⁸·1.01·5.63·10⁶ = 0.116. Together ≤ e^2.148 ≤ 8.57. t grows by a factor ≤ 1.029 (T₁μ/t_h ≤ 2.82·10⁶, t_max ≥ 2t_h). So |J| ≤ 8.57·1.187·1.029·½t_max(1.0005ℓ+4.2·10⁻⁸T₁far) ≤ 5.24·t_max(ℓ+4.2·10⁻⁸T₁far). With N ≥ 8 step 1 gives |e₂| ≤ 4.0157·10⁻¹⁴/99·|J|, and cf·S·half·2|e₂| ≤ 9.6u·B(1+4.2·10⁻⁸T₁far/ℓ) ≤ 0.0051κB + 10⁻⁶u·T₁(far/ℓ)B, because κ ≥ 1888u.
8. *Sum.* Steps 6 and 7 add ≤ 0.14κB + 8.1u·T₁(far/ℓ)B; the conclusion allows 0.21κB + 17u·T₁(far/ℓ)B. ∎ (given `log_majorant`, L1, L5, L6)

**In Lean** (`ProjectedRulesContract.lean`; the counts and one Gauss rule in `ProjectedPiecesRules.lean`). `defect.projected.piece_rules` is lines 239-271 for one piece; the numbers of `log_majorant` for the 12 values of ρ and the two variables are arguments of it. `piece_rules.contract`: conclusion 1, except that E is finite if `log_target` ≤ 700; and conclusion 2 in this form: if E is finite, the product Gauss rule with these counts errs for J on [−1,1]², times half, by at most E + half·(4δ₀μ+2δ₂) + 10⁻²⁹⁰. Here μ bounds the length of the angles v that the discs miss, δ₀ the change of J from there to an angle that they cover, and δ₂ the error of the rule in v for a piece with half ≤ 10⁻⁹. All roundings of the loop :256-271 are in it: steps 1, 2 and 3 of *Why*, and the splitting of step 6. `discs_cover` is the exact part of step 4 (24 discs of radius H·π/48 cover the upper half of the ellipse). *Assumed, as hypotheses:* J is continuous on the square, and for each ρ with a finite M ≤ 2300 it is holomorphic on the closed ellipse with |J| ≤ exp(M+0.06) there (`log_majorant`, and steps 4 and 5); a finite M is ≥ −1000; the rules have the properties listed in step 1 (`IsRule`); the accuracy of log and exp (`Accurate`). *By hand:* the rounded centres and radii of the discs in step 4, step 5, and the values of δ₀μ and δ₂ in steps 6 and 7, which give 0.21κ and 17u·T₁·far/ℓ. No example meets all hypotheses.

**Read a second time** (30 December 2026). The proof by hand was done again step by step against the source, and its constants were calculated again with exact fractions or many digits: all hold, no error.

**Used by.** `projected_defect` (:528). The counts go to `rounding_per_bound` and `piece_moments`, E to the error number at :570.

**Open.** Nothing.

## `centre_harmonics` (lines 276-349)

The function gives the Fourier coefficients of F₀ at the Gauss points of one polar cell. It contains the inner functions `as_columns` (:316-317) and `upper` (:340-343).

**Assumes.**
- The grid `g` stands at the polar cell and the numbers of nodes for which the plan `pc` was made. *Caller: :483; for the second call :591.*
- The plan is right: its programs give the parts of F₀ from the stored fields, its first integrand gives the three components F_1, F_2, F_3 of F₀ and the density F_1² + (1−x²)(F_2²+F_3²), the degrees belong to this density (which is ≥ 0, as `weights` of the grid demands), and each torus size is at least 2M+1, where M bounds the Fourier numbers of F₀ in that direction. *Caller: contract of `plan_centre_cell`, `orbit/torus.py:183-234`, sizes at `orbit/torus.py:229-230`; called at :480 with κ = 0, so only the entry for the empty power exists.*
- `evaluate_batch`, `torus_samples`, `torus_matrix`, `node_ball` and `weights` of the grid return balls that enclose the slots, the values of F₀'s parts at the torus points, the numbers e^(−2πi(js₁/N₁+ls₂/N₂)), the node values, and the upper weights of the Gauss rule. *Contracts in `orbit/defect_program.py:358-406`, `orbit/torus.py:96-116, 51-68`, `orbit/cell_grid.py:208-249, 280-300`.* The second value of `weights`, an error, is thrown away at :282. It is exactly 0, since the option `signed` is not set (`orbit/tables.py:271-275, 300, 311-315`).
- Each label in `rows` satisfies 2|j| < N₁ and 2|l| < N₂, and `rows` is not empty. *Caller: :595-596; the label (0, 0) is always there.* An empty list would stop the call.
- The rows of the two operands of `ball_product` have the same length. *By reading: both have `n_samples` entries (:306, :317, :333).*
- No bit of the fault word was set during the call. *Test, later: :608 calls `add_sums`, which reads the word (`orbit/torus.py:145`), once after each second call. All work runs on one stream, so no report is lost.*
- PyTorch divides an array by a number of Python with at most two roundings if the array is real, as in `legendre`, and with a relative error of at most 3.9u in each part if it is complex. Its modulus of a complex array errs by at most 1 %. *Specification: L5 (two roundings, also in each part of a complex array) and L1 (modulus 5u); source of PyTorch 2.9.1.* In `evaluate_batch` (:285) several numbers can be written at one repeated place of an array (only for the pressure, see `orbit/defect_program.md`); this disturbs no *other* place, and the repeated place is cut off afterwards. *Specification: N16; source of PyTorch 2.9.1.*

**Concludes.** *First call, before the tables are filled* (`g.dry`): the result is empty. The call only registers the tables that the grid must compute. *Second call:* five outputs. Let F_(k,b)(p) be the exact coefficient of label b of the component k at the exact Gauss node p, without the factor e^(iwΦ).
1. `mids`, `rads`, arrays (component, node, label): where both are finite, |F_(k,b)(p) − mids| ≤ (1+6u)·rads + 2⁻¹⁰⁷⁰. A component without any term keeps the value 0 and radius 0, and it is exactly 0.
2. The weights: three rows w, w·(1−x²), w·(1−x²), one for each component. Each number is at least the exact upper weight, times 1−x² in the last two rows. The numbers of the first row are ≥ 0: *test* :346-347, which "not a number" fails; then there is no result. An infinite weight passes and makes the sums infinite.
3. `sums`: for each chunk of nodes the partial sums on the card, which enclose the sum of weight times density over the nodes and torus points of the chunk, with the divisor `n_samples`. They are used only for a recorded number (`mesh_norm`, :889).
4. The number 0.0 for the error of the torus sum. This is right, because the torus resolves all Fourier numbers of F₀.

Also changed: the tables and stored node values of the grid, and possibly bits of the fault word. The option `memory` only decides how many nodes are treated at once; it changes the partial sums, not the claims. If a number of `mids` or `rads` is not finite, nothing is claimed for it, and the final test `defect/projected_stage.py:115` refuses the result.

**Computes.** With n_s = N₁N₂ torus points s: F_(k,b)(p) = (1/n_s)·Σ_s F_k(p, s)·e^(−2πi(js₁/N₁+ls₂/N₂)).
- The samples F_k(p, s) are balls; the sum is a matrix product of balls with 64 bits, for the real and the imaginary part apart: middle h, low word l, radius r for each part.
- mids = h/n_s; rads = ((|l|+r) of the real part + the same of the imaginary part)/n_s + 4u·|mids|.
- Upper end of a ball X = (h, l, r): RN(RN(RN(h+|l|)+r)·(1+8u)).

**Why.** *The formula:* two Fourier numbers of F₀ that agree modulo N₁ and N₂ are equal, by the size 2M+1; so the discrete sum gives the coefficient. *Item 1:* n_s·F differs from h by at most the sum of |l|+r over the two parts. The held radius loses at most 5.1u of itself: two sums, two roundings of the division, one more sum. The division moves mids by at most 3.9u·|mids|, which 4u·|mids| pays. *Item 2:* for h ≥ 0 three roundings lose at most 3u, and 8u are added. For h < 0 we have RN(h+|l|) ≥ h, so h+r ≥ X is enough for the enclosed number X > 0. For 1−x², a ball made by `arb_to_ball`, this follows from r ≥ (1+4u)·|X−h−l| (its conclusion 1, page `orbit/tables.md`), because |X−h−l| ≥ X+(1−u)|h|. *The weight with h < 0:* it is the product of two such balls (h₁, l₁, r₁), (h₂, l₂, r₂), made by `ball_mul`. Let r be finite, m_i = h_i+l_i, D_i the distance of m_i from the exact number, and Σ = |m₁|D₂+|m₂|D₁+D₁D₂. Then X ≤ m₁m₂+Σ. By `product_radius` and `mid_bound` (page `arith/kernels/balls.md`), with r_i ≥ (1+4u)D_i, the radius is r ≥ (1+4u)Σ + 8u²|h₁h₂| + 2⁻¹⁰⁰⁰. The last two terms pay |h+l−m₁m₂| (`ball_mul_RR`, Why 3). So h+r ≥ X + 4uΣ − |l|, up to numbers far below u²Σ. Since X > 0 and h < 0, Σ > |m₁m₂| up to such numbers, and |l| ≤ u|h|. So 4uΣ pays |l|, and h+r ≥ X. (A low word of a factor can exceed u|h_i| by η/2 at most, and only if |h_i| < 2⁻⁹⁶⁹. The exact weights are far larger than that, so D_i is large and pays this, too.) *Item 4:* see the formula. ∎ (given the contracts named above)

**In Lean** (`ProjectedCentreContract.lean`; its parts are in `ProjectedBoundCentre.lean` and `ProjectedBoundCentreExact.lean`). `defect.projected.centre_harmonics` is lines 331-347 for all components, nodes and labels: the products of balls, `mids`, `rads`, the three rows of weights and the test :346-347. `centre_harmonics.contract`: conclusion 1 (the exact coefficient of the label, 0 if the label is no mode or the component has no term) and conclusion 2, with the case of a negative high word proved. The formula for the coefficients (*Why*, *The formula*) is `discrete_coefficient`. *Assumed, as hypotheses:* the balls of the samples and of the torus matrix enclose, and the integer product fits; a component is a trigonometric polynomial with 2|m_i|+1 ≤ N_i, and the labels have 2|k_i| < N_i (`plan_centre_cell`); the balls of the weights are as `arb_to_ball` makes them, and the exact weights are ≥ 10⁻¹⁰⁰. *Left out:* items 3 and 4, `evaluate_batch`, the chunks and the first call. No example meets all hypotheses together.

**Used by.** `projected_defect` (:483 first call, :599 second call; read at :602-644).

**Open.** Nothing.

## `polar_geometry` (lines 356-369)

**Assumes.**
- P has nine columns, and the first three hold valid numbers i, j, K. *Caller: `cell_pieces` (:475), filtered at :513.*
- `rules` has an entry (D_t, D_x) for each pair (i, j) that occurs. *Caller: :513 keeps only such pairs; a missing one stops the call.*
- Breaks increase and boxes are finite with ρ₀ < ρ₁, z₀ < z₁. *`orbit/cell_grid.py:89-100`; test `defect/projected_stage.py:34-35`.*

**Concludes.** Four outputs. i, j, K are the first three columns as whole numbers, exactly. `geo` has one row for each piece and ten columns in this order:

t_m, t_h, x_m, x_h, ρ_m, ρ_h, z_m, z_h, D_t, D_x.

The middles and half lengths are those of the polar cell (i, j) and of the cell K, rounded as in `centre_half`; the degrees are exact. This order is the one that :208-209, :379-380, :517, :520 and :710-713 read. No argument is changed.

If P has no row, `geo` gets nine columns instead of ten, and `rounding_per_bound` then stops with an index error. So a unit without pieces gives no result, although :541-542 provide for this case. No wrong number can come from it. The check `checks/data_conditions.py:719` asks for at least one piece in every unit anyway.

**Computes.** Reads the ends of the intervals from the lists and applies `centre_half` to each.

**Why.** Numbers i, j, K below 2⁵³ are exact as doubles. The rest is `centre_half`. ∎

**Used by.** `projected_defect` (:514).

**Open.** Nothing.

## `rounding_per_bound` (lines 376-405)

It gives, for each piece, a number κ. The rounding errors of `piece_moments`, a different function, shall be at most κ times B.

**Assumes.**
- `P`, `geo` and i as given by `cell_pieces` and `polar_geometry`. *Caller: :514-516.*
- `Rb`[i] is the held inner radius of ring i, finite. *Caller: :470; i is never the last break.*
- q ≤ 10. *Test :394.*
- `wK` = W ≥ 0, and `Nu`, `Nv` are the counts of `piece_rules`. *Caller: :519, :526-533.*
- L₀, r_c ≥ 10 and box numbers ≤ 6·10⁴. *(L).*
- tan, hypot and log1p on the card have a relative error of at most 8u. *Specification: section 3 of `Assumptions.md` and N11; source of PyTorch 2.9.1.* An error of 1 % would do, since at most 0.85·κ is needed.

- The size of the data. Each with its supplier:
  - 0 ≤ ρ₀, z₀ (*test `defect/projected_stage.py:34`*) and half sides of K ≥ 10⁻¹² (*(L) gives 0.625*);
  - ρ_m, ρ_h, z_m, z_h and the half widths t_h, x_h of the polar cell are those of `centre_half`, within u (:366), and 10⁻³⁰ ≤ t_h, x_h ≤ 10. *The breaks are different doubles from [0,1], and (L) keeps the ones that are not 0 at 10⁻¹² or more.*
  - θ₀ = 0 or θ₀ ≥ 10⁻⁵⁰; θ₁ ≥ θ₀+10⁻¹³; θ₁ ≤ RN(π/2). *(L): :547 and :558.*
  - 0 ≤ `Rb`[i] ≤ 10³⁰. *It is L₀t/(1−t) for a break t < 1.*
  - L₀ ≤ 10¹⁰, r_c ≤ 10¹⁰ and 0 < β ≤ 10¹⁰. *Data check `defect/ranges.py:74-76`: L₀ ≤ 100, r_c ≤ 200, 0 < β_c ≤ 40.*
  - 1 ≤ D_t, D_x ≤ 1000 and q ≥ 1. *Tests :508, :424 and `defect/projected_stage.py:39`.*
  - N_u, N_v ≤ 10⁶ (*test :267: at most 200*) and W ≤ 10¹². *Memory: the array `m` on the card (:491) has at least 27 complex numbers for each n from 0 to the largest J, so J < 2³¹; and W ≤ J+24 (:519, with `l_proj` ≤ 12 by `defect/projected_stage.py:19, 74`).*
- A division of an array by a number has at most two roundings. *Specification: L5.*

**Concludes.** Three outputs, one number for each piece; no argument is changed.
1. `tilt` = T₁, `r_far` = far, `kappa` = κ, each up to a relative error of 10⁻¹¹. Exception: if θ₀ = 0 and a side has kind 1, T₁ is infinite; the held `tilt` and κ are then above 10²⁸⁰ or infinite, and the tests (L) fail. With R_n = (1−10⁻⁹)·max(R_i, |(ρ₀, z₀)|), μ = far·L₀/(R_n+L₀)², ν = min(far/R_n, far/(2r_c)) and h the smaller of ρ_h, z_h, κ is the sum of the five numbers in the table.
2. For q > 10 the call stops.

It does **not** conclude that κ is large enough. This is concluded in `piece_moments`, which needs at most 0.64·κ, and in `piece_rules`, at most 0.21·κ; together 0.85·κ. The table says what each part is made for.

The last column is relative to the sum of the moduli of the terms, which is at most 0.61·B. It is counted with 5u for sine and cosine, as in `piece_moments`.

| part of κ | must cover | needed in `piece_moments` (its table) |
|---|---|---|
| 64u·T₁·D_t(D_t+1)(μ+0.1)/t_h | position of t in the polynomials of degree D_t, and the factor t | (18.2·T₁μ+3)u·D_t(D_t+1)/t_h |
| 16u·D_x²/x_h | position of cos θ in the polynomials of degree D_x | 13.7u·D_x²/x_h |
| 66u·T₁·q(q+1)·far/h | position of ρ and z in the Legendre polynomials on K | 25.8u·T₁·q(q+1)·far/h |
| 64u·T₁·Wβ(ν+1+log(1+far/r_c)) | the phase wΦ | (24.1·T₁ν+16.3·log(1+far/r_c))·Wβu |
| 4u·(N_uN_v+4(D_t²+D_x²)+400) | sums over the nodes and over the coefficients, recurrences, the other factors | (N_uN_v+5.7(D_t²+D_x²)+1132)u |

**Computes.** The formulas above, each operation rounded once or a few times.

*Consequences of the test κ ≤ 4·10⁻⁸* (:411), used in `log_majorant` and `piece_rules`: each part alone is below this limit. So T₁D_t(D_t+1)(μ+0.1)/t_h ≤ 5.63·10⁶, D_x²/x_h ≤ 2.26·10⁷, T₁q(q+1)far/h ≤ 5.46·10⁶, T₁Wβ(ν+1+log(1+far/r_c)) ≤ 5.63·10⁶.

**Why.** For item 1: ρ_m−ρ_h and z_m−z_h are ρ₀ and z₀ up to 3u·far < 3·10⁻¹¹. They enter only next to L₀ ≥ 10, or in ν where R_n ≥ 2r_c ≥ 20. All other steps are products, quotients and sums of positive numbers, with less than 100u in all. ∎

*The constants 64, 16, 66, 64, 4* were counted by hand for the steps of other functions, and no line of the program tests them. That they are large enough is proved by hand: *Why* of `piece_moments` (steps 4 to 7) and of `piece_rules` (steps 6 to 8), given the library bounds named there. The smallest reserve is that of D_x²/x_h: 13.7 of 16 in `piece_moments`. A change of the steps of these functions asks for a new count.

**In Lean** (`Audit/defect/projected.lean`). `rounding_per_bound.contract`, for one piece: conclusions 1 and 2. With θ₀ = 0 beside a side of kind 1, `tilt` and `kappa` are at least 10²⁸⁰ or +∞. `rounding_per_bound.exists_result`: for q ≤ 10 there is a result. An example meets the assumptions. For a very small β the phase term has no relative error bound. Lean uses that it lies between 0 and its value at β = 10⁻⁴⁵, and that these two change κ by less than one part in 10²⁰. *Assumed:* the items above (structure `RpbBase` and 0 < β ≤ 10¹⁰), with 8u and 2η for tan, hypot, the square and log1p of the card, and the two forms of a division by a number. *Left out:* the loop over the pieces. Like the page, it does not say that κ is large enough.

**Used by.** `projected_defect` (:538). κ and `tilt` are tested at :541-546, and all three enter the error number at :569.

**Open.** Nothing.

## `require_allowance_conditions` (lines 408-416)

**Assumes.**
- The argument names five numbers: the largest κ and the largest T₁ (`tilt`) of all pieces of this part, the largest degree D of a fit, the largest number P of pieces on one cell K, and the degree q. *Caller: `projected_defect` at :546, the only one. It forms them at :540-545.* κ and T₁ come from `rounding_per_bound`. Nothing is assumed about their size, and they may be infinite or "not a number".

**Concludes.** It returns nothing and changes nothing. If it returns, then κ ≤ 4·10⁻⁸(1+u), T₁ ≤ 1000, D ≤ 1000, P ≤ 2300 and q ≤ 10. The factor 1+u is there because the limit is the double next to 4·10⁻⁸. A value "not a number" or +∞ fails. If a test fails there is no result: nobody in `defect/` catches this, so the part stops and with it the run.
There are seven tests. Two of them (κ ≤ 5·10⁻³ and P ≤ 4500) are weaker than the test that follows and have no effect.
The function says nothing about what κ is good for. That κ bounds the rounding is the conclusion of `piece_moments`.

**Computes.** Seven comparisons of a double or a whole number with a constant. Nothing is rounded except the constants.

**Why.** Each comparison is exact, and each is false for "not a number". ∎

**Used by.** `projected_defect` (:546). The five numbers are also stored and compared again, as exact fractions, by the clause `projected_conditions` (`checks/data_conditions.py:706-732`, limits at `checks/data_conditions.py:658-659`). There D ≤ 60 is asked, and also κ > 0, at least one piece in each part, and exactly 8 parts.

**Open.** Nothing.

## `require_underflow_conditions` (lines 419-426)

**Assumes.**
- The argument names six numbers: L₀; the largest box number Y; the smallest half side H of a cell K; the largest degree D of a fit; and the smallest and largest number a₋, a₊ of a list. *Caller: `projected_defect` at :558, the only one. It forms them at :549-557.* The list has all breaks in t and x, all box numbers, and for each piece used in this part the angles θ₀ and RN(RN(π/2)−θ₁). Exact zeros are left out. The list is never empty, because 1 is a break.

**Concludes.** It returns nothing and changes nothing. If it returns, then L₀ ≤ 100, Y ≤ 6·10⁴, H ≥ 5/8, D ≤ 60 and 10⁻¹² ≤ a₋, a₊ ≤ 10¹² (with the doubles next to these two limits). "Not a number" fails each test. For the caller this means:
- Each cell K has sides ≥ 5/4 up to one rounding, and ρ₁ ≥ 5/4. Each point of K has distance < 8.5·10⁴ from 0.
- For each piece that is used, θ₀ is 0 or ≥ 10⁻¹², and θ₁ ≤ RN(π/2) < π/2. A larger θ₁ would give a negative number in the list, and the test of a₋ would fail.

If a test fails there is no result, as above.

**Computes.** Six comparisons of doubles with constants.

**Why.** The comparisons are exact and false for "not a number". ∎

**Used by.** `projected_defect` (:558). The limits serve two purposes: the count of rounding in `piece_moments` and `fit_residual`, and the bound for products that are lost because they are too small. The stage `defect_projected` has no range monitor, so this second bound must come from such limits.

**Open.** Nothing.

## `require_few_nodes` (lines 429-431)

**Assumes.**
- The argument is an array with one number for each cell K: the number of nodes on K, summed over the 8 parts. *Caller: `_merge` at `defect/projected_stage.py:110-111`, the only one; the summands are made by `projected_defect` at :559.* They are whole numbers stored as doubles, and the sums are exact: each piece has at most 200·200 nodes (*test :267*).

**Concludes.** It returns nothing and changes nothing. If it returns, each number is ≤ 10⁹. An entry "not a number" fails the test, because NumPy's maximum passes it on. An empty array passes. If the test fails there is no result; the number x_π is then already computed, but it is not returned.

**Computes.** The maximum, and one exact comparison.

**Why.** One exact comparison. ∎
Remark: after the other tests this one cannot fail. A cell has at most 2300 pieces, counted over all parts, with at most 40,000 nodes each. This gives at most 9.2·10⁷ nodes.

**Used by.** `_merge` (`defect/projected_stage.py:111`). The limit is used only to bound the sum of the products that are too small for a double.

**Open.** Nothing.

## `fit_residual` (lines 438-445)

**Notation.** One polar cell c, its nodes (t, x), one label, one of the three components. F is the exact coefficient of the field at the node (see `projected_defect`). C = (C_ab) is the stored matrix of the fit, f(t) = (1−t)²/t, and G = f(t)·Σ C_ab P_a(τ)P_b(ξ) at the exact Gauss node, where τ, ξ ∈ (−1,1) are its coordinates in the cell. a ≤ D_t, b ≤ D_x.

**Assumes.**
- |F − V| ≤ Rd·(1+8u) + 2⁻¹⁰⁷⁰, and Rd ≥ 0. *Caller :599, by the contract of `centre_harmonics`.*
- The breaks of the polar cell satisfy 0 ≤ t_i ≤ t_(i+1) ≤ 1. *Test `orbit/cell_grid.py:95-100` (the breaks go from 0 to 1); they are a sorted set (:89-91).*
- The product of the complex array with the real array `prefactor` (:634) has an error of at most 3u of its modulus, besides small absolute losses. *Specification: L1; source of PyTorch 2.9.1.*
- `refit` is the stored value of f·Σ C_ab P_a P_b, formed with the stored f, C and polynomial values. *Caller :634.* Nothing is assumed about how good the fit is. C is a proposal, and every finite C is allowed.
- `sum_c` ≥ Σ_ab |C_ab|. *Caller :633: a sum of at most 61² terms, raised by the factor UP.*
- `prefactor` is the stored f, formed from the stored nodes t̂ = middle + half length·x̂, and `shift` is the stored value of 32u/min t̂(1−t̂) over the nodes. *Caller :619-623 and :635.* That the stored f has a relative error of at most 9.2u/(t(1−t)) is step 1 of *Why*.
- t(1−t) ≥ 10⁻¹⁰ at each node. *Data check `defect/ranges.py:57`, called for the state at `defect/ranges.py:302`: the first break in t is ≥ 10⁻³, and the last cell has a width ≥ 10⁻⁵. The refinement of the breaks leaves the last cell as it is and makes no first break below 10⁻³ (`orbit/polynomials.py:184-197`). A Gauss node of a rule with N points keeps a distance of at least 1/(N(N+1)) of the width from both ends. By the limits for degrees and exponents (`defect/ranges.py:51, 86`) N ≤ 136 here.* (*Why*, step 2, finds N ≤ 132.) This check is made in another stage (`ranges`), after this one.
- 1 ≤ D_t, D_x ≤ 60. *Tests :508 and :424.*
- The stored values of P_a at the stored nodes differ from the exact values at the exact nodes by at most (6.7a²−4.7a)u for a ≥ 1. *Contracts of `legendre` and `gauss_on_card`.*
- `refit` (:634) is made by two products of matrices, and in each of them one factor is a real matrix, stored as complex. Then each part of a sum of K products errs by at most Ku/(1−Ku)·Σ|a||b| + 2Kη, where the sum for each part has only the products of this part. So the modulus of the error is at most Ku/(1−Ku)·Σ|a||b| + 3Kη. *Contract of `batched_product` (`arith/fma_products.py:80-123`), conclusion (P), "complex times real"; without it the bound for complex products has 2K. `install` (:158-175 there) only puts this function in the place of PyTorch's products, `driver/stages.py:72` switches it on; that `einsum` reaches it: L15.*
- The square of a real array on the card (:623) is one rounded product. *Specification: L5; source of PyTorch 2.9.1.* An error of 5u would do, see step 1.
- In which order the three factors at :634 are multiplied is not known (L2), and it does not matter, see *Why*. At :632 it does not matter either, because C is a proposal.
- The modulus of a complex array on the card has a relative error of at most 30u. *Specification: L1 (5u+4u²); source of PyTorch 2.9.1.*

**Concludes.** One output, the array r with one number for each component, node and label. No argument is changed. If r is finite, then

|F − G| ≤ r·(1+40u) + 3·10⁻³⁰⁹.

The last summand pays the products that are too small for a double. It does not grow with V, `Rd` or C, so no upper limit for them is needed. If r is infinite or "not a number", nothing is claimed. Then the sums made from it are not finite either. Either the final number is refused (`defect/projected_stage.py:115`), or the other branch of the minimum in `projected_bound` is used, and this branch does not use r. There are no options.

**Computes.** *Exact object:* a bound for |F−G| at each node. *Steps:* ops = 8(D_t²+D_x²)+100, a whole number; e = RN(f·`sum_c`·(`shift`+ops·u)); r = RN(RN(|V−`refit`|·(1+8u)) + Rd) + e, rounded. The constants are counted by hand. This is the comparison, in units of f·Σ|C_ab|:

| source of error | needed | allowed |
|---|---|---|
| polynomial values, sums | [6.7(D_t²+D_x²) − 3.7(D_t+D_x) + 2]·1.001u | [8(D_t²+D_x²)+97]u |
| the factor f | 9.2u/(t(1−t)) | 32u/min t(1−t) |
| last product | 3u | 3u |

The rounding of the last steps is paid by 1+8u and by the factor 1+40u in the conclusion. For large degrees the room in the first line is 6.7 against 8.

**Why.** |F−G| ≤ |F−V| + |V−`refit`| + |`refit`−G|. The first is ≤ Rd(1+8u)+2⁻¹⁰⁷⁰. Steps 1 to 5 show that the third is ≤ 0.92·e; step 6 collects. A hat marks a stored number, Σ|C| is the sum of all |C_ab|. Steps 1 to 6 leave out the loss of very small products; step 7 adds it.
1. *f.* t is the middle of the cell plus the half length (≤ ½) times the exact node x. The stored middle errs by at most u/2, the half length by u and x̂ by 2u (relative), the product and the sum by one rounding each. So |t̂−t| ≤ u/2 + ½·4.01u + u < 4u. Hence t(1−t) changes by a relative 4u/(t(1−t)) < 10⁻⁵ at most, and `shift` ≥ (1−2·10⁻⁵)·32u/min t(1−t). |(log f)′| = (1+t)/(t(1−t)) ≤ 2/(t(1−t)). f̂ has the rounding of 1−t̂ (twice, by the square), of the square and of the quotient, together ≤ 4.01u ≤ 1.01u/(t(1−t)), since t(1−t) ≤ ¼. In all f̂ = f(1+ε) with |ε| ≤ 9.2u/(t(1−t)) < 1.1·10⁻⁵. (With 5u for the square this still holds: |t̂−t| is in fact ≤ 3.51u, and 2·3.51+8.01/4 < 9.1.)
2. *Number of nodes.* For a tuple (n_t, p_t, p_s, p_d, n_x, p_y, p_v) put T = n_t+p_t+p_s−2p_d and X = n_x+p_y+p_v. In a product both add, in a sum both take the maximum (`orbit/polynomials.py:88-137`). By the two tables of `slot_degrees` (page `orbit/defect_program.md`) R, 1/R, K, K1, K2, Z0 have T = 0; x, q, 1/q have X = 1, 2, −2; a jet of row a and order b has T ≤ 48+8+(0,1,2,3,1,2,1)_a and X ≤ 54−b, since the degrees are ≤ 48, e₀, e₁ ≤ 4 and the powers of x and q ≤ 2. Put this into the formulas of `spherical` and `slots`. The velocity has T ≤ 57, its curl ≤ 58, the slots 12 to 14 ≤ 59, so F₀ has T ≤ 115 and |F₀|² has T ≤ 230. In the same way X ≤ 224 for |F₀|². The needed degree is T+2p_d−2+k_t+k_s+nw in t and X+k_y+k_v+nw in x (`weight_rule`), with p_d ≤ 6 and k_t, k_y, k_v ≤ 2, k_s ≤ 6 (`projected_bound`, Why, *Loss* 5). In t this is ≤ 256 (nw = 8), and in the last ring, where k_s = 0 and nw = 16, ≤ 258; in x ≤ 244. The number of nodes for the degree v is the smallest multiple of 4 that is ≥ ⌊v/2⌋+1 (`orbit/torus.py:223`): N ≤ 132 in t and ≤ 124 in x.
3. *Polynomials.* P̂_a differs from P_a at the stored node by ≤ 5.7a(a−1)u (`legendre`). The node is moved by ≤ 2u, and |P_a′| ≤ a(a+1)/2 on [−1,1]. Together ≤ (6.7a²−4.7a)u, largest at a = D.
4. *Triple sum.* If P_a·C or C·P_b is formed first, two sums with D_t+1 and D_x+1 terms are formed, and by (P) they add the relative errors (D_t+1)u and (D_x+1)u. With step 3 this is the first line of the table; 1.001 covers all products of errors, because each error is < 10⁻¹¹. If the two real matrices were multiplied first, there would be one more rounding and one sum with (D_t+1)(D_x+1) ≤ ½(D_t²+D_x²)+D_t+D_x+1 terms. Then [7.2(D_t²+D_x²)−3.7(D_t+D_x)+2]·1.001u is needed, still less than allowed.
5. *Third part.* The product with f̂ errs by ≤ 3u (L1). So |`refit`−G| ≤ f·Σ|C|·(9.2u/(t(1−t)) + [6.7(D_t²+D_x²)+2.1]·1.001u + 3u) (or 7.2 in place of 6.7), and f ≤ f̂(1+1.1·10⁻⁵). On the other side `sum_c`·(`shift`+ops·u) ≥ Σ|C|·(31.9u/(t(1−t)) + [8(D_t²+D_x²)+100]u). The quotient of the two is at most 0.91: 7.21 to 8 for the squares, 9.3 to 31.9, 5.2 to 100. e has three roundings: ops·u is exact, then one sum and two products. So the third part is ≤ 0.92·ê.
6. *Last steps.* V−`refit` has one rounding in each part, its modulus an error ≤ 30u, then the factor 1+8u, one product and one sum: at least (1−27u)|V−`refit`| is in r. Rd loses at most 2u, ê at most u. As (1−27u)(1+40u) ≥ 1 and (1−2u)(1+40u) ≥ 1+8u, r(1+40u) is at least the sum of the three parts.
7. *Lost products.* In the first two orders of step 4 the first sum loses ≤ 3·61η in modulus. This is multiplied by |P̂| ≤ 1.01 and added over 61 terms; the second sum loses 3·61η more: together < 1.2·10⁴·η. In the third order a loss ≤ 3η in P_a·P_b is multiplied by |C_ab| and is paid by the room in step 5; the one sum loses ≤ 3·61²·η < 1.2·10⁴·η. Now f̂ ≤ 1/(t(1−t))·(1+10⁻⁴) ≤ 1.1·10¹⁰. So `refit` loses < 1.4·10¹⁴·η. `sum_c` can be too small by 4·61²·η; this is multiplied by f̂·(`shift`+ops·u) < 5·10⁵. All other products lose < 100η together, and |F−V| has 2⁻¹⁰⁷⁰ = 16η. The sum is < 1.5·10¹⁴·η < 10⁻³⁰⁹.
8. *Not finite.* Let r be finite. All its summands are ≥ 0, ∞ or "not a number", so each is finite. A modulus is finite only if both parts are (L1), so V and `refit` are finite, and by (P) all C_ab. So the steps above hold. ∎ (given the contracts named above)

**In Lean** (`Audit/defect/projected.lean`). `fit_residual.contract`, for one node, label and component: if r is finite, then |F − G| ≤ r·(1+40u) + 3·10⁻³⁰⁹. An example meets the assumptions. *Assumed, as hypotheses:* the items under Assumes. The facts about `legendre` and `gauss_on_card` enter as hypotheses about the stored nodes and polynomial values; they are not joined to those two theorems. *Left out:* arrays, and the choice of the node with the least t(1−t).

**Used by.** `projected_defect` (:636). The caller squares r, multiplies by weights and adds.

**Open.** Nothing.

## `projected_defect` (lines 452-678)

**Notation**, in addition to the one at the top of the file. The cells K are the cells of the certificate; each has a weight fac_K > 0 and a number n_max(K). On a polar cell the state is smooth.
The coefficient of F₀ for a label (j,l) is F·e^(iwΦ). F has three components a₀, a₁, a₂; the parts along ρ, φ, z are s(a₀+x·a₁), s·a₂, x·a₀−s²·a₁ with s = sin θ. So |F|² = |a₀|²+s²|a₁|²+s²|a₂|². It is enough to take the labels with n > 0, or n = 0 and l ≤ 0. They count with mult = 2, only (0,0) with mult = 1. τ_|l| is the table of the caller. fac_K contains here the factor 1+2⁻²² of the caller (`defect/projected_stage.py:43`). "Fitted labels" are those with |l| ≤ l_proj.
G is the *fitted part*: on each polar cell f(t)·Σ C_ab P_a P_b with f(t) = (1−t)²/t and the stored C, and G = 0 for all other labels. p_a and p′_b are the Legendre polynomials of degree ≤ q, orthonormal on [ρ₀,ρ₁] and [z₀,z₁].
For a polar cell c put W_c(n,l) = τ_|l|·mult·max fac_K over all K that meet c and have n_max(K) ≥ n.

**Assumes.**
- The cells K are finite boxes in ρ, z ≥ 0 with ρ₀ < ρ₁ and z₀ < z₁. Their interiors are disjoint. n_max(K) ≥ 0 is a whole number, fac_K > 0 and τ_l ≥ 0 are finite, and q ≥ 2. *Test `defect/projected_stage.py:33-42`. "Not a number" fails there.* The boxes and the factors of the data are doubles without rounding. *Test `data/read.py:841-843`.* The numbers τ_l are here the doubles of the table. They are the nearest doubles to the row weights among the parameters (`data/read.py:847`) and can differ from them by a relative u. This difference is paid outside this file, in `_merge` (`defect/projected_stage.py:117`).
- L₀, r_c and β are doubles. *`data/read.py:204-205`.* 10 ≤ L₀ ≤ 100, 10 ≤ r_c ≤ 200, 0 < β ≤ 40, 3 ≤ m ≤ 20, and the coefficients of the state have modulus ≤ 5·10⁵. *Data check `defect/ranges.py:74-76, 92`, made in another stage.* L₀ ≤ 100 is tested here, too (:421).
- F₀ contains no forcing field. *Test `defect/projected_stage.py:71`.*
- The state is given in the form with ω×u. *Caller `defect/projected_stage.py:74`; the reader always sets it, `data/read.py:354`.* So the other option of `rot` does not occur in the certified run, and this section does not cover it.
- `part` = (p, 8) with p = 0, …, 7. *Caller `defect/projected_stage.py:53-54, 75`.*
- Contract of `cell_pieces` (:475): `touch` lists for each polar cell all K that meet it in a set of positive area. The integral over K∩c of a function bounded by g₀ (in the measure dR dθ, also up to 2e outside K∩c) differs from the sum over the pieces by at most g₀·(n_i·ℓ·(1.15·10⁻¹³+11.27·`drop`) + Σ(θ₁−θ₀)·2.02·10⁻¹²·far), where n_i is the number of parts into which the ring is cut. For a ring without a used piece, with n_i = 1, 1.1141·10⁻¹³·(ℓ+6.2u·R_(i+1)) stands in place of ℓ·1.15·10⁻¹³, since no line gives a lower limit for its width.
- Contract of `piece_rules` (:528): N_u, N_v ≤ 200, and for |w| ≤ w_K the exact Gauss rule errs by at most cf·S·E + (0.21κ+17u·T₁·far/ℓ)·B. Contract of `rounding_per_bound` (:538): κ, T₁ and far are the numbers given by its formulas. That κ is large enough is *not* assumed; it is the conclusion of `piece_moments`.
- Contracts of `twice_off_mean`, `legendre`, `gauss_on_card`, `polar_geometry` and `centre_harmonics`. For the last one: |F−V| ≤ Rd(1+8u) + 2⁻¹⁰⁷⁰; each stored weight w is at least the exact upper weight; and no error comes from the finite torus, so the returned number E₂ is 0 (:349).
- The rule with the stored weights is also an upper bound for the error of the fit: ∫_c |F−G|² dV ≤ Σ w|F−G|² for every C. *Contract of `CellGrid.weights` (`orbit/cell_grid.py:280-300`), conclusion 1, for every integrand ≥ 0 that has the same prefactors and a small enough degree. That |F−G|² is such an integrand is shown here: Why, last paragraph.*
- Contract of `plan_centre_cell` (`orbit/torus.py:183-234`): if it returns no plan, then F₀ = 0 on c. Otherwise its degrees are valid for |F|² and the planned rule is long enough. *From this the contract of `CellGrid.weights` (`orbit/cell_grid.py:280-300`, conclusion 1) gives* ∫_c |F|² dV ≤ Σ w|F|². And the torus has 2M+1 points in each direction, M at least all indices of F₀ (`orbit/torus.py:229-230`). So a label that is left out at :596 has F = 0. The page of `orbit/torus.py` concludes this.
- The number of additions into one stored number of `m` or `em` is below 4·10⁴. *At most 2300 pieces (:415), and at most one more term for each polar cell. The breaks of the state are among those of the parameters (test `defect/defect.py:412`), and these are at most 300 and 100 numbers (`checks/data_conditions.py:498-499, 554-555`). The first break in t is ≥ 10⁻³ and the last cell has a width ≥ 10⁻⁵, so the refinement with the ratio 1.5 adds at most 45 breaks (contract of `refine_breaks`, `orbit/polynomials.py:184-197`, conclusion 3). This gives at most (299+45)·99 = 34,056 polar cells.*
- Global values: the precision is 300 bits (:458); the matrix products are the routed ones (`driver/stages.py:72`). The list of Gauss rules at :49 has only true rules (contract of `gauss_on_card`).

**Concludes.** Outputs: the returned dictionary; new entries in two memories (Gauss rules; programs of `orbit/torus.py:197-220`); the fault word, which is 0 on return. No argument is changed. The dictionary has:
1. `m` and `em`, for each K and each fitted label: 3(q+1)² complex numbers m and one number em ≥ 0. Let μ̄ be the exact moments of G over the polar cells of *this part*: μ̄ = Σ_c ∫_{K∩c} G^i·e^(iwΦ)·p_a(ρ)·p′_b(z)·ρ dρ dz, i = ρ, φ, z. If n ≤ n_max(K), then for all i, a, b
 |μ̄−m| + 10⁻¹³|m| ≤ (1−10⁻¹⁰)·em + a₁, with a₁ ≤ 10⁻¹⁹⁸. No upper limit for S is needed: the loss that grows with S is paid by the rest named in *Why* (ii).
 If em = 0, the moments of G are below 10⁻²⁶⁰. For n > n_max(K) nothing is claimed, also because the rules are made only for |w| ≤ w_K; those rows get the weight 0 later (:858, :873). A label with |w| > w_cap has C = 0, so G = 0 and m = 0.
2. `fit_residual2` ≥ Σ_c Σ_{|l|≤l_proj} W_c ∫_c |F−G|² dV, up to the loss below. Here dV = r² dr dx.
3. `unfitted2` ≥ the same sum with G = 0.
4. `other_rows2` ≥ Σ_c Σ_{|l|>l_proj} W_c ∫_c |F|² dV, |l| ≤ last index of the table. Labels with larger |l| are not counted anywhere in this file. `torus_error2` = 0. In 2 to 4 the sums run over the polar cells of this part. "Up to the loss" means: because of products that are too small for a double, the square root of each number can be too small by at most 2·10⁻¹⁵⁴·√(w̄·max(1,τ\*)). Here τ\* is the largest product τ_|l|·fac_K and w̄ ≥ 1 a bound for the stored weights of the nodes. The estimate and the limits for w̄ stand under `projected_bound`, Why, *Loss*. No limit for τ\* is tested; see Open there.
5. `conditions` and `underflow`: the numbers that passed the two tests above. `nodes_per_cell`: the exact number of nodes on each K in this part. `rows`: the list of fitted labels, the same for all parts. `m_order` = m.
6. `cells`: the polar cells of this part that meet some K. `all`: the same for all parts together. A polar cell belongs to part p if the number of its ring is ≡ p mod 8, so the 8 parts have disjoint lists with union `all`.
7. `acc`: two fractions for the norm of F₀. They are only recorded (`orbit/torus.py:140-179`).

A part without any piece gives no result, although :541-542 provide for it. If no part has a piece, the call stops at :514. If only this part has none, `geo` gets nine columns instead of ten, and the call stops with an index error in `rounding_per_bound` (:380), called at :538.
Not finite: an infinite or "not a number" value in m or em is passed on by all later sums, and the final number is refused (`defect/projected_stage.py:115`). If a test fails, or if the fault word is not 0 at `orbit/torus.py:145`, there is no result. This word is read once for each polar cell, after all kernels of the cell that can set it. They run in order on the one current stream; the function makes no other. What follows are operations of PyTorch and the product kernel of `arith/fma_products.py`, and these set no bits.

**Computes.** *Exact objects:* the moments μ̄ and the three sums.
1. Radii R_i = L₀t_i/(1−t_i). A ring with R_i > r_c is cut into at most 16 sub-rings, so that wΦ changes by at most 50 in each for |w| ≤ 30, if 16 are enough. w_cap is the largest whole |w| for which the change over the whole ring, divided by the number of parts, is ≤ 50 (rounded). The number of cuts decides only about cost and about w_cap. Then the pieces.
2. The plans of the polar cells of this part, first without computing; then the tables are filled.
3. Degrees of the fit: the largest D_t, D_x ≤ 52 such that the rule with the upper weights is still long enough for |F−G|². If one is < 1, there is no result (:508).
4. For each piece: cf; w_K = min(n_max(K)+2l_proj, w_cap); the node numbers and E; κ, T₁, far. The tests of the sections above, and θ₁−θ₀ ≥ 4·10⁻¹³ for each piece of all parts (:547).
5. The error number of a piece: Eq = cf·(E + 2t_max·(θ₁−θ₀)·strip)·UP. Here strip = ℓ·UP·κ + (4·TOL + 64u·T₁)·far.
6. For each polar cell: the list H of its labels, sorted so that the fitted ones stand first, and their number n_fit (:595-598). V, Rd, w. The sums Σ(|V|+Rd)²w. The test of the fault word. The weights W_c.
7. C = the least-squares fit of V/f by Legendre polynomials, by the Gauss rule. It is a proposal. The columns with |w| > w_cap are set to 0. S = max over i of Σ_ab|C^i_ab|, raised by UP. Then `fit_residual`, its square times w times W_c, summed.
8. For the omitted sets: em += cf·ℓ·UP·(5·10⁻¹³ + 17·`drop`)·n_i·S. The integrand is at most 1.22·cf·t_max·S, also up to 2e outside K∩c. So by the contract of `cell_pieces` only 1.41·10⁻¹³ + 13.75·`drop` is needed, except in a very thin ring; see *Why* (iii).
9. Pieces with equal node numbers go together to `piece_moments`.

The error numbers and sums of moduli have a factor UP (:566, :570, :633, :675-677). One such factor pays up to 9·10⁶ roundings. Only `em` itself gets no factor after its additions; the factor UP in each term (:566, :570) pays them.

**Why.** *Item 1.* Fix K, a fitted label with n ≤ n_max(K), and i, a, b. If C = 0, then G = 0 and m gets only zeros. (C·0 is "not a number" if C is not finite; this is passed on.) If C ≠ 0 then |w| ≤ w_cap, and |w| = |n−2l| ≤ n_max(K)+2l_proj, so |w| ≤ w_K. μ̄ is a sum over the polar cells c of this part that meet K in a set of positive area. Each stands in `touch`; one without a plan has F₀ = 0 and is left out with G = 0.
(o) *Integrand.* In dR dθ it is L₀²t·s·g_i·e^(iwΦ)·p_a·p′_b (`piece_moments`), at most 1.1852·1.0067⁴·cf·t_max·S < 1.22·cf·t_max·S on K∩c and up to 2e outside (steps 4 and 6 of its *Why*).
(i) *One piece.* The integral over K∩c becomes the sum of the integrals I over its pieces (`cell_pieces`), I becomes the exact rule Q = m* (`piece_rules`), and m* becomes m̂ (`piece_moments`). For one piece the three errors are at most, apart from the omitted sets and the lost products,
 1.22·1.01·10⁻¹²·(far/ℓ)B ≤ 1.24·TOL·(far/ℓ)B, by 2cf·t_max·(θ₁−θ₀)·S = B/ℓ;
 cf·S·E + (0.21κ+17uT₁·far/ℓ)·B;
 (0.64κ+31uT₁·far/ℓ)·B.
Exactly, Eq·S/UP is cf·S·E + UP·κB + (4·TOL+64uT₁)(far/ℓ)B. So at least 2.76·10⁻¹²·(far/ℓ)B is left. *Rounding of Eq·S:* all terms are ≥ 0; κ, T₁ and far are held within 10⁻¹¹ (`rounding_per_bound`), the rest within 20u. The factor UP pays this and leaves a factor 1+9·10⁻¹⁰.
(ii) *Additions.* |m̂| ≤ 0.62·B for a piece (end of step 6 of `piece_moments`). At most 2300 pieces are added into one number of m, so the additions err by ≤ 2300u·1.001·Σ0.62B ≤ 1.6·10⁻¹³·Σ(far/ℓ)B, because ℓ ≤ far·(1+10⁻¹⁵). And 10⁻¹³|m| ≤ 0.63·10⁻¹³·Σ(far/ℓ)B. Of the rest in (i) at least 2.5·10⁻¹²·Σ(far/ℓ)B remains. In em fewer than 4·10⁴ numbers ≥ 0 are added; this can lose a relative 4.5·10⁻¹² < 9·10⁻¹⁰ − 10⁻¹⁰.
(iii) *Omitted sets* on one c: ≤ 1.22·cf·t_max·S·n_i·ℓ·(1.15·10⁻¹³+11.27·`drop`) ≤ cf·ℓ·n_i·S·(1.41·10⁻¹³+13.75·`drop`), since t_max ≤ 1. Step 8 adds cf·ℓ·UP·(5·10⁻¹³+17·`drop`)·n_i·S; its rounding is < 20u. Here ℓ is formed for the whole ring, as in the contract. This needs that the width y = outer−inner of the ring is ≥ 10⁻⁷·inner.
*Very thin rings.* Let y be smaller. Then n_i = 1 (the number that is rounded up at :474 is at most 30·40·1.1·10⁻⁷/50 < 1), and the ring has no used piece, in no part (`ring_pieces`, Assumes). Let c be a cell of this ring with a plan (without a plan G = 0) and K a cell of `touch` for c. By :86 inner ≤ far·(1+2·10⁻¹²) < 8.5·10⁴, so y < 10⁻², and the diagonal of K is ≥ 1.76. So ℓ = y. By conclusion 3 of `ring_pieces` needed is at most cf·ℓ·S·(X + 13.75·`drop`), X = 1.22·t_max·σ·(1+6.2u·outer/y), where σ ≤ 1.1141·10⁻¹³ bounds the sum of the angles left out. Step 8 adds at least cf·ℓ·S·(5·10⁻¹³ + 17·`drop`).
 (a) *y ≥ 2.4u·outer.* X ≤ 1.22·1.1141·10⁻¹³·(1+6.2/2.4) < 4.9·10⁻¹³. This is less than 5·10⁻¹³, and 17 is more than 13.75.
 (b) *y < 2.4u·outer, and some interval of this ring, for any K and any polar cell, is held as empty at its middle.* It is not shorter than 10⁻¹⁴, and span ≤ y, far ≥ inner·(1−10⁻¹²). So :122 gives `drop` ≥ 64u·far·10⁻¹⁴/y ≥ 2.6·10⁻¹³. The radii are different doubles (test :143), so y ≥ u·outer and X ≤ 1.22·1.1141·10⁻¹³·7.2 ≤ 9.8·10⁻¹³. So X + 13.75·`drop` is less than 5·10⁻¹³ + 17·`drop`, because 3.25·2.6·10⁻¹³ > 4.8·10⁻¹³.
 (c) *y < 2.4u·outer, and no such interval.* An interval of (c, K) that is not shorter than 10⁻¹⁴ would give a row, and this row would be a used piece. So all intervals are shorter, and all marks lie between start and stop, in a window shorter than 1.2·10⁻¹³. How many marks can there be? A mark asin(ρ_a/r), r = inner or outer, belongs to the point (r, θ) with r·sin θ = ρ_a up to 5.1u·ρ_a; a mark acos(z_a/r) to one with r·cos θ = z_a up to 7.3u·r. All these points lie within 1.3·10⁻¹³·outer < 2·10⁻⁸ of each other. The sides of K are ≥ 1.25 up to one rounding, because the test is on the rounded difference. So not both ρ₀ and ρ₁ occur, and not both z₀ and z₁. This leaves at most four marks of this kind, the two directions of the corners (ρ₀,z₀) and (ρ₁,z₁), and start and stop: at most 8 marks and 7 intervals. (In Lean: `ThinRing.asin_point`, `acos_point`, `marks_at_most_eight` in `Common/ThinRingMarks.lean`. They need sides of length at least 1, which the test of the half sides gives. That a kept mark lies between start and stop, and the window, are hypotheses there.) By conclusion 3 of `ring_pieces` with s = 7, σ ≤ 7.14·10⁻¹⁴. In X the factor t_max is t_(i+1).
 If t_(i+1) ≤ 0.78, then y ≥ u·outer gives X ≤ 0.78·1.22·7.14·10⁻¹⁴·7.2 < 4.9·10⁻¹³.
 If t_(i+1) > 0.78, both breaks are multiples of u above ½, and 1−t is formed without rounding. The exact relative width of the ring is (t_(i+1)−t_i)/(t_(i+1)(1−t_i)) ≥ u/(0.78·0.22)·(1−10⁻¹⁰) ≥ 5.8u. The held radii have two roundings each, so y ≥ 1.7u·outer. This gives X ≤ 1.22·7.14·10⁻¹⁴·(1+6.2/1.7) < 4.1·10⁻¹³.
 So step 8 pays in all cases: in (a) and (c) with the 5·10⁻¹³ alone, in (b) only together with the part 17·`drop`. (In Lean, `Audit/Common/OmittedSets.lean`, namespace `OmittedSets`: the inequalities of (ii), (iii) and of the three cases are `omitted_paid`, `thin_a`, `thin_b`, `thin_c`, `angle_sums`, `term_counts`; `drop` ≥ 2.6·10⁻¹³ is `drop_large`; y ≥ u·outer is `DoubleGap.double_gap` (`Audit/Common/DoubleGap.lean`); y ≥ 1.7u·outer is `thin_ring_width`; "at most 8 marks" is `thin_marks`; the window is `thin_window`. That the program computes these quantities is read off by hand.) (A second reader did the three cases again on 29 December 2026 and found no error. In a small trial of their own, not a part of the proof, with 5270 very thin rings at corners of cells, the area left out needed at most 0.49 of what step 8 adds, and there were at most 8 marks.)
*Lost products.* For a piece `piece_moments` loses ≤ 10⁻²⁹⁰·max(1,S). In Eq·S the losses are ≤ η·10²⁰·max(1,S). The rest of (ii) is at least 2.4·10⁻¹²·2·(cf·far)·t_max·(θ₁−θ₀)·S ≥ 10⁻³³·S, since cf·far ≥ 100·5/2·2√2 > 700 (far ≥ 2√(ρ_h²+z_h²) ≥ 2√2·√(ρ_hz_h)), t_max ≥ 10⁻¹² and θ₁−θ₀ ≥ 4·10⁻¹³. So it pays every loss that grows with S. The others are ≤ 2300·(10⁻²⁹⁰+10²⁰η), and η for each product of step 8: together a₁ ≤ 10⁻²⁸⁶ < 10⁻¹⁹⁸.
*em = 0.* Then all products of step 8 are 0. The stored radii of a ring differ (test :143), are 0 or ≥ 10⁻¹¹, so ℓ ≥ 1.1·10⁻²⁷. cf ≥ 100·5/(6·10⁴) ≥ 8.3·10⁻³. So S ≤ (η/2)/(4.5·10⁻⁴²) ≤ 6·10⁻²⁸³ on each c. The moments are ≤ 1.22·cf·S·∫dR dθ over K ≤ 1.22·1.7·10⁵·1.34·10⁵·S < 10⁻²⁶⁰.
*Order of the labels* (used in items 1 to 4; whole numbers only, no rounding). H has each label (n−l, l) at most once, because n and l give different pairs. The list `rows` has all labels with n ≤ max n_max(K), |l| ≤ l_proj, and n > 0 or l ≤ 0. The labels of H satisfy the same conditions on n, with the largest n_max(K) of the cells that meet c. So a label of H is in `rows` exactly if |l| ≤ l_proj. The sort at :597 uses the answer to "is not in `rows`" as key, and Python puts "false" before "true". So the places 0, …, n_fit−1 of H hold exactly the fitted labels of H, and the places from n_fit on hold exactly those with |l| > l_proj. n_fit counts the first group (:598). V, Rd and W_c are formed after the sort, in the order of H (:599, :614). Hence the choice of the fitted columns (:603-605, 627), the cuts of the three sums (:640-642) and the places in m and em (:647-649) belong to the right labels.
*Items 2 to 4.* At each node |F−G| ≤ r(1+40u)+3·10⁻³⁰⁹ (`fit_residual`) and |F| ≤ |V|(1+31u)+Rd(1+8u)+2⁻¹⁰⁷⁰ (`centre_harmonics`). Σ w|F−G|² and Σ w|F|² bound the two integrals from above (next paragraph, `weights`), for each label and summed over the components. W_c is an upper bound for τ·mult·fac_K for every K that meets c with n_max(K) ≥ n, because `touch` may only contain too many K; one rounding, mult is exact. A label with n above all these n_max(K) does not count, W_c = 0. A label of the table that is missing in H has F = 0 (Assumes, last clause on `plan_centre_cell`). Roundings: at most 3·136²+401²+34,056 additions in one sum and < 100 others in one term, together < 2.6·10⁵, that is 2.9·10⁻¹¹; the factor UP on each of the three numbers pays this. Losses: `projected_bound`, *Loss*. Not finite: all summands are ≥ 0 or "not a number", so each of these is passed on. E₂ = 0 gives `torus_error2` = 0.
*Items 5 to 7* copy numbers, or are only recorded. The rule p mod 8 for the ring gives disjoint parts with union `all`. The fault word is read at :608, after the kernels of the cell that can set it (*Concludes*). ∎ (given the contracts named above)
*The weights fit |F−G|²* (used in items 2 to 4). Let N_t be the number of nodes in t, and mt = (k_t, k_s, k_d) and mx = (k_y, k_v) the exponents of `weight_rule` for |F|². Let om_t = t^{−k_t}(1−t)^{−k_s}d^{−k_d} and om_x = (1−x)^{−k_y}(1+x)^{−k_v}. For one label the density is |H_1|²+(1−x²)(|H_2|²+|H_3|²), with H = F or H = G. Multiply it by t²(1−t)⁻⁴ and divide by om_t·om_x; call the result Q_H.
- *H = F.* Q_F is a polynomial of degree at most the needed degree less nw, by the contract of `weight_rule`. This also holds for each of the three summands, because the tuple of a sum takes the least powers and the largest degree (`join_degrees`).
- *H = G.* G_i is (1−t)²/t times a polynomial of degrees D_t, D_x. The factor (1−t)⁴t⁻² cancels t²(1−t)⁻⁴. So Q_G is a polynomial of degree ≤ 2D_t+k_t+k_s+2k_d in t and ≤ 2D_x+2+k_y+k_v in x. The choice of D_t, D_x at :503-507 makes both ≤ 2N−1−nw (without nw if the exponents are 0), with N the number of nodes in the direction.
- *The mixed terms.* In each of them every power of t, 1−t, d, 1−x, 1+x is half the sum of the two powers in the squares, so it is ≥ 0. It is a whole number, because the prefactors of F_i and G_i have whole powers. The degree is half the sum of the two degrees.

So the integrand for F−G has the prefactors of |F|² and a degree ≤ 2N−1−nw, and conclusion 1 of `CellGrid.weights` gives ∫_c |F−G|² dV ≤ Σ w|F−G|².

**In Lean, the steps with rounding.** `defect.projected.projected_defect` (`ProjectedDefectPieces.lean`, `ProjectedDefectContract.lean`) is what lines 517, 554-570, 655-659 and the additions of `piece_moments` do for one cell K, one fitted label, one component and one pair (a, b), with the pieces in any order. `projected_defect.contract` is conclusion 1 for one of the 8 parts: |μ̄−m| + 10⁻¹³·|m| ≤ (1−10⁻¹⁰)·em + 10⁻²⁸⁴, and |μ̄| ≤ 10⁻²⁶⁰ if em = 0. (The page has 10⁻²⁸⁶ for the last number; both are far below the 10⁻¹⁹⁸ that `projected_bound` needs.) `projected_defect.short` (`ProjectedDefectSums.lean`) is the rounding and the loss of items 2 to 4: the three raised sums of the 8 parts satisfy the hypothesis `Short` of `projected_bound.contract_joined`. *Assumed, as hypotheses:* for each piece the conclusions of `rounding_per_bound`, `piece_rules` and `piece_moments` (`PieceGood`), for each polar cell that of `cell_pieces` with the three cases of a very thin ring (`CellGood`); for the sums the numbers of terms, weights ≤ 10¹⁸⁰, and the conclusions of `fit_residual` and `centre_harmonics` at each node. *By hand:* the plans, the grouping, the lists of labels and rows, the choice of the fit degrees (:499-509), `log_target` (:518-523), the integrals themselves, and that Σ w|F−G|² is at least the integral (*The weights fit |F−G|²*).

**Read a second time** (30 December 2026). The proof by hand was done again step by step against the source, and its constants were calculated again with exact fractions or many digits: all hold, no error.

**Used by.** `_run` (`defect/projected_stage.py:74`), once for each of the 8 parts. The results are stored and read by `_merge` (`defect/projected_stage.py:106-108`).

**Open.** Nothing of its own. Handed on: the **[warning]** under `projected_bound` on an upper limit for the weights.

## `piece_moments` (lines 685-748)

**Notation.** As at the top of the file and in `projected_defect`. ξ and η are the coordinates of the rule in [−1,1]², ξ along R and η along θ.

**Assumes.**
- `chosen` lists pieces with the same node numbers N_u, N_v, and `rule_u`, `rule_v` are the Gauss rules with these numbers. *Caller :661-671.* The relative error of nodes and weights is ≤ 2u (*contract of `gauss_on_card`*).
- For each piece, `p` has θ₀, θ₁ and the kinds and values of its two sides; `G` has middle and half width of its cells in t, x, ρ, z. *Caller :514-516, by the contracts of `cell_pieces` and `polar_geometry`.*
- `C_real` has the real and imaginary parts of the fit C, and `sS` has S for each label. *Caller :650-652.*
- `cols` are different places, and `w_rows` has the exact numbers w = j−l. *Caller :647-649.*
- |w| ≤ w_K for each label with n ≤ n_max(K) and C ≠ 0. *Caller :519 and :628: |w| = |n−2l| ≤ n_max(K)+2l_proj, and C = 0 if |w| > w_cap.*
- The limits (L). *Tests :546, :547, :558, before the first call.* The caller hands over β_c with its sign; β_c > 0 by the data check in (L).
- The first break in t after 0 is ≥ 10⁻³. *Data check `defect/ranges.py:57` for the state (made in a later stage, see (L)), and conclusion 2 of `refine_breaks`.* D_t, D_x ≥ 1. *Test :508.*
- `Eq` has the error number of each piece. *Caller :570.* This function only adds it.
- On the card sin and cos have a relative error ≤ 5u, and log(1+y) one of ≤ 4u. *Specification: section 3 of `Assumptions.md` and N11; source of PyTorch 2.9.1.* The exact value is 5u+4u²; about 7u would still do, by the first line of the table. The three products of matrices (:716, :718, :743) have two real factors: error at most Ku/(1−Ku)·Σ|a||b| + 2Kη, *contract of `batched_product`, (P), real*. The exponential of an imaginary number and the product of two complex arrays have a relative error of at most 16u, the product of a complex array with a real array or with i one of at most 3u. An array divided by a number of Python has at most two roundings. *Specification: L1 and L5; source of PyTorch 2.9.1.*
- The sides: for θ₀ ≤ θ ≤ θ₁ the point (R, θ) with R between lo and hi lies in the ring and in K up to a distance of 2e in R, and |hi−lo| ≤ ℓ+2e; lo, hi ≤ far·(1+1.1·10⁻¹²); the angles lie in the held polar cell up to 6.3u. *Contract of `ring_pieces`, conclusion 2, with its e = 1.0028·10⁻¹²·far. ℓ is formed with the held radii (:555-561), from which lo and hi are taken.*

**Concludes.** It returns nothing. It changes `m` and `em` only at (K, label), where K is the cell of a piece in `chosen` and the label is in `cols`:
- To m it adds m̂, with |m̂ − m*| ≤ B·(0.64κ + 31u·T₁·far/ℓ) + 10⁻²⁹⁰·max(1,S) for each component and each (a,b), if n ≤ n_max(K). Here m* is the exact value of the product Gauss rule for the exact integrand on the piece. For n > n_max(K) nothing is claimed.
- To em it adds the product Eq·S, rounded.

Each addition has one more rounding; `projected_defect` counts them. Two pieces of one call can lie on the same K; the loop adds them one after the other, so none is lost. If a value is not finite, m or em gets it and nothing is claimed.
The arguments that go to `legendre` exceed [−1,1] by at most δ with n²δ ≤ 1.2·10⁻⁵ for the degree n. So n(δ+√(2δ+δ²)) ≤ 0.0050 < 1/150, as that function needs.
So the numbers κ and 64u·T₁, which are formed elsewhere from constants counted by hand, are compared here with the steps that they are meant for. The conclusion says that they are large enough (no line of the program tests them); the part for `piece_rules` (0.21κ and 17u·T₁·far/ℓ) is proved there.

**Computes.** *Exact object:* the product rule for ∫∫ L₀²·t·s·g_i·e^(iwΦ)·p_a·p′_b dR dθ, with s = sin θ, x = cos θ, g = (s(a₀+x·a₁), s·a₂, x·a₀−s²·a₁) and a_i = Σ C^i_ab P_a P_b. It uses f(t)·R² = L₀²t.
1. θ = (θ₀+θ₁)/2 + η·half. The two sides at θ. R = lo + (hi−lo)(1+ξ)/2, t = R/(R+L₀).
2. The a_i: first the sum over the degree in x, then the sum over the degree in t.
3. The phase e^(iwΦ) and the three parts g_i.
4. The factor L₀²·t·s·(hi−lo)/2·half·(weights)/(2√(ρ_h z_h)). The test functions √(2a+1)√(2b+1)·P_a·P_b in the coordinates of K.
5. The sum over all N_u·N_v nodes, then the two additions.

*Comparison of the constants.* All errors are relative to a bound of the integrand; the integral of this bound is at most 0.61·B. μ, ν and h are defined in `rounding_per_bound`.

| source | needed | allowed | line |
|---|---|---|---|
| argument in x | 13.7u·D_x²/x_h | 16u·D_x²/x_h | :397 |
| argument in t, and the factor t | (18.2·T₁μ+3)·D_t(D_t+1)u/t_h | 64·T₁(μ+0.1)·D_t(D_t+1)u/t_h | :396 |
| arguments in ρ and z | 25.8·T₁·q(q+1)u·far/h | 66·T₁·q(q+1)u·far/h | :398 |
| phase | (24.1·T₁ν+16.3·log(1+far/r_c))·w_K βu | 64·T₁(ν+1+log(1+far/r_c))·w_K βu | :399 |
| sums, recurrences, constants | [N_uN_v+5.7(D_t²+D_x²)+1132]u | 4[N_uN_v+4(D_t²+D_x²)+400]u | :400 |
| width hi−lo, in units of B | 29.3u·T₁·far/ℓ | 64u·T₁·far/ℓ, less 17u·T₁·far/ℓ for `piece_rules` | :569 |

The first line has the least room, 13.7 against 16. The conclusion 0.64κ uses only that each line is at most the allowed number; with the quotient 13.7/16 the steps give 0.53κ. κ also has to pay 0.21κB for `piece_rules`; together at most 0.85κB is needed. The change of a side of kind 1 or 2 is at most 4(T₁−1)·far times the change of θ. So T₁ is what makes steep pieces safe.

**Why.** A hat marks a stored number; without it the exact value at the exact node of the rule, for the held data of the piece. Steps 1 to 7 leave out the loss of very small products; step 8 adds it. Products of two errors are covered because each last digit below is rounded up; all relative errors together are below κ ≤ 4·10⁻⁸.
1. *Angle.* RN(θ₀+θ₁) errs by ≤ 2u, halved u. half·x̂_v has two roundings and the error 2u of x̂_v: ≤ 4.01u·π/4 ≤ 3.15u. The last sum: ≤ u. So |θ̂−θ| ≤ 5.2u; 6u is used. The stored sine and cosine then err by ≤ 6u+5u = 11u.
2. *Sides.* Kind 0 is exact: v+0·s, and `where` hides the other branch. For kind 1 the logarithm of v/sin θ changes at the rate cot θ ≤ cot θ₀ ≤ 4(T₁−1), for kind 2 at tan θ ≤ 4(T₁−1). As T₁ ≤ 10³, θ₀ ≥ 2·10⁻⁴ or π/2−θ₁ ≥ 2·10⁻⁴ there, so the 5.2u by which θ̂ can leave the piece changes the rate c by at most 5.2u(1+c²) ≤ 10⁻¹¹·c+6u. With 5u for the sine or cosine and u for the quotient, lo and hi err by ≤ (24(T₁−1)+6.1)u·far. So the stored width errs by ≤ (48(T₁−1)+13.2)u·far ≤ 48T₁u·far.
3. *R and t.* λ = (1+ξ)/2 errs by ≤ 1.5u. R = (1−λ)lo+λhi is a mean of the two sides. Add u·far for each of the three roundings (width, product, sum) and 1.5u·far for λ: |R̂−R| ≤ (24(T₁−1)+11)u·far = (24T₁−13)u·far. dt/dR = L₀/(R+L₀)². R ≥ max(R_i, |(ρ₀,z₀)|)·(1−3.1u) − 2e, because max(ρ₀/sin θ, z₀/cos θ) ≥ |(ρ₀,z₀)|; and 2e ≤ 1.8·10⁻⁷ < 2·10⁻⁸·L₀. So far·dt/dR ≤ 1.0000001·μ, on the way from R to R̂, too. With two roundings |t̂−t| ≤ (24.1T₁μ+2.1)u.
4. *Arguments of the polynomials.* A held middle errs by ≤ u (t, x) or u·far (ρ, z). The half length, the difference and the quotient add ≤ 3.02u, relative to an argument ≤ 1+10⁻⁵; as t_h, x_h ≤ ½ and ρ_h, z_h ≤ far/2, this is ≤ 1.6u/t_h, 1.6u/x_h, 1.6u·far/h. Errors:
 x: (11+1+1.6)u/x_h = 13.6u/x_h.
 t: (24.1T₁μ+2.1+1+1.6)u/t_h = (24.1T₁μ+4.7)u/t_h.
 ρ, z: R·sin θ and R·cos θ err by ≤ (24T₁−13+11+1)u·far, so the argument by ≤ (24T₁−13+11+1+1+1.6)u·far/h = (24T₁+1.6)u·far/h ≤ 25.6T₁u·far/h.
 *Outside [−1,1].* t, ρ and z leave it by ≤ 2e·μ/(far·t_h) or 2e/h before rounding. By κ ≤ 4·10⁻⁸ (consequences in `rounding_per_bound`) n²δ ≤ 2.0056·10⁻¹²·5.63·10⁶ + 3·10⁻⁸ < 1.14·10⁻⁵. For x: δ ≤ 20u/x_h, D_x²δ ≤ 5.1·10⁻⁸.
 *Effect.* P_n′ = Σ(2j+1)P_j over the j < n with n−j odd, and |P_j| ≤ 1.0067 there (`legendre`). So |P_n′| ≤ 1.0067·n(n+1)/2. This gives 13.7u·D_x²/x_h (as D_x(D_x+1)/2 ≤ D_x²), (12.14T₁μ+2.4)u·D_t(D_t+1)/t_h, and for the two factors in ρ and z together 25.8T₁q(q+1)u·far/h. The factor t of the integrand errs by (24.1T₁μ+2.1)u ≤ (6.03T₁μ+0.6)u·D_t(D_t+1)/t_h relative to t_max, because t_max ≥ 2t_h and D_t(D_t+1) ≥ 2. The two t-parts: (18.2T₁μ+3)u·D_t(D_t+1)/t_h.
5. *Phase.* |dΦ/dR| = βR/(r_c²+R²) ≤ 1.001βν/far; with step 3 the position gives 24.1T₁ν·|w|βu. y = (R/r_c)²: the quotient errs by 2u, y by 5u, so log(1+y) by ≤ 5u·y/(1+y) ≤ 5u·log(1+y), plus 4u for the function, u for the product with β/2, and 3u each for the products with i and w: ≤ 16.1u·|w|(β/2)·log(1+y) ≤ 16.3u·|w|β·log(1+far/r_c), by 1+y ≤ (1+R/r_c)². An error ε of wΦ changes e^(iwΦ) by ≤ |ε|·(1+10⁻⁷). |w| ≤ w_K where C ≠ 0; where C = 0 both sides are 0.
6. *Size.* s²(1+x) ≤ 32/27 < 1.1852 (at x = 1/3), s² ≤ 1, sx+s³ ≤ 1.155. So the integrand is at most 1.1852·1.0067⁴·cf·t_max·S ≤ 1.2174·cf·t_max·S in dR dθ. The weights of each rule add up to 2, so with half·(hi−lo)/2 the total length is (θ₁−θ₀)·|hi−lo|, and |hi−lo| ≤ ℓ+2e. So the sum of the moduli over all nodes is ≤ 1.2174·cf·t_max·S·(θ₁−θ₀)(ℓ+2e) = 0.6087·B·(1+2e/ℓ).
 *t above t_max.* Up to 2e outside the ring t exceeds t_max by a relative 2e/R_(i+1) ≤ 2·10⁻⁵ at most, because R_(i+1) ≥ 10·10⁻³ (first break in t, see Assumes). The number 1.2174 is larger than 1.1852·1.0067⁴ by a relative 9·10⁻⁵ and pays this.
 *2e/ℓ is small.* The first part of κ ≤ 4·10⁻⁸ gives t_h ≥ 3.5·10⁻⁷(μ+0.1), as D_t(D_t+1) ≥ 2 (:508). The width of the ring is 2t_h(R_i+L₀)(R_(i+1)+L₀)/L₀ ≥ 7·10⁻⁷(μ+0.1)y with y = R_n+L₀, because R_n ≤ R_(i+1) for a cell K that meets the ring (:86). With μ = far·L₀/y² this is 7·10⁻⁷(far·L₀/y+0.1y) ≥ 7·10⁻⁷·2√(0.1·far·L₀) ≥ 1.4·10⁻⁶√far. The diagonal of K is ≥ 1.7. As far ≤ 8.5·10⁴, 2e/ℓ ≤ 5·10⁻⁴ and uT₁·far/ℓ ≤ 3·10⁻⁵. With the error found in step 7, |m̂| ≤ (0.6091+0.64κ+31·3·10⁻⁵)B < 0.62·B.
7. *The other errors, relative to this bound.* Sines and cosines in s²(1+x), s², sx+s³: the sum of the moduli of the two partial derivatives is ≤ 4.072, so 11u·4.072 ≤ 44.8u. The operations of :725-731: ≤ 7u. Exponential 16u, product with it 16u. The factor `angular` 6u, `jac` 9.5u. The two test functions 2·(5.7·90+2)u = 1030u, their product with each other and with `jac` 2u. Sum ≤ 1132u. The sums over the degrees and the recurrences: 5.7D(D−1)+D+1 ≤ 5.7D² for each direction (`legendre`, (P)). The sum over the nodes: N_uN_v·u by (P). With steps 4 and 5 each line of the table is at most 13.7/16 of the allowed one. (Least room after x: the last line, at most 0.65.) The error in units of B is therefore ≤ 0.6087·(1+2e/ℓ)·(13.7/16)·κ(1+10⁻¹⁰) ≤ 0.53κ + 10⁻¹⁹·far/ℓ (e = 1.0028·10⁻¹²·far, κ ≤ 4·10⁻⁸). The width by step 2: ½·1.2174·48T₁u·far/ℓ ≤ 29.3T₁u·far/ℓ. Together ≤ 0.64κ + 31uT₁·far/ℓ.
8. *Lost products.* There are at most 4·10⁴ nodes. At each node the inner sums and the other products lose at most 2·10⁴ amounts of η (most in :716: for each of 61 degrees a sum of 61 terms). All factors that follow, with 1/t_h, 1/x_h, 1/h times the squares of the degrees ≤ 6·10⁷ and `jac`·tests ≤ 1.2·10¹⁰ and L₀, r_c, β from (L), are ≤ 10²⁰·max(1,S). So the loss is ≤ 8·10²⁸·η·max(1,S) < 10⁻²⁹⁴·max(1,S).
9. *Order of the arrays* (by reading). The nodes are numbered with θ first, in `fit` and in `tests` alike. In `tests` the degree in ρ comes before the one in z, so (a,b) has the place a(q+1)+b. `moments` is turned to (label, component, (a,b)), the order of `m`. f(t)·R² = L₀²t and the norm 2√(ρ_hz_h) are as in *Computes*.
10. *Not finite.* If m̂ is finite, then by (P) all factors in the three matrix products are finite; the steps above hold for them. If one is not, it goes through the products and sums into m, since ∞·0 is "not a number". Eq·S goes into em in the same way. ∎ (given the contracts named above)

**In Lean** (`ProjectedMomentsContract.lean`; the steps for one node are in `ProjectedMomentsSteps.lean`, `ProjectedMomentsNode.lean`, `ProjectedMomentsBounds.lean`, `ProjectedMomentsTable.lean` and `ProjectedMomentsOne.lean`). `defect.projected.piece_moments` (`ProjectedMomentsFrame.lean`) is lines 685-744 for one piece and one label: the numbers m̂ for all components and all (a,b). `piece_moments.contract`: if m̂ is finite, then |m̂ − m\*| ≤ B·(0.64κ + 31u·T₁·far/ℓ) + 10⁻²⁹⁰·max(1,S) and |m̂| ≤ 0.62·B + 10⁻²⁹⁰·max(1,S). κ and T₁ are the exact numbers of `rounding_per_bound.contract`, and m\* is written out (`ruleX`). All roundings, the losses near 0 and the case "not finite" are in it: steps 1 to 8 and 10 of *Why*. So the comparison of the constants with κ is proved. Some constants of the steps are a little larger there (sine and cosine 11.31u, a side (25.21·T₁−19)u·far, the width 50.42·T₁u·far) and still fit. `piece_moments.exists_result`: there is a result. *Assumed, as hypotheses:* the held numbers and the limits (L) (`Held`), with T₁ ≤ 10³+10⁻³, κ ≤ 4.001·10⁻⁸ and N_uN_v ≤ 4·10⁴ (the tests (L) are on the held T₁ and κ, which are wrong by at most 10⁻¹¹ of themselves); nodes and weights of the rules as in `gauss_on_card`, each weight between 10⁻¹⁰ and 2, their sums 2; |w| ≤ w_K or S = 0, and |w| ≤ 10¹². *By hand* (`Geometry`, `Lengths`): that the exact points of the rule leave the ring and the cells as little as steps 4 and 6 say, by the contract of `ring_pieces`. *Left out:* step 9, and the additions into m and em (:745-748), which are in `projected_defect.contract`. No example meets all hypotheses together.

**Read a second time** (30 December 2026). The proof by hand was done again step by step against the source, and its constants were calculated again with exact fractions or many digits: all hold, no error.

**Used by.** `projected_defect` (:670).

**Open.** Nothing.

## `norm_bound_holds` (lines 755-774)

Exact; it supplies the first property of `gram_factors`. The arguments are a square matrix L of doubles and a double σ (`size`). It forms M = σ²·I − L·Lᵀ in fractions, without rounding, and eliminates symmetrically without exchange of rows. It returns False if a pivot is negative, or if a pivot is 0 and the rest of its row is not. Otherwise it returns True.
**Assumes.** Nothing. An infinite entry or "not a number" cannot be made a fraction; Python then raises an error, and there is no result.
**Concludes.** True or False; no argument is changed. If True, then M ≥ 0 as a quadratic form, that is ‖L‖₂ ≤ |σ|. Here σ > 0. If False, the caller stops (:806).
**Why.** M is symmetric, and each step keeps it symmetric. After a step with pivot p > 0, M is a square plus the remaining form. If p = 0 and its row is 0, the variable does not occur. So if no step fails, M is a sum of squares with coefficients ≥ 0. ∎
**Used by.** `gram_factors` (:806). **Open.** Nothing.

## `defect_bound_holds` (lines 777-796)

Computed with balls of 300 bits; it supplies the second property of `gram_factors`.

**Assumes.**
- L is a square matrix of n rows of doubles, n ≤ q+1; r₀, r₁ and `defect` are doubles. *Caller `gram_factors` at :812.* Nothing is assumed about their values.
- Arb: each ball contains the exact result, and a comparison is true only if it holds for all numbers in the balls (*standing assumption*). Doubles become balls without rounding.

**Concludes.** True or False; no argument is changed. If True, then ‖I − L·Γ·Lᵀ‖_F ≤ |`defect`|. Here Γ is the exact matrix of the form ∫ρ·p_i·p_j dρ on [r₀,r₁] for the n first orthonormal Legendre polynomials: Γ_ii = (r₀+r₁)/2, Γ_{i,i+1} = (r₁−r₀)/2·(i+1)/√(4(i+1)²−1) with i = 0, 1, …, and 0 elsewhere. If an entry is "not a number", the result is False. If False, the caller stops.

**Computes.** The sum of the squares of all entries of I − LΓLᵀ, as a ball, and the comparison with `defect`² as a ball. Global value: 300 bits, set in the function itself.

**Why.** ρ = (r₀+r₁)/2 + (r₁−r₀)/2·X with X ∈ [−1,1], and X·P_i = ((i+1)P_{i+1} + i·P_{i−1})/(2i+1). Normalise. The rest is the contract of Arb. ∎

**Used by.** `gram_factors` (:812).

**Open.** Nothing.

## `gram_factors` (lines 799-814)

**Assumes.**
- 0 ≤ r₀ < r₁. *Caller `projected_bound` at :852; test `defect/projected_stage.py:34-35`.* Also r₁ ≥ 5/4. *Test :423, in every part.*
- 2 ≤ q ≤ 10. *Tests `defect/projected_stage.py:39` and :416.*
- `jacobi` is the symmetric matrix of order q+2 with entries k/√(4k²−1) beside the diagonal, each up to 3u relatively, and exact zeros elsewhere. *Caller :834-836: a root and a quotient.* `shapes` has the numbers (q+1,q), (q+1,q+1), (q,q+1). *Caller :840.*
- r₁ ≤ 10¹⁰⁰. *Test :422: all box numbers ≤ 6·10⁴.*
- A norm by NumPy is not negative; the one used for `defect` may also be +∞ or NaN. *Specification: the norm at :804 is the largest singular value (document of NumPy, `linalg.norm`, `ord` = 2), and a singular value is not negative; the norm at :807 is the root of a sum of squares.*

**Concludes.** Four outputs; no argument is changed.
1. `gram`: a matrix of order q+2 with entries ≥ 0. Each entry equals the entry of the exact matrix Γ of `defect_bound_holds` up to 6u relatively.
2. `inverses`: three matrices L of doubles, of orders q+1, q+1 and q. The two numbers `size` and `defect` satisfy for each L: ‖L‖₂ ≤ `size`, and ‖I − LΓLᵀ‖_F ≤ `defect` < 10⁻⁶, with Γ exact and cut to the order of L. So each L is invertible.
3. `size` < 900.

If a test fails or the factorisation of NumPy fails, there is no result, and the merge of the stage stops. That the matrices L are triangular or near an inverse factor is not claimed, and nobody needs more than 2.

**Computes.** `gram` = (r₀+r₁)/2·I + (r₁−r₀)/2·`jacobi`, rounded. L = inverse of the Cholesky factor, by NumPy; this is a proposal. `size` = the largest norm by NumPy, times UP. `defect` = the largest norm of I−L·`gram`·Lᵀ by NumPy, plus 10⁻¹²·`size`²·r₁. Both numbers are proposals. The tests at :806, :809 and :812 decide, for each of the three L.

**Why.** 2 is what `norm_bound_holds` and `defect_bound_holds` conclude; "not a number" fails at :809. For 3: 10⁻¹²·`size`²·r₁ ≤ `defect`·(1+4u) < 10⁻⁶·(1+4u), so `size`² < 10⁶/r₁·(1+4u) ≤ 8·10⁵·(1+4u). For 1: r₀ ≥ 0, so nothing cancels in r₀+r₁; the difference r₁−r₀ has one rounding. ∎

**In Lean** (`Audit/defect/projected.lean`). `gram_factors.contract`: conclusions 1 to 3 for every result; `jacobiOff_close`: the entries as the caller builds them are within 3u, for q ≤ 10. *Assumed:* the items above. L may be any doubles. Of the two norms of NumPy only the last item above is assumed. `norm_bound_holds` is modelled as exact elimination, `defect_bound_holds` as a test with a ball that contains the sum of squares. *Left out:* that Γ is the Gram matrix of the polynomials, and the building of the array `jacobi`. The example that gives a result is for q = 0, outside the range 2 to 10.

**Used by.** `projected_bound` (:852), once for each cell K that is not skipped.

**Open.** Nothing.

## `projected_bound` (lines 817-891)

**Notation.** As in `projected_defect`. For a cell K and a label let P_{K,(n,l)} be the orthogonal projection, in L² with ρ dρ dz on K, onto the fields (φ_ρ, φ_φ, φ_z) whose components are polynomials of degrees (q, q−1), (q, q), (q−1, q) in (ρ, z) and that have divergence 0 when multiplied by exp(i·n·m·φ). Put
T(F)² = 4π·Σ_K Σ_{(n,l), n≤n_max(K)} τ_|l|·fac_K·mult·‖P_{K,(n,l)}(F·e^(iwΦ))‖².
Here |l| ≤ l_max, the last index of the table, and of each pair (j,l), (−j,−l) only one label is taken. τ_|l| is the double of the table. The page of `defect/projected_stage.py` calls this norm S(F₀).

**Assumes.**
- `parts` are the 8 results of `projected_defect` for p = 0, …, 7, each with its conclusion. *Caller `_merge` at `defect/projected_stage.py:106-108`. All parts have the same options and the same data: tests `defect/projected_stage.py:95-96`.* Each polar cell that meets a cell K was treated exactly once. *Test :822.* Numbers come back unchanged from the store: *contract of `Store.get`, `driver/store.py:194-210`.*
- `cells`: the same as for `projected_defect`. *Caller `defect/projected_stage.py:105`, tests `defect/projected_stage.py:33-42`. That the merge read the same data files as the parts is not tested here, but at `final.py:322-323`.*
- F₀ = 0 on polar cells without a plan. *Contract of `plan_centre_cell`, as in `projected_defect`.* On polar cells that meet no K, nothing is needed.
- The number of pairs (cell K, label) is at most 2³¹−600. *Memory: each part makes one array with 3(q+1)² ≥ 27 complex numbers of 16 bytes for each pair (:491), on one card. With 2³¹−599 pairs this would be more than 9.2·10¹¹ bytes.*
- Contract of `gram_factors`.
- Sums and matrix products of NumPy are sums in some order; a complex product may be formed from four real products or from three (*specification: `Assumptions.md`, section 5, bounds (C1) and (C2)*). The modulus of a complex array (:829) has a relative error of at most 8u (*L7; source of NumPy 2.5.5*); by the table below far more would do. `y` of the least-squares routine is a proposal; nothing is assumed about it.
- Each non-zero product τ_l·fac_K is at least 2⁻¹⁰²², and its double is finite. *Data check `checks/data_conditions.py:1604-1628`, clause `tauNormal`, demanded at `checks/side_conditions.py:690, 710, 738`.* That twice this double is finite (mult = 2) is **not** supplied: the clause tests the exact product, not the rounded one (remark on the page of `checks/data_conditions.py`, `finite_tau_faults`). If it were infinite, no wrong bound would come out, see *Not finite* below. For these data the largest product is about 400.
- An upper limit for τ_|l|·fac_K, needed for the products that are lost. *No line tests it; for these data the largest is about 400, see Open.*
- For the size of the weights of the nodes: (M) the last break before 1 in the state's mesh in t is ≥ 1/2. *No line tests it; true for the state file of this data, see Open.* The other sizes are tested for the state (*data check `defect/ranges.py:45-93`, called at `defect/ranges.py:302`*).
- At :867 the squares of the three norms are powers of NumPy numbers and go to the C function `pow` (`Audit/Common/Assumptions.md`, section 8, L7). ‖C‖_F enters only the term 10⁻¹²·size·‖C‖_F·‖y‖, which needs 1.6·10⁻¹³ of the factor 10⁻¹². So a square that is wrong by one half would still do. *Tested in the certified run: the three matrices were formed again by the program's own statements for all 2,548 cells and every n up to the order of the cell, on the same model of processor; the squares of their norms were compared in fractions, also for the 32 doubles on each side of each norm, since a matrix product enters; largest error 0.5 units in the last place to two digits (`Audit/Common/Sources.md`, "Check of single powers at the numbers of the certified run").*

**Concludes.** Output: a dictionary. The arrays of the caller are not changed. The number `xN` =: X is what counts:

**T(F₀) ≤ X + a₀**, where fac_K in T is without the factor 1+2⁻²², and a₀ is the loss by products that are too small for a double. Let τ\* be the largest τ_|l|·fac_K. `final.py:573` adds 10⁻²⁰ to x_π. All losses in this inequality are in a₀, so the 10⁻²⁰ has nothing else to pay.
- Under (M) alone: a₀ ≤ 10⁻⁶²·√max(1,τ\*). The 10⁻²⁰ pays this if τ\* ≤ 10⁸⁰.
- Under (M′): a₀ ≤ 10⁻¹²⁰·√max(1,τ\*), paid if τ\* ≤ 10¹⁸⁰. (M′) says: no K meets the last ring of polar cells, and each cell in x that does not end at 1 has a half length of at most 4 times its distance from 1.

With τ\* ≤ 400.0002, the number of the certified run, a₀ is below 3·10⁻⁶¹ under (M) and below 3·10⁻¹¹⁹ under (M′).

The other eight entries (`fitted_rows`, `fit_residual`, `other_rows`, `rows_unfitted`, `torus_error`, `mesh_norm`, `without_divergence`, `rule_allowance`) are only recorded (`defect/projected_stage.py:121`). Nobody uses them, and nothing is claimed.
Cells with em = 0 in all rows are skipped (:849). There G has moments below 10⁻²⁶⁰, and this is part of a₀. Rows with n > n_max(K) are skipped and have weight 0. If a polar cell is missing or occurs twice, there is no result.
*Not finite:* "not a number" and infinity go through all sums, also when multiplied by the weight 0. `np.minimum` at :870 passes "not a number" on. At :879 Python's `min` returns the second argument only if it is smaller, so "not a number" in the first is returned. An infinite first argument is replaced by the second, which is a valid bound by itself. If only the second is "not a number", the first is returned, and this is a valid bound by itself, too. At the end `defect/projected_stage.py:115` asks for a finite number ≥ 0.

**Computes.** *Exact object:* T(F₀) ≤ hypot( min( T(G) + A, A₀ ), A₁ ), where A², A₀², A₁² are 4π times the exact sums 2, 3, 4 of `projected_defect` over all parts. *Steps:*
1. m = sum of the 8 arrays, em = sum of the 8 numbers + 10⁻¹²·max|m|, maximum over the components and (a,b).
2. For each K: `gram_factors`. The equation "divergence 0" for the coefficients c of φ is C_ρc_ρ + i·n·m·c_φ + C_zc_z = 0. Here C_ρ = (2/(ρ₁−ρ₀))·(D·Γ) ⊗ I and C_z = Γ ⊗ (2/(z₁−z₀))·D, cut to the degrees, and D is the matrix of the derivative of orthonormal Legendre polynomials. The order q+2 of Γ is needed because ρ·p_q has degree q+1.
3. v = the three vectors L·m^i, one below the other; A = the three matrices L·C_iᴴ, in the same way; y = a least-squares solution of A·y ≈ v. e₀ = `size`·em·√(length of v).
4. plain = (‖v‖·UP+e₀)²/(1−`defect`). reduced = ‖v−Ay‖·UP+e₀+10⁻¹²·`size`·‖C‖_F·‖y‖. kept = min(plain, reduced²/(1−`defect`)).
5. S₁ = (4π·UP·Σ kept·weight)^½, weight = τ_|l|·fac_K·mult. S₂, S₃, S₄ in the same way from the sums `fit_residual2`, `unfitted2`, `other_rows2` of all parts. X = hypot(min(S₁+S₂, S₃), S₄)·UP.

*Comparison of the allowances:*

| source | needed | allowed | line |
|---|---|---|---|
| L·m, in units of `size`·√length·max\|m\| | 4.1·10⁻¹⁵; with three real products 2.6·10⁻¹⁴ | 10⁻¹² | :829 |
| A and A·y, in units of `size`·‖C‖_F·‖y‖ | 4.5·10⁻¹⁴; with three real products 1.6·10⁻¹³ | 10⁻¹² | :869 |
| the sum over all pairs (K, label) | (N+80)u, N ≤ 2³¹−600 | 2⁻²² | `defect/projected_stage.py:43` |
| all other sums | below 4·10⁵ roundings | 10⁻⁹ | :675-677, :875, :879 |

**Why.** *(a) Splitting.* T² is the sum over |l| ≤ l_proj plus the sum over the larger |l|. The projection P does not increase the norm, and the cells K are disjoint up to sets of area 0. W_c is at least the weight of (K, label) for every K that meets c in a set of positive area. So a sum of the weights times ∫_K|H|² is at most Σ_c W_c∫_c|H|². With H = F₀ this gives the second part, and √(first part) ≤ A₀. On the first part T is a seminorm, so it is ≤ T(G)+T(F₀−G) ≤ T(G)+A. Polar cells without a plan have F₀ = G = 0. By :822 the parts together have each c once.
*(b) The equation "divergence 0".* Let p_j be orthonormal for dρ on [ρ₀,ρ₁]. ρ·p_j has degree ≤ q+1, so it is Σ_k Γ_kj·p_k with k ≤ q+1, Γ the matrix of `defect_bound_holds` of order q+2. From P_j′ = Σ(2k+1)P_k over k < j, j−k odd, follows p_j′ = 2/(ρ₁−ρ₀)·Σ√((2j+1)(2k+1))·p_k; this is D. ρ·div φ·exp(−i·n·m·φ) = ∂_ρ(ρφ_ρ) + i·n·m·φ_φ + ρ∂_zφ_z has degree ≤ q in ρ and in z. Its coefficients are C_ρc_ρ + i·n·m·c_φ + C_zc_z, with C_ρ, C_z as in *Computes*; the shapes (q+1,q), (q+1,q+1), (q,q+1) are the degrees of the three components. C_φ = i·n·m·I, so C_φᴴ = −i·n·m·I as at :862.
*(c) One pair (K, label), exact.* Let φ have divergence 0 and coefficients c^i, and μ^i the exact moments of G. ⟨G,φ⟩ = Σ_i μ^i·conj(c^i). L is invertible (`gram_factors`). Put c^i = (Lᵀ⊗I)d^i. Then ⟨G,φ⟩ = Lμ·conj(d), and ‖φ‖² = Σ (d^i)ᴴ(LΓLᵀ⊗I)d^i ≥ (1−`defect`)|d|². The equation of (b) becomes Aᴴd = 0, so ⟨G,φ⟩ = (Lμ−Ay)·conj(d) for every y. Hence ‖PG‖ ≤ (‖Lm−Ay‖ + ‖L(μ−m)‖)/√(1−`defect`), and ‖L(μ−m)‖ ≤ `size`·√length·max|μ−m|. y = 0 gives `plain`.
*(d) Merge of the parts.* The sum of 8 numbers m_p errs by ≤ 7.1u·Σ|m_p| < 10⁻¹³·Σ|m_p|, and `projected_defect`, item 1, pays this in each part. em has 8 sums, the product and the modulus (8u) in it, all ≥ 0; the factor 1−10⁻¹⁰ of item 1 pays them. So for the exact sums |μ−m| + 0.99·10⁻¹²·max|m| ≤ em + 8a₁.
*(e) v and A.* L⊗I has at most q+1 ≤ 11 numbers ≠ 0 in a row; zeros cost nothing. Each part of an entry of v errs by ≤ 11.01u·Σ|L||m|. ‖ |L| ‖₂ ≤ ‖L‖_F ≤ √11·`size`. So v errs by ≤ 36.6u·`size`·√length·max|m| = 4.1·10⁻¹⁵·(…), and the 0.99·10⁻¹² of (d) in e₀ pays it. *C:* D has 1.1u, Γ 6u (`gram_factors`), the sum of ≤ 11 numbers ≥ 0 11u, the two divisions 3u: each entry within 22u. *A:* so A differs from L·C_iᴴ, with exact C, by ≤ (22+36.6)u·`size`·‖C‖_F in ‖·‖_F. *A·y:* at most (q+1)² = 121 complex products, 242 real ones in each part: error ≤ √2·242.1u·‖A‖_F·‖y‖ ≤ 342.4u·`size`·‖C‖_F·‖y‖. Together ≤ 402u = 4.5·10⁻¹⁴ in units of `size`·‖C‖_F·‖y‖. The term with 10⁻¹² pays it: its own roundings are < 700u relative.
*The same with three real products* (`Assumptions.md`, section 5; any order of the sums). L is real, with ≤ 11 numbers ≠ 0 in a row, so by (C2) an entry of v errs in modulus by ≤ 3·23.01u·Σ|L||m|, and v by ≤ 69.03u·√11 ≤ 229u = 2.6·10⁻¹⁴ in the units above; 0.99·10⁻¹² pays it. A differs by ≤ (22+229)u. A·y has two complex factors and ≤ 121 terms: by (C1) ≤ √10·(3·121+2)·1.0001u ≤ 1155u. Together ≤ 1406u = 1.6·10⁻¹³, and 10⁻¹² = 9007u pays it. (A second reader did this count again and found the same.)
*(f) Norms and squares.* The length of v is ≤ 3·121−22 = 341. ‖v‖ and ‖v−Ay‖ have ≤ 350 roundings, UP pays them and the subtraction. The roundings that UP does not cover (in e₀, the sums, the square, 1−`defect`, the quotient, the weight and its product with `kept`) are fewer than 80 in each term. So kept·weight ≥ (1−u)⁸⁰·weight·‖PG‖², up to the loss.
*(g) The long sum.* N ≤ 2³¹−600 numbers ≥ 0, in any order: the factor is ≥ (1−u)^(N+80). The weight has the factor 1+2⁻²². (1+2⁻²²)(1−u)^(2³¹−520) ≥ 1, because log(1+2⁻²²) ≥ 2⁻²²−2⁻⁴⁵ and (2³¹−520)·u·(1+u) ≤ 2⁻²²−519u, while 2⁻⁴⁵ = 256u. So S₁ ≥ T(G) up to the loss.
*(h) The end.* UP in 4π·UP pays π, the sums of 8 numbers, the products and the roots; UP at :879 pays the two sums and `hypot` (< 1 ulp, L10). E₂ = 0. Hence S₁+S₂ ≥ T(G)+A, S₃ ≥ A₀, S₄ ≥ A₁ up to the losses, and X ≥ T(F₀)−a₀.
*(i) Skipped cells.* em[K] = 0 in all rows: no moment of G is above 10⁻²⁶⁰ there (`projected_defect`, item 1); see *Loss* 3. Rows with n > n_max(K) have weight 0. ∎ (given the contracts named above, the assumption (M) and the estimate of a₀ in *Loss*)

*Loss.* A product that is too small for a double errs by at most η/2 < 2.5·10⁻³²⁴ besides its relative error. Let w̄ ≥ 1 be a bound for the stored weights of the nodes. X grows with S₁, …, S₄ at most as fast as their sum, so the losses of S₁ and S₂, or of S₃, and of S₄ add up.
1. *Number of terms.* A rule has at most 136 nodes in each direction (`fit_residual`, Assumes). The index of a key is ≤ 100 (`defect/ranges.py:80`), so at most 401² labels are used on a polar cell. There are at most 34,056 polar cells (`projected_defect`, Assumes). With three components this gives fewer than 3.1·10¹⁴ terms in each of S₂², S₃², S₄².
2. *S₂, S₃, S₄.* A term is a square, times a weight ≤ w̄, times a factor ≤ 2.01·τ\*. Each of the three products can lose η/2, and the later factors multiply this. So the sum loses less than 5·10⁻³⁰⁹·w̄·max(1,τ\*), and after 4π and the root each of S₂, S₃, S₄ loses less than 3·10⁻¹⁵⁴·√(w̄·max(1,τ\*)). The numbers under the square are themselves too small by at most 3·10⁻³⁰⁹ (`fit_residual`, `centre_harmonics`). By the triangle inequality this adds less than 10⁻³⁰⁰·√(w̄·max(1,τ\*)).
3. *S₁.* For one row on K the bound of ‖PG‖ is too small by less than 10⁻¹⁵⁹. The largest part comes from the squares inside the norms at :866-869: at most 682 lost squares under a root give 5·10⁻¹⁶¹. The moments are uncertain by a₁ ≤ 10⁻¹⁹⁸ in each of 8 parts, times `size`·√length < 1.7·10⁴. Products lost inside A are multiplied by |y|; the term 10⁻¹²·`size`·‖C‖_F·‖y‖ ≥ 3·10⁻¹⁵·‖y‖ pays them (in Lean: `ProjWeight.lost_in_A`, `entry_one`, `size_low` in `Common/ProjectedWeights.lean`; a lost entry of at most 10⁻²⁰⁰ is assumed there) (`size` ≥ 1/300, because ‖Γ‖ ≤ ρ₁ ≤ 6·10⁴; ‖C‖_F ≥ 1, because C_ρ has an entry 1). With fewer than 2³¹ rows S₁ loses less than 3·10⁻¹⁵⁴·√max(1,τ\*). A cell that is skipped because em = 0 adds less than that by far: its moments are below 10⁻²⁶⁰, and the inverse factor of the exact Γ has a norm ≤ 21. (*This norm.* Γ has order n ≤ 11. Its eigenvalues are (ρ₀+ρ₁)/2 + (ρ₁−ρ₀)/2·x_k with the zeros x_k of the Legendre polynomial of degree n (*mathematics: the Jacobi matrix of these polynomials*), and 1+x_k ≥ 2/(n(n+1)) ≥ 1/66, by step 2 of *The exact rule* under `gauss_on_card`, which does not use that N is even. With ρ₀ ≥ 0 and ρ₁−ρ₀ ≥ 6/5 each eigenvalue is ≥ 0.6/66 > 1/441.)
4. The weights τ·fac·mult lose nothing, because they are 0 or ≥ 2⁻¹⁰²² (Assumes). The remaining products are single ones. So **a₀ ≤ 10⁻¹⁵²·√(w̄·max(1,τ\*))**.
5. *Size of a weight.* It is at most ω_i·L₀³·(1−t_i)⁻⁴·(1+2e_t/om_t(t_i)) times ω_j·(1+2e_x/om_x), up to a factor 1+10⁻¹⁰, with Gauss weights ω ≤ 1 and the majorant errors e of `chebyshev_majorant` (page `orbit/tables.md`). The powers for |F₀|² are k_t ≤ 2, k_s ≤ 6, k_d ≤ 6, k_y ≤ 2, k_v ≤ 2, read off `orbit/defect_program.py:39-48, 134-215`. The least powers are taken with e₀ = e₁ = k_q = 0; larger ones give smaller k. Suppliers: e₀, k_x, k_q ≥ 0 by the test `data/read.py:385`, e₁ ≥ 1 by `data/read.py:429-433` (page `data/read.md`, `close`, item 8). A second and a third count by program for these lines gave the same numbers. (With e₁ ≥ 1 even k_s ≤ 4; the larger 6 is used.) e is at most the bound for the ellipse with ρ = 1.2, if this one is usable. If it is not, no larger one is, and there is no result. Let [a,b] be the cell, ℓ its half length.
   - *Rings before the last.* The refinement gives b ≤ 2a (or a = 0 and k_t = 0) and 1−a ≤ 1.5(1−b), up to rounding. So ℓ ≤ 1/6. The zeros of d have an imaginary part of size L₀r_c/(L₀²+r_c²) ≥ 0.04987, and the ellipse has the half height 0.1834·ℓ ≤ 0.0306. So they keep a distance ≥ 0.0192 from it, and e_t/om_t ≤ 9·10²² on the cell. With 1−t ≥ 10⁻⁵ the radial weight is ≤ 2·10⁴⁹.
   - *The last ring under (M).* Now ℓ ≤ 1/4, the distance is ≥ 0.004, k_s = 0, and e_t/om_t ≤ 3·10²⁹. A node has 1−t ≥ 10⁻⁵/273² (136 nodes). The radial weight is ≤ 2·10⁷⁵.
   - *In x.* If b = 1 then k_y = 0, and the factor is below 40. If b < 1, the majorant contains 1/E² with E ≈ 1−b−ℓ/60. Exactly, E = 1−b−(b−a)(M−2⁵²)²/(2⁵⁴M), where M/2⁵² is the double 1.2 and M < 2⁵³. The breaks are 0 or ≥ 4·10⁻⁴ up to rounding, so they are multiples of 2⁻⁶⁴. So 2⁵⁴·2⁶⁴·M·E is a whole number. As E > 0, E ≥ 2⁻¹⁷¹, and the angular weight is ≤ 4·10¹⁰⁴. Under (M′) E ≥ 0.93·(1−b), 1−a ≤ 9·(1−b), and the angular weight is ≤ 4·10³.

   So w̄ ≤ 10¹⁸⁰ under (M) and w̄ ≤ 10⁵⁶ under (M′). With 4 this gives the two bounds. *In Lean (`Common/ProjectedLoss.lean`): items 1 and 2 `ProjectedLoss.count`, `ProjectedLoss.three_products`, `ProjectedLoss.square_sum`, `ProjectedLoss.values_short`; item 3 `ProjectedLoss.row_slack`, `ProjectedLoss.kept_sum`; items 2 to 4 `ProjectedLoss.total`, `ProjectedLoss.a0_le`; item 5 `ProjectedLoss.binary_gap`, `ProjectedLoss.ring_weight`, `ProjectedLoss.last_ring_weight`, `ProjectedLoss.node_weight_M`, `ProjectedLoss.node_weight_M'`, `ProjectedLoss.a0_M`, `ProjectedLoss.a0_M'`. The sizes that item 5 takes as given are in `Common/ProjectedWeights.lean`: the bounds of e_t/om_t are `ProjWeight.radial_error` and `radial_error_last`; the radial weights `radial_weight`, `radial_weight_last`; the angular weights `angular_weight_M`, `angular_weight_M'`, `angular_weight_end`. They assume that e is at most (1+10⁻¹⁰) times the bound for the ellipse with ρ = 1.2. They are not joined with items 1 to 5 into one theorem.*

**In Lean.** The function is `defect.projected.projected_bound` (`ProjectedBoundProg.lean`). `projected_bound.contract` (`ProjectedBoundMain.lean`), for 2 ≤ q ≤ 10 and a finite result X: X ≥ 0 and √(Σ τ_|l|·c) ≤ X + a₀ with numbers c ≥ 0, where for a pair (K, label) with n ≤ n_max(K) c = 4π·fac_K·mult·‖P‖², and a₀ = 2ℓ + 10⁻¹⁴⁰·√max(1,τ\*). Here ‖P‖ is the least norm of the functional of the exact moments of F₀ on the fields with the exact equation and the exact Γ, and ℓ is the loss in each of the three sums S₂, S₃, S₄, a hypothesis. `projected_bound.contract_run` (`ProjectedBoundExample.lean`): a₀ ≤ 10⁻²² under τ\* ≤ 10⁸⁰ and (M), where the bound w̄ ≤ 10¹⁸⁰ under (M) and ℓ ≤ 4·10⁻¹⁵⁴·√(w̄·max(1,τ\*)) are hypotheses. The sharper bound of *Concludes* is by hand. That the exact Γ is at least 1/441, so that its inverse factor has a norm ≤ 21 (*Loss*, 3), is proved: `gram_low` (`ProjectedGramLow.lean`). The Lean proof uses only `size` ≥ 1/1000. `Common/ProjectedLoss.lean` and `Common/ProjectedWeights.lean` have separate theorems on parts of *Loss*; the join with this contract is the next paragraph; the hypotheses listed below are those of `contract` and `contract_run`.

`ProjectedBoundJoin.lean` joins the parts of *Loss*: `projected_bound.contract_joined` has a₀ ≤ 10⁻²² under τ\* ≤ 10⁸⁰ with no separate hypothesis on ℓ or w̄: the bound of the weights is now part of `Short`. Each of the three sums of `projected_defect` is given term by term (`Short`: at most 3.1·10¹⁴ terms, weights ≤ 10¹⁸⁰, the losses of *Loss* 2), and `ProjectedLoss.values_short` and `square_sum` give the loss. In `Short` the loss of a node has a factor 1.01, and at most 10¹¹ products outside of the sum over the nodes lose η/2 each; both are paid by the step from 3 to 4 in 4·10⁻¹⁵⁴·√(w̄·max(1,τ\*)). `node_weight` gives the bound 10¹⁸⁰ of one weight of the last ring from `radial_weight_last`, `plus_error` and `node_weight_M`; it takes the bounds of e/om (`radial_error_last`, `angular_weight_M`) as given. The bound of the Gram matrices (*Loss*, 3) is no hypothesis: the statement `GramBound` is proved from `gram_low` (`gram_bound`), and `contract` uses `gram_low` itself. *By hand:* that the run's three sums have the terms of `Short` (so (M), used by `node_weight`, stays an assumption about the mesh: `LIMITS.md` row 34).

*Hypotheses of `projected_bound.contract` and `contract_run` that stand for proofs by hand:*

| hypothesis | what it says | who supplies it |
|---|---|---|
| `moments` | conclusion 1 of `projected_defect`, for the pairs with n ≤ n_max(K) | `projected_defect.contract` |
| `fitted_sum`, `unfitted_sum` | conclusions 2 and 3 of `projected_defect` together with step (a) | `projected_defect.short` for rounding and loss, the integrals by hand; *Why* (a) |
| `other_sum` | conclusion 4 of `projected_defect` together with step (a) | the same |
| `stored` | the sums are ≥ 0 | `projected_defect` |
| ℓ in the three sums | what products that are too small for a double cost | *Loss*, 2 |
| `page_weights`, `page_loss` (only `contract_run`) | the size of the weights, and ℓ | *Loss*, 2 and 5 (by hand) |

*Assumed about the run and the data:* the number of pairs is ≤ 2³¹−600; the tests on the boxes, on the rounded sides (5/4 ≤ RN(ρ₁−ρ₀), as :423 tests it); fac_K ≤ 1, τ_l ≥ 0, each product τ_l·fac_K is 0 or ≥ 2⁻¹⁰²²; mult is 1 or 2; n·m ≤ 10⁶ (no line tests an upper limit of n_max; for these data n_max ≤ 31 and m ≤ 20); the norms of NumPy are ≥ 0.

*Not in Lean:* that ‖P‖ is the norm of the projection; step (b), that the equation says "divergence 0"; step (a), that T splits into these terms; the test :822 and the lists of polar cells; the entries that are only recorded (:876-890). The example that meets all hypotheses has all numbers 0, so its one cell is skipped, and no example runs a pair that is not skipped.

**Used by.** `_merge` (`defect/projected_stage.py:108`). There X·(1+10⁻¹⁵) becomes a decimal number with 18 digits, x_π (`defect/projected_stage.py:117`). `final.py:573, 581` uses it for the rows of the defect. So an X that is too small would make the bound N′ of the certificate too small.

**Open.**
- **Not in Lean.** *Conclusions 1 to 4 of `projected_defect` are hypotheses* of the Lean contract. `projected_defect.contract` and `projected_defect.short` have their form, but no theorem joins them with it, and they have hypotheses of their own (page `projected_defect`, *In Lean*).
- **Not in Lean.** *Steps (a) and (b) of* Why *are not in Lean:* that the norm of the theorem is the norm of the projection of the page, that the equation is "divergence 0", and that T splits into the terms of the pairs.
- **Not in Lean.** *The loss by products that are too small for a double* (*Loss*, 2, 4 and 5): `contract_joined` derives it from sums given term by term (`Short`). `projected_defect.short` proves the rounding part of `Short`; that the terms are those of the run, and that they bound the integrals, is by hand. The bound a₀ ≤ 10⁻⁶²·√max(1,τ\*) of *Concludes* is by hand.
- **Not in Lean.** The Lean contract assumes n·m ≤ 10⁶. No line tests an upper limit of n_max; for these data n·m ≤ 620.
- **[warning]** No line gives an upper limit for the numbers τ_|l|·fac_K. Products that are too small for a double are lost, and nothing watches them in this stage. The loss in X is at most a constant times the root of the largest product τ\*. The data check `checks/data_conditions.py:1626` only asks that twice the largest product is below 2¹⁰²⁴. The factors fac_K are ≤ 1 (`count/count.py:143`, demanded at `count/count.py:235` and `final.py:215`), so only the table τ_l lacks a limit; `final.py:579-580` limits the products formed with the other table, the row weights of the count. If the two tables are equal, all products are ≤ 400·(1+2⁻¹⁹) (`final.py:212`, `checks/clauses.py:22, 347`); the clause `tauNormal` only records whether they are (`equal_to_tau_rows`, `checks/data_conditions.py:1642-1647`). By the estimate under *Loss*, τ\* ≤ 10⁸⁰ is enough under (M), and τ\* ≤ 10¹⁸⁰ under (M′). *The certified run stays far below the limit, by a copy of its data:* the largest table entry is 400.0002 and the largest factor is 1. The number `tau` of the certified run is the same (`LIMITS.md`, section 0 and row 28). The program does not test it.
- **[warning]** (M): no line tests that the last break before 1 in the state's mesh in t is ≥ 1/2 (`defect/ranges.py:56-58` gives only that the last cell has a width ≥ 10⁻⁵ and that the first break is ≥ 10⁻³). Without it the ellipse for the last ring can come very near to a zero of d. Then the weights there have no limit from this estimate. The point is empty if no K meets the last ring. *This data keeps it* (`LIMITS.md`, section 0 and row 34): the header of the state file (SHA-256 beginning f3711f5a) has L₀ = 50, r_c = 105 and the last break 0.99983. So the last ring begins at R = 3·10⁵, but all K lie in R ≤ 8.5·10⁴ (test :422). In x the half lengths are at most 3.1 times the distance from 1. So (M) and (M′) hold for this file. The program does not test them.

## Other functions

| function | lines | class | |
|---|---|---|---|
| `edge` | 65-73 | part of `ring_pieces` | value of a side at an angle |
| `reciprocal` | 156-159 | part of `log_majorant` | 1/z for a disc |
| `bernstein_log` | 162-166 | part of `log_majorant` | logarithm of the ellipse through a disc |
| `disc_product` | 169-171 | part of `log_majorant` | product of two discs |
| `log_majorant.side` | 184-188 | part of `log_majorant` | a side as a disc |
| `centre_harmonics.as_columns` | 316-317 | part of `centre_harmonics` | reorders an array |
| `centre_harmonics.upper` | 340-343 | part of `centre_harmonics` | upper end of the ball of a weight |
| `projected_defect.radial_length` | 565-566 | part of `projected_defect` | ℓ·UP in step 5 |
| `projected_defect.normalised` | 581-582 | part of `projected_defect` | factors (2a+1)/2 of the fit |
| `piece_moments.side` | 699-702 | part of `piece_moments` | a side at the nodes |

There is no glue, and no function that is never called. No whole function is a proposal, but five numbers inside functions are. The test or the reason that decides:
- The cuts of the rings (:472-474): each number of cuts from 1 to 16 is allowed; `cell_pieces` tests the order. The array of log1p of :472 also enters w_cap (:518); nothing bounds its error, and no bound rests on it.
- The wanted accuracy of the rules (:523): the error number E of `piece_rules` counts, not the wish.
- The fit C (:632): `fit_residual` bounds the rest for each C.
- The inverse factors, `size` and `defect` (:803-808): tests :806, :809, :812.
- The least-squares vector y (:864): the bound holds for each y.
