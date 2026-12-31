# bounds/arb_tables.py

Arb is a library that computes with intervals: a midpoint with many digits and a radius. This file turns an Arb interval into three doubles, a high word h, a low word l and a radius R, such that every number of the interval lies within R of h+l.
It does this for a single number, for a list (the result is an array of balls on the card), and for a table of basis functions. The table keeps only h and l, and one common error bound for all entries.
The results go to `bounds/cell_polynomials.py` and `bounds/traced_modes.py`, and from there into the values of the second model Wˢ at Chebyshev points.

**Notation.** u = 2⁻⁵³, η = 2⁻¹⁰⁷⁴ (the smallest positive double). RN is rounding to the nearest double. κ = 2⁻¹⁰⁴ is the global constant `TABLE_KAPPA` (:13); it is never changed. A ball (h, l, R) *encloses* x in the sense of `Audit/Common/Words.md`, section 2; "small" is used as there. NaN is "not a number".

## `ball_pair` (lines 16-21)

**Assumes.**
- v is an Arb interval, and Arb results contain the exact values. Its upper end, as Arb gives it, is not below any number of the interval. *Specification: `Audit/Common/Assumptions.md`, section 5 (Arb) and section 8, L3 (`mid`, `upper`).* The working precision is not an assumption: with fewer digits only R grows.
- Let y ≥ 0 be a number held by Arb and f the double made from it by Python's `float`. Then f ≥ 0, and if f is finite, |f−y| ≤ max(2u·y, η). *Specification: `Audit/Common/Assumptions.md`, section 8, L3; it says more, namely the nearest double; source of python-flint 0.9.0 and documents of FLINT.* Only the conversion of the radius needs this. h and l may be any doubles.
- Double arithmetic rounds to nearest, also for very small numbers. *Specification IEEE 754; samples are tested at* `arith/float_checks.py:146-156`.
- If h or l is infinite or NaN, then y is infinite or NaN and f is not finite. *Specification: `Audit/Common/Assumptions.md`, section 8, L3; source of FLINT 3.6.0 (`src/arf/sub.c:14-48`, `src/arb/abs.c:14-19`, `src/arb/get_ubound_arf.c:14-21`, `src/arf/get.c:51-61`).* If the middle of v is NaN, h and v−h are NaN. If it is ±∞, h is the same infinity, and the difference is NaN. If it is finite and h = ±∞, then v−h is the other infinity, l is equal to it, and the last difference is NaN. If h is finite, l is finite. NaN and ±∞ pass through the modulus, the upper end and `float`. So a finite R implies that h and l are finite (used by `orbit/tables.py`, `arb_to_ball`, and through it by `orbit/torus.py`, `roots_of_unity`).

**Concludes.** Three outputs h, l, R, all doubles.
1. R is not negative and not −∞. If R is finite, R ≥ 2024η.
2. If h, l and R are finite, then |x−(h+l)| + 2η ≤ R for every number x of the interval v.

Nothing is claimed about the size of l, and h can be infinite or NaN. If `float` gave the nearest double, l would be small by itself; this page does not use that. Both callers test h and l: `ball_vector` and `band_table` hand h and l to `Ball.from_data` (`arith/balls.py:278-283`). The extra 2η is needed twice: for very small h (`ball_vector`), and in the proof of `band_table`.

**Computes.** The exact object is the interval v.
- h = the double made from the midpoint of v, and l = the double made from the midpoint of v−h.
- y = the upper end of |v−h−l|, computed by Arb, and f = the double made from y.
- R = RN(RN(f·(1+8u)) + 2024η). The program writes the last number as the decimal 10⁻³²⁰; the nearest double is 2024η.

**Why.** Let h, l, R be finite and d = |x−(h+l)|. Then d ≤ y, and f is finite.
- *y ≥ 2⁻¹⁰²².* f(1+8u) ≥ (1−2u)(1+8u)y ≥ 2⁻¹⁰²². So its rounded value is ≥ (1−u)(1−2u)(1+8u)y ≥ (1+4u)y ≥ y+2η, as 4u·2⁻¹⁰²² = 2η. Adding 2024η and rounding does not go below this.
- *y < 2⁻¹⁰²².* f ≥ y−η, and the rounded product is ≥ f. The sum with 2024η is below 2⁻¹⁰²¹ and has no error. So R ≥ f+2024η ≥ y+2023η.

R ≥ 2024η always, because the first summand is ≥ 0. If y is infinite or NaN, so is R. ∎

**Used by.** `ball_vector` (:26), `band_table` (:36).

**Open.** Nothing.

## `ball_vector` (lines 24-27)

**Assumes.**
- `values` is a list of Arb intervals with at least one entry. *Caller:* `bounds/traced_modes.py:258-263` and `bounds/cell_polynomials.py:88-90`, one interval for each node; the numbers of nodes are ≥ 1. An empty list would stop with an index error.
- Number i of the list contains the exact number X_i. *Caller: in both files the intervals come from Arb operations on intervals that contain the exact nodes; sections `TileGrid.__init__` and `ChebyshevGrid.__init__` of their pages.*
- `ball_pair` has its contract. *This page.*

**Concludes.** One output, an array of real balls on the card, or no result.
1. If the call returns: all h are finite, |l| ≤ RN(u|h|), and each R is ≥ 0 or +∞. *Test* `Ball.from_data`, `arith/balls.py:278-283`; *NaN fails in each of the three tests.*
2. Ball i encloses X_i, and every other number of interval i, in the full sense of `Audit/Common/Words.md`, section 2, so l is small. *Of the two possible reasons near 0 this page uses the second one there: the test |l| ≤ RN(u|h|) together with R ≥ |x−(h+l)| + 2η (`Encloses.of_rounded_test` in `Audit/Common/Ball.lean`).* If its R is +∞, it claims nothing.

**Computes.** `ball_pair` for each entry, then a copy of the three columns to the card. No further rounding.

**Why.** The distance is conclusion 2 of `ball_pair`. For "l is small" there are two cases. If u|h| is a double, the test gives |l| ≤ u|h|. Otherwise |h| < 2⁻⁹⁶⁹ and |l| ≤ RN(u|h|) ≤ u|h|+η/2. If now |l| > u|h|, then l ≠ 0, so u|h| > η/2. All doubles are whole multiples of η, and R ≥ d+2η by conclusion 2 of `ball_pair`. This is the second case of "small", with w = η. ∎

**Used by.** `TileGrid.__init__` (`bounds/traced_modes.py:258-263`, six arrays), `ChebyshevGrid.__init__` (`bounds/cell_polynomials.py:88-90`, three arrays). The function of the same name in `count/conformity_geometry.py:211` is another one.

**Open.** Nothing.

## `band_table` (lines 30-40)

A *band table* holds numbers T_ok(i): i is a node, o the order (which derivative), and k = 0..d counts the d+1 basis functions that are not zero at the node. `starts`[i] is the number of the first of them.

**Assumes.**
- `rows`[i][o][k] is an Arb interval that contains T_ok(i). There is at least one node, and all nodes have the same numbers of orders and of functions. *Caller: `TileGrid.band`, `bounds/traced_modes.py:340`, the only one; see its section. Nodes with different numbers would not give one array, and the call stops.*
- `starts` are integers below 2³¹, exactly one for each node, in the same order. *Caller: the same line; rows and starts are made from one list `last`* (`bounds/traced_modes.py:304, 333, 340`). *Their size: a start is less than the number of functions of the space, and this is far below 2³¹ by the count in section `TileGrid.coefficient_block` of the page `bounds/traced_modes.md`.* The constructor changes them to 32 bits (`arith/balls.py:736`) and would not notice every number that is too large.
- `ball_pair` has its contract. *This page.*
- The maximum of NumPy hands on NaN. *Specification: NumPy, `maximum` and `max`.*

**Concludes.** One output, a `BandTable` on the card with h, l, the starts, κ and a number `eta`, or no result. Let η₀ ≥ 0 be the smallest number with |T−(h+l)| ≤ κ|h|+η₀ for all entries. Let e* = 0 if |l| ≤ u|h| for all entries, and e* = η/2 otherwise. If the call returns:
1. All h are finite, |l| ≤ RN(u|h|), all starts are ≥ 0, and 0 ≤ `eta` < 10¹⁰⁰. *Tests* `arith/balls.py:278-283` and `:739-741`; *NaN and infinity fail.*
2. |T−(h+l)| ≤ κ|h| + `eta` for every entry. This is what `TileGrid.band` uses.
3. RN(`eta`·(1+8u)) ≥ (1+2u)η₀ + e*. The left side is the number that `band_apply` hands to the card (`arith/balls.py:787`); the kernel `band_kernel` needs this inequality (`arith/kernels/balls.md`, assumptions 3, 4, 7 there).
4. 2 and 3 stay true for a part of the table with the same κ and `eta` (`bounds/traced_modes.py:354-357`), because η₀ and e* of a part are not larger.

The array has the order (o, k, i), as `arith/balls.py:771` reads it.

**Computes.** For each entry (h, l, R) from `ball_pair`:
- y = RN(RN(κ|h|)·(1−8u)): the part of the error that κ pays;
- z = the maximum over all entries of RN(R−y) and 0;
- `eta` = RN(z·(1+8u)).

**Why.** The constructor refuses an h that is not finite. If all h are finite and some R is +∞ or NaN, then `eta` is not finite and is refused. So let all numbers be finite. Put D = |T−(h+l)|−κ|h| for an entry, and X = R−y. RN(κ|h|) ≤ κ|h|+η/2, because κ is a power of two. Hence y ≤ κ|h|+η/2, and by `ball_pair` X ≥ D+(3/2)η. Let `eta`′ be the left side of 3.
- *η₀ > 0.* Take an entry with D = η₀; then X > 0. *If X < 2⁻¹⁰²²*, R−y has no error, and z, `eta`, `eta`′ are all ≥ X ≥ η₀+(3/2)η. As 2uη₀ ≤ 2u·2⁻¹⁰²² = η, this is ≥ (1+2u)η₀+η/2. *If X ≥ 2⁻¹⁰²²*, `eta` ≥ (1−u)²(1+8u)X ≥ X ≥ η₀, and `eta`′ ≥ (1−u)³(1+8u)²X ≥ (1+8u)X ≥ (1+2u)η₀+(3/2)η.
- *η₀ = 0.* 2 is clear, and 3 is clear if e* = 0. Otherwise some entry has |l| > u|h|. Then |h| < 2⁻⁹⁶⁹, κ|h| < 2η, y < 3η, and X ≥ 2024η−3η by conclusion 1 of `ball_pair`. So `eta`′ ≥ RN(X) > η/2. ∎

Here, too, it is not used that `float` gives the nearest double. An entry with |l| > u|h| passes the test only near 0, and then e* in 3 pays for it.

**Used by.** `TileGrid.band` (`bounds/traced_modes.py:340`). `orbit/cell_grid.py:192-193` has the same formula for `eta` in its own text.

**Open.** Nothing.

## `exact_ball` (lines 43-45)

The function returns an Arb interval that contains the double x: it takes x as a fraction p/2ᵏ, which has no error, and gives it to Arb. With 53 bits or more the interval is the point x; all calls use 300 bits, but no caller needs more than "contains". *Assumptions:* x is a finite double; infinity and NaN stop with an error of Python (*specification: Python*). x is a double already, otherwise the first step would round it; *callers:* the breaks of the mesh, which are arrays of doubles (`bounds/cell_polynomials.py:70`, from `bounds/second_model_state.py:137`), L₀ and r_c (`bounds/traced_modes.py:249, 250`, from `data/read.py:204-205`), and the knots 0, 1, −1 of the constant spaces (`bounds/traced_modes.py:178`, from `bounds/second_model_state.py:23`). The local function of the same name in `cells/elimination.py:206` is another one.

## Other functions

There are no others.
