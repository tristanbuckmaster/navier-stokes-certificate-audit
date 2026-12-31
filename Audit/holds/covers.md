# holds/covers.py

Two tools for estimates on a square cell B of the half plane. First: B is cut along a polar mesh, and each part is covered by *pieces*. A piece is the image of the square [−1,1]² under an explicit map Φ, which is analytic. Second: *discs* in the complex plane, with an arithmetic that keeps them large enough. With them the map Φ and everything built on it is bounded on complex neighbourhoods of [−1,1].
The results go to `holds/enclosures.py` (stage `holds`), to `models/cell_models.py` (stage `cell_models`) and to one data check, `checks/data_conditions.py`.

**Rounding.** u = 2⁻⁵³. RN is rounding to the nearest double. A line number without a file belongs to this file.

**Mesh and box.** Points of the half plane are (ρ,z), and R = √(ρ²+z²). The box is B = [r₁,r₂]×[z₁,z₂]. The mesh has knots 0 = t₀ < … = 1 and 0 = x₀ < … = 1 and a length L₀. The exact radii are R_i = L₀t_i/(1−t_i). The mesh cell is M_ij = {R_i ≤ R ≤ R_{i+1}, x_jR ≤ z ≤ x_{j+1}R}.

**Curves.** A curve is a pair (kind, c), read as a function of v. Kind 0: c. Kind 1: c·v. Kind 2: √(c²−v²), only for v ≤ c. In polar pieces also kind 3: c/cos v, and kind 4: c/sin v.

**Rows.** A piece is stored as a row of 11 numbers: i, j, kind, a, b, the lower curve lo (two numbers), the upper curve hi (two numbers), u₀, u₁. At first u₀ = 0 and u₁ = 1. The callers later halve [a,b] or [u₀,u₁].

**The map Φ of a row** on [−1,1]². Put v = (a+b)/2 + s₁(b−a)/2, y = (u₀+u₁)/2 + s₂(u₁−u₀)/2 and w = lo(v) + (hi(v)−lo(v))·y. Kind 0: (ρ,z) = (w,v). Kind 1: (ρ,z) = (v,w). Kind 2, *polar*: (ρ,z) = (w cos v, w sin v). The numbers in the row are taken as exact. The image of a whole row (u₀ = 0, u₁ = 1) contains all points with a ≤ v ≤ b and lo(v) ≤ w ≤ hi(v).

**Discs.** The pair (c,r), c complex and r real, *encloses* z if |z−c| ≤ r (`Audit/Common/Words.md`, section 2). It encloses z *with reserve* if |z−c| ≤ r − 10u|c|. If r is +∞ or not a number (NaN), the pair claims nothing. In this file r is never negative and never −∞.

**Range monitor** (`arith/range_monitor_torch.py`). Its function `disc` counts an event if an entry of an array is below 2⁻³⁰⁰ but not 0. Called with its second argument it looks only at the other end: it counts an entry above 2²⁰⁰ that is finite. For a single number of Python it counts if the number is finite, not 0 and outside [2⁻³⁰⁰, 2²⁰⁰]. ∞ and NaN pass. All events must be 0: `holds/merge.py:155` with `holds/stage.py:74`, `models/stage.py:201-202`, `final.py:241-243`. The functions that use discs run with the watcher off (`holds/enclosures.py:284`, `models/cell_models.py:447`), but `disc` counts all the same.

## `boundary_value` (lines 26-31)

**Assumes.**
- The kind is 0, 1 or 2. *Caller: `_cover_interval` (:130, :131, and :38) takes curves from the lists made at :97-107. `holds/enclosures.py:538-545` reads rows after the test "no polar piece" (:448, in the same call of `cell_errors`). `checks/data_conditions.py:424` can also meet kinds 3 and 4, but only in polar rows, and these make the check fail (:459-460).*
- For kind 2: 2⁻⁵⁰⁰ ≤ c ≤ 2⁵⁰⁰, so that c² does not underflow or overflow. *Caller: `pieces`: a circle has a radius ≥ 9·10⁻¹³ (test :78-79).*
- 0 ≤ v and 0 ≤ c, no overflow. *Caller: `pieces` concludes 0 ≤ a ≤ b and finite numbers below 10¹⁵ on its rows of kind 0 and 1.*

**Concludes.** One output, a double.
- Kind 0: exactly c. Kind 1: RN(cv).
- Kind 2 and v < c: a number l′ ≥ 0 with |l′² − (c²−v²)| ≤ 4.01u·c². If also v ≤ 0.8718c and l = √(c²−v²), then |l′−l| ≤ (1.005c²/l+l)u, so its relative error is ≤ 5.2u.
- Kind 2 and v ≥ c: −∞. For v = c the exact value would be 0. If c or v is NaN, also −∞.

That the pieces cover the box needs nothing about the accuracy of this value; see `_cover_interval`. The relative error is used by `weights_of_pieces` in `holds/enclosures.py` and by the data check.

**Computes.** For kind 2: RN√( RN( RN(c²) − RN(v²) ) ). The number under the root is ≥ 0, because v < c and rounding keeps the order.

**Why.** The three roundings under the root cost ≤ (c²+v²+l²)u = 2c²u, up to terms in u²; the root adds 2ul² to the square, and l² ≤ c². For v ≤ 0.8718c we have l² ≥ 0.2399c². The error under the root changes the root by ≤ c²u/l, and the root itself is rounded with ≤ lu. The factor 1.005 pays the products of errors. The relative error is ≤ (1.005/0.2399+1)u < 5.2u.

**Used by.** :38, :130, :131; `holds/enclosures.py:538, 539, 541, 542, 545`; `checks/data_conditions.py:424`.

**Open.** Nothing.

## `_origin_pieces` (lines 55-67)

This function makes the pieces of a mesh cell M_0j for a box that has the origin as corner: i = 0, r₁ = z₁ = 0.

**Assumes.**
- 0 ≤ x_a < x_b ≤ 1, where x_a = x_j and x_b = x_{j+1}. *Caller: `pieces`, from its assumption on the knots.*
- The held number `outer` is finite and ≥ R₁. *Caller: `pieces` (:86).*
- r₂ = z₂ > 0. *Data check: `assembly/index_checks.py:239-241` compares, in fractions, every box of the cell list with the square given by its level and its two integers (`assembly/skeleton.py:143-147`); `count/assembly.py:143-144` demands a pass. Concluded in `Audit/assembly/index_checks.md`, `check_skeleton_cells`.*
- For the cover: the held arc sine errs by at most 9·10⁻¹⁴, the held atan2, cosine and sine by at most 10⁻³. For the conclusion "Size": these four and the arc cosine have a relative error ≤ 100u. *Specification: `Audit/Common/Assumptions.md`, section 8, L10 (≤ 3u); manual and source of the GNU C library.*

**Concludes.** No returned value. It appends rows (0, j, 2, a, b, lo, hi) to the list and changes nothing else. For the new rows:
- The curve lo is the constant 0. The curve hi has kind 0, 3 or 4. The intervals [a,b] follow each other without gap from asin(x_a) − 10⁻¹³ to asin(x_b) + 10⁻¹³, up to the error of the arc sine.
- hi is defined on all of [a,b]: for kind 3 cos v ≥ 0.7 there, for kind 4 sin v ≥ 0.7.
- The images of the new rows together contain B ∩ M_0j. This includes the origin, and with every angle: for each v from asin x_a to asin x_b there is a row with a ≤ v ≤ b and lo(v) = 0.
- **Size.** Every point of the image of a new row has −2·10⁻¹³·r₂ ≤ ρ, z ≤ r₂(1+1500u). So the coordinates 2ρ/r₂ − 1 and 2z/z₂ − 1 in the box have modulus ≤ 1+4·10⁻¹³. In other words: r|cos v| and r|sin v| are ≤ r₂(1+1500u) for each v in [a,b] and 0 ≤ r ≤ hi(v).
- **Next to the axis.** Let μ be the held arc sine of z₂/`outer`, for z₂ < `outer`. (i) Each mark other than the two ends and μ is ≤ π/2 − 1/400. (ii) z₂/sin v ≤ `outer`·(1+6u) for μ ≤ v ≤ π/2 + 2.1·10⁻¹³. So a row with a ≥ μ whose hi has kind 0 or 4 has hi ≤ `outer`·(1+10⁻¹³)(1+8u) on [a,b]. *For (i): `outer` ≤ 200(r₂+z₂), test :87. For (ii): error of the arc sine ≤ 4u, L10.*

The first angle can be slightly negative and the last slightly above π/2, both by at most 2.1·10⁻¹³. So a point of a polar piece can have ρ or z slightly below 0. `param_map` hands this on. Its caller must allow it (`models/cell_models.py:218, 228`).

**Computes.** The set {R ≤ R₁, R cos v ≤ r₂, R sin v ≤ z₂, asin x_a ≤ v ≤ asin x_b} in polar coordinates.
1. Marks: the two ends, moved outward by 10⁻¹³; the angle of the corner (r₂,z₂); the angles where the circle of radius `outer` meets the sides ρ = r₂ and z = z₂, if it does. Marks outside the two ends are dropped, equal ones count once.
2. For two neighbouring marks, m = RN((a+b)/2). Of the three numbers `outer`, r₂/cos m, z₂/sin m the least decides which curve is hi: `outer`, r₂/cos v or z₂/sin v. If m ≤ 0, the third is not considered.
3. The constant of hi is multiplied by 1 + 10⁻¹³ (≈ 900u, against 2u of rounding).

**Why.** *(In Lean, on a model of the function: `Audit/Common/OriginPieces.lean` and `OriginPiecesSize.lean`, `holds.covers.OriginPieces.cover`, `cover_row`, `defined`, `size` (upper bounds), `axis_curve`, `axis_mark`. That every mark below the last is ≤ π/2 − 10⁻⁸ is a hypothesis there.)* On B ∩ M_0j each of the three curves is an upper bound for R. So any choice covers. The choice matters only for hi being defined. The held corner angle is a mark if it lies between the ends, so [a,b] lies on one side of π/4 up to e = 10⁻³. At the upper end m < π/2, so cos m > 0: every mark below hi is ≤ π/2 − 1.4·10⁻⁸, because 1−x_a ≥ 10⁻¹², and z₂ < `outer` gives z₂/`outer` ≤ 1−u. Kind 3 is chosen only if the held cos m ≥ the held sin m, so m ≤ π/4 + 1.5e. On the lower side then b ≤ π/4 + e; on the upper side a ≥ π/4 − e and b ≤ 2m − a ≤ π/4 + 4e. So cos v ≥ 0.7 on [a,b]. Kind 4 in the same way.

*Size.* Now all errors are ≤ 100u, and hi carries a factor ≤ 1+902u. We have 0 ≤ w ≤ hi(v) and r₂ = z₂.
- Kind 3: ρ ≤ r₂(1+902u). The choice at m gives tan m ≤ 1+202u, so m ≤ π/4+101u. The held corner angle is π/4 up to 79u and not strictly between a and b. If it is ≥ b, then b ≤ π/4+79u. If it is ≤ a, then b ≤ 2m−a+2u ≤ π/4+283u. So tan b ≤ 1+570u and z ≤ r₂(1+1475u). Kind 4 in the same way, with ρ and z exchanged.
- Kind 0, only if chosen, so `outer` ≤ √2·r₂(1+110u). If r₂ ≥ `outer`, nothing is to show. Otherwise put q = r₂/`outer` ≥ 0.707. The held angle θ of the crossing with ρ = r₂ has cos θ = q up to a relative 81u, and it is not strictly between a and b. If θ ≤ a, then cos v ≤ q(1+81u). If θ ≥ b, then cos b ≥ q(1−81u), while the choice at m gives cos m ≤ q(1+102u). The cosine is concave here, so cos a ≤ cos m + (cos m − cos b) + 2u ≤ q(1+290u). So ρ ≤ r₂(1+1200u). In the same way for z, with the sine and the crossing with z = z₂.
- Below: the ends pass 0 and π/2 by at most 1.1·10⁻¹³ + 100u·π/2 < 1.3·10⁻¹³, and w ≤ r₂(1+10⁻¹²) near these ends.

*(In Lean, on the same model: `Audit/Common/HoldCoverEnds.lean`. `ends_cover`, `ends_size` give the two ends from the held arc sine; `size_below` is the lower bound of "Size"; `axis_hi` is the bound for hi in a row with a ≥ μ.)*

*Next to the axis.* (i) The other marks are the corner angle, π/4 up to rounding, and the held arc cosine of q′ = RN(r₂/`outer`). As r₂ = z₂, :87 gives q′ ≥ (1−4u)/400. Then arccos q′ = π/2 − arcsin q′ ≤ π/2 − q′ − q′³/6, and q′³/6 > 2·10⁻⁹ pays all errors. (ii) Let q′ = RN(z₂/`outer`) and μ₀ = arcsin q′, so μ ≥ μ₀(1−4u). As μ₀·cot μ₀ ≤ 1, sin μ ≥ q′(1−4u) ≥ (z₂/`outer`)(1−5.1u). The sine grows up to π/2. Beyond it, it is ≥ 1−3·10⁻²⁶, and this is larger, because z₂/`outer` ≤ 1−u. The constant of hi has the factor 1+10⁻¹³ with two roundings.

**Used by.** :93. Its rows reach only `models/cell_models.py:608`. The stage `holds` refuses them (`holds/enclosures.py:448`, `checks/data_conditions.py:459-460`).

**Open.** Nothing.

## `pieces` (lines 70-125)

**Assumes.**
- The option is "slivers" or "single". *Test :77. All three callers pass "slivers"; the default "single" is never used.*
- The t knots and the x knots increase strictly from 0 to 1. *For the stage `cell_models`: test `models/cell_models.py:87-89`; NaN fails. For the stage `holds` and for the data check, whose mesh comes from the fields `force_…` and `generator_…`: data check `data/read.py:147-149` (NaN fails), called at :156 and :165 for every scalar that `half_domain` reads (`Audit/data/read.md`, `_t_space` and `_x_half`). That function reads the forces at `adjoint/norms_stage.py:46` and the generators at `adjoint/adjoint_stage.py:62-63`, in other stages of the run. The stage `holds` itself does not test the order. It tests symmetry and ends of the x knots (`holds/enclosures.py:150-151`), and `checks/data_conditions.py:236-243` tests the ends of x, all widths in x and the widths in t of the rings from 3 on.*
- The held radii do not decrease and have a relative error ≤ 3.1u, except the last one. *Caller: the contracts of `Mesh.__init__` (`holds/enclosures.py:98`; the data check uses the same class, `checks/data_conditions.py:408`) and of `StatePolynomials.__init__` (`models/cell_models.py:92`): difference, product and quotient, one rounding each.* That L₀ > 0 needs no supplier: for L₀ ≤ 0 test :84 fails.
- The held `math.hypot` has a relative error ≤ 100u (:81, :82). *Specification: `Audit/Common/Assumptions.md`, section 8, L10: below one unit in the last place.*
- 0 ≤ r₁ < r₂ and 0 ≤ z₁ < z₂. *Data check, in fractions, for every cell of the count: `models/exact_checks.py:236-238`, called at `models/stage.py:255-256` (`Audit/models/exact_checks.md`, conclusion 3 there). The test at :78 looks at moduli only and would let a negative number pass.*
- For a box with r₁ = z₁ = 0 that meets M_0j: r₂ = z₂. *Data check as for `_origin_pieces`.*
- All numbers of the box, the held radii but the last, the x knots x_j and the numbers 1−x_j are 0 or have modulus in [10⁻¹², 10¹²]. *Test :78-79. NaN and ∞ fail.*
- The box lies inside the last radius but one: RN(R(r₂,z₂)(1+10⁻¹³)) < R′_{n−1}. *Test :84. So the ring that reaches to infinity is never used.*
- For each ring used, its outer radius is ≤ 200(r₂+z₂). *Test :87.*
- For each cell used: x_{j+1} ≤ 0.87 in kind 0, x_j ≥ 0.5 in kind 1. *Test :105.*

If a test fails, no caller goes on: `holds/enclosures.py`, `models/stage.py:120-133` and `checks/side_conditions.py:719-720` do not catch it, and the unit is marked as failed (`driver/worker.py:401-409`).

**Concludes.** One output, an array with 11 columns, one row for each piece. Nothing else is changed.
- **(a) Cover.** Let (i,j) be a mesh cell that meets B. Every point of B ∩ M_ij is in the image Φ([−1,1]²) of a row that carries this (i,j). So the images of all rows contain B. No null set is left out. For a row of kind 0 or 1 such a row can be chosen with lo(v) ≤ w ≤ hi(v) at the point (v,w), by the cover of `_cover_interval`; `holds/enclosures.md`, `_quadrature`, uses this.
- **(b) Form of the rows.** u₀ = 0, u₁ = 1. All numbers are finite and have modulus below 10¹⁵ (tests :78, :87). Rows of kind 0 and 1: 0 ≤ a ≤ b, and lo and hi have kind 0, 1 or 2. Rows of kind 2 occur only for i = 0 and r₁ = z₁ = 0, and then as in `_origin_pieces`. For such a box all rows with i = 0 are of kind 2.
- **(c) Circles.** If lo or hi of a row of kind 0 or 1 is a circle of radius c, then b ≤ 0.8702c. So the root is defined, its number is ≥ 0.2427c², and the circle is ≥ 0.4926c on [a,b].
- **(d) Distance from the box.** Call a row of kind 0 or 1 *needed* if there is a point of B ∩ M_ij with a ≤ v ≤ b, where v is its z for kind 0 and its ρ for kind 1. The whole image of a needed row lies in [r₁−ε, r₂+ε]×[z₁−ε, z₂+ε] with ε = 66u(r₂+z₂). On all of [a,b] a needed row has lo(v) − hi(v) ≤ 13u(r₂+z₂); so where lo lies above hi, it is by no more than this. For rows of kind 2 every image, needed or not, has coordinates of modulus ≤ 1+4·10⁻¹³ in the box ("Size" in `_origin_pieces`). Both stay true if [a,b] or [u₀,u₁] is halved later, because the image gets smaller.
- The needed rows and those of kind 2 alone already cover B. This is (a): the row that contains a point of B ∩ M_ij is needed.
- The array has at least one row, because B is not empty.

Not concluded: a piece may stick out of M_ij, two pieces may overlap, and lo may lie above hi. A row that is not needed can stick out of B much farther, by up to about 4·10⁻¹⁰(r₂+z₂) times the slope of a line (one row may be 4·sliver wide, :139).
*What this means for the callers.* `holds/enclosures.py` adds numbers ≥ 0 over the pieces, `models/cell_models.py` takes maxima. So a row that is not needed can only enlarge a bound or stop the run, whatever the values on it are. On a needed row the callers use the values at all nodes, also at those outside B. They must be right there, and for this (d) gives the distance. The tests `holds/enclosures.py:707` and `models/cell_models.py:218` look at the coordinates in the mesh cell M_ij, not at those in the box.

**Computes.** With δ = 10⁻¹³, which is about 900u.
1. *Rings and sectors.* On B the radius R runs from R(r₁,z₁) to R(r₂,z₂), and z/R from z₁/R(r₂,z₁) to z₂/R(r₁,z₂). The held ends are moved outward by the factors 1∓δ. A binary search in the held knots gives the ranges of i and j; both are cut to the mesh. The error of the ends is at most 110u, that of the held radii 3.1u, against 900u.
2. For each (i,j): inner = R′_i(1−δ), outer = R′_{i+1}(1+δ), and s(x) = √((1−x)(1+x)), rounded.
3. If i = 0 and r₁ = z₁ = 0: `_origin_pieces`.
4. *Kind 0*, if RN(x_j+x_{j+1}) < RN√2. Here v = z and the other coordinate is ρ. Lower curves: r₁; the line with slope s(x_{j+1})/x_{j+1}; the inner circle if inner > 0. Upper curves: r₂; the outer circle; the line with slope s(x_j)/x_j if x_j > 0. The variable v runs from max(z₁, inner·x_j) to min(z₂, outer·x_{j+1}).
5. *Kind 1*, otherwise. Here v = ρ and the other coordinate is z. Lower curves: z₁; the line with slope x_j/s(x_j); the inner circle if inner > 0. Upper curves: z₂; the outer circle; the line with slope x_{j+1}/s(x_{j+1}) if x_{j+1} < 1. The variable v runs from max(r₁, inner·s(x_{j+1})) to min(r₂, outer·s(x_j)).
6. All slopes and the ends that come from the mesh are moved outward by a factor 1∓δ. The rounding in them is at most 10u. The sides of the box are exact.
7. If the first end is above the last, there is no piece: the set is empty.
8. *Marks:* the two ends; `inner`, if it lies strictly between them; every held crossing of two curves of different kind that lies strictly between them. Two crossings of a constant, a line and a circle: c₁/c₂, √(c₂²−c₁²), c₂/√(1+c₁²). If the two ends are equal, the interval is one point and is kept.
9. For each two neighbouring marks: `_cover_interval`.

**Why.** On B ∩ M_ij the point (v,y) satisfies all inequalities of step 4 or 5, also after the shifts, because 900u is more than all roundings. The marks have no gap, and `_cover_interval` covers what lies over each interval. For (c), outer circle: v ≤ min(…) ≤ outer·max(0.87, √0.75)(1+δ). Inner circle: `_cover_interval` chooses it only if at the middle of [a,b] it is above the lower line; their held crossing v₀ is a mark, and v₀ ≤ inner·max(0.87, √0.75)(1+δ); so b ≤ v₀(1+40u).

*Proof of (d)*, for kind 0; kind 1 is the same with ρ and z exchanged. The interval in v is inside [z₁,z₂] without error, by the maximum and minimum at :99. So only w counts. Let [a,b] be the interval between two marks from which the row comes, lo and hi its curves, (v\*,y\*) the point of B ∩ M_ij.
1. *lo ≤ hi + 13u(r₂+z₂) on [a,b].* If lo and hi are r₁ and r₂, two lines or two circles, then lo ≤ hi, because v ≥ 0. Otherwise lo − hi is monotone with one zero v₀, or it is negative everywhere (if it were positive everywhere, there would be no v\*). The point satisfies the exact inequalities of M_ij, and the curves were moved outward by 900u, of which rounding takes at most 20u. So v\* lies on the side of v₀ where lo < hi, at a distance of at least 880u relative if a line takes part, and of at least 1700u·c² in v² if a circle of radius c meets a side of the box. The held crossing errs by at most 3.1u relative in the first case and 6.1u·c² in v² in the second. So v\* lies on the same side of the held crossing. This is a mark or lies outside, so it is not strictly between a and b, and all of [a,b] lies on this side. What is left is the error of the held crossing. With a circle it counts at most 6.2u·c, because by (c) a circle is never lower than 0.49 of its radius.
2. *lo ≥ r₁ − 35u(r₂+z₂) and hi ≤ r₂ + 35u(r₂+z₂) on [a,b].* At m, up to rounding, lo is not below r₁. The held crossing of lo with r₁ is not strictly between a and b, and lo is monotone. If the crossing is on the good side, lo ≥ r₁ up to its error. If not, m is within a few u of the crossing, so all of [a,b] is short and near it: 12u·r₁ for a line. For a circle the errors in v² are at most 35u·c², and by (c) this gives 35u·c in lo. (If the inner circle does not reach r₁, it is nowhere above r₁. Then it is not chosen, because for equal values the constant comes first.) The same for hi; an outer circle of radius ≤ r₂ is ≤ r₂ everywhere.
3. *Radii.* The inner circle has radius < r₂+z₂ (:85). The outer one is chosen as hi only if 0.49·`outer` ≤ r₂ up to rounding, so `outer` ≤ 2.04·r₂; in step 1 with lo = r₁ also ≤ 2.04·r₁ where lo > hi.
4. Every w lies between lo(v) and hi(v). So r₁ − 48u(r₂+z₂) ≤ w ≤ r₂ + 48u(r₂+z₂). ∎

As a check the formulas were put into a small separate script, with random boxes and meshes whose lines pass near the corners: 532,183 needed rows left the box by at most 0.96u(r₂+z₂). A script of the second reader gave at most 1.14u(r₂+z₂) on 60,000 others, and for "Size" at most 1405u with library errors of 90u put in.

**Used by.** `holds/enclosures.py:561` (only if the outer corner of the box lies beyond the fourth radius, up to 10⁻⁹: :560), `models/cell_models.py:608`, `checks/data_conditions.py:422` (forms the same rows again and tests them).

**Open.** Nothing in the proof on this page. `covers.lean` has less: the one step of `LEAN_SCOPE.md`, which is (a) for the cells that are not origin cells (`pieces.contract`), with the cover of `_cover_interval` as a hypothesis; `pieces.covers_cover_interval` shows that the program's `_cover_interval` meets it. (b), (c) and (d) have no Lean proof. The origin cells: `pieces.contract_origin` (`coversOrigin.lean`) joins the model of `_origin_pieces` (`Common/OriginPieces.lean`, `HoldCoverEnds.lean`) to `pieces`: for a box [0, r₂]×[0, z₂] with r₂ = z₂, every point of B ∩ M_0j is in the image of a polar row of the result. Its hypothesis `OriginRows` says that the marks of the call `_origin_pieces` are those of that model (ends at the arc sines, every mark below the last ≤ π/2 − 10⁻⁸) and that for each pair of neighbouring marks the call appends a row whose curve `hi` is the one of a row of the model on this pair; an example in the file shows that `OriginRows` can hold.

**Sizes, (b).** *By hand.* u₀ = 0 and u₁ = 1. A constant of a curve is one of: a side of the box, which is 0 or ≤ 10¹² (test :78); `inner` or `outer`, where `inner` < `outer` and `outer` ≤ 200(r₂+z₂) ≤ 4·10¹⁴ (test :87); a slope s(x)/x or x/s(x) times 1 ∓ δ, with s(x) = √((1−x)(1+x)) ≤ 1. A slope s(x)/x is used only for x = x_{j+1} > 0, or for x_j > 0, so x ≥ 10⁻¹² (test :78) and the slope is below 2·10¹². A slope x/s(x) is used only where s(x) > 0, so 1−x ≥ 10⁻¹² (test :78), s(x) ≥ 10⁻⁶ and the slope is below 2·10⁶. The ends a, b of a row of kind 0 or 1 lie in [a, b] of two marks (`_cover_interval.contract`), the marks in [v_start, v_end], and `max`, `min` of :99 and :104 put these inside [z₁, z₂] or [r₁, r₂], so 0 ≤ a ≤ b ≤ 10¹². In a polar row |a|, |b| ≤ 2 and the constant is `outer` or r₂ times 1+δ. So every number of a row is below 10¹⁵, which is what `param_map` assumes (`param_map.Sizes`).

## `_cover_interval` (lines 128-162)

**Assumes.** Its only caller is `pieces` (:122), so all suppliers are lines there.
- 0 ≤ a ≤ b, finite. *Caller: neighbours in a sorted list, or one mark taken twice (:117-121).*
- Both lists contain a constant. All constants, slopes and radii are finite and ≥ 0. *Caller :97-107.*
- The radius `inner` is not strictly between a and b. *Caller: it is a mark if it lies strictly between the ends (:110).*
- The upper list contains one circle, of radius `outer`, and b ≤ 0.8702·outer. The lower list contains at most one circle, and inner < outer. *Caller :99, :104, :105; the knots increase.*
- On [a,b] all lower curves are ≤ 200.1(r₂+z₂). *Caller :87, with the ends of v: a lower line times the last v is at most `outer`.*
- tol = RN(10⁻¹³(r₂+z₂)), sliver = RN(10⁻¹⁰(r₂+z₂)) > 0. *Caller :118, :122.*

It is not assumed that no two curves cross inside, and not that the marks are exact.

**Concludes.** No returned value. It appends rows (i, j, kind, a′, b′, lo, hi) to `out` and changes nothing else.
- a ≤ a′ ≤ b′ ≤ b. All new rows have the same two curves: lo from the lower list, hi from the upper list. Both are defined on [a,b].
- **Cover.** Let S be the set of all (v,y) with a ≤ v ≤ b, y ≥ every lower curve that is defined at v, and y ≤ every upper curve. For every point of S there is a new row with a′ ≤ v ≤ b′ and lo(v) ≤ y ≤ hi(v).
- If lo is the inner circle, then b ≤ inner. Let v₀ be the held crossing of this circle with the lower line. If v₀ is not strictly between a and b, then b ≤ v₀(1+40u). *Caller: v₀ is a mark (:111-116).*

This holds for both options and for each way through the function. It may append nothing; then S is empty.

**Computes.** Let m = RN((a+b)/2).
1. lo is the lower curve with the largest held value at m, hi the upper curve with the least. A circle that is not defined at m counts as −∞, so lo is always defined at m.
2. The held *gap* at v: G(v) = RN(lo₋(v) − hi₊(v)). Here a circle is moved to the safe side: the number under the root is changed by ∓10⁻¹⁵c² (9u·c², against at most 5.1u·c² of rounding). Constants and lines are not moved. If lo₋ is not defined, G = −∞.
3. If G(a) > tol and G(b) > tol: nothing is appended.
4. Otherwise, if G(m) ≤ 0 or b−a ≤ 4·sliver: one row with [a,b].
5. Otherwise, option "slivers": as long as G(a) ≤ tol and a < b, append a row that begins at a and has the width sliver, then 8·sliver, and so on, but does not go beyond b; its end is the new a. Then the same from b downwards. The ends of neighbouring rows are the same doubles.
6. At the end the test :162 demands a ≥ b, or G > tol at both ends of what is left. The two loops end only in this way, so the test cannot fail.
7. Option "single" (no caller): one row of width sliver at each end where G ≤ tol; then the test :149 demands G > tol at both ends of the rest.

**Why.**
- *Any choice of lo and hi covers:* S lies in {lo(v) ≤ y ≤ hi(v)}. So only the parts of [a,b] without a row need a reason.
- *G(v) > tol implies lo(v) > hi(v) exactly.* The circles are on the safe side. Where G > 0, the held hi is below the held lo, so both are ≤ 200.1(r₂+z₂). Two lines then err together by at most 401u(r₂+z₂), and tol is about 900u(r₂+z₂).
- *The bound b ≤ v₀(1+40u).* At m the held circle is not below the held line, so m ≤ v₀(1+12u). If b > v₀, then a ≥ v₀, and b = 2m−a up to rounding.
- *The part left out.* g = lo − hi is monotone on [a,b] for each pair that can occur. A constant or a line minus the outer circle grows. A circle minus a constant or a line falls, and so does a constant minus a line. Line minus line is a multiple of v. The inner circle minus the outer circle falls, because inner < outer. So g > 0 at both ends gives g > 0 between them, and there no y satisfies lo ≤ y ≤ hi.

**Used by.** :122.

**Open.** Nothing.

- **[Lean]** `_cover_interval.contract` (`Audit/holds/covers.lean`) has the conclusions above. It assumes more sizes than the list above names (`_cover_interval.Sizes`): all numbers of the curves are at most 2⁴⁰⁰, the radii of the circles are at least 2⁻⁴⁰⁰, and 2⁻¹⁰⁰ ≤ r₂+z₂ ≤ 2¹⁰⁰. In the proof of `pieces.covers_cover_interval` they come from the hypothesis of `pieces.Covers`. That a result exists is shown only for the option "slivers" (no caller uses "single").

## `Disc.__init__` (lines 171-175)

Makes a disc from a computed centre c and a computed radius r.

**Assumes.**
- r ≥ 0, or r is NaN. *Caller: the tables of `grids`, or a radius formed by the functions below, all sums, products and quotients of numbers ≥ 0.*
- The held modulus of c has a relative error ≤ 5.1u if |c| ≥ 2⁻³⁰¹. *Specification: `Audit/Common/Assumptions.md`, section 8, L1 (5u+4u²); source of PyTorch 2.9.1 with the CUDA table for `hypot`.* For c = 0 it is 0, for smaller c ≠ 0 it is neither 0 nor ≥ 2⁻³⁰⁰. If a part of c is not finite, it is +∞ or NaN. L1 states all of this. That c ≠ 0 does not give 0 follows from its error bound for all but twelve numbers, with parts (±η, ±η), (±2η, ±η), (±η, ±2η), η = 2⁻¹⁰⁷⁴; for these it was tried on a card H200 with the libraries of the certified run, and every modulus was above 0.
- No event is counted. *Test: see "Range monitor" above.*

**Concludes.** No returned value. The fields are set: the centre is c, unchanged; the radius is a new number r′.
- If r′ is finite, then c and r are finite, and c = 0 or |c| ≥ 2⁻³⁰⁰(1−6u).
- r′ ≥ r(1+32u) + 35u|c|, and r′ ≥ 10⁻¹⁴⁰(1−u).
- **What the other functions use:** let c₀ be the exact centre and |c−c₀| ≤ 20u|c| + 2⁻¹⁰⁰⁰. If |z−c₀| ≤ r(1+30u), then the new disc encloses z with reserve.
- One number, the modulus of c, goes to the range monitor.

**Computes.** r′ = RN( RN( RN(r + RN(q·|c|′)) · (1+q) ) + 10⁻¹⁴⁰ ), where q is the double nearest to 4·10⁻¹⁵, about 36.03u, and |c|′ is the held modulus.

**Why.** 36.03u(1−5.1u)(1−u)³ ≥ 35u, and (1+36u)(1−u)² ≥ 1+32u. Adding 10⁻¹⁴⁰ does not go below the other summand. What is lost in products below 2⁻¹⁰²² is at most 2⁻¹⁰⁷⁴ each and is covered by 10⁻¹⁴⁰.

**Used by.** :179, :180, :184, :185, :189, :192, :198, :207, :211; `holds/enclosures.py:453`; `models/cell_models.py:405, 406`.

**Open.** Nothing.

## `Disc.__add__` (lines 177-180)

**Assumes.**
- The disc encloses x. The other operand is a disc that encloses y. *Caller: the contracts here; first discs from `grids`.*
- Or the other operand is a real number or real array ô, held for an exact y with |ô−y| ≤ 10u|ô|. If ô ≠ y, the disc must enclose x with reserve. *Caller: y is exact at :268 and :270 (two discs), and for the constants 1, −1, L₀ (`holds/enclosures.py:454, 460, 464, 475`, `models/cell_models.py:409, 416, 419, 420, 422`). It is rounded once at :235 for (a+b)/2 and at :243 for c²; there the first operand is a product of a disc with a number, so it has a reserve. At :236 it is exact, because u₀, u₁ are multiples of 2⁻¹³. A piece that comes here was halved at most 13 times along an axis: the loops have 14 rounds, and the first uses the whole pieces (`holds/enclosures.py:607`, `models/cell_models.py:610` with :52). The pieces that `holds/enclosures.py` keeps were halved at most 12 times.*

**Concludes.** One output, a new disc that encloses x + y with reserve. If its radius is finite, both operands are finite.

**Computes.** Centre RN(c₁+c₂) or RN(c₁+ô), part by part. Radius RN(r₁+r₂) or r₁, enlarged by `Disc.__init__`.

**Why.** The centre errs by at most u|C|, C the new centre. For a rounded ô: |ô| ≤ |c₁| + |C|(1+u), so 10u|ô| ≤ 10u|c₁| + 10.1u|C|. The first part is the reserve of the operand. The second, with u|C| and the new reserve 10u|C|, is below 35u|C|.

**Used by.** :235, :236, :243, :268, :270; `holds/enclosures.py:454, 460, 464, 475`; `models/cell_models.py:409, 416, 419, 420, 422`.

**Open.** Nothing beyond the modulus in `Disc.__init__`.

- **[Lean]** `Disc.__add__.contract` (`Audit/holds/covers.lean`) is the conclusion above for a run without an event. For a number it allows |ô−y| ≤ 10u|ô| + 2⁻¹⁰⁰⁰.

## `Disc.__sub__` (lines 182-185)

**Assumes.** As for `Disc.__add__`, with x − y. *Caller: two discs at :265 and :268. Real numbers: the knots t_i, 1−t_{i+1}, x_j, the sides of the box and 1 (`holds/enclosures.py:463-465, 472, 473`, `models/cell_models.py:422, 423, 430, 431`). They are held exactly, except 1−t_{i+1} for t_{i+1} < 1/2, which errs by u; that disc is thrown away by `select`.*

**Concludes.** One output, a new disc that encloses x − y with reserve. If its radius is finite, both operands are finite.

**Computes.** Centre RN(c₁−c₂) or RN(c₁−ô). Radius RN(r₁+r₂) or r₁, enlarged by `Disc.__init__`.

**Why.** As for `Disc.__add__`.

**Used by.** :265, :268; `holds/enclosures.py:463, 464, 465, 472, 473`; `models/cell_models.py:422, 423, 430, 431`.

**Open.** Nothing beyond the modulus in `Disc.__init__`.

- **[Lean]** `Disc.__sub__.contract` (`Audit/holds/covers.lean`), as for `Disc.__add__`.

## `Disc.__mul__` (lines 187-192)

**Assumes.**
- The disc encloses x. The other operand is a disc that encloses y. *Caller: the contracts here.*
- Or it is a real number or real array ô, held for an exact y with |ô−y| ≤ 20u|y|. *Caller: exact or rounded once at :235, :236, :264, :266; constants formed by at most four operations: 1/r_c², L₀, 1/L₀, the reciprocals of half widths and of sides of the box (`holds/enclosures.py:455-475`, `models/cell_models.py:377-379, 410-423, 430, 431`).*
- The held product of two complex numbers has an error ≤ 16u|c₁c₂|, that of a complex and a real number ≤ 3u|c₁ô|. *Specification: `Audit/Common/Assumptions.md`, section 8, L1, which gives 3u; source of PyTorch 2.9.1.*
- No event is counted. *Test: see "Range monitor". For ô (:191): each entry of an array is 0, ≥ 2⁻³⁰⁰ or not finite; a number of Python is 0, not finite or in [2⁻³⁰⁰, 2²⁰⁰].*

**Concludes.** One output, a new disc that encloses xy with reserve. If its radius is finite, both operands are finite. The case 0·∞ gives a radius NaN, which claims nothing.

**Computes.**
- Two discs: centre c₁c₂. Radius (|c₁|r₂ + |c₂|r₁ + r₁r₂)(1+10⁻¹⁴), each operation rounded, enlarged by `Disc.__init__`.
- Disc and number: centre c₁ô. Radius r₁|ô|(1+10⁻¹⁴), enlarged by `Disc.__init__`.

**Why.** |xy − c₁c₂| ≤ |c₁|r₂ + |c₂|r₁ + r₁r₂. The roundings, with 5.1u for the moduli, cost at most a factor 1−10u, and 10⁻¹⁴ is 90u. For a number: |xy − c₁ô| ≤ r₁|ô| + 20.1u(|c₁|+r₁)|ô|; the part with r₁ is paid by 90u+32u, the part with c₁, together with 3u|C| for the product, by 35u|C|, where 11u|C| remain; the reserve needs 10u|C|. A centre that is not 0 has modulus ≥ 2⁻³⁰⁰, so nothing is lost by small numbers except absolute errors below 2⁻¹⁰⁷⁰.

**Used by.** :235, :236, :243, :264, :265, :266, :268, :269, :270; `holds/enclosures.py:455, 456, 458, 459, 460, 463, 464, 465, 472, 473, 475`; `models/cell_models.py:410, 411, 413, 414, 416, 419, 420, 421, 422, 423, 430, 431`.

**Open.** Nothing.

- **[Lean]** `Disc.__mul__.contract` (`Audit/holds/covers.lean`) is the conclusion above for a run without an event. It assumes also that the discs that go in were made by `Disc.__init__` without an event (`Made`). For a number it allows also ô = 0 with |x·y| ≤ 2⁻⁹⁹⁹.

## `Disc.inv` (lines 194-198)

**Assumes.**
- The disc (c,r) encloses x. The disc was made by `Disc.__init__` with no event: if r is finite, then c is finite and r ≥ 10⁻¹⁴⁰(1−u). *Caller: the contracts here.*
- The held value of 1/c for a complex c with 2⁻³⁰¹ ≤ |c| ≤ 2²⁰¹ has a relative error ≤ 16u. *Specification: `Audit/Common/Assumptions.md`, section 8, L1 (≤ 5u); source of PyTorch 2.9.1.*
- If r is finite, then |c| ≤ 2¹⁰⁰⁰. *Caller: not shown on this page. It follows from the making of the disc if the modulus gives the same result for the same number in two calls: a held modulus +∞ gives an infinite radius there.*
- No event is counted, so |c| ≤ 2²⁰⁰·(1+25u) or |c| is not finite. *Test: `disc` with its second argument (:196). It does not look at small numbers; that c = 0 or |c| ≥ 2⁻³⁰⁰(1−6u) comes from the making of the disc (:173).*

**Concludes.** One output, a new disc. If its radius is finite, then the disc (c,r) does not contain 0, and the new disc encloses 1/x with reserve. If r(1+10⁻⁹) ≥ |c| up to rounding, or c = 0, or c or r is not finite, the radius is +∞ or NaN.

**Computes.** Centre 1/c. Let n be the held |c|·(1−2·10⁻¹⁵); then n ≤ |c|. If n > r(1+10⁻⁹): radius r/(n(n−r))·(1+10⁻¹³), enlarged by `Disc.__init__`. Otherwise +∞. A comparison with NaN is false and gives +∞.

**Why.** |1/x − 1/c| ≤ r/(|c|(|c|−r)), and this grows if |c| is replaced by the smaller n. The roundings cost at most 5u against 900u. n ≤ 2²⁰⁰ excludes that n(n−r) becomes ∞ and the radius 0. n−r ≥ 10⁻⁹n·(1−u) excludes a loss below.

**Used by.** :249, through it :266; `holds/enclosures.py:454, 457, 461`; `models/cell_models.py:409, 412, 417`.

**Open.** Nothing.

## `Disc.sqrt` (lines 200-207)

**Assumes.**
- The disc (c,r) encloses x. The disc was made by `Disc.__init__` with no event: if r is finite, then c is finite and r ≥ 10⁻¹⁴⁰(1−u). *Caller: the contracts here.*
- The held root of a complex c with Re c > 0 and 2⁻³⁰¹ ≤ |c| ≤ 2²⁰¹ is the principal root with a relative error ≤ 16u. *Specification: `Audit/Common/Assumptions.md`, section 8, L1 (≤ 11.4u for Re c > 0); source of PyTorch 2.9.1.*
- If r is finite, then |c| ≤ 2¹⁰⁰⁰. *Caller: not shown on this page. It follows from the making of the disc if the modulus gives the same result for the same number in two calls: a held modulus +∞ gives an infinite radius there.*
- No event is counted. *Test: `disc` with its second argument (:203) for the upper limit, the making of the disc (:173) for the lower.*

**Concludes.** One output, a new disc. If its radius is finite, then Re z > 0 for every z in the disc (c,r), and the new disc encloses the principal root √x with reserve. If Re c ≤ r(1+10⁻⁹) up to rounding, or if c or r is not finite, the radius is +∞ or NaN.

**Computes.** Centre √c. Let p = min(r/|c|, 1). Radius |√c|·(1−√(1−p))·(1+10⁻⁹) + 10⁻¹⁴|√c| if Re c > r(1+10⁻⁹), otherwise +∞; then enlarged by `Disc.__init__`.

**Why.** Put x = c(1+h), |h| ≤ p < 1. The power series of 1−√(1−h) has only positive coefficients, so |√x−√c| ≤ |√c|(1−√(1−p)). Where the radius is used, p ≤ 1−10⁻⁹(1−2u), so the rounding of 1−p and of the quotient changes the bracket by a relative 2.2·10⁻¹¹ at most, against 10⁻⁹. The absolute error of the bracket, ≤ 2.5u, is paid by 10⁻¹⁴ = 90u.

What the minimum does with NaN does not matter: then the comparison is false and the radius is +∞.

**Used by.** :246, through it :265 and :270.

**Open.** Nothing.

## `Disc.cos_sin` (lines 209-211)

**Assumes.**
- The disc (c,r) encloses x. *Caller: :239, the variable v of `param_map`.*
- If c and the held value are finite, the held cosine and sine of c err by at most 9u·cosh|Im c| + 20u|cos c|, or with |sin c|. Nothing is assumed of a value that is not finite. *Specification: `Audit/Common/Assumptions.md`, section 8, L1 (≤ 11u·|cos c| or 11u·|sin c|); source of PyTorch 2.9.1 with the CUDA table.*
- The held real cosh errs by at most 100u relative. *Specification: `Audit/Common/Assumptions.md`, section 3, 1 unit in the last place, from tests.*
- No event is counted. *Test: see "Range monitor".*

**Concludes.** Two outputs, new discs. If the radius of the first is finite, it encloses cos x with reserve; the second in the same way sin x. If cosh overflows, or cos c is not finite, the radius is +∞ or NaN.

The function is applied to all rows. Only rows of kind 2 use the result (:266, :269, `models/cell_models.py:413, 414`). For the others v is a length; for a long interval [a,b] the discs can be infinite there. They are thrown away by `select`, and `disc` lets infinity pass.

**Where the value is used, and what the check of the library functions does here.**
- *Used:* for polar pieces (kind 2) only. There v is an angle: v = s₁(b−a)/2 + (a+b)/2 with a, b in [−10⁻¹², π/2+10⁻¹²]. The centres of the discs for s₁ lie in the ellipses of `grids`, the largest with parameter 14, so their imaginary part is at most (14−1/14)/2 < 6.97. Hence |Im c| ≤ 6.97·(π/4+10⁻¹²) < 5.5, and cosh|Im c| < 123.
- *Not used:* for kinds 0 and 1, where v is a length and |Im c| can be many thousands. In Lean `param_map.cos_sin_unused` (`Audit/holds/coversCosSin.lean`): for such a row, with curves of kinds 0, 1, 2, `param_map` gives discs for ρ, z and R that a program without cosine and sine gives as well. That the callers take the discs for cos v and sin v only for kind 2 is read (`models/cell_models.py:413, 414`; in `holds/enclosures.py` there are no polar pieces, test :448, and the caller drops the triple with them, :453).
- *The check* (`checks/functions/`) compares each finite value with a reference and asks for the bound above. A value that is not finite is refused if |Im c| ≤ 700. If |Im c| > 700 it is accepted without a comparison and counted as "DISCS WITHOUT A CLAIM". By the first point no such value belongs to a polar piece.
- *Second safeguard:* if such a value were taken all the same, `Disc.__init__` gives a centre that is not finite a radius that is not finite (:171-175). Such a disc claims nothing.

**Computes.** Centres cos c and sin c. The same radius for both: (r+10⁻¹⁵)·cosh(|Im c|+r)·(1+10⁻¹³), enlarged by `Disc.__init__`.

**Why.** Between c and x the derivative is at most cosh(|Im c|+r), so |cos x−cos c| ≤ r·cosh(|Im c|+r), the same for the sine. The argument is finite only below 711; its rounding changes cosh by at most 711u, together with the other roundings less than the 900u of 10⁻¹³. The part 10⁻¹⁵ = 9u pays the first part of the error of the library.

**Used by.** :239.

**Open.** Nothing.

- **[Lean]** `Disc.cos_sin.contract` (`Audit/holds/covers.lean`) has the enclosures with reserve, and for a finite radius a bound of the centre, for a run without an event. Its assumption on the library (`torch.ccos`, `torch.csin`) is for a finite argument and a finite value only; `Common.FunctionCheck.csin_line211` gives the same statement for an entry that passed the check or was accepted. The last sentence of "Concludes" (overflow, a cosine that is not finite) is not a Lean conclusion. No run without an event is shown to exist.

## `Disc.upper` (lines 213-215)

**Assumes.** The disc (c,r) encloses x. The disc was made by `Disc.__init__` with no event: if r is finite, then c is finite and r ≥ 10⁻¹⁴⁰(1−u). *Caller: the contracts here.* The modulus is as in `Disc.__init__`.

**Concludes.** One output, a real array q. If q is not NaN, then q ≥ |x|. If c or r is not finite, q is +∞ or NaN. The callers replace such values by +∞ (`holds/enclosures.py:477-481`, `models/cell_models.py:438-442`).

**Computes.** q = (|c|+r)(1+10⁻¹⁴), rounded in each step.

**Why.** |x| ≤ |c|+r. The roundings cost at most 9u, and 10⁻¹⁴ is 90u. By `Disc.__init__` no number here is below 10⁻¹⁴¹.

**Used by.** `holds/enclosures.py:474, 475`; `models/cell_models.py:433`.

**Open.** Nothing beyond the modulus in `Disc.__init__`.

## `Disc.ellipse` (lines 217-220)

For complex x let E(x) = s + √(s²−1) with s = (|x−1|+|x+1|)/2. This is the parameter of the ellipse with foci ±1 through x. So E(x) = |x+√(x²−1)| for the larger choice of the root, and |P_n(x)| ≤ E(x)ⁿ for the Legendre polynomials.

**Assumes.** The disc (c,r) encloses x. The disc was made by `Disc.__init__` with no event: if r is finite, then c is finite and r ≥ 10⁻¹⁴⁰(1−u). *Caller: the contracts here.* The modulus is as in `Disc.__init__`, here for c−1 and c+1. (No call of `disc` looks at these two; a very small one does not matter, because s ≥ 1.)

**Concludes.** One output, a real array q. If q is not NaN, then q ≥ E(x) and q ≥ 1. If c or r is not finite, q is +∞ or NaN; the callers replace this by +∞, as for `Disc.upper`.

**Computes.** S = ((|c−1|+|c+1|)/2 + r)(1+10⁻¹⁴), then q = S + √max(S²−1, 0), rounded in each step.

**Why.** s ≤ (|c−1|+|c+1|)/2 + r. The roundings in S cost at most 10u against 90u, so the held S is ≥ s(1+79u), and s ≥ 1. The held S²−1 is then ≥ s²−1, because s²·157u is more than its two roundings. The last two roundings cost at most 4u·s; they are paid by 79u·s. If S² overflows, q = +∞.

**Used by.** `holds/enclosures.py:471, 472, 473`; `models/cell_models.py:432`.

**Open.** Nothing beyond the modulus in `Disc.__init__`.

## `Disc._select` (lines 222-225)

Exact. From a truth array and two discs a, b it makes a new disc without calling `Disc.__init__`. Entry by entry, centre **and** radius are those of a where the entry is true, and those of b where it is false. So if the chosen disc encloses x, with or without reserve, the new one does too, and nothing of the other disc enters, also not a NaN. Assumption: the shapes can be brought to one common shape. *Caller: masks have one column, one entry for each row of the piece table; a and b have one column for each table disc.* In the class it is also called `select` (:227). Used at :240 (as `pick`, at :263-266, :269, :270), `holds/enclosures.py:462`, `models/cell_models.py:413, 414, 422`.

## `param_map` (lines 230-271)

The map Φ of a row, at several points for each row, with R. It has two modes with two contracts.

**Assumes.** In both modes:
- P has the form that `pieces` concludes in (b) and (c); or it comes from such a row by halving [a,b] or [u₀,u₁]. *Caller: `holds/enclosures.py:561, 597, 624-637`, `models/cell_models.py:608, 620-624`. The halves of [a,b] have ends in [a,b], so (c) stays true. u₀ and u₁ are multiples of 2⁻¹³ in [0,1], see `Disc.__add__`.*

Mode "discs" (last argument 1):
- The two given discs enclose s₁ and s₂. *Caller: `holds/enclosures.py:452-453`, `models/cell_models.py:404-407`, discs from `grids`.*

Mode "numbers" (last argument 0):
- s₁ and s₂ are doubles in [−1,1]. They are taken as exact. *Caller: `holds/enclosures.py:655-659`, nodes of a Gauss rule, tested at :69 against the exact nodes; `models/cell_models.py:660-673`, zeros of Chebyshev polynomials.*
- The real cosine and sine of the card have a relative error ≤ ε = 5.1u where the exact value has a modulus ≥ 2⁻¹⁰²², also near π/2. Where the exact value is below 2⁻¹⁰²², only an absolute error ≤ 3η is assumed, η = 2⁻¹⁰⁷⁴. Only for kind 2. *Specification: `Audit/Common/Assumptions.md`, section 3 and section 8, N11: 2 units in the last place from the correctly rounded value, from tests. Below 2⁻¹⁰²² such a unit is η.*
- Nothing is lost in small numbers. *Range monitor, watcher on: started at `holds/enclosures.py:765` and `models/stage.py:119`; both calls stand outside the parts where it is off.*

**Concludes, mode "discs".** Four outputs: discs for ρ, for z, for R, and a triple: discs for cos v and sin v, and the truth array "kind 2".
- If the radius of the disc for ρ is finite, this disc encloses ρ(s₁,s₂) with reserve. Here Φ is continued to complex s₁, s₂ by the same formulas, with principal roots. The same holds for z and for R = √(ρ²+z²); for kind 2, R = w. All outputs belong to the same s₁, s₂.
- If a radius is finite, then on the whole given discs every root in its formula was taken of numbers with positive real part, and every reciprocal of numbers that are not 0. So the formula is analytic there.
- For real s₁, s₂ in [−1,1] these are the values of Φ itself.
- The discs for cos v and sin v enclose these values. They are meant for kind 2 only.

**Concludes, mode "numbers".** The same four outputs as doubles ρ′, z′, R′, (cos′, sin′, "kind 2"). Let v°, y° be the exact values for the given s₁, s₂, and v′, y′ the held ones.
- |v′−v°| ≤ 1.001u((b−a)|s₁| + |a+b|/2 + |v°|). For a ≥ 0 this is ≤ 2.51u·b. For kind 2 with 0 < a ≤ b ≤ 2a and b−a < 1/10 it is also ≤ 2.05u.
- |y′−y°| ≤ 1.001u((u₁−u₀)|s₂|/2 + y°), and u₀ ≤ y′ ≤ u₁.
- The held curves, compared with the exact curves at v′: a constant is exact; a line l errs by ≤ u·l; a circle l of radius c by ≤ 1.001u(c²/l+l); kinds 3 and 4 by a relative 1.001(ε + 2u). Call these errors e_lo and e_hi.
- With w = lo(v′)+(hi(v′)−lo(v′))y′: |w′−w| ≤ 1.001u·(2y′|hi−lo| + |w|) + 1.001((1−y′)e_lo + y′e_hi).
- Kind 0: (ρ′,z′) = (w′,v′). Kind 1: (v′,w′). Both have R′ = √(ρ′²+z′²)·(1+2.001uθ) with |θ| ≤ 1.
- Kind 2: cos′ = cos v′·(1+εθ₁) with |θ₁| ≤ 1, so cos′ has the sign of cos v′. If |sin v′| ≥ 2⁻¹⁰²², sin′ = sin v′·(1+εθ₂) with |θ₂| ≤ 1; if |sin v′| < 2⁻¹⁰²², only |sin′ − sin v′| ≤ 3η. ρ′ = RN(w′cos′), z′ = RN(w′sin′), R′ = w′. So the numbers belong to the point with the held angle v′ and the held distance w′.
- No root of a negative number is taken. All values are finite. For kind 2 and s₂ > −1 also R′ > 0. Not concluded for kinds 0 and 1: R′ > 0. If R′ = 0 there, the callers' z′/R′ is NaN, and their test that the points lie in the mesh cell fails (`holds/enclosures.py:707`, `models/cell_models.py:218`).

**Computes.** v, y, the two curves, w, and then ρ, z, R, as in the definition of Φ. Each curve is formed for all rows in all five kinds. For a kind that the row does not have, the number under the root or the divisor is replaced by 1, and the result is thrown away.
- In the mode "discs" each step is one of the functions above. A constant c is made as v·0 + c. Three constants are rounded once: (b−a)/2, (a+b)/2 and c². The other numbers of the row are taken as they are held.
- In the mode "numbers" each step is one rounded operation. c² is rounded, too.

**Why.** "Discs": the contracts above, step by step. In the mode "numbers" and kind 2 the cosine of v′ is never below 2⁻¹⁰²², so its relative error holds: |v′| ≤ 2.1, and either |v′| ≤ 1 and cos v′ ≥ 1/2, or v′ is a multiple of 2⁻⁵², and no such number lies within 10⁻¹⁷ of π/2. The three rounded constants meet the conditions of `Disc.__mul__` and `Disc.__add__`: before each sum with a rounded constant stands a product with a number, which has a reserve. "Numbers": For kind 2 with b ≤ 2a the difference b−a is exact, and so are the halvings. With b−a < 1/10 the product with s₁ errs by ≤ 0.05u; a+b < 4 errs by ≤ 2u, which the halving makes u; the last sum is below 2 and errs by ≤ u. Together 2.05u. The circle has the number c²−v² under the root, with an error ≤ 2u·c². By (c) of `pieces` it is ≥ 0.24c². The other lines count roundings.

**Used by.** Mode "discs": `holds/enclosures.py:453`, `models/cell_models.py:407`. Mode "numbers": `holds/enclosures.py:659`, `models/cell_models.py:673`.

**Open.** Nothing new. The mode "discs" rests on the five items under `Disc.__init__`, `Disc.__mul__`, `Disc.inv`, `Disc.sqrt`, `Disc.cos_sin`.

- **[Lean]** `param_map.contract` (`Audit/holds/covers.lean`) joins `disc_contract`, `real_values` and `numbers_contract`. It assumes more than the list above names. "Discs": the two table discs are made without an event, finite, with centre and radius at most 100 (`Given`), and the row has the sizes of `Sizes` (numbers at most 10¹⁵). "Numbers" (`RowsN`): u₀ < u₁ are multiples of 2⁻¹³; the numbers of the curves lie in [0,10¹⁵]; for a circle the radius is at least 2⁻⁴⁰⁰ and b ≤ 0.8702c; for kind 2 the cosine or sine of a curve is at least 0.7 on [a−10⁻¹², b+10⁻¹²]; and the bound 2.05u needs also b ≤ 1.6. R′ > 0 is shown for kind 2 if lo is the constant 0 and hi a positive constant. No run without an event is shown to exist in either mode.

## `ellipse_boundary` (lines 289-293)

Let ρ > 1, A = (ρ+1/ρ)/2, B = (ρ−1/ρ)/2. The ellipse E_ρ is {A cos θ + iB sin θ}.

**Assumes.**
- (ρ,n) is (1.6, 28), (2.2, 28), (3.2, 28), (5, 28), (8, 28), (14, 28) or (2.2, 24). *Caller: `grids` (:328) with ρ from the list :274 (`holds/enclosures.py:450`, `models/cell_models.py:402`), and `ellipse_full` (:315) from :335.*
- NumPy's cosine and sine err by at most 4·10⁻⁶ on [0,π]. *Specification: `Audit/Common/Assumptions.md`, section 8, L7 (≤ 5u); source of NumPy 2.5.5 and manual of the GNU C library. In addition a test of the same tables in fractions, in another process: `models/exact_checks.py:145-163`, called at `models/stage.py:254`.*

**Concludes.** Two outputs, n centres and n equal radii. The discs cover the closed upper arc of E_ρ: for each θ in [0,π] there is a k with |A cos θ + iB sin θ − c_k| ≤ r.

**Computes.** With θ_k = (k+½)π/n: c_k = A cos θ_k + iB sin θ_k, and r = Aπ/(2n)·(1+10⁻¹²), all rounded.

**Why.** Let h = π/(2n) and |θ−θ_k| ≤ h. As B ≤ A, the distance of the two points of E_ρ is ≤ A·|e^{iθ}−e^{iθ_k}| ≤ 2A sin(h/2) ≤ Ah − Ah³/25. So Ah³/25 is left for all errors of the table; for n = 28 this is 7·10⁻⁶·A.

**Used by.** :315, :328; `models/exact_checks.py:151, 169` (tests).

**Open.** Nothing.

## `ellipse_fill` (lines 296-305)

**Assumes.** (ρ,n_x,n_y) is (ρ,10,5) with ρ from the list :274, or (2.2,6,3). *Caller: `grids` (:328, :332). A test of the same tables in fractions, with the growth by `Disc.__init__` included: `models/exact_checks.py:96-128`, called at `models/stage.py:254`.*
- `math.hypot` errs by less than 1 unit in the last place. *Specification: `Audit/Common/Assumptions.md`, section 8, L10.*

**Concludes.** Two outputs, the centres and as many equal radii. The discs cover the closed upper half of the filled ellipse, {x+iy : (x/A)²+(y/B)² ≤ 1, y ≥ 0}.

**Computes.** The rectangle [−A,A]×[0,B] is cut into n_x × n_y equal rectangles. The centres are the middles of those rectangles whose point nearest to 0, measured with (x/A, y/B), lies in the filled ellipse. The radius is half the diagonal of a rectangle, times 1+10⁻¹².

**Why.** Each rectangle lies in its disc, with a room of about 10⁻¹³·A; the roundings are a few u·A. A rectangle that is dropped by exact arithmetic does not meet the half ellipse. If rounding drops one whose nearest point lies on the curve up to a few u, only a neighbourhood of this corner of size a few u·A is concerned. The corner also belongs to the next rectangle towards 0, which is kept, and whose disc has the room.

**Used by.** :328, :332; `models/exact_checks.py:102` (test).

**Open.** Nothing.

## `segment` (lines 308-310)

**Assumes.** n is 4 or 8. *Caller: `grids` (:329, with :277, :278).*

**Concludes.** Two outputs, n centres (complex numbers with imaginary part 0) and n equal radii. The discs cover [−1,1].

**Computes.** The centres (2k+1)/n − 1, without error for these n. The radius (1+10⁻¹²)/n, rounded.

**Why.** The intervals of half width 1/n around the centres fill [−1,1].

**Used by.** :329; `models/exact_checks.py:133` (test).

**Open.** Nothing.

## `ellipse_full` (lines 313-316)

**Assumes.** (ρ,n) = (2.2, 24). *Caller: `grids` (:335, with :279, :281).*

**Concludes.** Two outputs, 2n centres and 2n radii. The discs cover the whole ellipse E_ρ.

**Computes.** The table of `ellipse_boundary`, followed by the conjugate centres with the same radii. No rounding is added.

**Why.** The lower arc is the mirror image of the upper arc.

**Used by.** :335; `models/exact_checks.py:168` (test).

**Open.** Nothing beyond `ellipse_boundary`.

## `grids` (lines 322-340)

Exact, apart from the tables that it puts together. Input: an axis 0 or 1, a parameter ρ, and two truth values, "polar" and "check". Output: two pairs, (centres, radii) for s₁ and (centres, radii) for s₂. Each is one row with the same number G of entries, on the card. The entry with number g in all four belongs together.

*What it covers.* Let X be the filled upper half of the ellipse E_ρ if "check" is true, and its upper arc if not. Let Y = [−1,1]. If "polar" is true and the axis is 0, then Y is the whole filled ellipse E_2.2 if "check" is true, and the whole curve E_2.2 if not. Axis 0: for each s₁ in X and s₂ in Y there is a g such that the disc g of the first pair contains s₁ and the disc g of the second contains s₂. Axis 1: the same with s₁ and s₂ exchanged; then Y is always [−1,1].

*Why.* All combinations of a disc for X with a disc for Y are listed, centres and radii in the same order. The filled ellipse E_2.2 is covered by the table of its upper half and the mirror image.

*Assumptions.* ρ is one of 1.6, 2.2, 3.2, 5, 8, 14. *Caller: both loops run over the list :274 (`holds/enclosures.py:450-452`, `models/cell_models.py:402-404`).* So each table used is in the list :283-286, and that list is tested in fractions (`models/exact_checks.py:178-201`, called at `models/stage.py:254`). The result is kept under the key of all four inputs and handed out again. *No caller changes it: they only expand it and hand it to `Disc.__init__`, which makes new radii.*

*For the callers.* Only the upper half of the ellipse is covered. This is enough because all constants of a row and of the mesh are real: the conjugate point gives the conjugate value and the same bounds. The callers use this. Used at `holds/enclosures.py:452` and `models/cell_models.py:404`.

## Other functions

| function | lines | what it is |
|---|---|---|
| `boundary_value_shifted` | 34-40 | part of `_cover_interval`, step 2: the value of a curve; a circle is moved by 10⁻¹⁵c² under the root |
| `boundary_crossing` | 43-52 | part of `pieces`, step 8: the held crossing of two curves of different kind, or nothing |
| `_cover_interval.gap` | 133-135 | part of `_cover_interval`, step 2: the number G |
| `param_map.col` | 233-234 | part of `param_map`: one column of the table |
| `param_map.const` | 242-243, 254-255 | part of `param_map`: a constant with the shape of v, once for discs and once for numbers |
| `param_map.root` | 245-246 | part of `param_map`: `Disc.sqrt` |
| `param_map.recip` | 248-249, 258-259 | part of `param_map`: `Disc.inv`, or a rounded reciprocal |
| `param_map.curve` | 262-266 | part of `param_map`: one curve of each row at v |
| `clear_caches` | 343-344 | never called |

The marks in `pieces` are proposals as far as the cover goes: `_cover_interval` covers for any marks without gap. They are needed for (c) and to keep the pieces few.
