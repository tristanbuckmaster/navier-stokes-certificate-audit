# exterior/labels.py

For a mode with labels (n, l) the energy inequality needs that a quadratic form in two variables is ≥ 0 at every point, after certain losses ("charges") are paid. This file tests this with rounded numbers for modes with |l| ≤ L, where L is the last block of the count.
On each cell K it finds, for each l and each sign of n, a number from which on all |n| pass. Outside the square [0, H₀]² it tests all n. The modes with |l| > L are tested in `weights/tail.py`.
The result is a list of rectangles of labels, called `entries`. It is stored at `exterior/stage.py:40`. The function `uncovered` in `assembly/label_cover.py` tests that these rectangles, those of `weights/tail.py` and the modes in the matrices cover all labels.
All work is NumPy and Python on the processor, in one thread. No card, no streams.

## Notation (used by all sections)

**Rounding.** u = 2⁻⁵³; RN is rounding to nearest. M is the double `UPWARD` = 1 + 90072u, that is 1 + 10⁻¹¹. "Raised" means multiplied by M and rounded. δ is the double of 10⁻¹¹; it lies between 90071u and 90072u.

**Position**, as on the page `weights/tail.md`. r is the distance to the origin, x ∈ [0, 1] the cosine of the polar angle, Q = √(1−x²). The distance to the axis is ϱ = rQ, the height is rx. t = r/(r+L₀), s = 1−t, so r = L₀t/s. A *mesh cell* Z is [t_lo, t_up] × [x_lo, x_up]. A cell K of the count is a rectangle [ϱ₁, ϱ₂] × [z₁, z₂] in distance to the axis and height.

**Labels.** m = 19 is the order of symmetry, k = m|n|. The *class* of an integer φ is min(|φ|, L+1). The mode (n, l) has the class of l and the class of l−n. For each pair of classes there are five exact functions of the position: h° = θ − c, e°, a_ω°, a_s°, B°. They are the right sides of 1 to 5 in the section `CertificateCells.coefficient_bounds` of `weights/tail.md`, without the reserves. As there, "at every point" leaves out a set of volume 0: the points r = 0 and the knot lines, where a gradient of the weights can jump. The inequalities are integrated, so this does not matter.

**Field.** λ is the largest eigenvalue of the strain of the second model W, |∇ω|₀ the size of the gradient of its mean vorticity, |∇ω|′ the size of the rest of this gradient. κ = √(7/2). The constant `SQRT_7_2` is ≥ κ: exact test of its square at `checks/clauses.py:676, 794-796`. `plane/admissible_charge.py:18` takes the two constants `UPWARD`, `SQRT_7_2` and the function `spelled` from this file.

**The pointwise condition.** Given are a label (n, l) with n ≠ 0, a point with ϱ > 0, a length ℓ > 0, charges ch₀, ch₁, ch₂, γ ≥ 0, and a number σ ≥ 0. Put

𝒜 = a_s° − ½κ|∇ω|′ℓ − ch₁ − γ + 2·min(a_ω° − λ − ch₀ + e°(k−1)²/ϱ², 0) + h°(k−2)²/ϱ²,
𝒱 = (s²/L₀²)·B° − ½κ|∇ω|′/ℓ − ch₂.

**(P)** says: h° ≥ 0, e° ≥ 0, 𝒜 ≥ σ, 𝒱 + σ(k−1)²/ϱ² ≥ 0, and 4(𝒜 − σ)(𝒱 + σ(k−1)²/ϱ²) ≥ κ²|∇ω|₀².

**What (P) is for.** Section 5 of `Audit/Common/CellForm.md` shows: for a label that is neither in the matrices of K nor joined to them, only the integral o_ι over K is left of the energy form. Its integrand, at a point with ϱ > 0 and for the part of the field with this label, is

h°|∇s|² + e°|∇ω|² + (a_ω° − λ − ch₀)|ω|² + (a_s° − ½κ|∇ω|′ℓ − ch₁ − γ)|s|² + 𝒱|v|² − κ|∇ω|₀·|s||v|.

Here v is this part of the field, s its gradient and ω its curl, in the notation of that page. (|∇ω|₀ and |∇ω|′ belong to the profile W; |∇ω| without a mark belongs to the field.) *(P) implies that this is ≥ 0.* Four facts are used, with k ≥ 2 (steps 1(c), 1(d) and 9 of that page): |∇s| ≥ (k−2)|s|/ϱ, |∇ω| ≥ (k−1)|ω|/ϱ, |ω|² ≤ 2|s|², |v| ≤ ϱ|s|/(k−1).
- Since h°, e° ≥ 0, the first two facts put (k−2)²/ϱ² and (k−1)²/ϱ² in place of the derivatives.
- The factor of |ω|² is then b = a_ω° − λ − ch₀ + e°(k−1)²/ϱ², and b|ω|² ≥ 2·min(b, 0)|s|². So the integrand is ≥ 𝒜|s|² + 𝒱|v|² − κ|∇ω|₀|s||v|.
- By the last fact σ|s|² ≥ σ(k−1)²|v|²/ϱ². So it is ≥ (𝒜−σ)|s|² + (𝒱 + σ(k−1)²/ϱ²)|v|² − κ|∇ω|₀|s||v|. By (P) both squares have factors ≥ 0, and four times their product is at least the square of κ|∇ω|₀. Hence the sum is ≥ 0. ∎

This uses κ and λ, |∇ω|₀, |∇ω|′ at the point itself. `CellForm.md` states o_ι in the same way: section 5, and step 4 of its proof, "Values at the point". So both tests below give what is needed for a cell: the first one works with the larger numbers of K, the second one may use the smaller numbers of a mesh cell. That the form outside the square is at least a sum of such integrals is shown in `Audit/Common/ExteriorForm.md`, (a) and (b), by hand, with several readers besides the writer, and in Lean (`Common.ExteriorForm.outside_nonneg`), relative to the hypotheses of that page; see Why of `exterior_labels`.

**Range monitor.** It counts products, quotients, powers and `hypot` that fall below 2⁻¹⁰⁰⁰ although no factor is 0, and what NumPy reports as overflow, division by 0 or invalid (section `report` in `Audit/arith/range_monitor_numpy.md`). That it runs and watches this file is tested at `exterior/stage.py:24` and `checks/clauses.py:503`. The count must be 0: `exterior/stage.py:35-42`, `checks/clauses.py:553, 563, 569-571`, `final.py:241-243`. It is read after the last line of this file has run, and no line of this file runs without it. When it may be named as supplier: `Audit/Common/Assumptions.md`, section 4. **One gap:** a product of two plain Python floats that becomes infinite is not reported (section `mul` of the same page). See assumption 12 of `exterior_labels`.

**Later tests.** The tests named in `checks/clauses.py` run after `final`. They supply something for a run that ended with PASS (`Audit/Common/Words.md`, section 4).

**Failed tests.** A failed `require` ends the unit (`driver/worker.py:401-409`). No caller catches it and goes on, and no result of the failed call is used.

## `spelled` (lines 22-24)

An exact function. For a finite double x it returns the fraction T that Python's shortest decimal text of x stands for. T is in general **not** x. What is true: the double nearest to T is x, so |T − x| ≤ u|x| for |x| ≥ 2⁻¹⁰²². *Specification: `Audit/Common/Assumptions.md`, section 6.* T can lie on either side of x. **Assumes:** x is finite; for "not a number" and ±∞ Python stops with an error. *Caller: lines 284, 285 (c: `weights/tail.py:106`; c_μ and w₀: `weights/functions.py:76-77`; cex: 142; `kappa`: 90, and for +∞ Python stops here) and `plane/admissible_charge.py:169-171` (numbers of the same object).* **Used by** these lines, to write the constants of the tests into the stored summary. They are compared as fractions at `final.py:231-239` and `count/count.py:201-204, 215-220`. What the difference between T and x means for the tests is said in conclusion 4 of `exterior_labels`. **Open.** Nothing.

## `lowered` (lines 27-29)

**Assumes.**
- There are 2 to 7 terms t₁, …, t_n, doubles or arrays of doubles. *Caller: lines 39, 40, 41, 43 have 4, 6, 3, 2 and 3 terms; lines 188, 192-195 have 3, 2, 3, 4, 5; lines 242-245 have 3, 5, 7, 4; lines 269, 270 have 3 and 2.*
- The terms are added from left to right with one rounding each. *Specification: `Audit/Common/Assumptions.md`, section 1. (New versions of Python add plain floats in a more exact way, section 8, L10 there. Here a plain float is never followed directly by a second one at the start of the sum: the second term is always an array, and from then on the sum is an array. So this does not happen.)*
- The product with δ is not lost by underflow. *Test: range monitor.*

Nothing is assumed about the size of the terms.

**Concludes.** One output, the number w; for arrays, entry by entry. No argument is changed. If w is finite, then all t_i are finite and

w ≤ Σt_i − 90050u·Σ|t_i|.

So, if t_i ≤ τ_i + 90000u|t_i| for real numbers τ_i, then w ≤ Στ_i. This is the form in which the callers use it: each term may contain some roundings.
If a term is infinite or not a number, or if a sum overflows, w is −∞ or not a number, never +∞. A test "w ≥ 0" then fails.

**Computes.** The exact sum, lowered: S = RN-sum of the t_i, T = RN-sum of the |t_i|, w = RN(S − RN(δT)).

**Why.** Let T₀ = Σ|t_i|. At most 6 additions give S ≤ Σt_i + 6.1uT₀ and T ≥ (1 − 6u)T₀. So RN(δT) ≥ 90070uT₀. The last rounding adds at most 1.1uT₀. Together w ≤ Σt_i − (90070 − 7.2)uT₀. If a term is infinite, T = +∞, and S − ∞ is −∞ or not a number.

**Used by.** `pointwise_test` (39-41, 43), `exterior_labels` (188, 192-195, 242-245, 269, 270).

**Open.** Nothing.

## `pointwise_test` (lines 32-44)

**Assumes.** The arguments are arrays of doubles; one entry of each is meant below.
- λ, g₀, g′, x₁, x₂, g_D and the three charges c₀, c₁, c₂ are ≥ 0, and ell > 0. *Caller: line 123 (tests at 55, 86, 87; x₁, x₂ are quotients of squares) and line 191 (minima and copies of the same numbers, 172-174, 198-202). There are no other calls.*
- x₁ > 0. *Caller: line 119 and line 201, with k = nm ≥ 19 and a finite radius; see `exterior_labels`.* This is needed. For x₁ = 0 and B = 0 the first alternative of the test is true for every A and every C.
- No product, quotient or power is lost by underflow, and none overflows. *Test: range monitor.*
- M², formed by Python's power, has a relative error of at most 1000u. *Specification: `pow` of the C library, `Audit/Common/Assumptions.md`, section 5.*

Nothing is assumed about the signs of e, e_ω, a_ω, a_s, a_v, nor that any argument is finite. The number κ′ (last argument) may be any number ≥ 0.

**Concludes.** One output, an array of truth values. No argument is changed. If the value is true, then all arguments are finite, e ≥ 0, e_ω ≥ 0, and there is a number σ ≥ 0, made only from the arguments, with

𝐀 ≥ σ, 𝐁 + σx₁ ≥ 0, 4(𝐀 − σ)(𝐁 + σx₁) ≥ κ′²g₀²,

for the exact numbers
𝐀 = a_s − ½κ′g′·ell − c₁ − g_D + 2·min(a_ω − λ − c₀ + e_ω·x₁, 0) + e·x₂ and 𝐁 = a_v − ½κ′g′/ell − c₂.

The three inequalities stay true with the same σ if 𝐀, 𝐁 or x₁ get larger, or if κ′ or g₀ get smaller. The callers use this for all points of a cell at once.
If the value is false, nothing is claimed. Any argument that is infinite or not a number gives false: it makes A or B equal to −∞ or not a number, or C infinite or not a number, and then each alternative contains a comparison that fails. For infinite C this uses that 4AB does not overflow (third assumption): +∞ ≥ +∞ would be true. In both calls g₀ is finite. κ′ is finite too, or +∞ if RN(`kappa`·M) overflows; then the term with κ′g′ makes A equal to −∞ or not a number, and the value is false.

**Computes.** Exactly: whether for some σ ≥ 0 the quadratic form (𝐀 − σ)v² − κ′g₀vw + (𝐁 + σx₁)w² is ≥ 0 for all real v, w. The steps:
- A_ω = `lowered`(a_ω, −λ, −c₀, e_ω·x₁);
- A = `lowered`(a_s, −½κ′·g′·ell·M, −c₁, −g_D, 2·min(A_ω, 0), e·x₂);
- B = `lowered`(a_v, −½κ′·g′/ell·M, −c₂); C = κ′·g₀·M.

The value is true if e ≥ 0, e_ω ≥ 0 and one of two things holds:
(i) `lowered`(A·x₁, −B) ≥ 0 and `lowered`(A·x₁, B, −C·√x₁·M²) ≥ 0; or (ii) A ≥ 0, B ≥ 0 and 4AB ≥ C²·M², both sides rounded.

**Why.** By `lowered`, A ≤ 𝐀 and B ≤ 𝐁; each product costs at most 3u, and M pays for the terms with minus; C ≥ κ′g₀. In case (i) A·x₁ ≥ B and A·x₁ + B ≥ C√x₁ hold exactly. Take σ = (Ax₁ − B)/(2x₁) ≥ 0. Then A − σ = (Ax₁ + B)/(2x₁), B + σx₁ = (Ax₁ + B)/2, and four times their product is (Ax₁ + B)²/x₁ ≥ C². In case (ii) M² pays for the roundings, so 4AB ≥ C², and σ = 0 works. Replacing A, B, C by 𝐀, 𝐁, κ′g₀ keeps the three inequalities.

**Used by.** `exterior_labels`, lines 123 and 191. The test outside the square (269-271) has the same form but is written out there.

**Open.** Nothing.

## `_values_on_cells` (lines 47-56)

An exact function: it puts the rows of a stored table into the order of the cells. **Assumes** nothing beyond its tests. **Concludes.** Two outputs. If it returns:
1. The cells named in the table are exactly the cells of `cell_keys` (test 50). The first output gives for each cell its row. If a cell stands in the table twice, the last row is taken.
2. The box stored in this row is equal to the box of the cell, number by number (test 53; NaN fails).
3. The second output has the wanted columns as doubles, in the order of `cell_keys`. All entries are finite and ≥ 0 (test 55; NaN fails).

The conversion to doubles is exact, because the tables are stored as doubles or as integers up to 10⁶ (`cells/global_leaf.py:89-98`, `cells/suprema_stage.py:129-137`). Nothing is changed. **Used by** `exterior_labels` at 82 (ℓ, the charges, γ, N_low) and 85 (ℓ, g₀, g′; the rows are used again at 86 for λ). The callers use all three conclusions. **Open.** Nothing.

## `exterior_labels` (lines 59-286)

**Assumes.**
1. `enc` is a result of `tail_enclosures`, with conclusions 1 to 4, 6 and 7 of that section (`weights/tail.md`). *Caller: `exterior/stage.py:27`, through `weights/stage.py:26-28`; `checks/clauses.py:540`, through `:537` and `:429`.* The second call has the bound of the first ring multiplied by 1.011. It is for users who need that bound in the form s²·constant; `checks/clauses.py:557` demands that both calls give the same `entries`, and that the second gives `passed`. *One part of conclusion 6 rests there on an assumption that no line tests:* that the double 4θ₂ is finite. It concerns row 1 of the class L+1 only, so here the coefficient of |ω|² for labels with |l−n| > L. The reserves of the rows (49000u, 69000u, 51000u) do not depend on it. On this data it holds, see Open.
2. *The table.* For each cell K, |l| ≤ L and every n, the row T₀, …, T₄ that `ModeWeights.all_cells` forms for (|l|, |l−n|) satisfies on K: T₀ ≤ h°, T₁ ≤ e°, T₃ ≤ a_s° + 2min(a_ω° − T₂, 0), T₄ ≤ (s²/L₀²)B°. *Test: `weights/tail.py:415-422`, demanded at `weights/stage.py:43` and again at `plane/admissible_charge.py:53` with `exterior/stage.py:33`; conclusion 1 of `tail_tests`.* For the second call: *test `checks/clauses.py:538, 543-545, 569-571`.* There T₀ to T₃ are tested with the raised bound for all pairs of classes. T₄ is tested with it only if |l−n| > L; for |l−n| ≤ L it is tested with the stored bound g. So for these labels the second call says nothing about a 𝒱 that is formed with 1.011·g. The section `first_radial_row` of `checks/clauses.md` says why g is enough: in T₄ the factor 1/(1−t₁)² is already in the formula.
3. The row that lines 77-79 and 95-105 of this file form is the same row. It is, bit by bit, if the arrays `base`, `grade_l`, `grade_shift` are stored with 64 bits: then both texts do the same operations in the same order. *Supplier: nobody in the program;* `Data.weights` (`Audit/data/read.md`) says that the format is not tested. On this data it holds: the three arrays have 64 bits (`LIMITS.md`, section 0 and row 20).
4. `suprema`: on K, λ ≤ λ_K, |∇ω|₀ ≤ g₀(K), |∇ω|′ ≤ g′(K). *Caller: `exterior/stage.py:28` and `checks/clauses.py:505` read what `cells/suprema_stage.py:129-137` stores; `RemainderCharges.field_constants`, conclusions 1 and 2, `Audit/cells/charges.md`.*
5. `global_charges`: the charges ch(K) are at least the numbers ch₀, ch₁, ch₂ of `Audit/Common/CellForm.md`, section 5, for every n and |l| ≤ L (there without the sums over shifts), the low charges for |n| ≤ N_low(K); and γ_D(K) is the charge that is added for |l| ≤ l_b. *Caller: `exterior/stage.py:29-30`, `checks/clauses.py:506-508`, from `cells/global_leaf.py:86-99` through `count/global_stage.py:42-43` (`Audit/count/global_stage.md`, `run`, conclusion 5); `RemainderCharges.deactivated_charges`, conclusions 2 and 3, `Audit/cells/charges.md`. That the labels were made with the charges that the count uses is tested at `count/count.py:194-198`.* Tests here: finite and ≥ 0 (55), the same length ℓ_K > 0 in both tables, low charge ≤ charge (87-88), l_b ≤ L (142).
6. `kappa` ≥ κ. *Test: line 90 in doubles; exact test of the square at `checks/clauses.py:680, 794-796`.* NaN fails. The value +∞ passes line 90, makes every test on the cells false, and stops the function at line 284.
7. m = 19. *Data check: `checks/clauses.py:345-349`; the m of the cells enters there by `count/count.py:246`.* Only m ≥ 2 is needed, so that (k−1)² > 0. (For m = 1 the quotient at line 272 would divide by 0, and the range monitor would count it.) The m of the potentials is the same: test 142.
8. θ ≥ c_form at every point, with c_form the constant of the quadratic form in the count. *Data check: `checks/clauses.py:870-873`.*
9. The mesh in t and in x goes from 0 to 1 and increases strictly; 1 − x ≥ 10⁻⁴ for mesh points x < 1; there is one level L ≥ 0. *Test: `weights/tail.py:82, 72-73`, `weights/functions.py:73-75`, run when `enc` is made.* That the levels of the table are the same, and that c and w₀ of the table are those of `enc`: *test 128.*
10. The boxes are those of the cells, with 0 ≤ ϱ₁, 0 < ϱ₂ and 0 ≤ z₁. *Test: 53 (equal to the stored boxes) and `weights/tail.py:269`. For ϱ₂ = 0 line 119 would divide by 0, an event.*
11. `a_lo`, `a_hi` are the exact fractions Ω₋/m, Ω₊/m of the frequency interval, and the doubles from which `enc` was made enclose them. *Caller: `exterior/stage.py:26-31`, `checks/clauses.py:504-509`, from `data/read.py:1171-1177`; no other parameter file may replace them (`data/read.py:1180`). Exact test of the enclosure: `checks/clauses.py:850-851`.*
12. No product, quotient or power is lost by underflow, and none overflows. *Test: range monitor*, for the first; for the second only where an array or a NumPy number takes part. Products of plain Python floats stand in lines 89, 148, 195, 244, 252 and 254, and the monitor does not see it if they become infinite. (Those in 40, 41, 233 and 234 only take a half or multiply constants.) This does no harm, each time a test then fails:
   - 89: `pointwise_test` is false everywhere, see there, and no row for a cell is written;
   - 148, 252, 254: c₀, b₀ ≥ 0, so `need` is +∞ or not a number, and a ≥ `need` fails, since a is finite (test 246);
   - 195, 244: c′w₀M = +∞ makes the coefficient −∞ or not a number; the first gives false in `pointwise_test`, the second is refused at 246.
13. Each power of a NumPy number or array, and `hypot` at line 171, has a relative error of at most 10⁻¹², if the arguments and the result are finite and the exact value is at least 2⁻¹⁰²². *Specification: `Audit/Common/Assumptions.md`, section 8, L7 (≤ 3u); for the powers, on processors with AVX512, as in the certified run, two trials (≤ 1.19u), otherwise the manual of the GNU C library; for `hypot` that manual.* The three conditions hold at 171: ϱ₂ and z₂ are finite (*test `weights/tail.py:268` for the stored boxes, which are the same as those of `suprema`; test 53*), and ϱ₂ > 0. With finite arguments and 0 events the result is finite and the exact value is above 2⁻¹⁰⁰¹ (*range monitor: `install`, and `hypot` under `_Numpy.__getattr__`, `Audit/arith/range_monitor_numpy.md`*). For the powers the same page says it under `power`; no infinite number is raised to a power in this file: the radius at 201, 202 is ≤ ϱ₂, and the one at 268 is finite by step 8 of the proof. Powers of plain Python numbers (the roots of 3.5 and 2, M², and (n₀m−1)² at 268) have an error of 1 ulp: *section 5 there, C library.*
14. k is represented exactly as a double (k < 2⁵³). *Memory: line 112 makes an array of all n up to the largest; with k = 19n ≥ 2⁵³ it would have more than 4·10¹⁴ entries, that is 3·10¹⁵ bytes.*

**Concludes.** One output, a dictionary; the arguments are not changed; the count of the range monitor may grow. The fields are `entries`; `passed`; `exterior` and `rescue`; the fractions `c_test`, `c_mu`, `w0`, `kappa`, `cex`, made by `spelled`; the fractions `Omega1_low`, `Omega1_high`. If no range event is counted, the following holds for every speed a ∈ [`a_lo`, `a_hi`].

1. **Cells.** `entries` has for each K a list of rows. A row (N, –, l₁, l₂, "pt", –) says: for all n ≥ N and all l with l₁ ≤ l ≤ l₂, (P) holds at every point of K with ϱ > 0. A row (–, −N, l₁, l₂, "pt", –) says the same for all n ≤ −N. Here
   - 0 ≤ l₁ ≤ l₂ ≤ l_K, where l_K = L is the last block of K, and N ≥ J_K + 1, where |n| ≤ J_K are the modes in the matrices;
   - ℓ = ℓ_K; the charges are ch(K), or the low ones if |n| ≤ N_low(K); γ = γ_D(K) if l ≤ l_b, else 0;
   - σ depends on K, the sign of n, l and |n|, and in the second test also on the mesh cell Z that contains the point, but not on the point. For all |n| from the last tested number on it is one and the same σ.

   Labels with l < 0 are not mentioned; the reader uses the symmetry (n, l) → (−n, −l).
2. **Outside the square.** `entries["exterior"]` has at most three rows. They speak of all points with ϱ > 0, height ≥ 0, that have ϱ > H₀ or height > H₀.
   - (1, –, 0, L, "pt", –) and (–, −1, 0, L, "pt", –), present exactly if the test for n ≠ 0 passed: for all n ≠ 0 and 0 ≤ l ≤ L, (P) holds with ℓ = cex/s, all charges 0 and γ = 0. σ depends only on Z and the two classes.
   - (0, 0, 0, L, "ext", "2"), present exactly if the test for n = 0 passed: there are numbers a, b₀, c₀ ≥ 0 (stored as `zero_n`) with a ≥ b₀/2 + c₀/√2, and for all these points and all 0 ≤ l ≤ L, n = 0: h° ≥ 0, e° ≥ 0, a_s° − ½κ|∇ω|′ℓ + 2min(a_ω° − λ, 0) ≥ a, r²𝒱 ≥ −b₀, rκ|∇ω|₀ ≤ c₀, again with ℓ = cex/s, charges 0 and γ = 0. The "2" is the constant of the inequality ∫|∇f|² ≥ 2∫|f|²/r². If it holds for the part v of the field with n = 0 on this region, then with X² = ∫|∇v|², Y² = ∫|v|²/r² the form is at least aX² − b₀Y² − c₀XY ≥ (a − b₀/2 − c₀/√2)X² ≥ 0. The inequality itself is mathematics outside the program. It is proved in `Audit/Common/ExteriorForm.md`, steps 4 and 5; it needs that the region is the outside of a square and that v_z = 0 on the plane z = 0.
3. **`passed`** is true exactly if both tests outside the square passed. **It says nothing about the cells.** If for some K, sign and l the last tested |n| fails, there is simply no row for this l. That nothing is missing is tested by the reader: `assembly/index_checks.py:1603-1605`, demanded at `count/count.py:199`.
4. **Constants.** 1 and 2 hold for the constant c_form in place of c, and also if w₀, c_μ, cex are replaced by the fractions `w0`, `c_mu`, `cex`. `c_test` ≥ c_form. `Omega1_low` = m·`a_lo` and `Omega1_high` = m·`a_hi` are exact, so the interval in the summary is the tested one.
5. `exterior`, `rescue` and `kappa` are information only; no line of the program reads them.

*Failure.* If `passed` is false, `exterior/stage.py:42` stops after storing the result; the readers refuse it (`assembly/index_checks.py:1593`). NaN or infinity in the table, the charges, λ, or the numbers outside is refused at 111, 55, 87, 246; elsewhere it makes a comparison false, so no row is written.

**Computes.**

*Order and tests (67-93).* All tables are put in the order of the cells. The test 93 on signs is not needed for the conclusions.

*The row (95-105).* With a = level of l and b = level of l′ (0 for ≤ L, 1 for L+1): the five numbers of `base` at (a, b, K). If a = 0, the entry g of `grade_l` with the largest depth ≤ L − l is added: g₀ to T₁, g₂ + 2g₁ to T₃, g₃ to T₄. The same with b, l′ and `grade_shift`. Each sum is rounded.

*First test (108-124).* For 0 ≤ l ≤ L, both signs, and n = 1, …, N_l with N_l = max(l+L+1, J_max+1), where J_max is the largest J_K. `pointwise_test` gets the row for (l, min(|l ∓ n|, L+1)) and
x₁ = (k−1)²/ϱ₂²/M, x₂ = (k−2)²/ϱ₂²/M, the charges and γ_D raised, κ′ = RN(`kappa`·M).
Test 113: N_low(K) < N_l, or both charges of K are equal.

*Mesh (133-140, 154-166).* r at both ends of Z from L₀t/(1−t), +∞ on the last ring. The largest and least ϱ and height of Z, moved outwards by the factors 1 ± 10⁻¹². Z is marked as outside if its largest ϱ or height is ≥ H₀. Test 140: no cell of the first ring is marked. The list of pairs (Z, K) has all pairs whose closed rectangles meet. Test 167: each K has at least one.

*Second test (168-207).* For each n ≤ N_l with a failure at a cell K with n > J_K and l ≤ l_K: `pointwise_test` for all pairs (Z, K) with the numbers of Z itself,
h = max(`lowered`(θ_low, −c′), 0); e = `lowered`(1, −(U₀+M₀)·M, −θ_up); a_ω = `lowered`(¼, U₁, M₁, −ϖ_up); a_s = `lowered`(ϖ_low, −D_θ, −c′w₀M, U₂, M₂); b = `lowered`(U₃, M₃, −D_ϖ).
U, M are the rows of `contributions` for the class of l, side +, and the class of l−n, side −; c′ is the c of `enc`. The fourth coefficient is b·s_up²·M/L₀² if b < 0, else b·s₋²/M/L₀², with s₋ = max(s_lo, L₀/(M·√(ϱ₂²+z₂²) + L₀)). λ, g₀, g′ are the smaller of the number of K and the raised number of Z. The radius is the smaller of ϱ₂ and the largest ϱ of Z. If all pairs of K pass, the failure at (n, K) is changed to a pass.

*Rows (210-228).* N = max(1 + last failing n, J_K + 1) if n = N_l passes; otherwise none. If N ≥ 10⁶ (`NO_PASS`), no row is written either. Neighbouring l with the same N are joined.

*Outside (231-278).* On all marked Z. A is a lower bound for the first coefficient as it is; B is one for the second coefficient times L₀²/s², and C an upper bound for κ|∇ω|₀ times L₀/s:
A = `lowered`(ϖ_low, −D_θ, −c′w₀M, U₂, M₂, −½κ·s_up²P′i_t/L₀²·cex·M, 2min(A_ω, 0)) with A_ω = `lowered`(¼, U₁, M₁, −ϖ_up, −λ_Z·M);
B = `lowered`(U₃, M₃, −D_ϖ, −½κ·s_up²P′i_t/cex·M); C = κs_up²P₀i_t/L₀·M².
P′, P₀ are the stored bounds of the scaled gradients, i_t = RN(1/t_lo).
- n = 0: a = min A, b₀ = max(−B, 0)·t_up² raised, c₀ = max of κs_up²P₀i_t·t_up/L₀·M², over marked Z and l ≤ L with classes (l, l). Test: e ≥ 0 and a ≥ RN((b₀/2 + c₀/√2)·M²).
- n ≠ 0: for classes (l, q), 0 ≤ l ≤ L, 0 ≤ q ≤ L+1: n₀ = |l − q|, or 2l if q = l; nothing for l = q = 0, since then n = 0. x = (n₀m−1)²/(M·t_upQ_up)²/M, and the test (i) or (ii) of `pointwise_test` for (A, B, C, x), with one factor M in place of M².

**Why.** *Conventions.* Let P = 10⁻¹² < 9008u; by assumption 13 each power, of NumPy or of plain Python, and `hypot` has a relative error of at most P. A "position" is a point with r > 0, ϱ > 0 that lies on no knot line. ch, γ are the exact charges, k = 19|n|. From `lowered` we use only: if t_i ≤ τ_i + 90000u|t_i| for all i, then `lowered`(t₁, …) ≤ Στ_i, or it is not finite and every test with it fails. For a double x ≥ 0 we have RN(xM) ≥ x, because x is itself a double ≤ xM. A finite sum or product is meant wherever a test has passed (assumption 12 and `pointwise_test`).

*Step 1, what `pointwise_test` gives.* Take a position of K, a label (n, l) and arguments of the test with
(a) 0 ≤ e ≤ h°, e_ω ≤ e°; (b) a_s + 2min(a_ω − μ, 0) ≤ a_s° + 2min(a_ω° − μ, 0) for each μ that has the form λ′ + c₀ − e_ωx₁ used by the test; (c) a_v ≤ (s²/L₀²)B°; (d) λ′ ≥ λ, g₀′ ≥ |∇ω|₀, g′ ≥ |∇ω|′ at this point; (e) c_q ≥ ch_q, g_D ≥ γ, and the exact ℓ; (f) 0 < x₁ ≤ (k−1)²/ϱ², 0 ≤ x₂ ≤ (k−2)²/ϱ²; (g) κ′ ≥ κ.
If the test is true, then (P) holds at this point with the σ of the test. *Proof.* Its section gives e, e_ω ≥ 0 and σ ≥ 0 with three inequalities for 𝐀, 𝐁, x₁, κ′g₀′. By (a) h° ≥ 0 and e° ≥ 0. By (b), (d), (e), (f): 𝐀 ≤ 𝒜, because min(·, 0) increases and e_ωx₁ ≤ e°(k−1)²/ϱ². By (c), (d), (e): 𝐁 ≤ 𝒱. So 𝒜 ≥ σ, 𝒱 + σ(k−1)²/ϱ² ≥ 𝐁 + σx₁ ≥ 0, and four times the product is at least κ′²g₀′² ≥ κ²|∇ω|₀².
(g) holds in all calls: κ′ ≥ RN(RN(√3.5)·M) by the test 90, the power has an error of 1 ulp, so κ′ ≥ (1−2u)(1−u)(1+90072u)κ > κ.

*Step 2, the first test (108-124).* Let l ≤ L, 1 ≤ n ≤ N_l. The row T₀, …, T₄ is the one of assumption 2 (assumption 3; the place in `depths` is found in the same way, `Audit/Common/Assumptions.md`, section 8, N15).
- (a), (c): assumption 2, and T₀ ≥ 0 if the test is true.
- (b): for real p, q we have min(p, 0) + min(q, 0) ≤ min(p+q, 0). With p = a_ω° − T₂, q = T₂ − μ: T₃ + 2min(T₂ − μ, 0) ≤ a_s° + 2min(p, 0) + 2min(q, 0) ≤ a_s° + 2min(a_ω° − μ, 0).
- (d), (e): assumptions 4 and 5, and RN(xM) ≥ x. The factor (l ≤ l_b) is 1 or 0, as γ needs it.
- (f): x₁ has two powers, a quotient and the division by M. So x₁ ≤ (1+P)(1+u)²/((1−P)(1+90072u))·(k−1)²/ϱ₂² ≤ (1−72000u)(k−1)²/ϱ₂² ≤ (k−1)²/ϱ², since 0 < ϱ ≤ ϱ₂. The same for x₂. x₁ > 0, since k ≥ 19 and nothing is lost by underflow.
So (P) holds at every position of K, with one σ for K, side, l, n.

*Step 3, all larger n.* Let the test for n = N_l be true, and |n| > N_l. Then |l−n| ≥ |n| − l ≥ L+1, so the class of l−n is L+1 for N_l and for n, and both have the same row (and the same functions h°, …, B°). N_low(K) < N_l, or both charges of K are equal (113); so the test has used the charges that belong to n. Only (k−1)², (k−2)² have grown, so (f) still holds. By step 1 (P) holds for n with the σ of N_l. This works in the same way if N_l has passed in the second test.

*Step 4, the mesh cells contain what they should.* t ↦ L₀t/(1−t) at a mesh point has a product, a difference and a quotient: a factor within 1 ± 4u. For a mesh point x < 1 we have 1−x² ≥ 1−x ≥ 10⁻⁴. So the error u of x² changes 1−x² by at most a factor 1 ± 10⁴u; with the difference and the root, √(1−x²) is right within 5002u. For x = 1 it is exactly 0. Two more products come after it, one with the double 1 + 9008u or 1 − 9007u. As 4 + 5002 + 2 < 9007, the largest ϱ and height are not too small, and the least ones not too large; the last ring has +∞. (x_up > 0 and √(1−x_lo²) > 0, so ∞·0 does not occur there.)
- If a position of K lies in Z, all four comparisons at 160-161 are true, and (Z, K) is in the list. The mesh cells cover all t < 1 and x ∈ [0, 1] (assumption 9), so every position of K lies in some Z of the list of K.
- If Z has a point with ϱ ≥ H₀ or height ≥ H₀, it is marked (139).

*Step 5, the second test (168-207).* Let (Z, K) be in the list and take a position in Z ∩ K. The rows U, M and the functions of the classes are bounds by the conclusions 6 and 7 of `tail_enclosures`, for every speed of the interval (assumption 11); for row 1 of the class L+1 this uses the open part of assumption 1. All terms go into `lowered`.
- (a): the lower θ minus c′ is ≤ θ − c_form = h°, as c′ ≥ c_form; with h° ≥ 0 (assumption 8) also the maximum with 0 is ≤ h°. The numbers U₀, M₀ are ≥ 0, so RN(RN(U₀+M₀)M) ≥ U₀+M₀, and e_ω ≤ e°.
- (b): a_ω ≤ a_ω°, and a_s ≤ a_s°, because RN(RN(c′w₀)M) ≥ c_form·w₀.
- (c): b ≤ B°. If b < 0: s ≤ (1+u)s_up, and two powers and four roundings stand against M, so the result is ≤ (s²/L₀²)b. If b ≥ 0: s ≥ L₀/(√(ϱ₂²+z₂²)+L₀) on K; the factor M in s₋ pays for `hypot`, two roundings are left; and s_lo ≤ (1+u)(1−t_up). So s₋ ≤ (1+3u)s, and the division by M pays for two powers and the rest (P + P + 11u < 90000u). So the result is ≤ (s²/L₀²)b ≤ (s²/L₀²)B°.
- (d): λ, g₀, g′ are the smaller of two bounds. The fields `lam`, `g0`, `gp` of `enc` are bounds on Z up to a factor 1 − 23u, which M pays.
- (e): as in step 2. (f): the radius is the smaller of ϱ₂ and the largest ϱ of Z, both ≥ ϱ, both > 0 and at least one finite.
So (P) holds at this position with the σ of (Z, K). Line 204 changes the failure of K only if no pair of K has failed. K has at least one pair (167), and by step 4 its pairs reach every position of K. So after a change (P) holds on all of K.

*Step 6, the rows (210-228).* n is the row number plus 1. `argmax` on the reversed column gives the distance of the last failure from the end, so line 212 gives the last n that fails, or 0. If n = N_l passes, then N = max(1 + last failure, J_K+1) ≤ N_l, since J_K+1 ≤ N_l. All n from N to N_l pass, and by step 3 all larger ones. If n = N_l fails, the number is 10⁶ and no row is written. The loop over l joins neighbours only if their N are equal, and it writes each group once, up to l_K. This is conclusion 1; l_K = L by the test 76, since there is one level.

*Step 7, outside: the numbers.* Let Z be marked. By test 140 it is not in the first ring, so t_lo > 0. Take a position in Z; t is its value. Then ϱ = L₀tQ/s, r = L₀t/s, and with ℓ = cex/s:
- ½κ|∇ω|′ℓ ≤ ½κ·s²P′cex/(L₀²t), (L₀²/s²)·½κ|∇ω|′/ℓ ≤ ½κ·s²P′/(t·cex), κ|∇ω|₀L₀/s ≤ κs²P₀/(L₀t), rκ|∇ω|₀ ≤ κs²P₀/L₀.
- The held numbers for the first three have s_up, i_t in place of s, 1/t, `SQRT_7_2` ≥ κ, at most two powers and fewer than 12 roundings, and at least one factor M. As P + P + 14u < 90000u, they are not too small. For rκ|∇ω|₀ the same with t_up·i_t ≥ 1 − 2u and M².
- So A ≤ a_s° − ½κ|∇ω|′ℓ + 2min(a_ω° − λ, 0), and B ≤ (L₀²/s²)𝒱, with 𝒱 for charges 0. The other terms are as in step 5.
- If e ≥ 0, then e° ≥ e ≥ 0. With h° ≥ 0 the two terms of 𝒜 with (k−1)², (k−2)² only help, so 𝒜 ≥ A.

*Step 8, outside, n ≠ 0.* Let 0 ≤ l ≤ L, and let q be the class of l−n. Then |n| ≥ n₀ ≥ 1: if q ≤ L, then |l−n| = q and |n| ≥ |l−q|; for q = l this leaves n = 2l, as n ≠ 0; if q = L+1, then |n| ≥ L+1−l. So the loop 262-263 reaches every label, for both signs of n. x ≤ (k−1)²/(tQ)², since radius ≥ (1−2u)M·t_upQ_up, and three factors 1/M pay two powers. x > 0, because Q_up is finite: an infinite Q_up would make the number G of `decaying_enclosure` infinite or not a number (`Audit/weights/functions.md`), and the test `weights/tail.py:224` refuses that.
Put C° = κ|∇ω|₀L₀/s ≤ C. If the test 270-271 is true, then as in `pointwise_test` there is a σ ≥ 0 (namely (Ax−B)/(2x) or 0) with A ≥ σ, B + σx ≥ 0, 4(A−σ)(B+σx) ≥ C². One factor M is enough here: in case (i) RN(RN(C·RN(√x))M) ≥ C√x; in case (ii) RN(RN(4A)B) ≥ RN(RN(C²)M) gives 4AB ≥ (1−u)²(1+90072u)/(1+u)²·C² ≥ C². Now 1/(tQ)² = (L₀²/s²)/ϱ². So multiplied by s²/L₀² these are 𝒜 ≥ σ, 𝒱 + σ(k−1)²/ϱ² ≥ 0 and 4(𝒜−σ)(𝒱 + σ(k−1)²/ϱ²) ≥ (s²/L₀²)C°² = κ²|∇ω|₀². This is (P). σ depends on Z, l and q only. The two rows are written only if no pair of classes has failed.

*Step 9, outside, n = 0.* Then l−n = l, so the classes are (l, l). By step 7 the first coefficient is ≥ A ≥ a. r²𝒱 = t²·(L₀²/s²)𝒱 ≥ t²B ≥ −t_up²·max(−B, 0) ≥ −b₀, with M against one power. rκ|∇ω|₀ ≤ c₀ by step 7. The test 255 gives e° ≥ 0 and a ≥ RN((b₀/2 + c₀/√2)M²) ≥ b₀/2 + c₀/√2 ≥ 0. This is conclusion 2. Conclusion 3 is read off from 280-286.

*Step 10, constants.* The fractions differ from the doubles by a factor within 1 ± u (`spelled`). c′ ≥ (1+7u)c_form, so `c_test` ≥ (1−u)(1+7u)c_form ≥ c_form. A change of w₀ or cex by u is paid by the factor M in RN(RN(c′w₀)M) and in the two terms with cex. A change of c_μ by u changes 1−c_μ by at most a factor 1 ± 9u (c_μ ≤ 9/10, *data check* `checks/clauses.py:863-866`), so the row 3 of `contributions` by at most 9u times the sum of the moduli of its terms, that is 9u·1000·(|row 3| + L₀²) by the test `weights/tail.py:226`; the reserve of 51000u there pays it. In the first test w₀ and c_μ stand in assumption 2, and `tail_tests`, conclusion 5, says it for them. The two ends of the frequency are products of fractions. ∎

*From (P) to the energy form outside the square.* This step is mathematics, not rounding. `Audit/Common/ExteriorForm.md` proves it by hand and in Lean (`Common.ExteriorForm.outside_nonneg`): the form there is at least a sum of integrals of the kind above, and for n = 0 the inequality with the constant 2 holds. The proof is relative to the hypotheses of section 3 there. One of them, v_z = 0 on z = 0 for n = 0, is a property of the fields in the main theorem; no line of the program tests it (`LIMITS.md`, section 5). The reader of `entries`, so the count, relies on this in every run. For the cells the step is `Audit/Common/CellForm.md`, section 5.

**In Lean** (`Audit/exterior/labels.lean`). `exterior_labels.contract`, for one certificate cell K: every point off the axis lies in a mesh cell; for both signs and each l ≤ L with a row, the first n is ≥ J+1 and (P) holds at every point of K for all n from it on; if the test for n ≠ 0 passed, (P) holds outside the square for all n ≠ 0; if the test for n = 0 passed, the numbers a, b₀, c₀ and their bounds. So conclusions 1 and 2 for one cell. The assumptions about the callers' data and the range monitor are named hypotheses of the theorem; `exterior_labels.exists_result` gives a result, and `exterior_labels.hypotheses_hold` (`LabelsExample.lean`) shows that the hypotheses can hold together. `Audit/exterior/labels_tail_join.lean` derives two of the hypotheses on the enclosures from the contracts of `weights/tail.lean`: the bounds in `tail` (not θ ≥ c_form; from the variant of the contract of `tail_enclosures` that also takes six doubles to be finite) and `scaled` in `pot`. Three things to know. (i) The theorem has one level L, which is also the last block of the cell. This file does not test that there is only one level; `plane/admissible_charge.py:55-57` does, in the same unit (`exterior/stage.py:30-33`). (ii) Lean assumes max(2L+1, J_max+1)·m < 2⁵³ (assumption 14), which no line tests. (iii) *Not in Lean:* the ordering of the tables (67-88), the joining of neighbouring l into rows (214-228), conclusions 3 to 5 (280-286) and the loop over the cells.

**Used by.** `exterior/stage.py:30`, which stores the result; `checks/clauses.py:507`, which compares `entries` with the stored ones. The stored result is read by `count/assembly.py:137` (then `assembly/index_layout.py:186-210`, `assembly/index_checks.py:1583-1613`), `count/count.py:335-336` and `final.py:132-134, 231-237, 528-530`; the self-test reads it too (`checks/selftest_stage.py:1967, 3183`).

**Open.**
- **[warning]** Assumption 3. No line tests that the three arrays of the weight table have 64 bits; `data/read.py:887-895` tests their shapes only. The table is tested in the format of the file (`cells/mode_weights.py:36-42`), but this file converts to 64 bits first and adds then. *Example with 32 bits:* base value 1, graded part 2⁻²⁴. The tested sum is rounded to 1; here it is 1 + 2⁻²⁴. If the true minimum is 1, the row used here is too large by 6·10⁻⁸. The reserve is only 10⁻¹¹, so a row of `entries` can be written that is not true. Who relies on it: the first test, hence `check_exterior_labels` and the count. The second test and the tests outside the square do not use the table. Can the certified run reach it: no, on this data; the three arrays have 64 bits (`LIMITS.md`, section 0, row 20). The program does not test it. The page `Audit/data/read.md`, `Data.weights`, says the same.
- **[warning]** Assumption 1, inherited from `tail_enclosures` (`Audit/weights/tail.md`, Open there, with the smallest example): nobody tests that the double 4θ₂ is finite. If θ₂ ≥ 2¹⁰²², one term of row 1 in the class L+1 is held as 0, and this row can be too large. Then the lower number for a_ω° is too large for labels with |l−n| > L: in the second test, outside the square for n ≠ 0, and through assumption 2 in the first test. Each row of `entries` with n ≠ 0 speaks of such labels, because it holds for all large |n|. The row for n = 0 does not use it. Can the certified run reach it: no, on this data; θ₂ = 0.04 (`LIMITS.md`, section 0, row 37), and a value of 4.5·10³⁰⁷ or more would be needed. The program does not test it.

## Other functions

| function | lines | what it is |
|---|---|---|
| `exterior_labels.table_bounds` | 95-105 | part of `exterior_labels`: the five numbers of the weight table for (l, l′) on all cells; the same formula as `ModeWeights.all_cells` |
| `exterior_labels.flat` | 150-151 | part of `exterior_labels`: copies a number for each mesh cell into one long list, without rounding |
| `exterior_labels.exterior_coefficients` | 236-247 | part of `exterior_labels`: the numbers e, A, B on the marked mesh cells for two classes; stops if one is not finite |

There is no proposal in this file, and no function that is never called.
