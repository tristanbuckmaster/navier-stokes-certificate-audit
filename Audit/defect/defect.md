# defect/defect.py

A trial solution is a field W^q = W₀ + Σ qᵢWᵢ with |qᵢ| ≤ rᵢ, i = 1, …, k. W₀ is the *centre*, W₁, …, W_k are the *tangents*. D^q is the *defect*: what is left when W^q is put into the equation. This file bounds D^q in L² for all q of the box. It also encloses the products of D^q with k *adjoint* fields ζⱼ and bounds some norms of Wᵢ. Nine *passes* C, D, H, S, F, T, Q, L, N integrate over the cells of a grid on the card, each cut into 8 parts. `merge` adds the parts with exact fractions and Arb balls. Its results go to `final.py:99-101`, `adjoint/adjoint_stage.py:190`, `defect/ranges.py:311` and `checks/data_conditions.py:1373`.
**Notation.** ":59" with a colon and no file means line 59 of this file. A number without a colon belongs to the file named just before it. u = 2⁻⁵³, RN is rounding to the nearest double. A *ball* of Arb is an interval; its ends are exact. All Arb work here has 300 bits (`orbit/tables.py:39`). Indices i, l of tangents and j of adjoints run from 0 in the program.
**Fields.** R is the radius, σ in [0,1] the time in one period. b₁, …, b_k are the *forces*; λ_l(q) = λ⁰_l + Σᵢ λᵢ_l qᵢ is the factor of b_l in the equation. χ is a cut-off: 0 for R ≤ R_m. The growth exponent moves by κ(q) = Σ dβᵢqᵢ; K = Σ|dβᵢ|rᵢ is its largest size, K′ ≥ K the bound used in the passes. ωᵢ = curl Wᵢ.
**Defect.** D^q = F₀ + Σ_{a≥2} κᵃA₀⁽ᵃ⁾ + Σᵢ qᵢFᵢ + Σᵢ Σ_{a≥1} qᵢκᵃAᵢ⁽ᵃ⁾ + Σ_{i≤l} qᵢq_l A_il(κ). Here A_il = ωᵢ×W_l + ω_l×Wᵢ for i < l and A_ii = ωᵢ×Wᵢ. The term κA₀⁽¹⁾ = Σ qᵢdβᵢA₀⁽¹⁾ is contained in the Fᵢ, and so are the forces Σ_l λᵢ_l b_l. On R ≤ R_m only F₀, Fᵢ, Aᵢ⁽¹⁾ and A_il occur (tested for the tangents at `orbit/box.py:252`), and A_il does not depend on κ there. This expansion is mathematics of the equation; the file uses it and does not test it.
**Grid.** t = R/(R+L0). A *ring* is the set of all cells with the same t-interval. Its *class* is 0 if χ = 0 on it, 1 if χ = 1, else 2 (`orbit/cell_grid.py:125`). *Inner* rings have class 0; they fill R ≤ R_m. The others are *far*.
**Norms.** N_Z(F)² = ∫₀¹∫_{R in Z} |F|² dy dσ for a set Z of rings, ⟨F,G⟩_Z = ∫₀¹∫_{R in Z} F·G dy dσ; without Z: all rings. The passes store these integrals divided by 4π.
**Failures.** A failed test gives no result: nobody catches it in this stage, and the run stops (`driver/worker.py:401-409`). `defect/` and `orbit/` use one stream, so no report of a kernel is lost. There is no range monitor in this stage (`driver/stages.py:70`). "Encloses", "loss" (of very small numbers) and "later test" are the words of `Common/Words.md`, sections 2 to 4. The letter λ of that page is not used here, since λ is the factor of a force. A conclusion without a remark on the loss is a full bound, loss included.

## `_upper` (lines 52-54)

Exact. The upper end of an Arb ball, as an Arb number with radius 0. It is ≥ every number in the ball. The callers use only this: :73 for each norm in a sum of squares, :150 for the two bounds of which the smaller is taken. At :73 a ball can be infinite if a sum in `_quadratic_factory` overflows. Then the total is not finite, and `upper_decimal` refuses it (:59). At :150 both balls are finite, because they are made from exact fractions; so the minimum is one of two exact numbers.

## `upper_decimal` (lines 57-62)

**Assumes.**
- `a` is an Arb ball that contains the number x to be bounded. *Caller: :164-174, :219, :220, :222, :223, :275, and :68 in `midpoint_and_radius`. The sections `defect_bounds`, `norms_bounds` and `midpoint_and_radius` conclude it.*
- The ball is finite and not certainly negative. *Test :59. "Not a number" and infinite ends fail. A ball like [−1, 0] passes.*
- float() of an exact Arb number X ≥ 0 has a relative error of at most 2u if X ≥ 2⁻¹⁰²², and gives a number ≥ 0 if X is smaller. *Specification: `Common/Assumptions.md`, section 8, L3 (the nearest double, so an error of u; source of python-flint 0.9.0 and documents of FLINT).* The proof below uses 2u; even 80u would be paid.
- Python writes a double with 18 digits as the nearest decimal. *Specification: `Common/Assumptions.md`, section 8, N7; document of Python.*

**Concludes.** One output, a text. Read as a decimal number D it satisfies **D ≥ X ≥ x**, X the upper end of the ball.
- If the ball is exactly {0}, the text is "0". For every other ball D ≥ 0.9·10⁻³⁰⁰, so D > 0.
- If a step exceeds the largest double, the text is "inf" and claims nothing. *`defect/ranges.py:124` refuses it, and the reader of numbers raises an error (`data/exact.py:42`), so `final.py:31-33` gives no result. Every number above 10¹⁰⁰ is refused too (`defect/ranges.py:151-158`).*
- D is not much too large: D ≤ (1 + 95u)·X + 1.1·10⁻³⁰⁰. No conclusion of the audit needs this.

**Computes.** With F = RN(1 + RN(10⁻¹⁴)) = 1 + 90u: y = RN(RN(float(X)·F) + RN(10⁻³⁰⁰)), and D is y rounded to 18 digits.

**Why.** Let X ≥ 2⁻¹⁰²². Then y ≥ X(1−2u)(1+90u)(1−u)² and the decimal costs at most a factor 1 − u/20. The product is above X(1+85u). If X < 2⁻¹⁰²², then y ≥ RN(10⁻³⁰⁰) > 2⁻¹⁰²², and D > X.

**Used by.** :68; `defect_bounds` :164-174; `norms_bounds` :219, 220, 222, 223, 275.

**Open.** Nothing.

## `midpoint_and_radius` (lines 65-68)

**Assumes.**
- `value` is a ball that contains y; `extra` is a ball that contains a number e ≥ 0. *Caller `norms_bounds`: :258, 268, 270, 272.*
- Both are finite. *Test :59, in `upper_decimal`: a value or an extra that is not finite makes the argument there not finite.*

**Concludes.** One output, a list of two texts (m, D). For every x with |x − y| ≤ e: **|x − m| ≤ D**, where m and D are read as decimal numbers. The readers do read them so: `adjoint/adjoint_stage.py:132-137` through `orbit/tables.py:59-63`, and `final.py:36-43`.

**Computes.** m: the midpoint of the ball, written with 30 digits. D: `upper_decimal` of e + |y − m|, a ball that is formed with the decimal m itself.

**Why.** |x − m| ≤ |x − y| + |y − m| ≤ e + |y − m|. How m was rounded does not matter, because the difference is taken from the written m.

**Used by.** `norms_bounds` :258, 268, 270, 272.

**Open.** Nothing.

## `_root_sum_of_squares` (lines 71-74)

Exact in Arb. For balls v₁, …, v_n it returns a ball whose upper end is ≥ (Σ xₙ²)^½ for all xₙ in vₙ with xₙ ≥ 0. Steps: upper ends, squares, sum, upper end, root. The xₙ must be ≥ 0, since the upper end is squared: *caller* :164, 166-170, where each entry is a sum of norms and of norms times products of rᵢ ≥ 0 and K (`defect_bounds`). The empty list gives 0, the norm over no ring. `zero` is the Arb number 0 at all six calls.

## `_zones` (lines 77-84)

Exact. From part 0 of pass C it returns four lists of ring numbers: inner (class 0), far (class not 0), all rings, and the rings with the mark `inside_pi`. Inner and far have no common ring and together give all. The marked rings contain every point with R < R_Π, because a ring is marked if its left end lies inside (:482, in exact fractions; `_sweep_part` concludes it). That class 0 means χ = 0 is concluded by `CellGrid.__init__` (`orbit/cell_grid.py:123-131`, with a test that the classes come in the order 0, 2, 1 and that the last ring has class 1). That all parts and all passes except S and F have the same rings is tested at :526. Callers: `defect_bounds` :125 and `norms_bounds` :185.

## `_norm_on` (lines 87-90)

**Assumes.**
- `J[name]` is a joined pass. For the given `exponent` a and each ring n of the zone the pair (M, R) stored under ("sq", a, n) satisfies M + R ≥ N_n(F)²/(4π), where F is the field that belongs to a. *Caller: `merge`, conclusion 2, from `_sweep_part`, conclusion 1.*
- **If a ring of the zone has no pair for a, then F = 0 on this ring.** The function does not notice a missing pair and counts it as 0. *Caller: `_sweep_part`, conclusion 1; the page of `orbit/box.py` concludes that a missing name means a function that is 0 on the cell (`plan_centre`, `cell_tangent`, `plan_norms`). In addition there are data checks that count the rings: `checks/data_conditions.py:1022-1046` (C), 1049-1081 (T), 1132-1152 (N; it compares with the coefficients in the files), 1155-1159 (D). `checks/side_conditions.py:707-711, 735-738` demands them.*
- The order a occurs on at least one ring. *Test `orbit/box.py:1201`.*
- Contract of `box.zone_norm` (`orbit/box.py:1194-1203`): it returns a ball that contains (4π·max(Σ(M+R), 0))^½, the sum over the rings of the zone. *`orbit/torus.py:177-180`.*

**Concludes.** Outputs: a ball whose upper end is **≥ N_Z(F)**; and a new entry `by_ring` in `J[name]`, made at the first call and used again later. It holds M + R for each order and ring. The pairs themselves are not changed; nobody changes them between two calls. For an empty zone the ball is {0}.

**Computes.** (4π·Σ_{n in Z}(M_n + R_n))^½. The sum is a sum of exact fractions; 4π and the root have 300 bits with their errors in the radius.

**Why.** The rings are disjoint, so N_Z(F)² is the sum of the N_n(F)². The rest is monotone.

**Used by.** `defect_bounds` :142, 154, 155, 158, 165, 174; `norms_bounds` :227, 236, 268, 270, 272, 275.

**Open.** Nothing.

## `_quadratic_factory` (lines 93-110)

**Assumes.**
- For each ring n of the zone, `J["Q"]["quadratic_bound"][n]` is a k×k matrix B_n with entries ≥ 0 and, **for each fixed κ with |κ| ≤ K′**, B_n[i,l] ≥ (1 − 7·10⁷u)·I_n[i,l] − 10⁻²⁹⁰. Here 4π·I_n[i,l] = ∫₀¹∫_{ring n} |ωᵢ|²|W_l|² dy dσ, with the fields that belong to this κ. *Caller: `merge`, conclusion 2, from `_sweep_part`, conclusion 2.* (The supremum over κ may not stand inside the integral: the rule is exact for polynomials, and a supremum is none. For a fixed q the number κ(q) is fixed, so this is enough.)
- There is a matrix for each ring of the zone. *Test :101; also `checks/data_conditions.py:1084-1094`.*
- The entries are finite and ≥ 0. *Test `orbit/box.py:1179`.*
- There are fewer than 4·10⁵ rings. *Data checks. The breaks of the grid of pass Q are the common breaks, the knots of χ and those of the refinement (`orbit/cell_grid.py:87-91`). The second model is not on this grid (:464). There are at most 300 common breaks in t (`defect/ranges.py:171`), and every break of a field is one of them (test :412-413). The number of knots of χ: they are also breaks of the grid of the stage `norms` (`adjoint/norms.py:267`), which has at most 10⁵ cells (`defect/ranges.py:238`); that grid is used for nothing else here. The refinement by the ratio 1.5 (`orbit/polynomials.py:184-197`) adds at most 45 breaks, because all inner breaks lie between 10⁻³ and 1 − 10⁻⁵ (`defect/ranges.py:170`, for the knots `checks/side_conditions.py:636`). Even if each logarithm there were rounded the wrong way, it would add only two more for each interval.*
- `four_pi` is a ball that contains 4π. *Caller :138 with :124, and :186 with :184.*

**Concludes.** It returns a function `quadratic(i, l, zone)`. For i ≤ l its value is a ball whose upper end is **≥ N_Z(A_il(κ)) for every |κ| ≤ K′**. Both callers use only i ≤ l (:157, :252, :254 with :274). For i > l the value bounds only N_Z(ωᵢ×W_l); no call has this. For an empty zone the value is a tiny number > 0. If a sum overflows, the value is infinite, and `upper_decimal` refuses it (:59). The matrix of a zone is kept inside the function and used again for the same list of rings; `J` is not changed.

**Computes.** *Exact object:* the largest value over |κ| ≤ K′ of (4π·Σ_n I_n[i,l])^½ + [i<l]·(4π·Σ_n I_n[l,i])^½.
- P = RN(RN(S·F₈) + 10⁻²⁸⁰), S the sum of the B_n with one rounding for each ring, F₈ = 1 + 10⁻⁸ rounded = 1 + 9.007·10⁷u.
- The value: (4πP[i,l])^½, plus (4πP[l,i])^½ if i < l, in Arb.

**Why.** Fix κ. |ωᵢ×W_l| ≤ |ωᵢ||W_l|, and Minkowski's inequality for the two terms of A_il. For P: at most 4·10⁵ additions and two more roundings cost less than 4.1·10⁵u. With the 7·10⁷u of the B_n this is less than the 9.007·10⁷u of F₈, second-order terms included. The number 10⁻²⁸⁰ pays 4·10⁵ times 10⁻²⁹⁰ and the underflow of the product. The factor F₈ also pays roundings made in `orbit/box.py:756, 925, 1171`: `_sweep_part` (Why, item 2) counts fewer than 6.981·10⁷ roundings for the three together, by the test `orbit/box.py:718`. The loss there is 10²⁰·2⁻¹⁰⁷³ for each node; it uses |W_l| ≤ 10¹⁰ (data check `defect/ranges.py:109-111`, called at 313).

**Used by.** `defect_bounds` :138 (values at :157); `norms_bounds` :186 (values at :252, 254).

**Open.** Nothing.

## `defect_bounds` (lines 113-175)

**Assumes.**
- `J` holds the nine joined passes with conclusions 1 to 3 of `_sweep_part` for whole rings. *Caller `merge` :534.*
- `first` is part 0 of pass C and has the same rings as C, T, Q. *Caller :519; tests :521, 526.*
- `radius` are the exact numbers rᵢ, k of them. *Caller :530.*
- rᵢ ≥ 0. This function does not test it, and a negative rᵢ would give wrong bounds. *Data check `adjoint/adjoint_stage.py:47` (all rᵢ > 0; the final inequalities need this stage), `defect/ranges.py:256`, `checks/side_conditions.py:606-608`.*
- `d_beta` holds the exact numbers dβᵢ used in the passes. *Caller :534; test :526.* Its indices lie in 0, …, k−1. *Test :134.*
- K ≤ K′. *Test :118, in exact fractions; `kappa_run` is not larger than the number that the passes used (`_sweep_part` :400-402).*
- The orders in pass C are powers of κ, those in pass T are powers of κ times one qᵢ. *Tests :135-137.*
- On each ring with a sum for F₁ there is a matrix G_n (key "gram"). *Test :145-147; `checks/data_conditions.py:1069-1074` demands it on every ring.* On a ring without a matrix all Fᵢ are 0 (`_sweep_part`, conclusion 3).
- In each of the passes C, D, T, Q, L, N some cell was computed again with a longer rule. *Test :119-120.* This is evidence for the degrees. No conclusion rests on it. For the matrices B of pass Q it is not even evidence: the repetition does not compare them (`orbit/box.py:938-953`).

**Concludes.** One output, a dictionary of decimal texts, each a number as `upper_decimal` gives it. `J` gets the entries `by_ring` (`_norm_on`). **All bounds are full bounds, loss included**, so `final.py:543, 581` need no amount of their own for `x_star` and `x_star_box`. For the part that comes from the matrices G this is meant as "in a run that ended with PASS", see "Why". For every q with |qᵢ| ≤ rᵢ:
- **`x_star` ≥ N(D^q)**, over all of space.
- `x_inner` ≥ N_inner(D^q) and `x_far` ≥ N_far(D^q).
- **`x_star_box` ≥ N_inner(D^q − F₀)**.
- `x_centre` ≥ N(F₀), and `F_tangent[i]` ≥ N(Fᵢ).
- `x_star_pi` and `x_star_box_pi`: the same as `x_star` and `x_star_box`, but over the rings that meet R < R_Π.
- `terms_all` and `terms_pi`: bounds for the four groups F₀; Σqᵢ Fᵢ; the terms with higher powers of κ; Σqᵢq_l A_il. Over all rings, and over the rings that meet R < R_Π.
- `kappa_bound` ≥ K.

The final inequalities read `x_star` and `x_star_box` (`final.py:543, 581`); `norms_bounds` reads `x_far` (:275, 537). The other numbers are only recorded and tested for their size (`defect/ranges.py:271-287`, `checks/data_conditions.py:1213-1252`). For k = 0 the program stops earlier (`data/read.py:769`).

**Computes.** *Exact object:* sup_q N_Z(D^q). For each ring n the bound is T_n = N_n(F₀) + L_n + H_n + Q_n with
- L_n = min( Σᵢ rᵢN_n(Fᵢ), (4π Σ_{i,l} rᵢr_l(|M_il| + R_il))^½ ), where (M_il, R_il) is the entry of G_n: its midpoint and radius;
- H_n = Σ_{a≥2} KᵃN_n(A₀⁽ᵃ⁾) + Σᵢ Σ_{a≥1} rᵢKᵃN_n(Aᵢ⁽ᵃ⁾);
- Q_n = Σ_{i≤l} rᵢr_l·quadratic(i, l, ring n).

Then `x_star` = (Σ_n T_n²)^½ over all rings, `x_inner` and `x_far` over the inner and the far rings. `x_star_box` is the same sum over the inner rings without N_n(F₀). The `terms` use the formulas for a whole zone at once; in L the matrices G_n are then added before the absolute value. All this is done with exact fractions and Arb balls; the only rounded steps are those of `upper_decimal` and `_quadratic_factory`.

**Why.** On one ring the triangle inequality and |κ| ≤ K give N_n(D^q) ≤ N_n(F₀) + N_n(Σqᵢ Fᵢ) + H_n + Q_n. The second term is at most the first number in L_n. Its square is at most 4πΣqᵢq_l(G_n)_il by conclusion 3 of `_sweep_part`, hence at most the square of the second number. The squares of disjoint rings add.
*Very small numbers.* The sums (M, R) have no loss: each radius of a kernel contains 2⁻¹⁰⁰⁰, and the rows are added as fractions (`orbit/torus.py:140-169`). The loss in the matrices B is paid by 10⁻²⁸⁰ (`_quadratic_factory`). What is left are the matrices G_n, made by `add_pairing` from lengths that can each be too small by about 10⁻¹⁵⁷.
- *Size.* M + R of the sum for Fᵢ is a bound for every field inside the balls of the samples. So the length and the error length of each row of `add_pairing` are, up to a small factor, at most `F_tangent[i]`, and this is ≤ 10¹⁰⁰. *Later test: `defect/ranges.py:151-158`, called at 315. It reads the stored number, and `final.py` reads that stage (`final.py:117, 267`).* No circle: `F_tangent` comes from the sums alone, not from G.
- *Loss.* One call loses at most about 10⁻⁵⁶. There is one call for each slab of a cell, and a slab has at least one node. A ring has at most 99 cells (*data check* `defect/ranges.py:171`), and in the certified run a cell of pass T has at most 144 nodes in t (*fact of the certified run*: degree 5 of χ and the program's own degree rules, as in `_sweep_part`, Why, item 2), so there are at most 14,256 calls for one ring. So the loss is below 10⁻⁴⁸. Even 10¹⁰ calls would be paid.
- *Payment.* Each radius R_il of a ring is at least 10⁻³⁰(1−9u). *Later test: `defect/ranges.py:96-106`, called at 304-310, also for the key "gram".* Of the factor 1+8u in `add_pairing` at least 4u is not used, that is 4·10⁻⁴⁶. (The page of `orbit/box.py`, `add_pairing`, finds more: 5·10⁻³⁷.)

So conclusion 3 of `_sweep_part` holds without loss. If the first number in L_n is the smaller one, G_n is not used at all.

**Used by.** `merge` :534.

**Open.** Nothing.

## `norms_bounds` (lines 178-276)

The function returns ten different things. They are called here by their names.

**Assumes.**
- `J` holds the nine joined passes with conclusions 1 to 6 of `_sweep_part`, among them the unused factor 1 + 5·10⁻¹⁰ of the suprema of pass F (conclusion 5). *Caller `merge` :536.*
- `first`, `radius`, `d_beta` as in `defect_bounds`, with rᵢ ≥ 0. *Same suppliers.*
- `kappa` is a ball that contains K. *Caller :535.*
- `n_forces` = `n_adjoints` = k, and in pass N the forces have the indices 0, …, k−1 and the adjoints k, …, 2k−1. *Caller :536; tests `data/read.py:774-780` and :532; order at :447.*
- `adjoint_rows` is the list that pass Q used: column c of its table belongs to the adjoint with number `adjoint_rows`[c]. *Caller :536 and :405, 441, both from the same parameters.*
- `x_far` is a text whose value is ≥ N_far(D^q). *Caller :537, from `defect_bounds`.*
- `gradW_lower`: 0 ≤ E < 1/2 for the weight error E of pass D. *Test :190; E ≥ 0 by the tests `orbit/cell_grid.py:298-299`.* Every inner ring has a sum for every curl. *Test :195.* Every field is free of divergence and decays, so that ‖∇v‖ = ‖curl v‖. *By construction: one component is calculated from the others so that the divergence is 0 (`orbit/defect_program.py:134-154`; the page of that file concludes it). The decay at infinity is a data check, `data/read.py:429-433`, made when `half_domain` reads the fields (`defect/defect.py:345`), and once more `data/field_guards.py:33-34`. That divergence 0 and this decay give the equality of the norms, for every κ, is shown on the page `orbit/defect_program.md`, "The velocity as a field in space", conclusion 6. No line of this file tests either.*
- `far_sup`, `far_gradL3`: exactly ten suprema of pass F are used. All are present, and > 0 on every far cell of the grid of pass F. *Tests :203-207; "not a number" fails.* No power of κ above 3 occurs. *Test :218. That there are no other keys: `checks/data_conditions.py:1162-1165`, demanded through 1177-1189.* 0 ≤ χ ≤ 1. *Test `orbit/cell_grid.py:118-122`.*
- `gradU_L3`: there are fewer than 4·10⁷ cells. *Fewer than 4·10⁵ rings (`_quadratic_factory`) times at most 99 (`defect/ranges.py:171`).*
- The tables of pairings have the right shapes. *Data checks `checks/data_conditions.py:1084-1094, 1201-1210`.* Their numbers are finite. *Test `orbit/box.py:1189`.*
- The weight errors E of the passes C, T, Q, L are finite. *Data check `checks/side_conditions.py:594-597`.* One that is not finite makes a radius that `upper_decimal` refuses.

**Concludes.** One output, a dictionary; `J` gets the entries `by_ring`. "Ball" means a pair (m, D) of `midpoint_and_radius`: the exact number differs from m by at most D. For every q of the box:
- **`gradW_lower`**, a text D. If D > 2⁻¹⁰²⁰, then **D ≤ N(∇W^q)**, a full bound, loss included: the sums of pass D have no loss, and the rest is exact up to F₋. If D is smaller, 0 or negative, nothing is claimed. *`final.py:656` needs D > 10⁻²⁰.*
- **`U_sup[i]`** ≥ |Wᵢ| everywhere in space and time, for all |κ| ≤ K′.
- **`gradU_L3[i]`** ≥ ‖∇Wᵢ‖₃ at every time, for all |κ| ≤ K′. Nothing has to be added for very small numbers.
- **`far_sup`** ≥ |W₀^κ − W₀| everywhere, for all |κ| ≤ K. W₀^κ is the centre with the phase that belongs to κ. For R ≤ R_m the difference is 0.
- **`far_gradL3`** ≥ ‖∇(W₀^κ − W₀)‖₃ at every time, for all |κ| ≤ K. For this and for `far_sup` the small loss of pass F is paid only if the bound is ≥ 10⁻¹⁰⁰. *Later test `defect/ranges.py:151-158`, called at 315: each bound is 0 or at least 10⁻¹⁰⁰.* It is 0 only if K = 0, by the test :203-207; then κ = 0 for all q, and 0 is right.
- The four kinds of balls `pair_F0`, `pair_Fe`, `pair_b`, `m2` hold up to the loss. In a run that ended with PASS their radii pay the loss, by an estimate by hand with the lengths of `Common.Lengths.rows` (page `Common/Lengths.md`; see Why). They become `m0`, `m1`, `e_row` and `m2` of `final.py:636-646` through `adjoint/adjoint_stage.py:230-237`. **`pair_F0[j]`**, a ball for ⟨F₀, ζⱼ⟩_inner. **`pair_Fe[j][i]`**, a ball for ⟨Fᵢ, ζⱼ⟩_inner. **`pair_b[j][l]`**, a ball for ⟨b_l, ζⱼ⟩.
- **`m2[j]`**, a list of [i, l, ball] for all i ≤ l. The ball is for −⟨A_il, ζⱼ⟩_inner − dβᵢ⟨A_l⁽¹⁾, ζⱼ⟩_inner − [i<l]·dβ_l⟨Aᵢ⁽¹⁾, ζⱼ⟩_inner.
- **`res[j]`** ≥ |⟨D^q, ζⱼ⟩_far|, a full bound, loss included. It is made from `x_far` and a norm of pass N, not from the tables of pairings.

Together the last items give ⟨D^q, ζⱼ⟩: on the inner rings ⟨D^q, ζⱼ⟩ = ⟨F₀, ζⱼ⟩ + Σqᵢ⟨Fᵢ, ζⱼ⟩ − Σ_{i≤l} qᵢq_l·m2(j,i,l). This is how `adjoint/adjoint_stage.py:230-238` and `final.py:641-651` use them.

*Branches.* If `d_beta` is empty, the terms with dβ are 0 (:237). For j not in `adjoint_rows` the pairing ⟨A_il, ζⱼ⟩ is enclosed by 0 ± quadratic(i,l,inner)·N_inner(ζⱼ) (:254). If pass F or the far rings were missing, the tests :203-207 stop the call, so the other values at :202, 210, 212 are never used.

**Computes.**
- `gradW_lower`. S₀ = Σ(M − R) and Sᵢ = Σ(M + R) over the rings of pass D, for curl W₀ and curl Wᵢ. Y = (4πS₀/(1+E))^½ − Σrᵢ(4πSᵢ/(1−E))^½ in Arb; a negative S₀ counts as 0. Then D = RN(float(Y₋)·F₋) in 18 digits, Y₋ the lower end of Y, F₋ = 1 − 90u.
- `U_sup[i]`: the largest of the stored suprema of pass S over all cells, then `upper_decimal`.
- `gradU_L3[i]` = (4π·RN(s·F₈))^⅓, s the rounded sum of the numbers o_c of pass H over all cells, F₈ = 1 + 9.007·10⁷u.
- `far_sup` = (K·V₁/e + Σ_{a=1}^{3} KᵃV⁽ᵃ⁾)/R_m; `far_gradL3` = (4π)^⅓/R_m·(K·V₁′·(6/81)^⅓ + (Σ_{a=1}^{3} KᵃV′⁽ᵃ⁾)·(1/3)^⅓). The V are the largest suprema of pass F over all cells. R_m is the left end of the first far ring of pass C, as an exact number.
- A ball for ⟨F, ζⱼ⟩: midpoint 4πM, radius 4πR + E·N(F)·N_inner(ζⱼ), with the entry (M, R) of the table and E of the pass. The tables are those of `_sweep_part`, conclusion 4. For `m2` the balls of the summands are combined by the triangle inequality.
- `res[j]` = `x_far`·N_far(ζⱼ).

**Why.**
- `gradW_lower`. The rule of pass D has |S − I| ≤ E·I for each integral I. So N_inner(curl W₀) is ≥ the first root and N_inner(curl Wᵢ) ≤ the second. χ = 0 there, so κ does not enter. N(∇W^q) = N(curl W^q) ≥ N_inner(curl W^q). For Y₋ ≥ 2⁻¹⁰²² the factor F₋ pays 2u for float(), u for the product and u/20 for the decimal. For smaller Y₋ the text is at most 2⁻¹⁰²¹.
- `gradU_L3`. ∫|∇Wᵢ|³ ≤ 4πΣ_c o_c. A sum of n numbers ≥ 0 loses at most (n−1)u, in any order; n < 4·10⁷, and F₈ pays it.
- `far_sup`. The phase of a mode with frequency w turns by wκg(R), 0 ≤ g ≤ ln(R/R_m). So the difference is at most (Σ KᵃV⁽ᵃ⁾ + K·V₁·ln ρ)/R with ρ = R/R_m > 1, and ln ρ/ρ ≤ 1/e. For the gradient there is one more factor 1/R; ∫₁^∞ ρ⁻⁴ dρ = 1/3 and ∫₁^∞ ρ⁻⁴ ln³ρ dρ = 6/81. *Small numbers:* the stored V can be too small by 10⁻¹³⁰. They contain an unused factor of at least 1 + 5·10⁻¹⁰ (conclusion 5 of `_sweep_part`), K ≤ 1 (`defect/ranges.py:162`) and R_m ≥ 10⁻² (`defect/ranges.py:75, 170`, `checks/side_conditions.py:636`). So for a bound ≥ 10⁻¹⁰⁰ the unused part is above 10⁻¹¹², far more than the loss.
- R_m is the same in both grids: it is the knot of χ where χ stops being 0. The knots are breaks of every grid (`orbit/cell_grid.py:88-91`), and a cell has class 0 exactly if the polynomial piece of χ on it is 0 (`orbit/cell_grid.py:123-125`).
- Pairings. The rule with signed weights has an error of at most E·N(F)·N(ζⱼ), the rounding is in R. In `pair_b` the zone "all rings" is allowed, since b_l = 0 for R > R_m. The formula for `m2` follows from the expansion of D^q on the inner rings with κ = Σdβᵢqᵢ.
- Loss of very small numbers in `pair_F0`, `pair_Fe`, `pair_b`, `m2` (estimate by hand): a limit for the lengths is needed only in calls with a tiny row. There 10⁹⁸ is enough for the other row, and `Common.Lengths.rows` gives at most 10⁹⁶ (`_sweep_part`, Why). For their use in `final.py` lengths up to 10¹²⁰ are enough (`final.md`, `last_inequalities`, (f)). The other six results do not need it.

**Used by.** `merge` :536.

**In Lean.** `norms_bounds.contract` (`DefectSweep.lean`) has the arithmetic of all ten outputs. What the function reads from the joined passes are variables, and what `_sweep_part` concludes about them stands as assumptions. No Lean theorem supplies these: the sums of the rings, the matrices of pass Q, and the tables of pairings, for which the loss of very small numbers is taken as already paid (by hand on this page; the lengths are bounded by `Common.Lengths.rows`). For the suprema of pass F, `cell_suprema.over_cell_factor` gives the factor at each point of a cell, but no Lean theorem leads from it to the assumption about the largest values over all cells. `gradW_lower` is stated for the norms over the inner rings. Not in Lean: N(∇W) = N(curl W) ≥ N over the inner rings; the mathematics that makes the formulas of `far_sup` and `far_gradL3` bounds of the norms (the inequality of Minkowski in L³ among it: the theorem says only that the numbers are not below the formulas); the caches, lists, keys and tests of shapes. A result is shown to exist only for data without tangents, forces, cells and rings, with one adjoint whose numbers are 0 (`norms_bounds.exists_result_trivial`).

**Open.** Nothing.

## `_encode` (lines 279-299)

Exact; `_sweep_part` :485 needs that nothing is changed on the way to the disk. It turns a value into lists, texts and whole numbers, and collects the arrays in the dictionary `arrays`, which it fills: each array under its own new name. A double becomes its hexadecimal text (also infinite and "not a number"), a fraction the text p/q, a dictionary a list of pairs. Numbers of NumPy become numbers of Python first. Any other type gives no result (:299). `arrays` must be empty at the start or hold only names given here. *Caller :484-485.*

## `_decode` (lines 302-317)

Exact. **`_decode`(`_encode`(x)) = x**, if `arrays` holds the same arrays under the same names: each marked entry is turned back into the same double, fraction, tuple, array or dictionary. Lists stay lists, tuples stay tuples, the order of a dictionary is kept. Between the two calls stands the store: it writes whole numbers and texts as they are and arrays bit by bit (`driver/store.py:144-153`), reads them back (194-207), and compares the check sum of the file with the listed one (178-192). A check sum once formed is used again as long as size, time stamp and number of the file are the same (156-168). Callers: :323 and `checks/data_conditions.py:982`.

## `_read_part` (lines 320-323)

Exact. It returns the dictionary that `_sweep_part` stored for this unit, with the same numbers. If the file is missing or was changed, there is no result (`driver/store.py:188-190, 208-209`). Callers: `merge` :517; `defect/ranges.py:308`, which reads the radii of the pairings; `checks/side_conditions.py:178`, which reads the weight errors.

## `_fields_of_pass` (lines 341-358)

**Assumes.** The files hold the fields that the theorem speaks about, and `half_domain` returns them exactly. *Contract of `data/read.py:343-355`.* `name` is one of the nine letters. *Caller :393; the names come from `units` (:489-490).*

**Concludes.** Outputs: (W₀, tangents, forces, adjoints), with the coefficients on the card when they are used. Nothing is changed. W₀ is always read. Otherwise a list is either complete, with k fields in the order 1, …, k, or empty:

| list | complete in the passes |
|---|---|
| tangents | T, Q, L, D, H, S |
| forces | C, T, L, N |
| adjoints | C, T, Q, L, N |

These are the lists that `_sweep_part` uses in each pass. All fields that are read have the same constants m, L0, r_c, β_c as W₀ (test :354). The tangents have the cut-off of W₀ (test :356; knots and coefficients are compared as doubles, the form in which the grid uses them; "not a number" fails). No force and no adjoint has a pressure (test :346). The cut-offs of forces and adjoints are not compared here, only in the stage `format` (`data/format.py:150-160`). In this file nothing depends on them, because the passes use these fields without κ (`orbit/box.py:964, 1009, 1106`).

**Computes.** Reading and three tests; no arithmetic.

**Why.** By reading.

**Used by.** `_sweep_part` :393.

**Open.** Nothing.

## `_covered` (lines 367-384)

**Assumes.** The returned test gets the grid of the pass and the set of cells (i, j) that have a plan. *Caller: `box.sweep`, `orbit/box.py:890-891`, in every part and for all cells, not only those of the part.* The classes of the rings are right. *`orbit/cell_grid.py:123-131`.*

**Concludes.** It returns a test. If the test passes, each cell below has a plan:

| pass | cells that must have a plan |
|---|---|
| C, T, Q, H, S | all |
| D | exactly the cells of the inner rings, no other |
| L, N | the cells of the inner rings |
| F | the cells of the far rings |

The last ring is left out for D. It is never an inner ring: its class is 1 by a test (`orbit/cell_grid.py:128`). So "without the last ring" removes nothing. If it did, :195 would fail.

**What a pass of this test does not say.** That a plan contains every field that is not 0 on the cell. This is the contract of the plan functions in `orbit/box.py` and `orbit/suprema.py`. For N on the far rings there is no demand here, since a force or an adjoint may be 0 there; `checks/data_conditions.py:1132-1152` compares with the coefficients in the files.

**Computes.** Two sets of pairs of whole numbers, and "is contained in" or, for D, "is equal".

**Why.** By reading.

**Used by.** `_sweep_part` :471.

**Open.** Nothing.

## `_sweep_part` (lines 387-486)

**Assumes.**
- The parameters are exact numbers or finite doubles: dₐ (k numbers), λ⁰, λ, `kappa_bound`, R_Π, and breaks that increase strictly from 0 to 1. *Tests `data/read.py:766-781, 1128-1170`.*
- The fields: `_fields_of_pass`. *Called at :393.*
- If some dβᵢ is given, there is a cut-off χ. *Test :398.* Since dβ has k ≥ 1 entries, β counts as moving in every certified run.
- There are no "exactly paired rows". *Test :404.*
- Every break of every field is a break of the parameters. *Test :412-413.* So all passes have the same breaks before the refinement.
- No force acts on a far ring or on the last ring. *Test :425, called for every cell in passes C and T (:431, 436). The other passes read the same forces. Also `data/format.py:181-184`.*
- Low words are kept in the kernels, Arb works with 300 bits, and kernels are compiled in the folder of this run. *Caller `run` :496-499.* Products of matrices on the card go through the program's own kernel, in full double precision. *`driver/worker.py:189-191`, contract of `arith/fma_products.py`; `orbit/box.py:883` tests samples in every part.*
- Contracts of the called functions. For each cell with a plan the numbers of nodes, the weights and the kernels give what stands under "Concludes". *`orbit/box.py`: `plan_centre` and `cell_centre` (961-1079), `plan_tangent` and `cell_tangent` (234-274, 319-490), `plan_quadratic` and `cell_quadratic` (630-805), `plan_linear` and `cell_linear` (808-871), `plan_norms` and `cell_norms` (1104-1120), `plan_curl` and `cell_curl` (1123-1145), `sweep` (874-958), `export_pairings` (1186-1191). `orbit/suprema.py`: `plan_suprema`, `cell_suprema`, `plan_lp`, `cell_lp`, `l3_bounds` (49-125, 150-255). Their pages must conclude it.*
- For the loss in the pairings (Why, at the end): each radius is ≥ 10⁻³⁰ (*data check* `defect/ranges.py:105, 304-310`), and the lengths are at most 10⁹⁶ (`Common.Lengths.rows`). This uses L4 in a weak form and L5: *specification*, `Assumptions.md`, section 8 (source of FLINT 3.6.0 and of PyTorch 2.9.1).
- `rational_to_ball` encloses each λ. *Contract of `arith/balls.py:203-220`.*

**Concludes.** The function returns nothing. It writes one unit "part" to the store (:486). The dictionaries `pairings` and `accumulated` live only inside the call. The stored part belongs to one pass and one of 8 parts of the cells, and says for the cells of this part:
1. **Sums** (passes C, T, N, D). Under ("sq", a, n) stands a pair (M, R) of fractions, summed over the cells of ring n. For C, T, N: M + R ≥ ∫∫|F|²/(4π) over these cells. If the pair is missing, F = 0 there. The field F of the order a:
   - C: a = () is F₀; a = (−1, …, −1) with a entries is A₀⁽ᵃ⁾.
   - T: a = (i) is Fᵢ; a = (−1, …, −1, i) with a times −1 is Aᵢ⁽ᵃ⁾.
   - N: a = (l) is b_l for l < k; a = (k+j) is ζⱼ.
   - D: a = (0) is ω₀ and a = (i+1) is ωᵢ, on inner rings only. Here |M − S| ≤ R with a number S that satisfies |S − I| ≤ E·I, where I is the exact integral divided by 4π and E the weight error of the pass.
2. **Matrices** (pass Q), one for each ring in which this part has a cell: B[i,l] ≥ (1 − 6.981·10⁷u)·I[i,l] − 10⁻²⁹⁵ for each fixed κ with |κ| ≤ K′, where 4π·I[i,l] = ∫∫|ωᵢ|²|W_l|² over the cells of this part in the ring. With at most 8 parts added this is what `_quadratic_factory` assumes.
3. **Matrices G** (pass T), one for each ring: with entry (M_il, R_il), and for all real q, ∫∫|ΣqᵢFᵢ|²/(4π) ≤ Σ qᵢq_l g_il for some numbers |g_il − M_il| ≤ R_il. A ring has no matrix only if all Fᵢ are 0 on its cells of this part. The loss is paid for whole rings, by two later tests: see "Why" of `defect_bounds`.
4. **Tables of pairings.** Up to the loss of very small numbers (Why, at the end), an entry (M, R) means: |P/(4π) − M| ≤ R + E·N(F)·N(ζⱼ)/(4π), P = ⟨F, ζⱼ⟩ over the inner cells of the part, E the weight error of the pass. If a table is missing in a part, P = 0 for all its entries on this part.
   - C, "centre_tests"[0][j]: F = F₀. T, "tangent_tests"[i][j]: F = Fᵢ.
   - L, "linear_tests"[i][j]: F = Wᵢ for i < k, F = b_l for i = k+l. L, "kappa_tests"[i][j]: F = Aᵢ⁽¹⁾.
   - Q, "second_order_tests"[i][l·p+c], p the number of rows in `m2_rows`: P = ∫∫(ωᵢ×W_l)·ζⱼ, j = `m2_rows`[c]; with the bound N(|ωᵢ||W_l|) instead of N(F).
5. **Suprema.** S, key (False, (), 0): for each cell and i a number ≥ |Wᵢ| on the cell, for all |κ| ≤ K′. F, key (g, (−1, …, −1), n) with a entries −1: for each far cell a number s with (1 + 5·10⁻¹⁰)·R·Σ mult·|w|ⁿ|V| ≤ s + 10⁻¹³⁰. The sum is over the modes, V is the coefficient of κᵃ in W₀ (g False) or in R∇W₀ (g True), w the frequency of the mode, mult = 2 except 1 for the mode (0,0).
6. **L³ numbers** (pass H, key "L3"): for each cell c and i a number o with ∫_c|∇Wᵢ|³ ≤ 4π·o, at every time and for each fixed |κ| ≤ K′. There is no loss from very small numbers, because each radius of a kernel contains 2⁻¹⁰⁰⁰ (page of `orbit/suprema.py`, `cell_lp` and `l3_bounds`). The key "L2" is stored too, and nobody reads it.
7. **Grid and constants:** the breaks, the classes, the cells of the part, the number of cells of the whole grid, the number of cells computed twice, `par`, dβ, `kappa_run` = K′ as an exact number. `inside_pi`[n] is true exactly if the left end of ring n has R < R_Π.

*Options.* The nine letters are the nine branches (:429-460); another name stops the call (:462). In pass C the forces are used only if some λ⁰ is not 0. In the certified run all are 0 (`final.py:263`). Pass Q makes the table of pairings only if `m2_rows` is not empty; `checks/data_conditions.py:1091` demands this. Fixed arguments: matrices G are always made (:438); no rows of single modes are made (`None` at :432, 438); in pass Q the list of pairs for exact cross terms is empty (:442), so this pass has no sums; pass F uses the factor R and the powers n = 0, 1 of the frequency (:459-460), pass S neither (:456-457). The sizes `BATCH`, `CHUNK_BYTES`, `SLAB_BYTES` and `OVERSAMPLING` change speed and sharpness only; the called functions put the errors that result into the radii. A part without cells stores empty sums; for pass H then no suprema (:475).

**Computes.**
- dβᵢ = 2m·dₐ[i], exact.
- The double for κ on the card: the next double above `float(kappa_bound)` if that is too small (:400-402). So it is ≥ K′ (`kappa_run`).
- The grid: the common breaks of the parameters and the knots of χ, refined in t with the ratio 1.5, for S and F with 1.2 (:466). Extra nodes: none. A weight that is no polynomial is replaced by a polynomial of degree 8, for L and N 16 (:467); on the last ring the degree in t and x is twice that (`orbit/cell_grid.py:136`).
- For each cell of the part the plan and then the cell function of the pass. Every 97th cell, and every ninth cell of a row on the first and the last ring, is computed again with longer rules, if it was not cut into slabs; the two results must agree within their errors (`orbit/box.py:930-953`). Compared are the sums and the tables of pairings. In pass Q there are no sums, and the matrices B are not compared; so for Q the test sees only the pairings, and on a far ring nothing. This is a test of samples and supplies nothing.
- `inside_pi`: L0·t < R_Π(1−t) in exact fractions, t the left break of the ring (:482).
- The result is encoded and stored.

**Why.** The called functions are used only through their contracts on the pages `orbit/box.md` and `orbit/suprema.md`. (For `sweep`, `cell_centre` and `cell_linear` the proof is a matter of that page.)

*Parameters.* dβᵢ = 2m·dₐ[i] is exact, because m is a whole number (*test* `data/read.py:183`) and dₐ[i] a fraction. `float` gives a double next to K′. If it is below K′, the next double above is ≥ K′. So `K_double` ≥ K′, and the ball around 0 with this radius, which `sweep` gives to the kernels, contains every κ with |κ| ≤ K′. `kappa_run` is K′ itself.

*Grid.* The empty field `mesh` has no scalars and no keys. It only adds the breaks of the parameters, and by :412-413 every break of a field is one of them. So before the refinement the breaks in t are those of the parameters and the knots of χ, the same in all passes. The refinement depends only on these and on the ratio. So C, D, T, Q, L, N, H have one grid, and S, F have one.

*From a cell to the space.* A cell function averages over the two angles a = (a₁,a₂) and integrates over the cell with R² dR dx. At a fixed point (R,θ) the angles are a₁ = mφ+τ, a₂ = mφ−τ, up to a shift that depends on R and κ only; τ runs through one full turn in a period. The mean of e^{ij·a} over φ and τ is 0 unless j₁+j₂ = 0 and j₁−j₂ = 0. So it is the mean over the torus, and the shift plays no part. This holds for every integrable function of the two angles, not only for finite sums of e^{ij·a}; below it is used for |F||ζⱼ|. For (φ, τ) → (mφ+τ, mφ−τ) is a homomorphism of the torus onto itself (its determinant is −2m ≠ 0), and such a map carries the uniform measure to the uniform measure. In particular the norms of Aᵢ⁽ᵃ⁾ do not depend on the phase that κ makes. The map (x, φ) → (−x, −φ) at a fixed time is a half turn of the space about an axis. Call it H. All fields satisfy F(Hy) = H F(y), also forces and adjoints. For the scalars this is the rule on the page `data/read.md`, `_half_families`, conclusion 3 (`half_domain` is called for each field); for the velocity it follows on the page `orbit/defect_program.md`, "The velocity as a field in space", conclusion 5. H is a rotation. So the curl, the Laplacian, y·∇, the time derivative and the product × of such fields follow the same rule. So does the gradient of a pressure π, because π(Hy) = π(y) by the rule for the scalars. Hence each term F of the equation follows it. So |F(Hy)| = |F(y)| and (F·ζⱼ)(Hy) = (F·ζⱼ)(y), and the integrals over x < 0 and over x > 0 are equal. The breaks, the axis and the origin have volume 0, and no part of a derivative sits there (conclusion 2 of that section). Together: ∫₀¹∫ over the cell and its mirror image = 2·2π·(integral over the cell of the mean) = 4π·(what the cell function sums). This is the 4π in all conclusions. A supremum over x ≥ 0 and all angles is one over the whole sphere. The axis and the origin add nothing to the supremum of a field, of its gradient or of its curl, because these are continuous there (conclusion 1 of that section).

*Which cells.* By `sweep`, conclusions 1, 2, 4 and 8, each cell of the part with a plan is added exactly once, slab by slab. The dry run returns before it adds anything. The second calculation leaves no trace in the sums and pairings; it runs only in passes with a period for it, and these do not use `accumulated`. *Test* `_covered`: every cell that a pass must cover has a plan. So on the rings that the conclusions speak of, a missing plan or a missing name means that the function is formally 0 there. (On other rings a pass can leave out cells although the fields are not 0: D and L beyond the inner rings, F on the inner rings. Nothing is concluded there.) The pairs [M,P] satisfy |S−M| ≤ P for the exact sum S of the rule. For weights W⁺ and an integrand ≥ 0, S ≥ integral, so M+P ≥ integral.

*Error of the signed weights.* For the mean G of F·ζⱼ the rule W° has on each cell an error ≤ E∫|G| ≤ E∫(mean |F||ζⱼ|). Added over the cells of the part, with E the largest one and the inequality of Cauchy and Schwarz, this is ≤ E·N(F)N(ζⱼ)/(4π). `add_pairing` puts the rounding into R. This is conclusion 4 in all four passes, once F is named.

*The nine branches* (the arguments are compared in the order of the parameters of the called function):
- **C.** `plan_centre` and `cell_centre` get W₀, the forces, λ⁰ as one row, and the adjoints. If all λ⁰ are 0, the plan has no forces, and Σλ⁰_l b_l = 0 is right. The order e = (−1,…,−1) with a entries is the coefficient of κᵃ, so F₀ and A₀⁽ᵃ⁾. Conclusion 1 of `cell_centre` gives item 1, conclusion 2 gives "centre_tests"[0][j] with F = F₀, since on inner rings the part κA₀⁽¹⁾ is not paired there.
- **T.** Row i of `lambda_balls` belongs to tangent i and column l to b_l, as `forcing_mix` wants it. Fᵢ contains dβᵢA₀⁽¹⁾ and Σ_l λᵢ_l b_l (`tangent_program`, conclusion 2). Conclusions 1 to 3 of `cell_tangent` give item 1; on inner rings Aᵢ⁽¹⁾ comes from its conclusion 2. Conclusion 4 gives item 3: the numbers g_il of the slabs and cells add up, and so do the radii. A ring has no matrix only if the power (0) has no integrand on any of its cells, that is if all Fᵢ are formally 0. Conclusion 5 gives "tangent_tests".
- **Q.** `plan_quadratic` gets the tangents, the ball for κ, all adjoints (for the number of samples) and the list ζⱼ, j = `m2_rows`[c], c = 0, …, p−1. So column l·p+c belongs to W_l and to this ζⱼ (conclusion 3 of `cell_quadratic`), and |mean((ωᵢ×W_l)·ζⱼ)| ≤ mean(|ωᵢ||W_l||ζⱼ|). For item 2 see below.
- **L.** The list is tangents, then forces, with k = the number of rows of "kappa_tests". So row i < k is Wᵢ and row k+l is b_l. The field Aᵢ\* of conclusion 2 there is Aᵢ⁽¹⁾ on inner rings: with χ = 0 only the slots 12-14 contain κ, through the term −(i/2)wκ of Λ (page `orbit/defect_program.md`, Notation).
- **N.** The list is forces, then adjoints: index l < k is b_l, index k+j is ζⱼ. A cell without a plan has all of them 0.
- **D.** The list is W₀, then the tangents: index 0 is ω₀, index i+1 is ωᵢ. Conclusion 1 of `cell_curl` gives |S−I| ≤ E·I on each cell. The I are ≥ 0, so this adds up with the largest E.
- **H.** Conclusion 2 of `l3_bounds`.
- **S.** Kind "v", exponent 0 of R, power 0 of w. By conclusion 2 of `cell_suprema` the number is ≥ Φ ≥ |Wᵢ| for each fixed κ of the ball, without a loss.
- **F.** Only rings of a class ≠ 0 are planned. Kind "vG", exponent 1 of R, powers 0 and 1 of w. The key (g, e, n) and the loss 10⁻¹³⁰ are those of conclusion 2 there. The unused factor 1 + 5·10⁻¹⁰ comes from the factor 1 + 10⁻⁹ in **Computes** of `cell_suprema` and the sizes in its **Why**, *Small numbers*: a finite s also satisfies (1 + 5·10⁻¹⁰)·Φ(t,x) ≤ s + 10⁻¹³⁰ (in Lean `cell_suprema.over_cell_factor` in `Audit/orbit/SupremaFactor.lean`, from the bounds at the nodes, for sizes up to 6.5·10²⁸ of the sum of the multiplicities with |w|ⁿ times the node factors).

*Item 2, the constant.* Let n be the number of nodes of the ring in this part. In `cell_quadratic` an entry loses at most (C+c+4)u, C ≤ 5·10⁷, c ≤ number of nodes of the slab. Then there is one addition for each slab, and a slab has at least one node. All summands are ≥ 0. So in all at most C+4+2n roundings act on one entry. With n ≤ 99·10⁵ this is below 6.981·10⁷, and `join_parts` adds at most 8 more; the sum is below the 7·10⁷ that `_quadratic_factory` assumes. The loss of small numbers is ≤ 10²⁰·2⁻¹⁰⁷³·n < 10⁻²⁹⁵ in each part, so below 10⁻²⁹⁰ for all 8. Here 99 is the largest number of cells in a ring (*data check* `defect/ranges.py:171`), and in the certified run a cell of this pass has fewer than 10⁵ nodes. No line tests the degree of the cut-off χ (`LIMITS.md`, row 39). *Fact of the certified run:* the degree is 5 (`orbit/fields/force_01/index.json`, `chi_m`; the stage `format` asks one χ of all files except a surrogate, `data/format.py:146-159`). With degree 5 and the largest field degrees and exponents that the data checks allow (48 for a basis, 4 for t and 1−t, 2 for x and q; `defect/ranges.py:51, 86-87`), the program's own degree rules (`orbit/box.py` `quadratic_program` and `rounded_rule`, `orbit/cell_grid.py` `weight_rule`), run on a processor, give at most 144 nodes in t and 124 in x, so 17,856 in a cell. For pass T the same calculation with the rules of `orbit/box.py` `tangent_program` and `plan_tangent` gives at most 144 nodes in t. With degree 100 in place of 5 they give 53,072.

*Item 7.* For t < 1 and L₀ > 0: R = L₀t/(1−t) < R_Π exactly if L₀t < R_Π(1−t). The list leaves out only the last break, 1. All other entries are copied from `sweep`. `_encode` writes fractions as p/q, doubles in hexadecimal and arrays as they are, so nothing is rounded. A fault of a kernel or a number that is not finite stops the call in `export_pairings`, `add_sums` or `l3_bounds`; for the suprema of S and F and the matrices of Q the test comes in `join_parts`. ∎ (given the contracts named, and up to the loss that follows)

*The loss of very small numbers in the pairings, conclusion 4* (estimate by hand). Squares below 2⁻¹⁰²² lose digits on the card. So a length or an error length in `add_pairing` (`orbit/box.py:547-557`) can be too small by about 10⁻¹⁵⁷, and the radius of a pairing by this times the other length. The unused part of the radius pays a loss up to 5·10⁻³⁷ (page of `orbit/box.py`, `add_pairing`, Why), since each radius is ≥ 10⁻³⁰ (*data check* `defect/ranges.py:105, 304-310`). Each call pays its loss itself, however long the rows are, unless one of the two rows is *tiny*: its error length plus 1.01·n·u times its length is below 2·10⁻¹⁴⁹ (n the number of entries), and the row is not exactly 0. A call with a tiny row loses at most 3.1·10⁻¹⁵⁷·L, L the larger of the length and the error length of the other row. One entry gets fewer than 1.84·10¹¹ calls (counted on that page). So L ≤ 10⁹⁸ is enough: the loss is then below 6·10⁻⁴⁸, and even for L = 10¹⁰⁶ it is below 6·10⁻⁴⁰. No line excludes tiny rows, and no line tests the lengths. But the page `Common/Lengths.md` derives them from the tested sizes of the data: in a run that ended with PASS every length and every error length is at most 10⁹⁶ (`Common.Lengths.rows`; `LIMITS.md`, section 5). The derivatives of χ play no part: these tables are formed only on inner rings, where χ = 0 (`orbit/box.py:265, 658, 812, 1009`).
*A second payment.* The limit 10⁹⁸ is for what the radii pay by themselves. The amount 10⁻²⁰ at `final.py:645` also pays for `e_row`, `m0`, `m1` and `m2`, for lengths up to 10¹²⁰ (page `final.md`, `last_inequalities`, conclusion (f), with the same count of calls).
*Who relies on it:* the tables of conclusion 4 only, so `e_row`, `m0`, `m1`, `m2` in `final.py`. Not `x_star`, `x_star_box`, `res`, `gradW_lower` and `gradU_L3`: for the matrices G see "Why" of `defect_bounds`, and the others use no table of pairings.

**Used by.** `run` :500. The stored parts are read by `_read_part` and by `checks/data_conditions.py:975-983`.

**In Lean.** `_sweep_part.contract` (`DefectSweep.lean`) covers one step, lines 399-402: the double for κ is +∞ or not below K′. `_sweep_part.exists_result` shows that there is a result if K′ is within the range of the doubles. Nothing else of this function is in Lean; conclusions 1 to 7 rest on the argument above.

**Open.** Nothing.

## `run` (lines 493-502)

Exact; it is the supplier of three switches. While `_sweep_part` runs, kernels are compiled in the folder `build` of this run (:496), low words are kept (:497), and Arb has 300 bits (:499). Afterwards low words are off again and the precision is the old one, also after a failure (:501-502; `arith/precision.py:7-15`). `unit` is "X.i" with a pass X and i = 0, …, 7. *Caller: the driver, `driver/worker.py:376`, with the names from `units`.* Each unit is a process of its own, so no other work of the process sees the switches.

## `merge` (lines 511-541)

**Assumes.**
- Each of the 72 parts is what `_sweep_part` wrote. *`_read_part`; the store lists the check sums. That the parts belong to the present data and program: `driver/worker.py:346, 390-391`.*
- Contract of `box.join_parts` (`orbit/box.py:1148-1183`): if every cell occurs in exactly one part, it returns the sums, matrices and pairings added over the parts, the largest weight error, and the suprema added over the parts. *Its tests: every cell once (1154-1159), suprema finite and ≥ 0 (1164), matrices finite and ≥ 0 (1179).*
- The radii are exact numbers, and there are as many adjoints and forces as radii. *`data/read.py:1148, 1159`; test :532.*

**Concludes.**
1. If it returns, all 8 parts of each pass together have every cell of the grid of the pass exactly once. *Tests :521-522 and `orbit/box.py:1154-1159`.* All parts have the same x-breaks, `par`, dβ and K′. All passes except S and F also have the same t-breaks, classes and marks `inside_pi` (test :526-527; "not a number" fails). Pass H does share the grid; only S and F have another one (:36, 524).
2. Joined sums, matrices and tables satisfy conclusions 1 to 6 of `_sweep_part` for whole rings and for the whole inner region. Midpoints and radii are added as exact fractions. Matrices B are added as doubles, 7 roundings; the factor in `_quadratic_factory` pays them. For the suprema and the L³ numbers at most one summand of each entry is not 0, so their sum is exact. For the pairings the errors E·N(F)·N(ζⱼ) of the parts add up to at most E·N_inner(F)·N_inner(ζⱼ), by Cauchy and Schwarz.
3. The returned dictionary holds the results of `defect_bounds` and `norms_bounds`. In addition: `rechecked_cells`, the number of cells computed twice in each pass (`final.py:269` demands more than 0 in the passes C, D, T, Q, L, N; for Q the number says nothing about the matrices B, see `_sweep_part`); `float64_products` and `passed`, the constant True. **`float64_products` is no measurement here.** The test is at `orbit/box.py:883` in every part; a part that fails it is not stored.

**Computes.** Reading, comparing, joining; K = Σ|dβᵢ|rᵢ as an exact fraction, then as an Arb ball (:535). Then the two functions above with 300 bits.

**Why.** Conclusion 1 is what the tests say. In 2, a sum of enclosures encloses the sum. For Cauchy and Schwarz: Σ_p x_p·y_p ≤ (Σx_p²)^½(Σy_p²)^½ over the parts p.

**Used by.** The driver, `driver/worker.py:393` through `driver/stages.py:70`. Its result is read at `final.py:99-101`, `adjoint/adjoint_stage.py:190`, `defect/ranges.py:311`, `checks/data_conditions.py:1373`.

**Open.** Nothing.

## Other functions

| function | lines | kind | remark |
|---|---|---|---|
| `_quadratic_factory.quadratic` | 97-108 | part of `_quadratic_factory` | the function that is returned |
| `defect_bounds.orders` | 127-130 | part of `defect_bounds` | the orders that occur in a pass, sorted |
| `defect_bounds.linear` | 140-150 | part of `defect_bounds` | the bound L for a zone |
| `defect_bounds.terms` | 152-158 | part of `defect_bounds` | the four summands of T for a zone |
| `norms_bounds.curl_square` | 192-193 | part of `norms_bounds` | S₀ and Sᵢ of `gradW_lower` |
| `norms_bounds.far_max` | 209-210 | part of `norms_bounds` | largest supremum of pass F for one key |
| `norms_bounds.kappa_series` | 215-216 | part of `norms_bounds` | Σ KᵃV⁽ᵃ⁾ for a = 1, 2, 3 |
| `norms_bounds.pairing` | 229-232 | part of `norms_bounds` | midpoint and radius of one product with ζⱼ |
| `norms_bounds.kappa_gradient` | 234-237 | part of `norms_bounds` | the same for Aᵢ⁽¹⁾; 0 if β does not move |
| `norms_bounds.d_beta_ball` | 239-240 | part of `norms_bounds` | dβᵢ as an exact Arb number |
| `norms_bounds.second_order` | 242-259 | part of `norms_bounds` | one entry of `m2` |
| `_MeshFamily.__init__` | 330-331 | glue | carries the common breaks to the grid; no keys, so it adds no field |
| `_cutoff` | 334-338 | part of `_fields_of_pass` | knots, degree and coefficients of χ as doubles, for the comparison |
| `_fields_of_pass.read` | 344-348 | part of `_fields_of_pass` | reads one field, tests that it has no pressure |
| `_ball_matrix` | 361-364 | part of `_sweep_part` | each λ becomes a ball by `rational_to_ball`; the parts go to the card unchanged |
| `_covered.test` | 369-382 | part of `_covered` | the test that is returned |
| `_sweep_part.support` | 422-426 | part of `_sweep_part` | no force on a far ring or the last ring; returns the grid |
| `prepare`, `compute` | 431-460 | part of `_sweep_part` | plan and work for one cell, one pair for each pass |
| `units` | 489-490 | glue | the 72 names X.i |
| `_same` | 505-508 | part of `merge` | equality of two values; arrays entry by entry |
