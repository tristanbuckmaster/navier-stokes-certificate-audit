# plane/admissible_charge.py

The count resolves the modes (n, l) with |l| ≤ L. For the others the energy form is shown to be ≥ 0 at every point of space (`weights/tail.py`).
Near the plane z = 0 something is left over there. This file computes how much: a number b ≥ 0, one for each rectangle and mode, such that the form stays ≥ 0 after b|v|² is subtracted.
How b is found is a proposal. The test at :153-159 decides.
The result is a table (cell, −n, l, b), stored as `plane_credit_rows` (`exterior/stage.py:41`). The index test `assembly/index_checks.py:1461-1542` compares it with the charges that the patches on z = 0 use. What a patch gives in return is tested in `plane/check_bernstein.py` and `plane/check_dual.py`.
All work is NumPy and Python on the processor, in one thread. No card, no streams.

**State.** The contract has its proof. It rests on the contracts of `weights/tail.py` and `cells/suprema_stage.py`; the squares of NumPy are settled by its source (L7). As in `tail_enclosures`, nobody tests that the double 4θ₂ is finite; on this data it is.

## Notation (used by all sections)

":n" means line n of this file. The notation is that of `Audit/weights/tail.md`; the main points again:

**Rounding.** u = 2⁻⁵³; RN is rounding to nearest. M is the double 1 + 90072u (`UPWARD`, `exterior/labels.py:17`). "Raised" means multiplied by M. The double of 10⁻¹³ is 900.7u.

**Position.** r is the distance to the origin, x the cosine of the polar angle, Q = √(1−x²). So rQ is the distance to the axis and rx the height. s = L₀/(r+L₀), t = 1−s. A *mesh cell* Z is [t_lo, t_up] × [x_lo, x_up]; the *first ring* has t_lo = 0. Held numbers for Z: s_up, s_lo (rounded 1−t_lo, 1−t_up), i_t (rounded 1/t_lo), Q_up ≥ Q. A *cell* K = [ρ₁, ρ₂] × [z₁, z₂] belongs to the count (distance to the axis, height); all cells lie in the square [0, H]².

**Rectangle.** A cell K with ρ₁ > 0, or a layer [ρ₁, ρ₂] × [z_a, z_b] of such a cell.

**Mode.** n and l are whole numbers with 1 ≤ n ≤ n_max, L+1−n ≤ l ≤ L; k = n·m. The mode that pays is (n, l+n). Its two numbers φ₊ = l+n ≥ L+1 and φ₋ = l belong to the classes v = L+1 and v′ = l. The mode (−n, −l−n) has the same numbers. In the table the row carries the label (−n, l) of the patch.

**Numbers of the energy form.** λ, |∇ω|′, |∇ω|₀ as in `Audit/weights/tail.md`. ℓ_K > 0 is the length and ch₀, ch₁, ch₂ ≥ 0 are the three charges of the cell K. h°, e°, a_ω°, a_s°, B° are the five exact coefficients for the classes (L+1, l): the right sides 1 to 5 of `CertificateCells.coefficient_bounds` without the reserves. For a point p of a cell K put

𝒜(p, K) = a_s° − ½√(7/2)·|∇ω|′·ℓ_K − ch₁ + 2·min(a_ω° − λ − ch₀ + e°(k−1)²/(rQ)², 0) + h°(k−2)²/(rQ)²,

ℬ(p, K) = B° − ½√(7/2)·(L₀²/s²)·|∇ω|′/ℓ_K − (L₀²/s²)·ch₂.

**Range monitor.** It counts products, quotients and powers below 2⁻¹⁰⁰⁰ from factors that are not 0, and every overflow and invalid operation that NumPy reports (`report` in `Audit/arith/range_monitor_numpy.md`). It is started at `driver/worker.py:340-342` for the stage `exterior` (`driver/stages.py:55-56`) and never switched off. That it watches this file is tested at `exterior/stage.py:24`. The count must be 0: `exterior/stage.py:35-42`, `final.py:241-243`.

**Failed tests.** A failed `require` ends the unit; nobody catches it and goes on (`driver/worker.py:401-409`). Nothing is stored then.

## `_cells_near_plane` (lines 23-26)

Glue, but it supplies one property. It returns the row numbers p of those cells in `box` that have ρ₁ > 0 and z₁ below a bound made from the two parameters `z0` and `height_fraction`. **Concludes:** ρ₁ > 0 for every number in the list. This is an exact comparison of a stored double, and it is false for NaN. The list has no number twice. *Assumes* nothing. The bound for z₁ is a choice: a cell that is left out gets no row, and the index test then takes b = 0 for it (`assembly/index_checks.py:1534`). Called at :65 only.

## `_rectangles` (lines 29-38)

A proposal, but it supplies one property. It returns a list of triples (p, lower height, upper height). **Concludes:** the first entries, one for each chosen cell and in the same order, are the whole cells with their stored heights z₁, z₂. After them come N layers for each cell, with the heights z₁ + (z₂−z₁)·i/N, rounded; two neighbouring layers have the same double as common end. *Assumes* N ≥ 1 (test :61). That the layers fill the cell exactly is not claimed; it is tested in fractions at `assembly/index_checks.py:1473-1476`. The charge b belongs to the rectangle with exactly these doubles as ends. Called at :66 only.

**Open.** Nothing.

## `admissible_charges` (lines 41-173)

**Assumes.**
- `enc` and `cc` are the results of `tail_enclosures` and `certificate_cells`, made for each other in this process. *Caller: `exterior/stage.py:27, 32-33`, through `weights/stage.py:26-31`; `Audit/exterior/stage.md`, conclusion 2. The properties used are the conclusions 1 to 4 of `tail_enclosures` and 1, 2, 3, 5 and 6 of `certificate_cells` (`Audit/weights/tail.md`).*
- The five arrays from `coefficient_bounds`(L+1, l) lie below h°, e°, a_ω°, a_s°, B°, for every speed a of the frame in [a_lo, a_hi], and also for speeds up to 4u·a outside. *Caller: :121; it is the contract of that function, with the last sentence in the conclusions of `tail_enclosures` for the speeds outside (`Audit/weights/tail.md`).* The bound for a_ω° needs that the double 4θ₂ is finite (*not tested; true on this data, see Open*); the other four do not need it. For e this is claimed only where e ≥ 0. *Test: :122, all mesh cells; NaN fails.*
- h° ≥ 0, that is θ ≥ c_form. *Later test: `checks/clauses.py:873`, in fractions, on all coefficients of the splines θ; required at `checks/clauses.py:947, 971`.* (`weights/functions.py:100` tests the same with the c of the weights in place of c_form.) The second half of the test :122 compares an *upper* bound of θ with c. It does not give this and is not needed.
- The potentials bound the field: |∇ω|′ ≤ s³P′/(L₀²t), |∇ω|₀ ≤ s³P₀/(L₀²t), and both are ≤ g on the first ring. *Caller: `weights/stage.py:20`; contract of `_sub_cell_suprema` in `Audit/bounds/second_model_suprema.md`.*
- The charges ch₀, ch₁, ch₂ (line 102) are all that the mode which pays owes in the cell K. *Contract of `certificate_cells`, conclusion 6, and of `charges_table` in `Audit/cells/suprema_stage.md`.* The table leaves out the charge γ_D of the hold columns (`cells/suprema_stage.py:88`). This is right here: γ_D is owed only for modes whose second number has modulus ≤ l_b, and the mode that pays has l+n ≥ L+1. *l_b ≤ L: test `exterior/labels.py:142`, which runs before this function in the same unit (`exterior/stage.py:30`).*
- There is one level L, and the last resolved block of every cell is L. *Test: :55-57.*
- 1 ≤ n_max ≤ L, N ≥ 1 layers. *Test: :61.* n_max is a whole number; otherwise `range` at :120 stops with an error. The bounds for `fraction` in :61 matter only for the proposal.
- m ≥ 2, so that k−2 ≥ 0. *Data check: m = 19, `checks/clauses.py:345-349` with `weights/tail.py:275`; m ≥ 3 also at `data/format.py:189`.* The numbers (k−1)² and (k−2)² are formed as whole numbers, without error.
- The constant C₇ (`SQRT_7_2`) satisfies C₇² ≥ 7/2. *Later test, in fractions: `checks/clauses.py:676, 794-796`, required at `checks/clauses.py:947, 971`.*
- A square of a NumPy array, or of a double in Python, has a relative error of at most 8u. *Specification: `Audit/Common/Assumptions.md`, section 8, L7 (one rounded product for arrays, ≤ 3u for single numbers); source of NumPy 2.5.5; and section 5 for Python.*
- No product is lost by underflow, and no operation on arrays overflows. *Test: range monitor (see above).* For products of plain Python numbers the monitor sees underflow but not overflow. They are C₇², products of m, L, the speeds and L₀; an infinite one would make A_q or B_q infinite or NaN and fail the test, or stand only in a text.

The flag `tail_passed` is tested at :53. The conclusion below does not use it.

**Concludes.** Three outputs: the list `rows`, the list `layer_rows`, the table `summary`. `enc` and `cc` are not changed. If the call returns:

1. *Which rows.* For every pair (n, l) as in the notation: `rows` has for each cell K of `_cells_near_plane` one row [key of K, −n, l, b]; `layer_rows` has for each layer one row [key of K, −n, l, z_a, z_b, b]. The key is the one of the cell with this box. Each b is a finite double ≥ 0, and it is the same double that was tested. (b = 0 can occur and allows no charge.)
2. *What b means.* Take a row, its closed rectangle Rec and a mesh cell Z that Rec meets. There is one number σ ≥ 0, which depends on the row and on Z only, such that for every point p of Rec ∩ Z at which the weights ε, μ are differentiable, every cell K′ that contains p (not only the cell of the row), every speed a in [a_lo, a_hi] or up to 4u·a outside, and every d with 0 ≤ d ≤ b:

   𝒜(p, K′) ≥ σ, ℬ(p, K′) + σ(k−1)²/(tQ)² − (L₀²/s²)·d ≥ 0,

   4·(𝒜 − σ)·(ℬ + σ(k−1)²/(tQ)² − (L₀²/s²)·d) ≥ (7/2)·(L₀/s)²·|∇ω|₀².

   So for all X ≥ (k−1)Y/(rQ) ≥ 0: 𝒜X² + (s²/L₀²)ℬY² − √(7/2)·|∇ω|₀·XY ≥ d·Y². With X = |∇v|, Y = |v| the left side is the lower bound of the energy form of the mode (n, l+n) at p. (That it is a lower bound is 2a.) The weights are polynomials inside each mesh cell, so the points left out lie on the edges of mesh cells and have measure 0.
2a. *The energy form.* Let U be a field as in `Audit/Common/CellForm.md`, section 5, "Field", ι = (n, l+n) the label that pays, s, ω, v the gradient, curl and field of its part, and o_ι the integral of that theorem on the cell K of the row, with λ°, g₀°, g₁° = λ, |∇ω|₀, |∇ω|′. Let d be a measurable function on Rec with 0 ≤ d ≤ b. Then, for every speed as in 2,

   o_ι(U_ι) ≥ ∫_Rec d·|v|².

   *Proof.* Here |l+n| ≥ L+1, so the label is off and γ_D is not in o_ι. Take a point of Rec, outside a set of measure 0, and write ρ = rQ for its distance to the axis, ρ ≥ ρ₁ > 0. k = n·m ≥ 19. By `CellForm.md`, step 1(c) and 1(d): |∇s| ≥ (k−2)|s|/ρ, |∇ω| ≥ (k−1)|ω|/ρ, |ω|² ≤ 2|s|², and, since v = N_k⁻¹(ρ·s_{·1}), |v| ≤ ρ|s|/(k−1). Also h° ≥ 0 (*Assumes*) and e° ≥ 0 (test :122 with `coefficient_bounds`, 2). Put A_ω = a_ω° − λ − ch₀ + e°(k−1)²/ρ². The terms with |∇ω|² and |ω|² are together at least A_ω|ω|² ≥ 2·min(A_ω, 0)·|s|². So the integrand of o_ι is at least 𝒜|s|² + (s²/L₀²)·ℬ·|v|² − √(7/2)·|∇ω|₀·|s||v| (in s²/L₀² the letter s is the number L₀/(r+L₀); elsewhere |s| is the norm of the gradient). By 2, with X = |s|, Y = |v| and d at this point, this is ≥ d·|v|². On the rest of K the integrand of o_ι is ≥ 0 (`CellForm.md`, section 10, the case |l| > top). Integrate over K. ∎

   The rectangles of one cell are the cell itself, or its layers, which fill it and overlap only in lines (*test* `assembly/index_checks.py:1473-1476`). So for a function d on K that is ≤ b of its layer, o_ι(U_ι) ≥ ∫_K d|v|². This is what the credits use: `check_partner_credit` tests that the sum of the charges of the patches is ≤ b on each layer. The proof is by hand; its pointwise part is `admissible_charges.form` in Lean.
3. *Every point is covered.* Each point of Rec lies in some mesh cell, and each mesh cell that Rec meets was tested. Every mesh cell of the first ring that is met is tested too, with g; but no point of a rectangle lies there (*later test: `checks/clauses.py:857-861`, a strict inequality*). This matters because `checks/clauses.py:517-572` repeats the tests of `weights/tail.py` and `exterior/labels.py` with g·1.011, and not the test of this file.
4. *Texts in `summary`.* `c_test`, `c_mu`, `w0` are the short decimals of the doubles used (`spelled`, within a relative u of the double). In 2 the constant c is the one of the form, c_form, and `c_test` ≥ c_form. 2 holds also with the decimals of w₀ and c_μ in place of the doubles, for the reason given in `tail_tests`, item 5 (`Audit/weights/tail.md`): the reserves of `coefficient_bounds` pay a relative change by u. `l_star` = L. `Omega1_low` ≥ (1−4u)·m·a_lo and `Omega1_high` ≤ (1+3u)·m·a_hi. So the interval of the texts can reach outside [a_lo, a_hi]·m by that amount; 2 holds there too. So 2 holds for every frequency in the interval of the texts, which is what `count/count.py:219` and `final.py:238-240` use. (The count is also held inside the exact interval by `count/count.py:201`, since the texts of `exterior/labels.py:285` are exact.)
5. `layers` is N. `smallest_charge` is the least b; it is information only. `passed` is True, but the caller writes over it (`exterior/stage.py:39`).

*Empty input.* If no cell is chosen, there is no rectangle, and :76 stops with an error. A rectangle that meets no mesh cell stops at :74. So a result has at least one row for each (n, l).

There is no option and no other branch. The two cases of `np.where`(`first`, …) are both covered.

**Computes.** *The exact object:* any b with property 2; the program aims at a part `fraction` of the largest one.

*Numbers for each mesh cell,* all rounded to nearest. λ̂, ĉh_q, ell_hi, ell_lo are the fields `lam`, `charges`, `ell_hi`, `ell_lo`; h, e, a_ω, a_s, B come from `coefficient_bounds`.
- G_A = s_up²P′i_t/L₀², on the first ring g/s_lo. G_B = `scaled_gradient`(P′).
- s_f = max(s_lo, L₀/(1.5H + L₀)); V = (L₀²/s_f²)·M.
- C = C₇²(s_up²P₀i_t/L₀)²·M, on the first ring C₇²g²L₀²/s_lo²·M.
- gain₁ = (k−1)²/(t_up·Q_up)², gain₂ = (k−2)²/(t_up·Q_up)².
- A_ω = a_ω − λ̂ + e·gain₁·s_lo²/L₀² − ĉh₀.
- A₀ = a_s − ½C₇G_A·ell_hi − ĉh₁ + 2min(A_ω, 0) + max(h, 0)·gain₂·s_lo²/L₀².
- B₀ = B − ½C₇·s_up·G_B/ell_lo − ĉh₂·L₀²/s_f² (the last term is 0 if ĉh₂ = 0).

*For each share* q ∈ {0, ⅛, ¼, ½, ¾, 9/10}: σ = q·max(A₀, 0),
A_q = A₀ − σ − 10⁻¹¹(|a_s| + |a_ω| + 1) − 10⁻¹³·T_A,
B_q = B₀ + σ·gain₁ − 10⁻¹¹(|B| + L₀²(L+1)·`Omega1`) − 10⁻¹³·T_B,
where T_A, T_B are the sums of the moduli of all terms (those of A_ω twice).

*Proposal for b* (:148-149): the minimum, over the mesh cells that Rec meets, of the largest (B_q − C/(4A_q))/V, times `fraction`, and 0 if this is negative.

*Test* (:153-159), with D = RN(RN(b·V)·M) and B′ = B_q − D − 10⁻¹³(|B_q| + D): for every mesh cell that Rec meets there is a share q with A_q ≥ 0, B′ ≥ 0 and 4A_q·B′ ≥ C·M.

"Rec meets Z" is the comparison of the corners `rho_low`, `rho_high`, `z_low`, `z_high` of Z with the ends of Rec, all with "≤" (:71-72).

**Why.** Fix a row (n, l) with its rectangle Rec, a mesh cell Z that Rec meets, a point p of Rec ∩ Z with position (r, t, s, x), a cell K′ that contains p, and a speed as in 2. "Exact" means: at p, for K′ and this speed. A term counts as "within j roundings" also if a square or an L₀² with its 8u is among them. All products of two or more such errors are paid by the round numbers below.

*Step 1: the lists.* The position gives ρ₁ ≤ rQ ≤ ρ₂ and z_a ≤ rx ≤ z_b. With the corners of Z (`certificate_cells`, 2) all four comparisons of :71-72 are true: `rho_low` ≤ rQ ≤ ρ₂, `rho_high` ≥ rQ ≥ ρ₁, and the same for the height. They are exact comparisons of doubles. So Z is in the block of Rec, and :157-158 tested it. As p lies in K′ and Z, Z is in the list of K′ (item 3 there). Hence `ell_lo` ≤ ℓs ≤ `ell_hi` with ℓ = ℓ_K′, and ĉh_q ≥ ch_q(K′) (items 5, 6). Also rQ ≥ ρ₁ > 0, so t > 0, Q > 0.

*Step 2: the test was passed by finite numbers.* The test is true for Z with some share q. Fix it; σ is the held double `trial_charge` for this share at Z, so σ ≥ 0 depends on the row and on Z only. No operation on arrays overflows (range monitor), so an infinite value can come only from an infinite input. The held sum T̂_A contains the modulus of every term of A_q. If a term is ±∞ or NaN, then T̂_A is +∞ or NaN, so A_q, which is something minus RN(10⁻¹³·T̂_A), is −∞ or NaN, and A_q ≥ 0 is false. The same with T̂_B, and with |B_q|+D in B′. So all terms of A_q, B_q, B′ are finite; for V infinite or NaN the product b·V is +∞ or NaN, which :156 turns into −∞ or NaN. If C were infinite or NaN, the third comparison would be false, because 4A_q·B′ is finite.

*Step 3: A_q ≤ 𝒜 − σ.* Let g_A, o, h₂ be the held values of ½C₇G_A·`ell_hi`, e·gain₁s_lo²/L₀², max(h,0)·gain₂s_lo²/L₀². Let T_A = |a_s| + g_A + ĉh₁ + 2(|a_ω| + λ̂ + o + ĉh₀) + h₂ + σ be formed without rounding, and
E = a_s − g_A − ĉh₁ + 2min(a_ω − λ̂ + o − ĉh₀, 0) + h₂ − σ, also without rounding.
- *Sums.* Three roundings in A_ω, and the minimum with 0 does not enlarge an error. Four in `room_A`, then three subtractions. A term meets at most 8 of them. So the held A_q is at most E + 8.1u·T_A minus the two margins. The second margin is ≥ 900.7u·(1−8u)·T_A, since T̂_A has at most 6 roundings.
- *Terms.* Each line says how far a held term can lie on the wrong side of the exact one.
  - g_A off the first ring: |∇ω|′ℓ ≤ s³P′/(L₀²t)·`ell_hi`/s = s²P′·`ell_hi`/(L₀²t). Here s ≤ (1+u)s_up, 1/t ≤ (1+u)i_t, C₇ ≥ √(7/2). Counting: s_up² 2+8, i_t 1, L₀² 8, three products and quotients in G_A, two more: ½√(7/2)|∇ω|′ℓ ≤ (1+25u)·g_A.
  - g_A on the first ring: |∇ω|′ℓ ≤ g·`ell_hi`/s, and s_lo ≤ (1+u)(1−t_up) ≤ (1+u)s. Together ≤ (1+5u)·g_A.
  - λ ≤ (1+13u)·λ̂ (contract of `area`).
  - o: 1/(rQ)² = s²/(L₀tQ)², because r = L₀t/s. We have t_up ≥ t, Q_up ≥ Q, s_lo ≤ (1+u)s and 0 ≤ e ≤ e° (test :122; `coefficient_bounds`, 2). Counting: (t_upQ_up)² 2+8, quotient 1, s_lo² 2+8, L₀² 8, three more: o ≤ (1+33u)·e°(k−1)²/(rQ)².
  - h₂ in the same way: max(h,0) ≤ h° because h ≤ h° and h° ≥ 0. So h₂ ≤ (1+33u)·h°(k−2)²/(rQ)².
  - a_s ≤ a_s°, a_ω ≤ a_ω° (`coefficient_bounds`, 3, 4, also for the speeds outside).
- *Together:* E ≤ 𝒜 − σ + 34u·T_A. So A_q ≤ 𝒜 − σ + (8.1 + 34 − 900)u·T_A ≤ 𝒜 − σ. As A_q ≥ 0, also 𝒜 ≥ σ.

*Step 4: B_q ≤ β := ℬ + σ(k−1)²/(tQ)².* Let g_B, f be the held values of ½C₇s_upG_B/`ell_lo` and ĉh₂L₀²/s_f², and T_B = |B| + g_B + f + RN(σ·gain₁).
- *Sums.* Two roundings in `room_B`, then three: at most 5 for each term. So B_q is at most the exact sum of the held terms + 5.1u·T_B − 900u·T_B.
- g_B: 1/ℓ ≤ s/`ell_lo` ≤ (1+u)s_up/`ell_lo`, and (L₀²/s²)|∇ω|′ ≤ (1+5u)G_B, on the first ring (1+21u)G_B (`scaled_gradient`). Three more roundings: the exact term is ≤ (1+26u)·g_B.
- f: p lies in [0, H]², so r ≤ √2·H < 1.5H and s > L₀/(1.5H+L₀). This number is formed with 3 roundings, and s_lo ≤ (1+u)s. So s_f ≤ (1+3.1u)s. With s_f² 6.2+8, L₀² 8 and two more: (L₀²/s²)ch₂ ≤ (1+25u)·f. If ĉh₂ = 0, then f = 0 = ch₂.
- σ·gain₁ ≤ (1+13u)·σ(k−1)²/(tQ)², with the same double σ as in step 3.
- B ≤ B° (`coefficient_bounds`, 5).
- *Together:* B_q ≤ β + (5.1 + 27 − 900)u·T_B ≤ β.

*Step 5: the charge.* V = RN(RN(L₀²/s_f²)·M) has the losses of f: V ≥ (1−26u)·M·L₀²/s². With two more products and M = 1+90072u: D ≥ (1−29u)·M²·b·L₀²/s² ≥ b·L₀²/s² ≥ d·L₀²/s². In B′ two roundings lose at most 2.1u(|B_q|+D) and the margin is ≥ 900u(|B_q|+D). So B′ ≤ B_q − D ≤ β − (L₀²/s²)d. The test B′ ≥ 0 gives the second line of 2.

*Step 6: the product.* We have
(7/2)(L₀/s)²|∇ω|₀² ≤ (7/2)·s⁴P₀²/(L₀²t²) off the first ring, and ≤ (7/2)L₀²g²/s² on it.
In the first form the held square has 14 roundings inside (s_up² 2+8, i_t 1, three more), so 28, then 8 for the square, 9 for C₇² and its product, 1 for M: the left side is ≤ (1+47u)·C/M ≤ C. In the second form there are fewer: g² 8, L₀² 8, s_lo² 2+8, C₇² 8, four more. The test gives RN(4A_q·B′) ≥ RN(C·M), so 4A_qB′ ≥ (1−3u)·M·C ≥ C. By steps 3 and 5 both factors 𝒜−σ ≥ A_q ≥ 0 and β−(L₀²/s²)d ≥ B′ ≥ 0 are at least the held ones. This is the third line of 2.
No product here is lost by underflow (range monitor); if a product is 0, a factor is 0.

*Step 7: the last statement of 2.* Put α = 𝒜−σ ≥ 0 and β′ = (s²/L₀²)(β−(L₀²/s²)d) ≥ 0. Since (s²/L₀²)·(k−1)²/(tQ)² = (k−1)²/(rQ)², and X ≥ (k−1)Y/(rQ),
𝒜X² + (s²/L₀²)ℬY² − dY² ≥ αX² + σ(k−1)²Y²/(rQ)² + (s²/L₀²)ℬY² − dY² = αX² + β′Y² ≥ 2√(αβ′)·XY ≥ √(7/2)|∇ω|₀·XY, because 4αβ′ ≥ (7/2)|∇ω|₀².

*Step 8: conclusion 1.* The loops :120, 124 run through l = L+1−n_max, …, L and n = L+1−l, …, n_max. These are exactly the pairs of the notation. `rectangles` holds first the whole cells, then the layers (`_rectangles`), and :162-167 writes one row for each. The key: `cell_keys` is indexed by the column of the table, and `certificate_cells`, 1 gives one column for each box. b is ≥ 0 by the maximum with 0 at :149, which hands on NaN; NaN and +∞ stop at :150. The value in the test :153 and the value in the row are the same entry of b.

*Step 9: conclusion 3.* The two meshes run from 0 to 1 (`_check_potentials`, 2) and 0 < t < 1, 0 ≤ x ≤ 1 in Rec. So p lies in a mesh cell, and step 1 applies. A point of Rec has r ≥ rQ ≥ ρ₁, and the clause says that ρ₁ is larger than the outer radius of the first ring.

*Step 10: conclusion 4.* `c_test` ≥ (1−u)(1+7u)c_form ≥ c_form. `Omega1_low` comes from m·a_lo by one product, the quotient by M, the product with M and the text: four steps, each a factor ≥ 1−u. `Omega1_high` has one product and the text. The speeds in between are allowed by step 3 and 4. *Text of w₀:* the change u in c_form·w₀ ≤ 1 is paid by R_s ≥ 138000u, which step 3 does not use. *Text of c_μ:* 1−c_μ changes by a factor of at most 1 ± 9u (c_μ ≤ 9/10, `checks/clauses.py:863-866`). It stands in one term of row 3, which is formed with a lower number for μ. This changes the row by at most 9u times the sum T of the moduli of its terms, and T ≤ 1000(|row 3|+L₀²) by the test `weights/tail.py:226`. So it is ≤ 9100u·(|row 3|+L₀²), less than the reserve 50000u of `coefficient_bounds`, 5, which step 4 does not use.

**In Lean** (`Audit/plane/admissible_charge.lean`). `admissible_charges.contract`, for one row (n, l) and one rectangle: b is finite and ≥ 0; for each mesh cell that the rectangle meets one σ ≥ 0 gives (P) at every point, for every d in [0, b]; every point of the rectangle in the mesh lies in such a cell (conclusions 1, 2, 3 for one rectangle). `admissible_charges.e_nonneg` is the test :122, `admissible_charges.form` the inequality in X, Y, `admissible_charges.exists_result` and `admissible_charges.hypotheses_hold` show that results exist and that the hypotheses can hold together. The data of `tail_enclosures`, `certificate_cells` and `coefficient_bounds` enter as named hypotheses (`PointBounds`, `CellData`, `CellNumbers`, `Constants`); `Audit/exterior/labels_tail_join.lean` derives some of them from the contracts of `weights/tail.lean`. The range monitor is the hypothesis `monitors`. One hypothesis is a size: (n·m)² < 2⁵³, so that (k−1)², (k−2)² are doubles without error. No line of the program tests it; n ≤ n_max ≤ L (test :61) and m = 19 give it for every level L below 4·10⁶, and the certified data are far below that. *Not in Lean:* the enumeration of the rows and the keys (:162-173), conclusion 4 (the texts), and 2a.

**Used by.** `exterior/stage.py:32`, the only call. The stored table is read by
- `assembly/index_layout.py:213-256` through `count/assembly.py:139`: where a cell has layers for (−n, l), their rows replace the row of the whole cell. Since N ≥ 1, every row of `rows` has layers, so only `layer_rows` reaches the index test;
- `assembly/index_checks.py:1461-1542`: for every layer, the sum of the charges of the patches with label (−n, l) there is ≤ b; without a row b = 0. This is conclusion 2 with d = that sum;
- `count/count.py:214-220` and `final.py:135-137, 216, 232-243`: the texts of `summary`, and the number of range events;
- `checks/selftest_stage.py:1971, 3185`, for tests of the program itself.

**Open.**
- **[warning]** Inherited, not new: nobody tests that the double 4θ₂ is finite (`Audit/weights/tail.md`, `tail_enclosures`, Open, with an example). Here it concerns only a_ω, through row 1 of the class L+1, and so only the lower bound of 𝒜 in conclusion 2. It can matter only if θ₂ ≥ 2¹⁰²² and also (s₁ε⁺)²·D·s₁²·t_up·X > 2⁹⁸⁰ on some mesh cell (notation of that section); else the reserve of row 1 pays.

## Other functions

| function | lines | what it is |
|---|---|---|
| `admissible_charges.on_mesh_cells` | 82-84 | part of `admissible_charges`: spreads an array over all mesh cells (adding 0·λ̂, which is 0) and picks the entries of the listed ones; exact |
| `admissible_charges.largest_admissible_charge` | 113-116 | proposal: the largest b for one share, −1 if A_q ≤ 10⁻⁹; decided by the test :153-159 |
