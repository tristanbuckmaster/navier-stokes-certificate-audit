# weights/tail.py

The count uses an energy inequality for modes with labels (n, l). Two weights ε₊, ε₋ and two weights μ₊, μ₋ (splines in the position) and two functions θ, ϖ make its five coefficients positive.
This file computes, on each cell of a mesh in position, lower bounds for the five coefficients, once for each class of labels (`tail_enclosures`, `coefficient_bounds`).
It connects the cells K of the count with the mesh cells (`certificate_cells`).
Then it tests two things (`tail_tests`): the table of coefficients that the count uses for |l| ≤ L lies below these bounds; and for all |l| > L the quadratic form is ≥ 0 at every point ("pointwise test").
Results: the stored `weights` and `pointwise_entries` (`weights/stage.py:41-42`), read by `final.py`, `count/assembly.py`, `checks/clauses.py`; the objects go on to `exterior/labels.py` and `plane/admissible_charge.py`.
All work is NumPy and Python on the processor, in one thread. No card, no streams.
**State.** Every conclusion has a proof. For the error of NumPy's powers of arrays see L7; with AVX512 it is a fact of the certified run, by two trials (`Common/Sources.md`, L7). Nobody tests in `tail_enclosures` that the double 4θ₂ is finite; on this data it is (θ₂ = 0.04). It matters only if θ₂ ≥ 2¹⁰²² and a value of the step function D is also huge.

## Notation (used by all sections)

**Rounding.** u = 2⁻⁵³; RN is rounding to nearest. M is the double 1 + 90072u (10⁻¹¹ above 1). The double of 10⁻¹³ is 900.7u, of 10⁻¹⁴ it is 90.07u. "Raised" means multiplied by M. "Within k roundings" means a factor between 1−ku and 1/(1−ku). (Where a proof below writes (1−u)ᵏ for a count k that contains a power, read 1−ku; the difference is of order k²u² and is paid by the spare in every place.) A square or cube of an array is counted as 8 roundings; see **Open** of `TailEnclosures.area`.

**Rules for roundings.** Let X ≥ 0. "x′ is X within k roundings" means x′ = Xρ with 1−ku ≤ ρ ≤ 1/(1−ku). Since (1−ju)(1−ku) ≥ 1−(j+k)u, the counts of factors add. A stored number that is taken as it is has k = 0.
- (N1) One rounded operation multiplies its exact result by a number between 1−u and 1+u ≤ 1/(1−u), and a power by one between 1−8u and 1+8u ≤ 1/(1−8u), if nothing is lost by underflow or overflow. So for numbers ≥ 0 within j and k roundings: a product or quotient is within j+k+1, a sum of two within max(j, k)+1, a sum of n numbers in any order within (largest k)+n−1, a square within 2k+8, a cube within 3k+8. Products with 0, 1 or a power of 2 cost nothing.
- (N2) If x′ is X within k ≤ 2000 roundings, then RN(x′M) ≥ (1+(90070−k)u)X and RN(x′/M) ≤ (1−(90070−k)u)X. For (1−(k+1)u)(1+90072u) ≥ 1+(90071−k)u − (k+1)·90072u², and the last term is below u; for the quotient (1−90072u+90072²u²)/(1−(k+1)u) in the same way.
- (N3) Add or subtract, one after another, numbers x′ᵢ, each within kᵢ roundings of Xᵢ ≥ 0; let x′ᵢ pass through aᵢ additions, and K = max(kᵢ+aᵢ) ≤ 100. Each addition multiplies all that it contains by one factor. So the result differs from the exact signed sum of the Xᵢ by at most (1/(1−Ku)−1)·ΣXᵢ ≤ 1.001·K·u·ΣXᵢ.
- (N4) For finite doubles RN(x−y) ≥ 0 exactly if x ≥ y: two different doubles differ by at least η, and RN keeps order. A NaN makes the comparison false.

**Position.** r is the distance to the origin, x ∈ [0, 1] the cosine of the polar angle, Q = √(1−x²), so the distance to the axis is rQ and the height is rx. t = r/(r+L₀), s = 1−t = L₀/(r+L₀), r = L₀t/s. A *mesh cell* Z is [t_lo, t_up] × [x_lo, x_up]. The *first ring* are the cells with t_lo = 0. Held numbers: s_up = RN(1−t_lo), s_lo = RN(1−t_up), i_t = RN(1/t_lo) (0 on the first ring), Q_up ≥ Q on Z.

**Labels.** L is the last block with own weights; there is one level (`weights/functions.py:73`). For a label (n, l) put φ₊ = l and φ₋ = l−n. The *class* of an integer φ is v = min(|φ|, L+1) ∈ {0, …, L+1}. T is the set φ ≥ L+1. By symmetry (n, l) → (−n, −l) one may take φ ≥ 0.

**Field.** W = Σ_β W_β is the second model, a finite sum over harmonics β; ω is its vorticity; |∇ω|′ belongs to ω without the harmonic (0,0), |∇ω|₀ to that harmonic; λ is the largest eigenvalue of the symmetric part of ∇W. a is the speed of the frame, Ω₁ = m·a. U_± = W + r·(½Q, ∓aQ, ½x).

**Potentials.** The stored arrays satisfy on each mesh cell (*contract of `_sub_cell_suprema`, tables (I) and (II), in `Audit/bounds/second_model_suprema.md`*): |ω| ≤ s²·P_ω/L₀; |∇ω|, |∇ω|′, |∇ω|₀ ≤ s³·P/(L₀²t) with P = P_∇ω, P′, P₀; λ ≤ s²·P_λ/L₀; s|U_±| ≤ V_± for a = a_pot; for one harmonic |W_β| ≤ t s X_W, |∇W_β| ≤ s²X_∇W/L₀, |ω_β| ≤ s²X_ω/L₀, |∇ω_β| ≤ s³X_∇ω/(L₀²t); on the first ring Σ_β |∇ω_β| ≤ g. The program lists one of ±β. The arrays for single harmonics are stored with 32 binary digits; that they are still upper bounds is `check_suprema`, conclusion 2, on the same page.

**Range monitor.** It counts products, quotients, powers and sums of products whose result is below 2⁻¹⁰⁰⁰ although no factor is 0, and what NumPy reports as overflow or invalid (contract of `report` in `Audit/arith/range_monitor_numpy.md`). That this file runs under it is tested at `weights/stage.py:17` and `checks/clauses.py:418`. The count must be 0: `weights/stage.py:40, 43`, `exterior/stage.py:37, 42`, `checks/clauses.py:553, 563, 569-571`, `final.py:241-243`. This is the supplier of "no product is lost by underflow" everywhere below. Infinite and NaN results are refused by the tests named in each section.

**Failed tests.** A failed `require` ends the unit; nobody catches it (`weights/stage.py`, `exterior/stage.py`, `checks/clauses.py:411-435`). Nothing is stored then.

## `_finite` (lines 30-32)

An exact function, only a test. If it returns, no entry of the given arrays is NaN or infinite. An empty array passes; the arrays here are never empty (one entry for each mesh cell or each cell K). Used at 93, 224, 234, 268, 321, 351, 356, 370, 403, 420, 431. Open: nothing.

## `TailEnclosures.area` (lines 47-49)

**Assumes.**
- h is an array of finite doubles ≥ 0. *Caller: 135 (P_λ, P_ω; test 92-94), 183, 184, 200, 201 (sums formed by `graded_sum` from tested numbers with whole factors ≥ 0).*
- s_up and L₀ are as in the notation, L₀ > 0. *Caller: made at 125 and 104; test `weights/functions.py:76-77`.*
- A square of a NumPy array has a relative error of at most 8u. *Specification: `Audit/Common/Assumptions.md`, section 8, L7 (one rounded product); source of NumPy 2.5.5.* In the whole file it is enough that each square and each cube has a relative error of at most 8u. L₀² (128) is a power of one Python number; it needs the same, and this is the row on the C library in section 5 there.
- Nothing is lost by underflow. *Test: range monitor.*

**Concludes.** One output, an array v ≥ 0; an entry can be +∞ (an overflow), and it is never “not a number”. For every point of the cell v ≥ (1−12u)·s²h/L₀. It is **not** rounded upwards: v can be smaller than the exact bound. Each user must pay 12u.

**Computes.** s²h/L₀ at s = 1−t_lo, with s_up in place of s: square, product, quotient.

**Why.** s ≤ 1−t_lo ≤ (1+u)s_up. Two roundings from s_up, 8 from the square, 2 more.

**Used by.** 135, 183, 184, 200, 201. Who pays: `tail_enclosures` with 10⁻¹¹ and the test at 226; `tail_tests` with 10⁻¹³ of the total (λ); for the field `lam` also `exterior/labels.py:172, 232` with a factor, and `plane/admissible_charge.py:80, 130` in its own margins.

**Open.** Nothing.

## `TailEnclosures.velocity` (lines 51-53)

**Assumes.** h is finite and ≥ 0. *Caller: 185, 204, 215, sums from `graded_sum`.* Nothing is lost by underflow. *Test: range monitor.*

**Concludes.** One output v ≥ 0 with v ≥ (1−3u)·t s h for every point of the cell. Not rounded upwards.

**Computes.** t_up·s_up·h, two products.

**Why.** t ≤ t_up and s ≤ (1+u)s_up; two more roundings.

**Used by.** 185, 204, 215. `tail_enclosures` pays.

**Open.** Nothing.

## `TailEnclosures.gradient` (lines 55-57)

**Assumes.**
- h is finite and ≥ 0. *Caller: 135, 136 (P_∇ω, P′, P₀; test 92-94), 201 (from `graded_sum`).*
- On the first ring the result is used only for a quantity that is ≤ g there. *Caller: at 135-136 for |∇ω|, |∇ω|′, |∇ω|₀, all ≤ Σ_β |∇ω_β| ≤ g. At 201 for Σ_β G(β)|∇ω_β| with factors G(β) ∈ {0, 1}, by the contract of `tail_classes`; the result is multiplied by 0 if all factors are 0.*
- Powers within 8u: *as in `area`, L7 (square one rounded product, other powers ≤ 3u); source of NumPy 2.5.5.* Underflow: *test, range monitor.*

**Concludes.** One output v ≥ 0 or +∞ (an overflow). On the first ring this is the sign of g. Off the first ring it is shown for t_lo ≥ 2⁻¹⁰²²: for a smaller t_lo the reciprocal can overflow, and then h = 0 gives ∞·0, “not a number” (an earlier text said v ≥ 0 without this condition).
- Off the first ring v ≥ (1−23u)·s³h/(L₀²t) for every point of the cell.
- On the first ring v = g, exactly the stored number. **The argument h is ignored there.** So the function bounds only quantities below g, not "s³h/(L₀²t)".

Not rounded upwards.

**Computes.** s_up³·h·i_t/L₀², or g.

**Why.** 3 roundings from s_up, 8 from the cube, i_t 1, 8 from L₀², 3 products and quotients.

**Used by.** 135, 136, 201. The fields `gp`, `g0` made at 136 are read at `exterior/labels.py:173, 174`, which multiplies by a factor above 1.

**Open.** Nothing.

## `TailEnclosures.scaled_gradient` (lines 59-62)

**Assumes.** As `gradient`, with these callers: 186 (Σ_β F(β)|∇ω_β|), 212 (|∇ω|), 361, `exterior/labels.py:234`, `plane/admissible_charge.py:104` (|∇ω|′). At 186 each pair ±β has F(β)+F(−β) ≤ 2 and the harmonic (0,0) has 0, by the contract of `tail_classes`; the program's factor of the listed one is this sum, so the sum is ≤ Σ_β |∇ω_β| ≤ g. On the first ring t_up < 1, so s_lo > 0. *Test: else the quotient is infinite or “not a number” and is refused at 224.*

**Concludes.** One output v ≥ 0 or +∞ (an overflow), a bound for L₀²/s² times the gradient. The sign is shown on the first ring under t_up < 1, and off it for t_lo ≥ 2⁻¹⁰²² (below that h = 0 can give “not a number”, as in `gradient`).
- Off the first ring v ≥ (1−4u)·s h/t for every point of the cell.
- On the first ring v ≥ (1−20u)·L₀²g/s² for every point of the cell. The argument h is ignored.

Not rounded upwards.

**Computes.** s_up·h·i_t, or g·L₀²/s_lo².

**Why.** Off the first ring: 1 from s_up, 1 from i_t, 2 products. On it: 1−t_up ≤ s, s_lo has 1 rounding, two powers, two products.

**Used by.** 186, 212, 361; `exterior/labels.py:234` (pays with its factor `UPWARD`), `plane/admissible_charge.py:104` (pays in its margins).

**Open.** Nothing.

## `TailEnclosures.level` (lines 64-65)

An exact function: the number of levels that are smaller than v. With the one level L it is 0 for 0 ≤ v ≤ L and 1 for v = L+1. *Assumes* v is an integer ≥ 0; *caller:* 255, 367, `exterior/labels.py:97, 185, 239`, `checks/clauses.py:453` give l ≥ 0 or a class. (The method of the same name in `cells/mode_weights.py:26-27` takes |v|; for v ≥ 0 both agree.) The callers use the value as index of the pair (a, b) of the functions θ_ab, ϖ_ab. Open: nothing.

## `_check_potentials` (lines 77-95)

**Assumes.**
- `pot` holds the stored potentials: the result of `merge_rows`, with L₀ from the summary. *Caller: the only call is line 108, in `tail_enclosures`, which gets it from `weights/stage.py:20-23` and `checks/clauses.py:422-427`. In the second run there the array g is multiplied by a factor > 1.*
- `breaks` are the break points of all weight splines and step functions. *Caller: `spline_breaks`, line 108.*

**Concludes.** Two outputs: the list of the listed harmonics (pairs of integers, in stored order), and the set of all harmonics (with −β for each listed β). If it returns:
1. The L₀ of the potentials is the L₀ of the weights (80).
2. Both meshes start at 0, end at 1 and increase strictly (82). NaN fails.
3. Every break point in t is a mesh point, and every break point x ≥ 0 is one (81). So on each mesh cell each spline is one polynomial and each step function is constant. For the side "−" the splines are read at −x; their knots are symmetric (`weights/functions.py:57, 83`), so the same holds.
4. Every mesh point x < 1 has 1 − x ≥ 10⁻⁴ exactly (84, `_away_from_pole` 68-74, in fractions). `certificate_cells` needs this for √(1−x²). `_sub_cell_suprema` and `chebyshev_values` (`bounds/second_model_suprema.py`) rest on it too: for them it is a later test that the mesh cells are not too thin in x.
5. The flag `finite` is true on every cell (85).
6. The listed harmonics are distinct, contain (0,0), and contain exactly one of β, −β (87-89).
7. With (n, l) also (−n, l−n) is a harmonic (90-91).
8. Every number of the twelve arrays P, V_±, g, X is finite and ≥ 0 (92-94). NaN fails.

*Not tested here:* that the arrays of single harmonics are in the order of the listed harmonics, and their shapes. *Caller: `suprema_of_rows` (conclusion 3) and `merge_rows` in `Audit/bounds/second_model_suprema.md`; a wrong number of entries stops at line 137 or 143.*

**Computes.** Comparisons of doubles, fractions and integers. Nothing is rounded, except the differences in 82, of which only the sign is used.

**Why.** Each item is the content of the test at its line. What has to be added:
1, 5 and 8 are the tests at 80, 85, 92-94.
2. Line 82 compares the ends with 0 and 1 and asks that each rounded difference of neighbours is > 0. The sign of a rounded difference is right (N4). A NaN in the list makes a difference NaN, and the test fails.
3. By 81 all break points in t, and those ≥ 0 in x, are mesh points. A cell lies between two neighbouring mesh points, so none lies strictly inside. For the side "−" a break of x → E(t, −x) at x > 0 comes from a break −x; the knots and the coarse mesh are symmetric, so x is a break too.
4. After 82 all mesh points are finite. Line 72 collects each x < 1 with 1 − x < 1/10000, formed as fractions, and 73 demands that there is none.
6. Line 87 demands that the list has no repetition and contains (0,0); line 88 that for a listed β ≠ (0,0) the pair −β is not listed. The second output is the list with all −β added; so of each pair ±β in it exactly one is listed.
7. Line 91 is this sentence. ∎

**Used by.** `tail_enclosures`, line 108.

**Open.** Nothing.

## `tail_enclosures` (lines 98-235)

**Assumes.**
- The weights are splines and step functions as `check_weight_functions` tests them. *Test: line 101. A pass gives: one level; all constants finite and > 0; c, c_μ < 1; finite spline coefficients, ≥ 0 for ε, μ, θ; θ ≥ c; steps > 0.*
- The potentials are bounds as in the notation, for the speed a_pot. *Caller: as for `_check_potentials`; the contract of `_sub_cell_suprema` must conclude it. Tests of form: line 108.*
- The spline functions return enclosures: `decaying_enclosure`: a pair around ε (or μ) and a number G ≥ |∇(sε)|·L₀/s² (or G′ ≥ |∇(s²μ)|·L₀/s³); `angular_enclosure`: a pair around the function and a number ≥ 0 that is at least 1+70u times a bound of L₀²/s² times the norm of its second derivative (0 where the function is constant; its page concludes 1+90u, so more than is needed here); `step_on_cells`, `support_indicator`: the constant value, and 1 on every cell where the spline is not 0. *Caller: lines 154-159, 230, 231; concluded in `Audit/weights/functions.md`. The numbers G, G′ hold for t > 0, at points where the weight is differentiable.*
- For a pair (middle m, radius r) around a function put S = |m| + r; S is ≥ the largest modulus of the function on the cell. A finite `real_upper` is ≥ the function + 240u·S, a finite `real_lower` is ≤ the function − 250u·S. If finite, their moduli are at most (1+20u)S + 10⁻²⁹⁹ and (1+20u)S (m is real here). *Called at 174, 175, 232, 233; concluded in `Audit/weights/functions.md`. Values that are not finite are refused at 224, 234.*
- `tail_classes` gives for each class v and side: `member` = 1 exactly if the class lies in T, else 0; N = 2(L+1) if it does, with 2φ ≥ N on the class; whole numbers F(β) ∈ {0, 1, 2} and G(β) ∈ {0, 1}, so that for each label ι with ι or −ι in the class: F(β) ≥ the number of signs ± for which ±ι ∉ T and ±ι+β ∈ T; and if κ is the one of ι, −ι that lies in T, then G(β) = 1 whenever κ−β ∉ T. Also F(β)+F(−β) ≤ 2, and F, G are 0 for β = (0,0). (T is applied to φ of the label.) *Caller: line 164; tests inside `weights/class_certificates.py:80-81, 86-87`; concluded in `Audit/weights/class_certificates.md`.* What that function needs is given here: the list of levels is tested at 101 and made whole at 102, the set of harmonics is closed under β → −β by line 90, and the two forms are the constants of line 163.
- `forcing_modes` is a list of pairs of integers, the modes of the forces. *Caller: `weights/stage.py:26`, `checks/clauses.py:429`; test `data/read.py:1084-1086`.*
- 0 < a_lo ≤ a_pot ≤ a_hi. *Test: 116; NaN fails.* a_lo and a_hi are the quotients of the frequency interval by m. *Caller: `weights/stage.py:27`, `checks/clauses.py:430`; the exact comparison with the interval is `checks/clauses.py:850-851`.*
- The argument `c0` is the double nearest to c_form, the constant c of the quadratic form in the count. *Caller: `weights/stage.py:28`, `checks/clauses.py:431`.* The constant of the tests, c′ = RN(`c0`·(1+10u)), satisfies 0 < c′ ≤ RN(c(1+10u)) with the c of the weights. *Test: 106.*
- At most 1200 harmonics. *Data check: `checks/clauses.py:862`.* (The margin M of `graded_sum` allows about 85000.)
- Powers within 8u: *as in `area`, L7 (square one rounded product, other powers ≤ 3u); source of NumPy 2.5.5.* Underflow: *test, range monitor.*
- Each entry of the product `@` of line 143 is a sum of rounded products, in some order. *Specification: `Audit/Common/Assumptions.md`, section 5, row "Matrix products"; for NumPy sources show it (section 8, L19).* This is not P4: the stages `weights` and `exterior` have no card (`driver/stages.py`).
- Nothing is assumed on what NumPy reports inside the product `@` of line 143 (`Audit/Common/Assumptions.md`, section 8, L9). *Later tests: 224 and 234.* The factors are finite (test 92-94, and whole numbers). If a sum overflows, it is +∞, since all its terms are ≥ 0, and +∞ or NaN goes on into a row of the table: later factors 0 turn it into NaN, and nothing turns it back into a finite number. Only on the first ring the sums of |∇ω_β| are not read; there g stands in their place (`gradient`, `scaled_gradient`).
- The four arrays X are stored with 32 binary digits, so a finite entry is below 2¹²⁸. *Caller: `suprema_of_rows`, conclusion 3, in `Audit/bounds/second_model_suprema.md`; finite: test 92-94.* And 10 ≤ L₀ ≤ 100. *Data check: `defect/ranges.py:74-76`.* (Both are used only in step 1a of the proof.)
- The doubles 2·ℓ, 4θ₁ and 4ρ, with ℓ, θ₁, ρ step values on a mesh cell, are finite. *No line tests it; these are NumPy products, so the range monitor counts an overflow.*
- The double 4θ₂ is finite. *No line tests it; on this data θ₂ = 0.04, see Open.* It is a product of plain Python numbers, so an overflow is no event, and a quotient by +∞ is 0 and no event either. It is needed only for row 1 of the class L+1. For the six doubles 2t₀, …, 2t₄, 2η nothing is assumed (step 1a). *Fact of the certified run:* t₀ = t₁ = t₃ = 1, t₂ is the double 0.3, t₄ = 4 and η = 320.0000112…, so all six are finite and step 1a is not used (`count/weight_functions.json`, SHA-256 58daad3f…).

The defaults for `a_hi` and `c0` are used by no caller.

**Concludes.** One output, the object `enc`, with these fields.
1. Copies: `weights`, `potentials`, `BT`, `BX`, `L0`, `c_mu`, `a_lo`, `a_hi`, `m`, `levels` = [L], `n_classes` = L+2, `harmonics`; `grid`; `L0sq` = L₀² within 8u; `gradomega_first` = g.
2. `s_up`, `s_lo`, i_t (`inv_t`), `t_up`, `first`, `Q_up` as in the notation; Q_up ≥ Q on the cell (contract of `SplineCells.__init__`).
3. `c` = c′ ≥ (1+7u)·c_form; `a_up` ≥ (1+90000u)·a_hi; `Omega1` ≤ (1−90000u)·m·a_lo.
4. `lam`, `gp`, `g0`: λ, |∇ω|′, |∇ω|₀ up to the factors of `area` and `gradient`. Not raised.
5. `eps`, `mu` with their supports: pairs around ε, μ and the numbers G, G′ for each side.
6. `contributions`: for each side ± and class v four arrays, one number for each mesh cell. For **every** speed a ∈ [a_lo, a_hi], Ω₁ = m a, and every point of the cell with t > 0 at which ε and μ are differentiable:
   - row 0 ≥ Th°,
   - row 1 ≤ A° − 49000u·(|row 1| + 1),
   - row 2 ≤ AA° − 69000u·(|row 2| + 1),
   - row 3 ≤ B° − 51000u·(|row 3| + L₀²),

   with the four functions of **Computes**. Th° ≥ 0, since all its factors are ≥ 0; so row 0 ≥ 0. In row 3 the exact sum of the moduli of all held terms (the T• of the proof) is at most 1001·(|row 3| + L₀²), by the test 226.
7. `class_functions`: for each pair (a, b) of levels: a lower and an upper number for θ_ab on the cell; a number ≥ (1+49u)·s²/L₀² times the bound of the second derivative; the same three for ϖ_ab, where the last one is not multiplied by s²/L₀² and has the reserve 1+70u. The upper ends of θ, ϖ keep the reserve 240u·S, the lower ends 250u·S.
8. `rounding_use`: information only.
9. *Forces.* Every listed mode (n, l) of a force has |l| ≤ L and |l−n| ≤ L (test 109-110), so ε and μ do not act on it.

The points left out in 6 (r = 0 and the knot lines, where a gradient can jump) have volume 0; the inequalities are integrated, so they do not matter. The statements "for every point" in the sections below are meant in the same way.

6 holds also for speeds up to 4u·a outside [a_lo, a_hi]: `Omega1` and `a_up` have a reserve of 90000u, the raised shift too, and V_± holds for speeds up to 100u·a_pot away from a_pot (`_sub_cell_suprema`, the remark below table (I)).

All numbers in 6 and 7 are finite (224, 234).

**Computes.** *Exact.* θ₁, ρ, b, D are the step functions (`th1`, `rho`, `lb`, `DD`); θ₂, t₀, …, t₄, η, c_μ, w₀ are constants of the weights; all are > 0. For side + the splines are read at x, for side − at −x. Put ε̂ = sε, μ̂ = s²μ, l̂ = b/s, D̂ = s·D. 1_ε is 1 where ε can be nonzero. w_F = Σ_β F(β)|W_β| over all harmonics, and g_F, o_F, q_F the same with ∇W_β, ω_β, ∇ω_β; w_G, … with G; g_all = Σ_β |∇W_β|. m is `member`. Then

Th° = m θ₁1_ε + θ₂1_ε w_F/D̂,

A° = −ε̂ g_F/(2t₁) + m·{ 2(L+1)Ω₁ε̂ − (ε̂|U| + |∇ε̂|)²/(4θ₁) − ε̂²D̂ w_G/(4θ₂) − ½ ε b|∇ω| − ε̂[a + ½(1+t₀)|ω| + ½t₁g_G + ½t₂q_G + ½t₃o_G] },

AA° = −ε̂ o_F/(2t₃) − μ̂ w_F/(2t₄) − m·{ ε̂|ω|/(2t₀) + ρ1_μ },

B° = (L₀²/s²)·( −ε̂ q_F/(2t₂) − g_all g_F/(2η) + m·{ 2(1−c_μ)(L+1)Ω₁μ̂ − ε̂|∇ω|/(2l̂) − (μ̂|U| + |∇μ̂|)²/(4ρ) − μ̂[a + ½t₄w_G] − ½ημ̂² − g_all²/(2η) } ).

That these are the right numbers for the energy inequality is mathematics outside the program and not claimed here.

*Steps.* Each bound is put in place of its quantity: upper numbers in the terms with minus, lower numbers (cut off at 0) for ε, μ in the terms with 2(L+1)Ω₁, where the factor is N·`Omega1`. Sums over harmonics: one matrix product, raised (143); the listed β gets the factor F(β)+F(−β), or F for (0,0). |U_±| gets V_± plus max(a_hi − a_pot, a_pot − a_lo)·L₀, raised (148-149), because |U| changes by at most r|a − a_pot| and s r ≤ L₀. For every row the sum T of the moduli of all terms is formed too. The held rows are row 0 raised; for row X = 1, 2, 3: X − 10⁻¹¹(|X| + 1), in row 3 with L₀² in place of 1. Test 226: 10⁻¹⁴·T ≤ 10⁻¹¹(|X| + 1 or L₀²) for all cells.

The hull of the function t at 119-123 can only stop the program; no result uses it.

**Why.** *Conclusions 1, 2, 4, 5, 8, 9* are read off the lines, with the contracts of `SplineCells.__init__`, `MidRad.upper` (Q_up), `area`, `gradient`, `decaying_enclosure`, `support_indicator`.

*Conclusion 3.* RN(1+10⁻¹⁵) = 1+10u, and `c0` ≥ (1−u)c_form. So c′ ≥ (1−u)²(1+10u)c_form ≥ (1+7u)c_form. `a_up`: (N2) with k = 0. `Omega1` = RN(RN(m·a_lo)/M): (N2) with k = 1.

*Conclusion 7.* The number is formed within 11 roundings (square 10, product) and divided by L₀² (8+1): 20 in all. (1+70u)(1−u)²⁰ ≥ 1+49u. The rest are the contracts of `angular_enclosure`, `real_upper`, `real_lower`; 234 tests that all six arrays are finite.

*Conclusion 6, step 1: infinite values.* Let a row be finite (test 224). Then all numbers that enter its terms are finite. For an operation entry by entry on finite numbers gives a finite number, or else there is an event. An infinite number can come only from `real_upper`, G, G′, the product at 143, or a product of plain Python numbers. In the terms such a number is only multiplied, added and squared, so it stays infinite or becomes NaN (0·∞, ∞−∞), and so does the row. It is a divisor only in the seven doubles 2t₀, …, 2t₄, 2η, 4θ₂; 4θ₂ is assumed finite, for the others see step 1a. The lower number −∞ of ε, μ becomes 0, which is right as ε, μ ≥ 0; NaN stays NaN in `maximum`.

*Step 1a: if one of 2t₀, …, 2t₄, 2η is +∞.* Then this constant is ≥ 2¹⁰²³, and the terms with this divisor are held as 0. The exact terms are too small to matter, because all rows are finite (ε⁺, μ⁺, s₁, s₂, p, q are explained in step 2):
 - *Sizes.* A sum of the entries X with the factors F, G or 1 over all harmonics is at most 2400·2¹²⁸ < 2¹⁴⁰. In row 1 of the class L+1 the square of s₁ε⁺ is formed (204), and in row 3 the square of μ⁺ (216). An overflow there would make the row infinite or NaN. So s₁ε⁺ ≤ 2⁵¹³ and μ⁺ ≤ 2⁵¹³.
 - *t₀, t₁, t₃, t₄.* |ω| ≤ Σ_β |ω_β|. So each of ε̂|ω|, ε̂g_F, ε̂o_F, μ̂w_F is at most 2⁵¹³·2¹⁴⁰, and the term, with a divisor ≥ 2¹⁰²⁴, is below 2⁻³⁷⁰.
 - *η.* (L₀²/s²)g_all g_F and (L₀²/s²)g_all² are at most 2²⁸⁰, so these terms are below 2⁻⁷⁴⁰.
 - *t₂.* By the table of `tail_classes` F(β) ≤ 2G(β), with the G of the class L+1. If all these G are 0, then q_F = 0. Else row 1 of the class L+1 contains the term s₁ε⁺·½t₂·q, with q for the factors G. It is finite and t₂ ≥ 2¹⁰²³, so s₁ε⁺q ≤ 5. The number p for the factors F is at most 2.1·qL₀²/s₁², on the first ring qL₀²/s₂², and s₁, s₂ ≥ 2⁻⁵³ there (s₂ = 0 on the first ring would make p infinite). So (L₀²/s²)ε̂q_F ≤ s₁ε⁺p ≤ 2¹¹⁰L₀², and the term is below 2⁻⁹⁰⁰L₀².

 In all, a row loses less than 2⁻³⁶⁰, in row 3 times L₀². Step 5 pays it. In steps 3 and 4 such a term is left out of X•.

*Step 2: numbers that enter.* Put s₁ = 1−t_lo, s₂ = 1−t_up, exactly. ε⁺, μ⁺ are the upper numbers times the support, ε⁻, μ⁻ the lower ones cut off at 0. Then ε⁻ ≤ ε ≤ ε⁺ and μ⁻ ≤ μ ≤ μ⁺ on the cell; where the support is 0, ε (or μ) and its gradient vanish, so G, G′ may be replaced by 0.
 X_W,F is the held sum at 143 for |W_β| with the factors F. A listed β ≠ (0,0) has the factor F(β)+F(−β), and |W_β| = |W_−β| because W is real. The sum has at most 1200 products, so it is within 1200 roundings before it is raised, and by (N2) it is ≥ the exact sum. So w_F ≤ t s X_W,F. In the same way g_F ≤ s²X_∇W,F/L₀, o_F ≤ s²X_ω,F/L₀, the same with G, and g_all ≤ s²X_all/L₀, where X_all is the held number `gradW_all`.
 For gradients of ω put q(P) = s₁³P/(L₀²t_lo) and p(P) = s₁P/t_lo; on the first ring q = g and p = gL₀²/s₂². Then |∇ω| ≤ q(P_∇ω) and (L₀²/s²)|∇ω| ≤ p(P_∇ω). The same holds for q_F and q_G with the held sums; in the table p and q without argument are taken at these sums. On the first ring this needs q_F, q_G ≤ g: they are at most Σ over the listed β ≠ (0,0) of 2|∇ω_β| ≤ Σ_β |∇ω_β| ≤ g; if all factors are 0, they are 0, and the program multiplies by 0.
 *Frame.* For a ∈ [a_lo, a_hi] the vector U_± changes by at most rQ|a−a_pot|, and s r = L₀t ≤ L₀. The shift is formed within 2 roundings and raised, so it is ≥ L₀·max(a_hi−a_pot, a_pot−a_lo). One more sum: the held `frame` is ≥ (1−u)·(V_± + shift). Put V = `frame`/(1−u); so s|U_±| ≤ V, and `frame` is V within 1 rounding.

*Step 3: the terms.* The table gives each term in exact arithmetic with the held numbers; k is its number of roundings by (N1), j the number of additions that it passes afterwards. (The first one, 0 ± x, is exact.) `area` costs 12, `velocity` 3, `gradient` 23 or 0, `scaled_gradient` 4 or 20 (first ring); s₁ε⁺ costs 2. N = 2(L+1), and D, b, θ₁, ρ are the held step values.

| row, term | formula | k | k+j |
|---|---|---|---|
| A: a1 | − s₁ε⁺·s₁²X_∇W,F/L₀/(2t₁) | 16 | 21 |
| c1 | + s₂ε⁻·N`Omega1` | 4 | 9 |
| c2 | − (ε⁺V + s₁²G/L₀)²/(4θ₁): summands 2 and 12, sum 13, square 34 | 35 | 39 |
| c3 | − (s₁ε⁺)²·D·s₁·t_up s₁X_W,G/(4θ₂) | 20 | 23 |
| inner | − s₁ε⁺·[`a_up` + ½(1+t₀)s₁²P_ω/L₀ + ½t₁s₁²X_∇W,G/L₀ + ½t₂q + ½t₃s₁²X_ω,G/L₀]: bracket 27 | 30 | 32 |
| c4 | − ½ε⁺b·q(P_∇ω) | 25 | 26 |
| AA: a2 | − s₁ε⁺·s₁²X_ω,F/L₀/(2t₃) | 16 | 19 |
| a3 | − s₁²μ⁺·t_up s₁X_W,F/(2t₄) | 16 | 19 |
| d1 | − s₁ε⁺·s₁²P_ω/L₀/(2t₀) | 16 | 18 |
| d2 | − ρ·1_μ | 0 | 1 |
| B: b1 | − s₁ε⁺·p/(2t₂) | 25 | 32 |
| b2 | − s₁²X_all X_∇W,F/(2η) | 13 | 20 |
| f1 | − s₁ε⁺s₁·p(P_∇ω)/(2b) | 26 | 32 |
| f2 | + (1−c_μ)L₀²μ⁻·N`Omega1` | 13 | 18 |
| f3 | − (L₀μ⁺V + s₁²G′)²/(4ρ): summands 3 and 11, sum 12, square 32 | 33 | 37 |
| f4 | − L₀²μ⁺·[`a_up` + ½t₄t_up s₁X_W,G]: bracket 5 | 15 | 18 |
| f5 | − ½ηL₀²·s₁²·(μ⁺)² | 29 | 31 |
| f6 | − s₁²X_all²/(2η) | 20 | 21 |

Let X• be the exact sum of the terms of a row. *X• ≤ the exact row.* Each term with minus grows with the upper numbers, each term with plus with the lower ones; s₂ ≤ s ≤ s₁, t ≤ t_up, `a_up` ≥ a, `Omega1` ≤ Ω₁. It remains to compare the formulas with **Computes**. For A and AA put ε̂ = sε, μ̂ = s²μ, l̂ = b/s, D̂ = sD, ε̂|U| ≤ εV and |∇ε̂| ≤ s²G/L₀. For B the factor L₀²/s² is taken into each term:
 (L₀²/s²)·sε q_F ≤ s₁ε⁺p; (L₀²/s²)·g_all g_F ≤ s²X_all X_∇W,F; (L₀²/s²)·sε|∇ω|·s/(2b) ≤ s₁ε⁺·s₁·p(P_∇ω)/(2b);
 (L₀²/s²)·s²μ = L₀²μ, and (L₀²/s²)·½ηs⁴μ² = ½ηL₀²s²μ²;
 (L₀²/s²)·(s²μ|U| + |∇μ̂|)² ≤ (L₀²/s²)·(sμV + s³G′/L₀)² = (L₀μV + s²G′)².

*Step 4: rounding.* Let x be the row before line 222, T• the exact sum of the moduli of the terms, T the held one, f = 1 or RN(L₀²). By (N3) |x − X•| ≤ 1.001·K·u·T• with K = 39, 19, 37. The held T has the same terms in the same order, so T• ≤ (1−u)⁻ᴷT. Test 226 (NaN fails) says that a rounded quotient is ≤ 1; so the exact one is ≤ 1+u, and with the three other roundings T ≤ (1+6u)·(RN(10⁻¹¹)/RN(10⁻¹⁴))·(|x|+f). The two doubles are 90071.99u and 90.07199u, their quotient is below 1000.001. Hence |x − X•| ≤ 39100u, 19100u, 37100u times (|x|+f).

*Step 5: line 222.* The row is y = RN(x − RN(RN(10⁻¹¹)·RN(|x|+f))) ≤ x − 90071u(|x|+f) + 2u(|x|+f). With step 4: y ≤ X• − R(|x|+f), R = 50900u, 70900u, 52900u. Finally |y|+f ≤ (1+2·10⁻¹¹)(|x|+f), and f ≥ (1−8u)L₀² in row 3. So the reserves 49000u, 69000u, 51000u of the conclusion are left, and more than 1800u(|x|+f) besides, which pays the loss of step 1a. *The sum of moduli:* by step 4 T• ≤ (1−u)⁻³⁹(1+6u)·1000.001·(|x|+f). Also |x|+f ≤ (1+2·10⁻¹¹)(|y|+f), since |x−y| ≤ 90074u(|x|+f). With f ≤ (1+9u)L₀² in row 3 this is below 1001·(|y|+L₀²). Row 0: θ₁1_ε is exact, the second term has 3 roundings, the sum 4; raised, (N2). As w_F/(sD) ≤ t_up X_W,F/D, the exact value of the formula is ≥ Th°.

*Step 6: a little more than was asked.* (a) *Speeds* up to 4u·a outside [a_lo, a_hi]. `Omega1` ≤ (1−90000u)m a_lo and `a_up` ≥ (1+90000u)a_hi cover them. For the frame let a = a_hi+e with 0 < e ≤ 4u·a_hi. If a_hi ≤ 25a_pot, then e ≤ 100u·a_pot, and V_± holds at a_pot+e; the distance from there to a is a_hi−a_pot, which the shift covers. If a_hi > 25a_pot, the raise of the shift, at least 90000u·0.96a_hi·L₀, covers eL₀. Below a_lo: e ≤ 4u·a_lo ≤ 4u·a_pot, as in the first case. (b) *c_μ.* If 1−c_μ is changed by a factor within 9 roundings, f2 has 18+9 = 27 ≤ 37. So row 3 has the same reserve for the changed c_μ. ∎

**Used by.** `weights/stage.py:26`, `checks/clauses.py:429`. The fields are read in this file and in `exterior/labels.py:126-268`, `plane/admissible_charge.py:54-133, 169-171`, `checks/clauses.py:444-459`.

**In Lean.** `tail_enclosures.contract` (`TailStep1a.lean`; the statement `tail_enclosures.Contract` is in `TailEnclosuresFull.lean`) has conclusions 2 to 7 and 9, and of conclusion 1 the copies of L₀, c_μ, a_lo, a_hi, m, `levels`, `n_classes`, g and the bound of L0sq. It is stated for one mesh cell, one side and one class. The bounds of i_t, `a_up`, `Omega1`, `lam`, `gp` and `g0` are stated for the case that the number is finite. Of conclusion 5 it has only that the pairs, the numbers and the supports are passed on. That they enclose the spline functions at the point, and that the potentials are bounds there, are assumptions (`AtPoint`), as under **Assumes**. It does not assume that 2t₀, …, 2t₄, 2η are finite (step 1a). It assumes the sizes above, finite doubles 2ℓ, 4θ₁, 4θ₂, 4ρ, arrays X of at most 2¹²⁸, and that the entry of the class L+1 of the same cell passes, with F ≤ 2G. No Lean theorem gives F ≤ 2G; it follows from the table of `tail_classes`, by hand. Not in Lean: the copies of `weights`, `potentials`, `BT`, `BX`, `grid`, `harmonics`, conclusion 8, and Q_up ≥ Q (this belongs to `SplineCells.__init__`). `tail_enclosures.premises_hold` (`TailRunExample.lean`) shows that all assumptions can hold together, with passing runs, on a small example (one harmonic, zero potentials, factors 0).

**Open.**
- The power, as in `TailEnclosures.area`.
- **[warning]** Nobody tests that 4θ₂ is finite; `check_weight_functions` tests only that θ₂ itself is finite and > 0. If θ₂ ≥ 2¹⁰²², then 4θ₂ = +∞, and the term c3 of row 1 in the class L+1 is held as 0. *Smallest example:* θ₂ = 2¹⁰²², and on one cell D = 2¹⁰¹⁰, s₁ = ½, ε⁺ = 2, t_up·X = 2⁻¹³ for the sums of |W_β|. The held term is 0. In exact numbers it is s₁²·2^(1010−13−1024) = 2⁻²⁹, and this is more than the reserve of row 1 (about 2⁻³⁷·(|row 1|+1)) if |row 1| ≤ 100. The other tests do not exclude it: row 0 is only θ₂t_up·X/D = ½. *When it matters:* only if θ₂ ≥ 2¹⁰²² ≈ 4.5·10³⁰⁷ and also (s₁ε⁺)²·D·s₁²·t_up·X > 2⁹⁸⁰; else the lost amount is at most 2⁻⁴⁴ and the reserve pays it. *Can the run reach it:* no, on this data; θ₂ is the number `th2` in `weight_functions.json`, and it is 0.04 (`LIMITS.md`, section 0, row 37). The program does not test it.

## `CertificateCells.cell_min` (lines 247-249)

**Assumes.**
- X has one number for each mesh cell (shape as the mesh). *Caller: 413, 416, `checks/clauses.py:459, 462`: outputs of `coefficient_bounds`.*
- The lists of mesh cells of the cells K are stored one after another, each not empty. *Caller: `certificate_cells`, test 304.*

**Concludes.** One output, a number for each cell K: the minimum of X over the mesh cells of the list of K, exactly. If one of these is NaN, the result is NaN.

**Computes.** A minimum over consecutive pieces. Nothing is rounded.

**Why.** With strictly increasing starting places, the piece of K is its whole list. If one list were empty, the library would return the next single entry instead; the test excludes it.

**Used by.** 413, 416; `checks/clauses.py:459, 462`.

**Open.** Nothing.

## `CertificateCells.coefficient_bounds` (lines 251-262)

**Assumes.**
- 0 ≤ v, v′ ≤ L+1. *Caller: `tail_tests` 366-369; `checks/clauses.py:452-455` (loops over all classes); `plane/admissible_charge.py:120-121` (v = L+1, v′ ≤ L).*
- The fields have the conclusions 3, 6, 7 of `tail_enclosures`. *Caller: the object is made only at 325 from it.*
- c_form ≥ 1/20 and θ_ab ≥ c_form. *Data check: c = 3/50 (`checks/clauses.py:341-349`), c ≤ c_form (`count/count.py:80`); all coefficients of θ_ab ≥ c_form (`checks/clauses.py:873`).*
- w₀ is the double nearest to 39/50. *Data check: `checks/clauses.py:334`, `final.py:235-236`.*
- Powers within 8u: *as in `TailEnclosures.area`, L7 (square one rounded product, other powers ≤ 3u); source of NumPy 2.5.5.* Underflow: *test, range monitor.*

**Concludes.** Six arrays, one number for each mesh cell. The class v belongs to |l|, v′ to |l−n|; a, b are their levels; rows with + are for v, with − for v′. Put D(f) for the bound of the second derivative of f (conclusion 7), D ≥ 0. For all points of the cell with t > 0 at which ε and μ are differentiable, and all speeds in [a_lo, a_hi] and up to 4u·a outside (as in `tail_enclosures`, 6):
1. h ≤ θ_ab − c_form.
2. If e ≥ 0, then e ≤ 1 − Th°₊ − Th°₋ − θ_ab. If e < 0, nothing is claimed.
3. a_ω ≤ ¼ + A°₊ + A°₋ − ϖ_ab − R_ω with R_ω = 48900u·(2 + |A₊| + |A₋|) + 230u·S, where A_± are the held rows and S belongs to ϖ_ab.
4. a_s ≤ ϖ_ab − D(θ_ab) − c_form·w₀ + AA°₊ + AA°₋ − R_s with R_s ≥ 138000u. The same holds for a_s + u|a_s|. (D(θ) here includes s²/L₀².)
5. B ≤ B°₊ + B°₋ − D(ϖ_ab) − 50000u·(|B₊| + |B₋| + 2L₀²), in units L₀²/s².
6. B̂ ≤ s²/L₀² times the right side of 5 without its reserve, for every s of the cell.

The numbers can be infinite only by overflow. An overflow in these sums is a range event (`Audit/Common/Assumptions.md`, section 4; `report` in `Audit/arith/range_monitor_numpy.md`), demanded absent at `weights/stage.py:38-43` and `checks/clauses.py:553, 563`; the numbers that go in are finite (224, 234). Line 370 tests every number e. Line 403 tests the result of the pointwise test on the cells that count. The tests at 420, 431 and `checks/clauses.py:466, 473` look at the gaps, which are minima: they see NaN and −∞, but not a single +∞ (`_pair_test`, last assumption). `plane/admissible_charge.py:122` tests only e ≥ 0, which excludes NaN in e; see that page.

**Computes.** h = lower θ − c′; e = 1 − (row 0₊ + row 0₋)·M − upper θ; a_ω = ¼ + row 1₊ + row 1₋ − upper ϖ; a_s = lower ϖ − D(θ) − c′w₀ + row 2₊ + row 2₋; B = row 3₊ + row 3₋ − D(ϖ); B̂ = B·s_up²/L₀² if B < 0, else B·s_lo²/L₀². Every step is rounded to nearest; there is no margin here, only the reserves from before.

**Why.** All numbers are finite. Write lo, up for the held ends of the function that is meant, A_± for the held rows 1, C_± for the rows 2, B_± for the rows 3. As in the conclusions of `tail_enclosures`: |up| ≤ (1+20u)S+10⁻²⁹⁹, |lo| ≤ (1+20u)S.

1. h = RN(lo − c′) with lo ≤ θ_ab − 250uS and c′ ≥ (1+7u)c_form. The rounding costs at most u(|lo|+c′) ≤ 3uS, because c_form ≤ θ_ab ≤ S. So h ≤ θ_ab − c_form − 247uS.

2. The rows 0 are ≥ 0, so P = RN(RN(row₊+row₋)·M) ≥ row₊+row₋ ≥ Th°₊+Th°₋ by (N2) with k = 1. e = RN(RN(1−P) − up) ≥ 0 gives RN(1−P) ≥ up by (N4), and up ≥ θ_ab > 0. So 0 < 1−P ≤ 1 and 0 ≤ RN(1−P)−up ≤ 1; the two roundings cost at most 2u. As up ≥ θ_ab+240uS and S ≥ θ_ab ≥ 1/20, e ≤ 1 − P − θ_ab − 12u + 2u.

3. Three additions, ((¼+A₊)+A₋)−up. By (N3) they cost at most 3.01u(¼+|A₊|+|A₋|+|up|). With A_± ≤ A°_± − 49000u(|A_±|+1) and up ≥ ϖ_ab+240uS: a_ω ≤ (exact value) − 48990u(2+|A₊|+|A₋|) − 236uS.

4. (((lo − D′) − RN(c′w₀)) + C₊) + C₋, where D′ ≥ (1+49u)D(θ_ab). As a_s+u|a_s| is a_s(1+u) or a_s(1−u), count one factor more. Then lo and D′ have 5 factors, c′w₀ has 1+3+1 = 5, C₊ has 3, C₋ has 2. Term by term:
 lo becomes at most lo+5.01u|lo| ≤ ϖ_ab − 250uS + 6uS ≤ ϖ_ab;
 −D′ becomes at most −(1+49u)(1−5u)D ≤ −D;
 −c′w₀ becomes at most −(1+7u)(1−5u)c_form w₀ ≤ −(1+u)c_form w₀, so the bound holds for the stored w₀ and for 39/50, which differs from it by at most u·w₀;
 C_± becomes at most C_±+3.01u|C_±| ≤ AA°_± − 69000u.
 The sum is conclusion 4 with 2·69000u = 138000u.

5. (B₊+B₋) − D₂ with D₂ ≥ (1+70u)D(ϖ_ab). B_± has 2 factors, D₂ has 1: B_± becomes at most B°_± − 51000u(|B_±|+L₀²) + 2.01u|B_±|, and −D₂ at most −(1+70u)(1−u)D(ϖ_ab) ≤ −D(ϖ_ab).

6. Let s₀ = 1−t_lo if B < 0, else s₀ = 1−t_up. Line 262 costs the square (10), a product, and the quotient by L₀² (8+1): so B̂ = y·s₀²/L₀², where y is B within 20 roundings and has the sign of B. In y each B_± has 22 factors and D₂ has 21. As in 5: y ≤ B°₊+B°₋−D(ϖ_ab) =: Y at every point of the cell, since (1+70u)(1−u)²¹ ≥ 1 and 22.01u < 51000u. If y < 0, then s ≤ s₀ gives y s₀² ≤ y s² ≤ Y s². If y ≥ 0, then s₀ ≤ s gives the same. ∎

**Used by.** 369; `checks/clauses.py:455`; `plane/admissible_charge.py:121` (uses the first five).

**Open.** Nothing.

## `certificate_cells` (lines 265-328)

**Assumes.**
- `enc` is the result of `tail_enclosures`. *Caller: `weights/stage.py:26-29`, `checks/clauses.py:429-432`, one line after the other.*
- `tree` holds for each cell K its box [ρ₁, ρ₂] × [z₁, z₂] (distance to the axis, height), a length ℓ_K > 0 and three charges ch_q(K) ≥ 0. *Caller: the stored `deactivated_charges` (`weights/stage.py:24`, `checks/clauses.py:428`), made at `cells/suprema_stage.py:129-137`; that the charges are large enough for every n is concluded in `Audit/cells/suprema_stage.md`, `charges_table`. Test here: 268-269, finite, ℓ > 0, charges ≥ 0, box ≥ 0.* The charge γ_D of the hold columns is not contained in them (`cells/suprema_stage.py:88`). It is owed only for |l| ≤ l_b, and `tail_tests` uses the charges only for |l| ≥ L+1 (372, 384, 388-389). *l_b ≤ L: test `exterior/labels.py:142`, and again `final.py:247-248`.*
- H > 0 (H is defined under **Concludes**). *Test: line 269 passes only if ℓ > 0 and box ≥ 0, and ℓ_K is made as a positive number times ρ₂ − ρ₁ (`cells/suprema_stage.py:69-70`). So 0 ≤ ρ₁ < ρ₂ ≤ H; there is a cell, because line 269 fails on an empty array.*
- `table` is the weight table, `cells` the cells of the count. *Caller: `data.weights()`, `data.cells()`; tests of shape `data/read.py:887-895`.*
- cex > 0, the length constant for the outside. *Test: 315.*
- 1−x ≥ 10⁻⁴ for mesh points x < 1. *Caller: `_check_potentials`, conclusion 4.*
- √ is correctly rounded. *Specification: IEEE 754.*
- Underflow: *test, range monitor.*

**Concludes.** One output, an object. H is the largest ρ₂, equal to the largest z₂ (270-271).
1. *Cells.* `box`, `column`, `zone`, `cell_keys`, `cert_index`. The rows of `box` and the columns of the table correspond one to one (277-281), by equal boxes. `zone` is 1 for every cell; the last resolved block of every cell is L (282-285). m of the cells is m of the potentials; the speed of the cells lies in [a_lo, a_hi] (275).
2. *Corners.* For every point of the mesh cell Z: `rho_low` ≤ rQ ≤ `rho_high`, `z_low` ≤ rx ≤ `z_high`; +∞ in the last ring.
3. *Lists.* If a point of K lies in Z, then Z is in the list of K. So the lists contain every mesh cell that K meets, perhaps more. No list is empty, and every mesh cell inside the square is in some list (304-306).
4. *Outside.* If Z has a point with rQ ≥ H or rx ≥ H, `outside` is true.
5. *Lengths.* `ell_lo` ≤ ℓ_K·s ≤ `ell_hi` for every K with Z in its list and every point of K ∩ Z. If `outside`, also `ell_lo` ≤ cex ≤ `ell_hi`. Both finite and > 0 (321).
6. *Charges.* `charges`[q] ≥ (1+90000u)·ch_q(K) for every K with Z in its list; 0 if there is none.
7. *Zone.* `zone_min` = 1 on every mesh cell.
8. `table` is the object with the weights, `table_constants` the c, w₀, θ_R of the table, compared in `tail_tests`. `r_lo` is information only.

The function does not test that the cells K fill the square without gaps; the message at 271 says more than the test. The users here do not need it: they speak of points of K and of points outside the square.

**Computes.** r_lo = L₀t_lo/(1−t_lo), r_hi the same with t_up; corners as products with √(1−x²) and x, moved outwards by 1 ∓ 9007u. The comparisons of corners with boxes and with H are exact comparisons of doubles. ℓ: maximum of ℓ_K over the list times s_up, raised; minimum times max(s_lo, L₀/(1.5H + L₀)), divided by M. Charges: maximum over the list, raised.

**Why.** 1. By 278 and 279 each cell K of the tree gets the column of a cell of the count with an equal box. By 280 these numbers are 0, …, n−1, each once, where n is the number of cells of the tree, and the stored table of columns has the same n numbers. So this table names n cells; line 277 reads the column of each cell of the count, so there are at most n of these; and n different columns are taken from them, so there are n, with n different boxes. The correspondence is one to one. There is one level, so 1 ≤ zone ≤ 1, and 284 gives the last block L. The last sentence of 1 is test 275.

2. *Radius.* L₀t_lo/(1−t_lo) is formed within 3 roundings, the same with t_up; for t_up = 1 the value +∞ is put in.
*Root.* Let x be a mesh point and y = 1−x². For x = 0 and 1 the held value is exact. Else 1−x ≥ 10⁻⁴, so y ≥ 10⁻⁴ and x²/y = 1/y − 1 < 10⁴. The rounded square is wrong by at most ux², the difference by one more rounding, so RN(1−RN(x²)) = y(1+g) with |g| ≤ 10002u. The root halves this, and its rounding adds u: the held root is Q(1+g′), |g′| ≤ 5004u.
*Corners.* RN(1−10⁻¹²) = 1−9007u and RN(1+10⁻¹²) = 1+9008u. On Z the distance rQ grows with r and falls with x. So `rho_low` ≤ rQ·(1+5004u)(1−u)⁻⁵(1−9007u) ≤ rQ, and `rho_high` ≥ rQ·(1−5004u)(1−u)⁵(1+9008u) ≥ rQ; the five roundings are the 3 of r and two products. The height rx grows with both; it has no root, 5 roundings against 9007u. *Last ring:* x_lo < 1 and x_hi > 0, so +∞ is multiplied by a number > 0 and stays +∞; the replacement of NaN at 293 and 295 is never needed.

3. Let a point of K lie in Z. Then ρ₁ ≤ rQ ≤ `rho_high`, ρ₂ ≥ rQ ≥ `rho_low`, and the same for z. These are the four comparisons at 297-298, made without rounding. The pairs are sorted by K; the first part of 304-305 says that each K has at least one, the second that each Z with `outside` false has at least one.

4. If rQ ≥ H, then `rho_high` ≥ H; the same for z.

5. The maximum of ℓ_K over the list, times s_up, is within 2 roundings of (max ℓ_K)(1−t_lo) ≥ ℓ_K s; then (N2). For a point of K: K lies in [0, H]², so r ≤ √2·H < 1.5H and s ≥ L₀/(1.5H+L₀). Also s ≥ 1−t_up. The larger of the two is held within 3 roundings, its product with the minimum of ℓ_K within 4; then (N2) for the quotient by M. If `outside`, taking the maximum and the minimum with cex is exact and makes the interval larger; if the list is empty, the start values 0 and +∞ leave cex. Line 321 tests that both are finite. They are > 0, as all factors are > 0 and nothing is lost by underflow.

6. (N2) with k = 0 for the exact maximum over the list; the start value is 0.

7. For `outside` the value 1 is put in. Else the list is not empty (item 3) and every zone is 1.

8. Copies. ∎

**Used by.** `weights/stage.py:29`, `checks/clauses.py:432`. Fields are read in `tail_tests`, `checks/clauses.py:450-471`, `plane/admissible_charge.py:55, 64-72, 94-110`.

**Open.** Nothing.

## `_pair_test` (lines 331-334)

It is called from this file and from `checks/clauses.py:463`, so it has its own contract.

**Assumes.**
- a_ω, a_s are the third and fourth output of `coefficient_bounds` for one pair of classes. *Caller: 369 with 417, `checks/clauses.py:455` with 463.*
- `row` has the five numbers of a table for each cell K, in the order of the cells. *Caller: 419, 427-430; `checks/clauses.py:465, 469-472`. The placeholder −10³⁰ of 427 stays only for cells without a column in the low table; there are none (355).*
- row 2 satisfies 0 ≤ b_ω ≤ 80000. *Test for ≥ 0: gap 2 at 416 with 422 and 432. Data check for ≤ 80000: `checks/data_conditions.py:502, 635-647`, required at `checks/side_conditions.py:683-690, 704`.*
- The lists are as `certificate_cells` concludes.
- No entry of a_ω or a_s is +∞. *Test of their inputs: lines 224, 234. An overflow in the sums of `coefficient_bounds` is a range event (`Audit/Common/Assumptions.md`, section 4; `report` in `Audit/arith/range_monitor_numpy.md`), demanded absent at `weights/stage.py:38-43` and `checks/clauses.py:553, 563`.*

**Concludes.** One output, a number d(K) for each cell. If d(K) ≥ 0, then for every point of K and every speed in [a_lo, a_hi]

a_s° + 2·min(a_ω° − b_ω, 0) ≥ b_s,

where a_ω°, a_s° are the right sides of 3 and 4 in `coefficient_bounds` without the reserves, and b_s is row 3. If an input is NaN, the result is NaN, and then "d(K) ≥ 0" is false. It is otherwise for +∞: an entry a_s = +∞ would be lost in the minimum, and a_ω = +∞ would drop its deficit term. The callers test that the gaps are finite (420, 431; `checks/clauses.py:466, 473`). The gaps are minima, so these tests do not see this; hence the last assumption.

The limit is needed. For larger b_ω the subtraction a_ω − b_ω can lose more than the reserves hold: a random test in the older work found false cases among rows up to 4·10⁵.

**Computes.** The minimum over the list of K of RN(a_s + 2·min(RN(a_ω − b_ω), 0)), minus b_s, rounded.

**Why.** Fix K, a point of K and a mesh cell Z that contains it; Z is in the list of K (`certificate_cells`, 3). Let x be the number of Z under the minimum. By (N4) d(K) ≥ 0 gives x ≥ b_s. So it is enough to show x ≤ a_s° + 2min(a_ω° − b_ω, 0).
Put d = a_ω − b_ω exactly. By `coefficient_bounds`, 3 and 4: a_ω ≤ a_ω° − R_ω and a_s + u|a_s| ≤ a_s° − 138000u.
- *d ≥ 0.* Then RN(d) ≥ 0 and x = a_s ≤ a_s°. Also a_ω° ≥ a_ω ≥ b_ω, so the minimum on the right is 0.
- *d < 0.* The factor 2 is exact, so x = RN(a_s + 2RN(d)) ≤ a_s + u|a_s| + 2d + 2u|d| + 2u(1+u)|d| ≤ a_s° − 138000u + 2d + (4+2u)u|d|.
 If d + R_ω ≥ 0, then a_ω° ≥ b_ω, the minimum on the right is 0, and 2d + (4+2u)u|d| ≤ 0. Done.
 If d + R_ω < 0, the minimum on the right is at least d + R_ω. So (4+2u)|d| ≤ 138000 + 2R_ω/u is needed. On the left |d| ≤ b_ω + |a_ω| ≤ 80000 + 1.01(¼+|A₊|+|A₋|+S+10⁻²⁹⁹), so the left side is at most 320002 + 5(|A₊|+|A₋|+S). On the right stands 138000 + 97800(2+|A₊|+|A₋|) + 460S = 333600 + 97800(|A₊|+|A₋|) + 460S. This is larger.

The argument closes for b_ω up to about 83000 (4·83000 + 2 < 333600). A NaN is handed on by `minimum`, by the minimum over the list and by the sums. ∎

**In Lean.** `checks.clauses.table_gaps.contract` (`checks/clauses.lean`) has `_pair_test` written out for one cell K. If the five gaps of K are finite, 0 ≤ b_ω ≤ 80000 and gap 3 is ≥ 0, then a_s° + 2·min(a_ω° − b_ω, 0) ≥ b_s for every mesh cell Z of the list whose a_ω and a_s are not +∞. Here a_ω°, a_s° are any numbers that stand to the held a_ω, a_s as in conclusions 3 and 4 of `coefficient_bounds` (`PairHeld`). `PairHeld` asks also |a_ω| ≤ 1 + 10(|A₊| + |A₋| + S), with the A_± and S of the reserve in conclusion 3. `pairHeld_of_coefficient_bounds` obtains all of it from the contract of `coefficient_bounds` and the formula for a_ω. Not in Lean: that this gives the inequality at every point of K (the lists of `certificate_cells` and (N4)).

**Used by.** 417; `checks/clauses.py:463`.

**Open.** Nothing.

## `_decimal` (lines 337-338)

An exact function: the text p/q of the shortest decimal that rounds to the double x (Python's `repr`). *Assumes* x finite; *caller:* 446, 447, 449, 450 (finite: 105-106, 224, 315, `weights/functions.py:76-77`). *Concludes:* the value differs from x by at most u|x|; it is in general **not** x, and can lie on either side. For c_μ and w₀, which come from a data file as decimals, it gives back the decimal, here 1/10 and 39/50 (compared at `final.py:235-236`). What the difference means for the texts is under `tail_tests`. Open: nothing.

## `tail_tests` (lines 341-458)

**Assumes.**
- `enc` and `cc` belong together and have the contracts above. *Caller: `weights/stage.py:26-30`, `checks/clauses.py:429-434`.*
- The c, w₀, θ_R of the weight table are the ones of the weights: |c_table − c′| ≤ 10⁻¹⁴, w₀ and θ_R equal. *Test: 349-350.*
- `low_table` is the second table with a column for every cell and rows up to |l−n| = 46. *Test: 353-356; shape and format `data/read.py:903-906`.* Without it (`None`) the second table is not tested; no caller omits it.
- `modes.all_cells(v, v′)` returns the five numbers that the cells use for |l| = v, |l−n| = v′. *Caller: contract of `ModeWeights.all_cells` (`cells/mode_weights.py:33-43`). For |l−n| ≥ L+1 the row does not depend on |l−n|, since its level is 1.*
- `certified` is true only if the linear inequality holds on the class. *Caller: 379; contract of `weights/class_certificates.py:13-31`.*
- No number that `coefficient_bounds` or the pointwise test computes overflows, in particular not the quotient 4A_qB_q/(C·M + 10⁻³⁰⁰). *Range monitor; no line tests the quotient itself: an infinite one gives `best` = 9 and passes the test of line 403.*
- m ≥ 3, so k = m|n| is 0 or ≥ 3. *Data check: m = 19 for the m of the cells (`checks/clauses.py:345-349`; the count takes it from the cells, `count/count.py:246`), and test 275 gives the same m here.*
- The constant of line 21 is ≥ √(7/2). *Data check: `checks/clauses.py:677`, demanded at :794-796.*
- Powers within 8u: *as in `TailEnclosures.area`, L7 (square one rounded product, other powers ≤ 3u); source of NumPy 2.5.5.* Underflow: *test, range monitor.*
- V_± holds also for speeds up to 4u·a_pot away from a_pot (only for 5 below). *Caller: `_sub_cell_suprema`, whose page concludes it up to 100u·a_pot; used through 6 of `tail_enclosures`.*

A remark on the first ring: the bound g is a constant there, not a constant times a power of s. The second run (`checks/clauses.py:537`) repeats all tests with g multiplied by 1.011 ≥ 1/(1−t₁)², t₁ the first mesh point (528-530), for users who need the form s²·constant. The contract holds for both runs, since it holds for any numbers with the properties of the potentials.

**Concludes.** Two outputs, `summary` and `entries`; no field of `enc` or `cc` changes. If `summary["passed"]` is true, then for every speed a ∈ [a_lo, a_hi], with a_ω° etc. as in `_pair_test`, e° and h° the right sides of 1 and 2 in `coefficient_bounds`, B° that of 5:

1. *Table, |l| ≤ L.* For every cell K, every point of K, |l| = v ≤ L and every n, with the row T₀, …, T₄ of the weight table for (l, |l−n|): T₀ ≤ h°, T₁ ≤ e°, T₂ ≥ 0, T₃ ≤ a_s° + 2min(a_ω° − T₂, 0), T₄ ≤ (s²/L₀²)·B°.
2. *Second table.* The same for the low table, for |l| up to L and up to its own last block; the row of the table is that of min(|l−n|, 46). For |l−n| > L+1 this is shown only if L ≥ 45, since the loop takes v′ ≤ L+1: for smaller L the rows L+2 to 46 are not looked at. No cell of the count uses this table.
3. *Pointwise, |l| ≥ L+1.* Let v = L+1, 0 ≤ v′ ≤ L+1, k₀ = m(L+1−v′) (0 if v′ = L+1), and Z a mesh cell. Then e ≥ 0, and there is one number σ ≥ 0 such that for all points of Z, all K whose list contains Z (and for the outside, if `outside`), and all labels with these classes, k = m|n| ≥ k₀:

   𝒜 = a_s° − ½√(7/2)·|∇ω|′·ℓ − ch₁ + 2min(a_ω° − λ − ch₀ + e°(k−1)²₊/(rQ)², 0) + h°₊(k−2)²₊/(rQ)²,

   ℬ = B° − ½√(7/2)·(L₀²/s²)|∇ω|′/ℓ − (L₀²/s²)ch₂,

   𝒜 ≥ σ, ℬ + σ(k−1)²₊/(tQ)² ≥ 0, 4(𝒜 − σ)(ℬ + σ(k−1)²₊/(tQ)²) ≥ (7/2)(L₀/s)²|∇ω|₀².

   Here ℓ = ℓ_K and ch = ch(K) for a point of K; ℓ = cex/s and ch = 0 outside the square. A term with 1/(rQ) counts as +∞ on the axis if its numerator is not 0.
4. *Constants in `summary`.* `sup_epsilon` ≥ sup Σ_± sε_±; `sup_grad_epsilon` ≥ sup Σ_± |∇(sε_±)|; `kappa_bound` ≥ sup Σ_± s²μ_±/(2(L+1)Ω₁). They are written exactly (hexadecimal).
5. *Texts.* `c_test`, `c_mu`, `w0`, `ell_exterior` are the decimals of the doubles used. 1 to 3 hold also with the c of the form and with the numbers of the texts for w₀, c_μ: c′ ≥ (1+7u)c_form pays a change of w₀ by u, and the reserve of row 3 pays a change of 1 − c_μ by 9u (c_μ ≤ 9/10, `checks/clauses.py:863-866`); the amount 10⁻¹³T pays a change of cex by u. (1−4u)·m·a_lo ≤ `Omega1_low` and `Omega1_high` ≤ (1+3u)·m·a_hi. So the interval of the texts can be a little wider than the tested one, and `final.py:529`, `count/count.py:201` allow all of it. 1 to 3 hold there too, by the last sentences in the conclusions of `tail_enclosures`. There is also a second reason: the same two places demand that the frequencies lie in the interval of the report of the exterior region (`final.py:528-530`; `assembly/index_checks.py:1609-1610` takes the intersection), and that report gives the exact ends Ω₋, Ω₊ of the frequency interval as fractions (`exterior/labels.py:285`; there `a_lo`, `a_hi` are the fractions Ω₋/m, Ω₊/m of `data/read.py:1171-1177`, not the doubles of this page). By the data check `checks/clauses.py:850-851` they satisfy m·a_lo ≤ Ω₋ and Ω₊ ≤ m·a_hi with the doubles a_lo, a_hi used here.
6. `first_tail_level` = `last_level` = L, `levels`, `low_table_tested`; `pointwise` with `passed` for 3 alone. Information only: `tests` (smallest margins; compared by `checks/clauses.py:547-552`), `worst_pairs`, `rounding_use`, `c_of_a`, `a_bound`. The last two are read by no one; `final.py:520` forms the bound again in balls.

`entries` has for each cell and for "exterior" one line, "all n, |l| ≥ L+1, pointwise test", with the constants and the value `passed` of 3 alone. The table test does not enter it; it is demanded separately by `weights/stage.py:43`.

If a test fails without NaN, both outputs come back with `passed` false; the stage then stops (`weights/stage.py:41-43`). NaN and infinity stop earlier: 370, 403, 420, 431. The comparisons at 405 and 422 would be false for NaN; these tests come first.

**Computes.** *Table (410-435).* For every v ≤ L, every v′, over the lists: min h − T₀, min e − T₁, T₂, `_pair_test`, min B̂ − T₄, each rounded once, compared with 0. A rounded difference is ≥ 0 exactly if the exact one is.

*Pointwise (372-409).* Only v = L+1 enters: `level`(v) ≥ 1 there, and by `zone_min` = 1 every mesh cell is tested. Here `grad_p` = s_up²P′i_t/L₀² (first ring g/s_lo) bounds |∇ω|′/s, and `gp_scaled` is the result of `scaled_gradient`. gain₁ = (k₀−1)²/(t_upQ_up)², 0 if k₀ < 2; gain₂ = (k₀−2)²₊/(t_upQ_up)².
- A_ω = a_ω − λ + max(e,0)·gain₁·s_lo²/L₀² − ch₀;
- A = a_s − ½√(7/2)·`grad_p`·ell_hi − ch₁ + 2min(A_ω,0) + max(h,0)·gain₂·s_lo²/L₀²;
- B′ = B − ½√(7/2)·s_up·`gp_scaled`/ell_lo − ch₂L₀²/s_f², s_f = max(s_lo, L₀/(1.5H+L₀)).

For σ = q·max(A,0), q ∈ {0, ⅛, ¼, ½, ¾} (only 0 if k₀ < 2): A_q = A − σ − 10⁻¹¹(|a_s|+|a_ω|+1) − 10⁻¹³T_A, B_q = B′ + σ·gain₁ − 10⁻¹¹(|B| + L₀²(L+1)`Omega1`) − 10⁻¹³T_B, where T_A, T_B are the sums of the moduli of all terms. The cell passes if e ≥ 0 and for one q: A_q, B_q ≥ 0 and 4A_qB_q/(C·M + 10⁻³⁰⁰) ≥ 1, where C ≥ (1−50u)·(7/2)(L₀/s)²|∇ω|₀² is `cross_sq`. The choice of q is a proposal; the test decides. That |n| ≥ L+1−v′ on the class is tested at 377-380 with exact fractions.

*Constants (436-443).* Largest value over the mesh cells of the sum over both sides, with upper numbers; raised at the end.

**Why.** Let `passed` be true: the smallest e over all pairs of classes and all mesh cells is ≥ 0, and the three numbers of failures are 0. By the tests of finiteness no compared number is NaN.

*1. Table.* For v ≤ L the level is 0, every zone is 1, so all cells K are compared (410). No failure means: the five differences are ≥ 0 for every K. Take a point of K; it lies in a mesh cell Z of the list of K. By (N4) T₀ ≤ h(Z) and T₁ ≤ e(Z), T₂ ≥ 0, and T₄ ≤ B̂(Z). With `coefficient_bounds` 1, 2 (e ≥ 0) and 6 these are the claims on T₀, T₁, T₄. T₃ is the contract of `_pair_test`. A label with |l−n| > L+1 has the row of the class L+1, by the contract of `all_cells`.

*2. Second table.* The same with the row of 429. For |l−n| ≤ L+1 it is the row min(|l−n|, 46) itself. For |l−n| > L+1 the tested row is min(L+1, 46); it is the row of the label if L+1 ≥ 46.

*3. Pointwise.* Fix v = L+1, v′ and Z. By `zone_min` = 1 the cell is tested, and "no failure" gives e ≥ 0 and best ≥ 0 (404-405). Labels with these classes have |n| ≥ L+1−v′ (test 377-380), so k ≥ k₀; and k₀ is 0 or ≥ 3.

*Step 1: inequalities between exact numbers.* All arguments are points of Z with t > 0, in K, or outside the square; s₁ = 1−t_lo, s₂ = 1−t_up.
- *Gains.* 1/(rQ)² = s²/(L₀tQ)² ≥ s₂²/(L₀t_upQ_up)², and (k−1)²₊, (k−2)²₊ grow with k. So gain₁·s₂²/L₀² ≤ (k−1)²₊/(rQ)², gain₁ ≤ (k−1)²₊/(tQ)², and the same for gain₂. On the axis the right sides are 0 or +∞, and so not smaller.
- *Terms with ℓ.* Put p₁ = s₁²P′/(L₀²t_lo), on the first ring g/s₂; then |∇ω|′ ≤ s·p₁. Put p₂ = s₁P′/t_lo, on the first ring gL₀²/s₂²; then (L₀²/s²)|∇ω|′ ≤ p₂. By `certificate_cells`, 5, ell_lo ≤ ℓs ≤ ell_hi, also outside, where ℓs = cex. So |∇ω|′ℓ ≤ p₁·ell_hi, and (L₀²/s²)|∇ω|′/ℓ = (L₀²/s²)|∇ω|′·s/(ℓs) ≤ s₁p₂/ell_lo.
- *Charges.* ch_q ≤ `charges`[q]; for a point of K, s ≥ s_f′ := max(s₂, L₀/(1.5H+L₀)), so (L₀²/s²)ch₂ ≤ `charges`[2]·L₀²/s_f′². Outside the square ch = 0.
- *Right side.* (L₀/s)|∇ω|₀ ≤ s₁²P₀/(L₀t_lo), on the first ring ≤ gL₀/s₂. Call the larger side c₀.
- *Coefficients.* a_s ≤ a_s°, a_ω ≤ a_ω°, B ≤ B°, 0 ≤ e ≤ e°, max(h, 0) ≤ max(h°, 0).

Let A•, B• be the formulas for A, B′ under **Computes** in exact arithmetic, with the held a_s, a_ω, B, e, h, ell, `charges`, Q_up, the held constant κ ≥ √(7/2) of line 21, and with s₁, s₂, p₁, p₂, s_f′, s₁²P_λ/L₀. The minimum with 0 is increasing in its argument. So A• ≤ 𝒜 and B• + σ·gain₁ ≤ ℬ + σ(k−1)²₊/(tQ)² for each σ ≥ 0.

*Step 2: rounding.* Count by (N1): λ 12; each gain 12 (two roundings of whole numbers and one of t_upQ_up, square, quotient), times e or h, s₂² and 1/L₀²: 33; `grad_p` 22, inner 24; outer 24 (first ring); s_f′ 3, the charge in B 24. Afterwards a_ω and λ pass 6 additions up to A−σ, every other term at most 5 (the gain with e: two in A_ω, then +2min, +gain₂, −σ); up to B′+σ·gain₁ there are at most 3. So every term has at most 33+5 = 38 roundings. The sums T_A, T_B contain the same terms, and again each has at most 38. Here σ = q·max(A, 0) as held is one stored number ≥ 0.
 The minimum with 0 changes by at most the change of its argument. So with K = 40 in (N3) the held A−σ is at most A•−σ+41uT, where T is the exact sum of the moduli, the terms of A_ω counted twice, as in line 395.
 Then two amounts ≥ 0 are subtracted. The first, with 10⁻¹¹, may be dropped. The second is RN(RN(10⁻¹³)·T_A) ≥ 900.7u(1−u)(1−40u)T. Their two subtractions multiply everything by two factors: at most 2.1uT for the terms, and the amounts lose at most 2u of themselves. By the range monitor no operation here overflows, since all numbers that enter are finite. So A_q ≤ A•−σ − 850uT, and in the same way B_q ≤ B•+σ·gain₁ − 850uT for the sum T of B.

*Step 3: the test.* Take the share q with the largest value; it is ≥ 0. If A_q < 0 or B_q < 0, the value would be RN(min(A_q, RN(B_q/L₀²))−1) < 0. So A_q, B_q ≥ 0, and by (N4) the held quotient of 4A_qB_q by RN(RN(C·M)+10⁻³⁰⁰) is ≥ 1. This quotient is finite, since nothing overflows; so the exact quotient of these two held numbers is ≥ 1−u. (An infinite quotient would pass the test without saying anything about the two numbers.) `cross_sq` has at most 45 roundings: 8 for κ², 1 for the product, and for the other factor 28 on the first ring (g² 8, L₀² 8, s₂² 10, two operations), else 36 (14 under the square). Hence
 4A_qB_q ≥ (1−u)³(1−u)⁴⁵(1+90070u)·(7/2)c₀² ≥ (7/2)(L₀/s)²|∇ω|₀².
 An infinite C would give the quotient 0 and a failure.

*Step 4.* With this σ, which depends only on the pair of classes and on Z: 𝒜−σ ≥ A_q ≥ 0 and ℬ+σ(k−1)²₊/(tQ)² ≥ B_q ≥ 0, so their product is at least A_qB_q. This is 3.

*4. Constants.* On a cell let the upper numbers be 0 where the support is 0. The term s_up·ε⁺ has 2 roundings, s_up²G/L₀ has 12, s_up²μ⁺/(2(L+1)`Omega1`) has 13; the sum of two sides adds 1. The largest value over the cells is raised: (N2). `Omega1` ≤ Ω₁. The second number holds where ε is differentiable. All are finite: ε⁺, μ⁺, G entered finite rows. The hexadecimal text is exact.

*5. Texts.* By `_decimal` a text differs from its double by at most u of it. (In Lean, `Audit/Common/IntervalTexts.lean`: the two ends of the interval are `IntervalTexts.interval_texts`, for m·a_lo and m·a_hi ≥ 2⁻⁵⁰⁰ and 0 < M ≤ 2⁵⁰⁰; the three payments are `IntervalTexts.pay_w0`, `IntervalTexts.pay_cmu`, `IntervalTexts.pay_cex`.) `Omega1` is RN(RN(m·a_lo)/M), and the text of `Omega1_low` is made from RN(`Omega1`·M): M cancels, four roundings remain, so `Omega1_low` ≥ (1−u)⁴m·a_lo. `Omega1_high` has two. So these speeds lie at most 4u·a outside [a_lo, a_hi], and 6 of `tail_enclosures` covers them; all that was used above holds there.
 w₀: `coefficient_bounds`, step 4 of its proof, has the factor 1+u left. c_μ: a change by u·c_μ changes 1−c_μ ≥ 1/10 by at most 9u of itself, which is step 6 (b) of `tail_enclosures`. cex: it enters only the two terms with ℓ; they change by at most 2u of themselves, and 850uT is left in step 2 above. c_form stands in the conclusions themselves.

*6* is read off 448-458. ∎

**Used by.** `weights/stage.py:30`, `checks/clauses.py:434`. `summary` is read by `final.py:128-131, 216, 231-247, 514-530`, `checks/clauses.py:207, 539, 551`; `entries` by `count/assembly.py:136`, then `assembly/index_checks.py:1583-1613` (label cover, `passed`, constants) and from there the constants by `count/count.py:200-206`; `passed` by `exterior/stage.py:33`.

**In Lean.** `tail_tests.contract` (`TailContract.lean`) is conclusions 1 to 4 for the whole function. The model `tail_tests` has the loops over the two classes, the mesh cells and the cells K, the lists from `certificate_cells`, the tests of finiteness, the smallest e, the shares, `best` and `outcome`, both tables, the counts of failures, the verdict of 444 and that of 445. The theorem says: if `pointwise["passed"]` is true, conclusion 3 holds (with e ≥ 0 for all classes; one σ for each v′ and Z, for all labels of the classes, all K and the outside); if `summary["passed"]` is true, also 1 and 2; the constants are bounds (4). It speaks of labels (n, l) and of points (R, x), x the cosine of the polar angle. That |n| ≥ L+1−v′ on the class (test 377-380) is proved there for every label. It is built from: `table.contract`, `constants.contract` (`TailTests.lean`), `pointwise.contract` (`TailPointwise.lean`), each for one mesh cell and with an example of its assumptions; `mesh_cover`, `pointwise_at_points_at`, `pointwise_outside_at` (`TailJoin.lean`), which pass from mesh cells to points; `certificate_cells.contract` (`tail.lean`).
 It assumes: the mesh and box data tested in `_check_potentials` and `certificate_cells`, and what the range monitor says of that step (`MeshOk`); for every pair of classes and every mesh cell what `coefficient_bounds` needs, T₂ ≤ 80000, the constant of line 21 ≥ √(7/2), and what the range monitor says of the pointwise test, among it that the quotient is finite (`NumbersOk`); for 4, what `constants.contract` needs, among it that the double 2(L+1)·`Omega1` is finite, which no line tests (`ConstOk`). At a point it takes as given the bounds of λ and of the two gradients by the potentials (`Fields`) and Q ≤ Q_up (`Point.q`, the contract of `SplineCells.__init__`). It takes κ² of line 364 as one rounded product κ·κ; the program has a power of a Python number, which the proof above counts as 8 roundings.
 By hand: conclusion 5 in the part that `Audit/Common/IntervalTexts.lean` does not have; 6 and the entries; the axis rQ = 0, which has measure 0; that the stored row for |l−n| > L+1 is that of L+1 (contract of `all_cells`); the tests 349-356 of the inputs. No example of a passing run of the whole function is proved.

**Open.** Nothing.

## Other functions

| function | lines | what it is |
|---|---|---|
| `TailEnclosures.__init__` | 44-45 | glue: stores the fields given by `tail_enclosures` |
| `_away_from_pole` | 68-74 | part of `_check_potentials`: the test 1 − x ≥ 10⁻⁴ in fractions |
| `tail_enclosures.graded_sum` | 140-144 | part of `tail_enclosures`: Σ over the listed harmonics of whole factors times X, raised; the same sum is formed once and stored |
| `CertificateCells.__init__` | 244-245 | glue: stores the fields given by `certificate_cells` |
| `certificate_cells.spread` | 308-311 | part of `certificate_cells`: maximum or minimum of a number of the cells K over all K whose list contains a mesh cell; the given start value if there is none |
| `tail_tests.against` | 415-417 | part of `tail_tests`: the five differences for one table |

There is no proposal here except the five shares q in line 27 and the choice of the best one (392-402); the tests at 400-408 decide.
