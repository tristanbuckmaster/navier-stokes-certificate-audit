# models/cell_models.py

The second model Wˢ is a velocity field, a finite sum of *harmonics* (n,l). Each cell K of the count has its own polynomial model of Wˢ, with only some of the harmonics (the *kept* ones). For a cell K = [ρ₁,ρ₂]×[z₁,z₂] this file computes upper bounds for the distance between Wˢ and the model of K, at every point of K and for all angles. This is done for four fields: velocity W, vorticity O, strain S, gradient of the vorticity G.
Method: K is cut into *pieces*. On each piece the distance is computed at Chebyshev points, with a bound for the rounding. A factor passes from the points to the whole piece, and a majorant in the complex plane bounds what is missed. Harmonics that the model leaves out count with their full size.
Where the results go: `models/stage.py:124-135` stores the bound `tot`. `models/stage.py:229-248` tests that it is not larger than the numbers e_W, e_O, e_S, e_G that the cells use, and the tested bounds become the table of errors for the count (`models/stage.py:265-275`).
A failed test ends the unit. Nothing in `models/` catches it (`models/stage.py:120-133` has only a `finally`), and no result of the failed call is stored.
State: every section has its proof, and nothing of its own is open. cuBLAS is closed, so no order of its sums is assumed. Of each real number r of a matrix product of cuBLAS, with the factors x_k, y_k of its J real products, the proofs take only what `Common.Checked` says (`Common/CheckedProduct.lean`): if r is finite, then all factors are finite, |r − Σx_ky_k| ≤ (J+1/20)·u·Σ|x_ky_k|, plus at most J·η/2·(1+u)^J for lost small numbers, and r = 0 if all products are 0; r = −∞ only if some product is below 0; r is not finite only if a factor is not finite or Σ|x_ky_k| ≥ (1−2⁻²⁸)·2¹⁰²². For the lines without allowed loss (:488, :514, :723-729) also: if no product is below 0, then r is not below 0. For the certified run this was checked for every number of these products (`checks/cublas/`: script, proof by hand, result: passed); for another run it is assumed (`Common/Assumptions.md`, section 5, row "Matrix products", supported by trials, P4). The specifications of libraries used here (L1, L5, L6, L7, L10, N11) are settled, mostly from sources, in `Common/Assumptions.md`, section 8. The place where most hangs on L6 ("not a number" is handed on) is `majorants`. The proofs of `amplitudes`, `_primitive_bounds`, `majorants`, `_model_values`, `_model_rounding` and `enclose` were done again by a second reader on 29 December 2026, with own calculation of the constants. The assumption on cuBLAS and the steps that use it were changed after that reading.

## Notation (used by all sections)

- (:n) is line n of this file. u = 2⁻⁵³. RN is rounding to nearest. A prime marks a computed number: r′ is the double for the real number r.
- r is the distance to the origin and v the angle with ρ = r cos v, z = r sin v; x = z/r and Q = ρ/r, so Q² = 1−x² at each real point. t = r/(r+L₀), s = 1−t = L₀/(r+L₀), d = (L₀t)²+(r_c s)².
- The mesh of Wˢ has the cells M_ij = [t_i,t_(i+1)]×[x_j,x_(j+1)] in [0,1]². ĥ_t and ĥ_x are the exact half widths. The local coordinates are ξ(t) = (t−t_i)/ĥ_t − 1 and η(x) = (x−x_j)/ĥ_x − 1. T_k is the Chebyshev polynomial.
- h numbers the harmonics of a mesh cell, c = 0..23 the components. On M_ij the *amplitude* is A_hc = G_hc·P_hc with G = t^p_t · s^p_s · d^(−p_d) · Q^(2p_q) and P = Σ_kl c_kl T_k(ξ)T_l(η). In the field, A_hc has the factor e^(iwφ(r)) with φ(r) = (β_c/2)·log(1+r²/r_c²) and an integer w, and a phase in the angles.
- *A(r,x,Q)* means this formula for three independent real numbers r > 0, x and Q > 0, also slightly outside the cell. (At the origin x can be slightly negative, see `_origin_pieces` on the page `holds/covers.md`.) The stored numbers for c_kl are C_kl, with |C_kl−c_kl| ≤ 0.9·δ.
- ρ_t = t_(i+1)/ĥ_t if t_(i+1) ≤ 1/2, otherwise (1−t_i)/ĥ_t; ρ_x = x_(j+1)/ĥ_x. Both are ≥ 2. They say how thin a mesh cell is for its place.
- *Losses of very small numbers* (`Common/Words.md`, section 3). In the sections up to `_frobenius_along` they are counted and paid by the lower limits 10⁻¹⁴⁰, 10⁻¹⁰⁰ and 10⁻²⁰⁰ of the program. The *range monitor* (page `arith/range_monitor_torch.md`) is a supplier there only for one number test inside `legendre_values`, see `orthonormal_legendre`. The later sections name it where they use it. It does not look at the modulus of a real number (`arith/range_monitor_torch.py:427-428`), so 0 events give no lower limit for one. No section takes such a limit from it: the moduli of real numbers (:147, :150, :218, :231, :426, :501) are exact and stand only in upper bounds and tests. The letters λ_hc in `amplitudes` and λ in `enclose` are other numbers, not losses.
- "L1", "L2", "L5", "L6", "L7", "L10", "N10", "N11" are entries of `Common/Assumptions.md`, section 8. N10 is mathematics (samples at Chebyshev zeros, and the inequality of Bernstein and Szegő behind it). The evidence for the others stands there: sources of PyTorch 2.9.1 and NumPy 2.5.5 with the CUDA table and the manual of the GNU C library. The item "Assumes" of a section also says how much error would do no harm.
- Some suppliers are tests of other stages (`defect/ranges.py`, `defect/projected.py`, `count/models_check.py`, `checks/clauses.py`, `models/exact_checks.py`). They are later tests in the sense of `Common/Words.md`, section 4: what they supply was true in a run that ended with PASS. The tests that are named do not rely on a result of this file.

## `chebyshev_values` (lines 56-65)

**Assumes.**
- x is an array of doubles with |x| ≤ 1+10⁻⁷. *Test :218 in the caller `amplitudes`, before both calls (:220, :221). The numbers tested there are finite, see `local_coordinates`.*
- 1 ≤ n ≤ 100. *Caller: n is the size of the stored array in one direction, `_prepare` :183, :184. It is ≥ 1 by `bounds/cell_polynomials.py:371` and ≤ 100 by the tests `bounds/cell_polynomials.py:268` (numbers of nodes), `:325` (degrees of the tile below them) and `:351` (degrees of the cell not above those of the tile).*

**Concludes.** One output, an array with one more axis of length n. Entry k, 0 ≤ k < n, is a finite double T′_k with |T′_k − T_k(x)| ≤ 1.6·u·k², for the exact value T_k at the double x. For k = 0 and k = 1 it is exact. The case n = 1 is covered (the column k = 1 is then not written).

**Computes.** T′₀ = 1, T′₁ = x, T′_(k+1) = RN(RN(2x·T′_k) − T′_(k−1)); 2x is exact.

**Why.** On |x| ≤ 1+10⁻⁷ and for k ≤ 100 we have |T_k| ≤ 1.002 and |U_k| ≤ 1.002(k+1), with U_k the Chebyshev polynomials of the second kind. One step adds a new error ≤ 3.01u, and at most 2⁻¹⁰⁷⁴ more from a very small product. The error e_k satisfies the same recursion with e₀ = e₁ = 0. So |e_k| ≤ Σ_(j<k) 1.002(k−j)·3.01u ≤ 1.51u·k(k−1), and the rest up to 1.6uk² pays the very small numbers. ∎

**Used by.** `amplitudes` (:220 in t, :221 in x). The function of the same name in `bounds/second_model_suprema.py:181` is another one.

**Open.** Nothing.

## `StatePolynomials.__init__` (lines 72-107)

**Assumes.**
- `meta` holds the numbers of Wˢ: L₀, r_c, β_c, m and the two meshes. *Caller: `models/stage.py:111` with `_state` (`models/stage.py:62-65`), the only one. They are stored at `bounds/cell_polynomials.py:405-408` from the data file.* `_state` reads them from the first unit of rows only. *Data check that all units have the same mesh, L₀ and r_c: `checks/data_conditions.py:794, 810`.* β_c and m are not compared; every unit takes them from the same data file (`bounds/cell_polynomials.py:398, 269-273`).
- `modes` is the list of (n,l) and `w` the list of the integers w, in the same order. *Caller: the same lines; made at `bounds/cell_polynomials.py:272-273`.* Again only the first unit is read. *Test that all units have the same list `modes`: `bounds/second_model_suprema.py:829`.* The list `w` is not compared; every unit makes it by the same lines from the same data file.
- `row(i)` returns the records of radial row i. *Caller: `models/stage.py:67-77`. This function calls nothing with it.*
- 10 ≤ L₀ ≤ 100, 10 ≤ r_c ≤ 200, 0 < β_c ≤ 40. *Data check `defect/ranges.py:74-76`, for this field by `defect/ranges.py:298-303`. That stage runs later; without it there is no finished result.*
- All widths, all inner knots t, 1−t, x, 1−x lie in [10⁻¹², 10¹²]. *Data check `models/exact_checks.py:223-243`, called in `models/stage.py:255`.*

**Concludes.** No returned value. The object has these fields:
1. `t_knots`, `x_knots`: the meshes, exact. They strictly increase from 0 to 1. *Test :87-89; "not a number" fails.*
2. `s_knots`: RN(1−t_i). This is exact for t_i ≥ 1/2 and has relative error ≤ u otherwise.
3. `half_t`, `half_x`: ĥ_t and ĥ_x with relative error ≤ u, all > 0. For t_i ≥ 1/2, `half_t` is exact.
4. `r_knots`: the radii L₀t_i/(1−t_i) with relative error ≤ 3.1u; the first is 0, the last +∞.
5. `modes`, `w`, H = the number of harmonics; `key`: the position of (n,l) in the list. The harmonics are different, and for (n,l) ≠ (0,0) never both of ±(n,l) are listed. *Test :97-99.* That (0,0) is listed is tested later (`models/stage.py:209`).
6. `ck`: the exact weight 1 for (0,0), 2 for the others. `wt`: w as a double, exact.
7. `L0`, `rc`, `beta`, `m`, `n_t`, `n_x`: the given numbers and the numbers of mesh cells. `row`, `cache` (12·10⁹ bytes, not changed by the caller) as given; `rows`, `prepared` empty; `bytes` = 0.

What the callers use of 5 and 6: Wˢ is real, so the harmonic −(n,l) has the conjugate amplitude, and |Σ over all harmonics| ≤ Σ_h ck_h·|amplitude of h|.

**Computes.** The formulas above, in double precision on the host.

**Why.** For t ≥ 1/2 the numbers t, 1−t and their differences are multiples of 2⁻⁵³ not larger than 1, so they are doubles. Other differences are rounded once; halving is exact. A rounded difference > 0 means that the exact one is > 0. r_knots has three roundings: 1−t, a product, a quotient. The last knot has 1−t = 0, and L₀/0 = +∞. ∎

**Used by.** `models/stage.py:111`. The fields are read by all later functions of this file and by `pieces` in `holds/covers.py:70-125`, which takes the object as a mesh.

**Open.** Nothing.

## `StatePolynomials._prepare` (lines 124-196)

It turns the stored record of the mesh cell (i,j) into the arrays that `amplitudes` and `majorants` read. It keeps the result in `prepared` (:195). Its only caller `cell` (:118-122) returns the kept one at the next call. `raw` (:109-116) fetches the record.

**Assumes.**
- 0 ≤ i < n_t and 0 ≤ j < n_x. *Test :110, in `raw`.*
- *The record is right.* Either there is a record. Then for each listed harmonic and each component there are exact numbers c_kl with A = G·Σ c_kl T_k(ξ)T_l(η) on M_ij, |C_kl−c_kl| ≤ 0.9·δ for all k,l, and c_kl = 0 unless k ≤ D_t and l ≤ D_x, where the degrees D_t, D_x (`deg`) are smaller than the sizes of the array. A degree can be −1; then the amplitude is 0. Or a harmonic is not listed, or there is no record; then its amplitudes are 0 on M_ij. *Caller: `models/stage.py:67-77` reads what `cell_polynomial_unit` stored (`bounds/cell_polynomials.py:403`); the sections of `mode_on_box`, `cell_entry` and `cell_polynomial_unit` on the page `bounds/cell_polynomials.md` conclude this.*
  *One exception stands there:* in a cell at the origin a degree D_t = −2 can occur, with ε < 0 and all C_kl = 0. The test ε ≥ 0 (:138) refuses such a record: the stage stops there, and nothing false is returned.
- ε ≤ 2⁹⁰⁰. *Not tested.* Without it, 5 fails: for ε near the largest double the right side of the test :161-163 is infinite and the test says nothing about δ.
- The shapes are h×24×N_T×N_X, h×24×4 and h×24, and C, ε (`e`) are finite with ε ≥ 0. *Test :132-144.* N_T·N_X ≤ 2500. *Test `bounds/cell_polynomials.py:268`.* The shapes of δ (`de`) and of the degrees are not tested here. *Caller: `bounds/cell_polynomials.py:368-387`.*
- p_t, p_s, p_d and 2p_q are integers, p_d ≥ 0, p_q ≥ 0. *Test :139-144; "not a number" fails.* All are finite. *Test :147 (infinity passes the tests before, but not this one).* |p_t|+|p_s|+p_d+2p_q ≤ 147. *Test :150.* p_t ≥ 0 if i = 0. *Test :145.*
- C_kl = 0 beyond the degrees, and (D_t+1)(D_x+1)·δ ≤ ε(1+10⁻¹²). *Test :161-163; "not a number" fails.*
- δ is finite, ≥ 0 and ≥ 10⁻¹⁴·|C_kl|. Neither the sign nor the size of δ is tested here. *Caller: conclusion 3 of `mode_on_box` and conclusion 1 of `require_ranges` on the page `bounds/cell_polynomials.md`. The reason: δ is made at least 0.99·10⁻¹³ times the largest node value (`bounds/cell_polynomials.py:341`), and a Chebyshev coefficient computed from the node values is at most 2.01 times the largest one.*
- The harmonics of a record are different, with numbers 0 ≤ `idx` < H. *Caller: `bounds/cell_polynomials.py:294-306` and `bounds/cell_polynomials.py:386`.*
- The library's modulus of a complex number z with 10⁻²⁰⁰ ≤ |z| ≤ 2⁴⁰³ has relative error ≤ 8u, and it is never "not a number" for finite z. For smaller |z| nothing else is needed. *Specification: L1 gives 5u+4u²; source of PyTorch 2.9.1 with the CUDA table for `hypot`.*

**Concludes.** Outputs: the returned record; `prepared`[(i,j)] is set to it; `bytes` is changed; old records may be dropped from `prepared`, and rows from `rows`, to save memory. A dropped record is made again when asked for. The result is None exactly if there is no record or an empty one; then all amplitudes are 0 on M_ij. (In a finished run every mesh cell has a record: `checks/data_conditions.py:810`.) Otherwise it has:
1. `idx`, `ex`, `h`, `NT`, `NX`: the numbers of the harmonics, the exponents (p_t, p_s, p_d, p_q), and the sizes, all exact.
2. `Cr`: the numbers C_kl exactly, as a real matrix. Row k·N_X+l; columns ordered by harmonic, component, real and imaginary part.
3. `al` ("allowance") α_hc ≥ 10⁻¹⁰⁰ and α_hc ≥ ε_hc + Σ_kl |C_kl|·γ_kl, with γ_kl = 10⁻¹² + 10⁻¹⁴(ρ_t+2)k² + 10⁻¹⁴(ρ_x+2)l². That this is enough for the rounding in `amplitudes` is shown there, not here.
4. `A`: numbers A_kl ≥ |c_kl|, in the same order of rows, columns by harmonic and component. `e` is 0, because the error of the coefficients is already in `A`. `majorants` uses exactly this (:479-488).
5. Σ_kl |C_kl−c_kl| ≤ ε̂_hc, where ε̂ is ε, raised to 10⁻²⁰⁰ if 0 < ε < 10⁻²⁰⁰ (:151). For such a tiny ε the sum can exceed ε itself.

**Computes.**
- a_kl = RN(m·(1+10u)) with m = the larger of |C_kl|′ and 10⁻²⁰⁰, and a_kl = 0 if C_kl = 0. A_kl = RN(a_kl+δ) for k ≤ D_t, l ≤ D_x; outside, A_kl = a_kl = 0. A positive δ is first raised to at least 10⁻²²⁰, a positive ε to at least 10⁻²⁰⁰.
- ρ_t, ρ_x from the stored knots and half widths. In the case t_(i+1) ≤ 1/2 the knot t_(i+1) is used, otherwise 1−t_i.
- α = RN(larger of (ε + Σ a_kl γ_kl) and 10⁻¹⁰⁰, times (1+9008u)).

**Why.** With a modulus error ≤ 8u, a_kl ≥ |C_kl|(1−8u)(1+10u)(1−u) ≥ |C_kl|; below 10⁻²⁰⁰ the lower limit does it. For 4: A_kl ≥ (1−u)(|C_kl|+δ) ≥ |C_kl|+0.9δ, because u|C_kl| ≤ 0.02δ; outside the degrees c_kl = 0. For 3: each term has at most 20 roundings and the sum at most 2500, together a loss below 2600u; the last factor gives 9008u. No product is below 10⁻²³⁵. For 5: at most (D_t+1)(D_x+1) terms are not 0, each ≤ 0.9δ. ∎

**Used by.** `cell` (:122), which is called at :211, :473, :475, :478, :643, :691, :692.

**Open.** Nothing.

## `local_coordinates` (lines 199-206)

**Assumes.**
- (i,j) is a mesh cell, and the fields of the object are as in `__init__`. *Test :110, reached through :211 before the call at :217.*
- r′ and x′ are finite doubles with 2⁻¹⁰⁰⁰ ≤ r′ ≤ 2¹⁰⁰⁰ and |x′| ≤ 2. *Caller: `amplitudes` (:217), from its own assumptions.* Without a bound for x′ the quotient :205 can overflow.
- r, x are real numbers with |r′−r| ≤ 24u·r and |x′−x| ≤ 46u·|x|. *Caller: the same.*
- A quotient of an array and a number of Python, or of a number and an array, takes at most two roundings. *Specification: `Common/Assumptions.md`, sections 5 and 8, L5; source of PyTorch 2.9.1.*

**Concludes.** Two outputs, arrays ξ′, η′ of finite doubles. If |ξ′|, |η′| ≤ 1+10⁻⁷ (the caller tests it afterwards, :218), then with t = r/(r+L₀)
|ξ′ − ξ(t)| ≤ 32u·ρ_t and |η′ − η(x)| ≤ 51u·ρ_x.

**Computes.** If t_(i+1) ≤ 1/2: ξ′ = (t′−t_i)/h_t − 1 with t′ = r′/(r′+L₀). Otherwise ξ′ = 1 − (s′−s_(i+1))/h_t with s′ = L₀/(r′+L₀). Both are the same number ξ(t) without rounding. The second avoids the loss of digits near t = 1; there s_(i+1) = 1−t_(i+1) is exact. η′ = (x′−x_j)/h_x − 1.

**Why.** A relative change e of r changes t and s by at most e. So t′ has relative error ≤ 26.1u and s′ ≤ 27.1u. The difference, the half width and the quotient (≤ 2.01) add ≤ 8.1u, the last difference ≤ 1.01u. So the error of ξ′ is ≤ 27.1u·ρ_t + 9.1u, and 9.1u ≤ 4.6u·ρ_t because ρ_t ≥ 2. In the same way for η′: 46.1u·ρ_x + 9.1u ≤ 51u·ρ_x. ∎

**Used by.** `amplitudes` (:217), the only place.

**Open.** Nothing.

## `amplitudes` (lines 209-242)

**Assumes.** The point is given by three arrays of doubles r′, x′, Q′ of the same length ≥ 1. They stand for three real numbers r, x, Q.
- |r′−r| ≤ 24u·r, |x′−x| ≤ 46u·|x|, and 2⁻¹⁰⁰⁰ ≤ r′ ≤ 2¹⁰⁰⁰. *Caller `enclose` (:695): the first two by items 4 and 5 of its "Why", for the point that it uses; the third by item 8, for all pieces that it needs.* `param_map` alone does not give the third: for pieces of kind 0 and 1 it does not exclude r′ = 0. Then x′ is "not a number" or infinite, and test :218 stops the run (if the maximum hands this on, L6).
- |x′| ≤ 2, and Q′ is finite and ≤ 2. *Caller `enclose` (:695): x′ and Q′ are a cosine, a sine or a quotient by r′ of a coordinate, all about 1 or less in size.*
- The mesh cell has at most 100 Chebyshev nodes in t and x together. *Test `bounds/cell_polynomials.py:268`.* The exponents satisfy |p_t|+|p_s|+p_d+2p_q ≤ 147, and 2p_q is a whole number, odd or even. *Test :147-150 in `_prepare`.*
- For amplitudes with p_q > 0: Q > 0 and Q′ ≥ 10⁻³⁰⁰, so that the replacement of :228 changes nothing. For p_q = ½ the statement is false without it: with a smaller Q′ both tests of :232-233 can pass while X′ is wrong by a large factor (for example L₀ = 10, r′ = 10e⁶⁰⁰, p_s = −1, the other exponents 0, Q = Q′ = 10⁻³¹⁰: X′ is 10¹⁰ times A). That a positive Q′ of the caller is not smaller is shown under "Why", item 7. If p_q = 0, Q does not enter. *Caller `enclose`: it uses the conclusion only at nodes with Q′ > 0. Item 6 of its "Why" shows that the other nodes do no harm.*
- With λ_hc = 2p_q·|log(Q′/Q)| (0 if p_q = 0) one of two cases: (a) λ_hc ≤ 46u·2p_q, or (b) λ_hc ≤ 1.64·10⁻¹¹. *Caller `enclose`, items 4 and 5 of its "Why": case (a) for pieces of kind 0 and 1 and for the point with the held angle. Case (b) allows a point whose angle differs a little from the held one; see "Not concluded".*
- The other call, `_sampled_deviation` (:345), needs none of this: its results only set the tolerances of the cutting (:601).
- The conclusions of `_prepare` for the cell (i,j). *Caller: `cell`, :211.*
- |ξ′|, |η′| < 1+10⁻⁷. *Test :218. The numbers are finite, so the test means what it says.*
- For each entry with computed exponent E′ ≥ −230: Σ|p·log| ≤ 2000. For each entry E′ ≤ 230. *Test :232-233. All logarithms are finite, since t′, s′, d′ > 0 and Q′ is raised to 10⁻³⁰⁰, so there is no "not a number".*
- *The mesh cell is not too thin:* ρ_t ≤ 2.01·10⁶ and ρ_x ≤ 7.2·10⁷. *Data check: the test κ < 10⁻⁶ at `bounds/second_model_suprema.py:414-415`. It is made in the stage `bounds_second_model` (`bounds/stage.py:54-72`) for the same mesh and the same records. The other stage cuts each mesh cell at least at its middle (`bounds/second_model_suprema.py:728-737`), and κ < 10⁻⁶ gives half widths ≥ 1.25·10⁻⁷ in t and ≥ 2.5·10⁻⁷ in the angle. So ĥ_t ≥ 2.5·10⁻⁷ and ρ_t ≤ 0.5/ĥ_t+2. In x the last inner knot is ≤ 1−4·10⁻⁴ (`defect/ranges.py:60`), which gives ĥ_x ≥ 1.41·10⁻⁸.*
- |C_kl| ≤ 2⁴⁰³. *Data check `bounds/cell_polynomials.py:487-488`: the node values are ≤ 2⁴⁰⁰.* So nothing overflows in X.
- Each number of the three matrix products (:223 for each part, :229, :231), with at most 2500, 4 and 4 products, keeps `Common.Checked` (see "State" above). No order of their sums is assumed. *Specification: `Common/Assumptions.md`, section 5, row "Matrix products": for the certified run checked for every number of these products (`checks/cublas/`: script, proof by hand, result: passed); for another run assumed, supported by trials (P4).*
- On the card, the modulus of a complex number has relative error ≤ 1/100, and the product of a complex and a real number ≤ 4u. *Specification: L1; source of PyTorch 2.9.1.* There exp has relative error ≤ 100u and log ≤ 6u. *Specification: N11 with the table of CUDA in `Common/Assumptions.md`, section 3, which gives 1 ulp for both; that PyTorch uses these functions: its source 2.9.1.*

**Concludes.** The result is None if and only if `_prepare` gives None; then all amplitudes are 0 on the cell. Otherwise there are three outputs, and `cell` may change its memory:
1. the numbers `idx` of the harmonics of the cell;
2. X′, complex, for each point, harmonic, component; X′ is finite;
3. b, real, of the same shape, b ≥ 10⁻¹⁴⁰ (it may be +∞).

They satisfy, with the exact A(r,x,Q) of the notation:
- in case (a): |X′ − A(r,x,Q)| ≤ 1.02·b;
- in case (b): |X′ − A(r,x,Q)| ≤ 2·b.

`enclose` adds 2·b (:709, :716), so both cases are enough for it. The factor e^(iwφ) is not in X′; the caller multiplies by it (:707).

*Not concluded.* b does not cover the error against A at the exact Chebyshev node if Q is near 0, that is near the axis. There the rounding of the angle alone can change Q by a large relative amount. Example, computed again with own arithmetic: angle interval from 0x1.921fadc553f60p+0 to 0x1.921fb54442edap+0, first of 140 nodes. The node has the distance 1.4·10⁻¹¹ from π/2. Q′ is right to 0.2u for the computed angle, but differs from Q at the exact node by the relative amount 7.2·10⁻⁶. For an amplitude with 2p_q = 1 the error is then about 6·10⁵ times b. So `enclose` uses the statement for the point with the held angle, where Q′ is right to a few u. It pays the rest, the change of the amplitude between the two angles, over the whole arc next to the axis (item 5 of its "Why"), not from b.

**Computes.** The exact object is A(r,x,Q). Steps:
- X₀ = Σ_kl RN(T′_k(ξ′)·T′_l(η′))·C_kl, real and imaginary part separately, as one matrix product;
- E′ = p_t·log t′ + p_s·log s′ − p_d·log d′ + p_q·(2 log Q′), a matrix product with four terms;
- g = exp(larger of E′ and −230), X′ = X₀·g;
- σ = larger of RN(g·α) and 10⁻¹⁴⁰, μ = larger of |X′| and 10⁻¹⁴⁰;
- b = σ(1+10⁻¹¹) + 10⁻¹¹·μ, and in addition 2(μ+σ) if E′ < −230.

**Why.** Conclusion 1 and "None" are those of `_prepare`. For 2 and 3:
1. *Place.* By `local_coordinates` and the bounds of ρ_t, ρ_x: |ξ′−ξ| ≤ 32u·2.01·10⁶ < 7.2·10⁻⁹ and |η′−η| ≤ 51u·7.2·10⁷ < 4.1·10⁻⁷. With test :218 all four numbers are ≤ 1+y in size, y = 5.1·10⁻⁷. There |T_k| ≤ cosh(k√(2y)) ≤ 1.0051 for k ≤ 99, because T_k(cosh a) = cosh(ka) and cosh a = 1+y gives a ≤ √(2y). And |T_k′| = k|U_(k−1)| ≤ 1.0051k², because U_(k−1) is a sum of k polynomials T_j with j < k.
2. *Sum.* With `chebyshev_values`, |T′_k(ξ′)−T_k(ξ)| ≤ 1.6uk²+1.0051k²·32uρ_t ≤ (32.2ρ_t+1.6)uk², and |T′_l(η′)−T_l(η)| ≤ (51.3ρ_x+1.6)ul². One product and the matrix product with at most 2500 terms add 2502u, relative to |C_kl|·|T_kT_l|; for real and imaginary part together this holds by Minkowski's inequality. So |X₀ − Σ C_kl T_kT_l| ≤ 1.0103u·Σ|C_kl|·[2503+(32.2ρ_t+1.7)k²+(51.3ρ_x+1.7)l²]. By conclusion 5 of `_prepare` the exact coefficients change the sum by at most 1.0103ε. Now 10⁻¹² = 9007.1u and 10⁻¹⁴ = 90.07u, and 2503 ≤ 0.28·9007, 32.2ρ_t+1.7 ≤ 0.36·90(ρ_t+2), 51.3ρ_x+1.7 ≤ 0.57·90(ρ_x+2). So the bracket is ≤ 0.57·γ_kl/u, and by conclusion 3 of `_prepare` |X₀−P| ≤ 1.0103·α.
3. *Exponent.* t′ and s′ have relative errors ≤ 26.1u and 27.1u (as in `local_coordinates`). So (L₀t′)² errs by ≤ 55.3u, (r_c s′)² by ≤ 57.3u, d′ by ≤ 62u. The place changes the exponent by at most 62u(|p_t|+|p_s|+p_d)+λ ≤ 9114u+λ. A logarithm errs by 6u, the matrix product with four terms by 4.1u: together ≤ 10.1u·Σ|p·log|. If p_q = 0, the last term is 0 times a finite number.
4. *Case E′ ≥ −230.* By test :232 Σ|p·log| ≤ 2001. So g = G(1+e) with |e| ≤ (9114+20211+100)u+λ ≤ 3.3·10⁻¹²+λ. The product X₀g errs by 4u. So |X′−A| ≤ |X₀−P|g + |P||g−G| + 4u|X₀|g ≤ 1.0105σ + (3.31·10⁻¹²+λ)·1.0001|X′|. On the other side b ≥ (σ+10⁻¹¹μ)(1−3u) and μ ≥ 0.99|X′|. In case (a) λ ≤ 147·46u < 7.6·10⁻¹³, and the second term is ≤ 0.42·10⁻¹¹μ. So the error is ≤ 1.02·b. In case (b) λ ≤ 1.64·10⁻¹¹, and the second term is ≤ 1.972·10⁻¹¹|X′| ≤ 1.992·10⁻¹¹μ. So the error is ≤ 2b.
5. *Case E′ < −230.* Here Σ|p·log| is not tested. But |log t′|, |log s′| ≤ 700 because 2⁻¹⁰⁰⁰ ≤ r′ ≤ 2¹⁰⁰⁰; d′ lies between 49 and 4.1·10⁴ because t+s = 1 and 10 ≤ L₀, r_c ≤ 200; and |2 log Q′| ≤ 1382. So Σ|p·log| ≤ 147·700, and E′ errs by at most 10.1u·102900+9114u+λ < 10⁻⁹. Hence G ≤ e^(−230+10⁻⁹) ≤ 1.0001g. The error is ≤ |X′|+G|P| ≤ 2.0002|X′|+1.0106σ, and b ≥ (3σ+2μ)(1−4u) with μ ≥ 0.99|X′|. So it is ≤ 1.02·b in both cases.
6. *Very small and very large numbers.* The losses in X₀ are below 2500·2⁴⁰³·2⁻¹⁰⁷⁴ < 10⁻¹⁹⁰, paid by α ≥ 10⁻¹⁰⁰ (the 1.0103 in 2 has room for it, since 1.0051² < 1.01023). g ≥ 1.2·10⁻¹⁰⁰, so gα is a normal double. A loss in X₀g is paid by σ ≥ 10⁻¹⁴⁰. So it does no harm that the range monitor is off at :215-233 and :236-238. The three matrix products are finite: their factors are finite and each of their products is below 2⁵⁰⁰ in modulus, so neither reason that `Checked` allows for a number that is not finite can occur. |X₀| ≤ 2500·1.02·2⁴⁰³ and g ≤ 1.01e²³⁰, so X′ is finite. b is formed by sums and products of finite positive numbers; it can become +∞, but not "not a number". For b = +∞ the claims are trivial.
7. *A positive Q′ of `enclose` is not below 10⁻³⁰⁰.* `enclose` makes Q′ only at :673-675, from `param_map` (`holds/covers.py:230-270`). The node of the outer variable is v′ = RN(RN(s′h′)+m′) with h′ = RN(b−a)/2 and m′ = RN(a+b)/2, where a, b are the ends of the row and s′ is the zero from NumPy; the node y′ of the inner variable is made in the same way from u₀, u₁. These operations are done on the card. Sums, differences, products, quotients and roots are rounded once (`Common/Assumptions.md`, section 1).
- *Kind 2:* Q′ is the cosine of the card at v′. The ends lie in [−10⁻¹², π/2+10⁻¹²] (`_origin_pieces` keeps the marks between its two ends; later halvings stay between them) and |s′| ≤ 9/8, so |v′| ≤ 4. No double there is nearer to π/2 than 6·10⁻¹⁷. So |cos v′| ≥ 3·10⁻¹⁷: for |v′| ≤ π it is the sine of the distance of |v′| from π/2, hence at least 2/π times that distance, and for π ≤ |v′| ≤ 4 it is above 0.65. The card errs by at most 5.1u, relative (N11). So Q′ ≤ 0 or Q′ ≥ 10⁻¹⁷.
- *Kinds 0 and 1:* Q′ = RN(ρ′/r′). Say that a number has the floor 2⁻ᵏ if it is 0 or at least 2⁻ᵏ in size. Rounding keeps a floor (k ≤ 1074). Two doubles with the floor 2⁻ᵏ are multiples of 2⁻⁽ᵏ⁺⁵²⁾, so their rounded sum and difference have the floor 2⁻⁽ᵏ⁺⁵²⁾. A product of numbers with the floors 2⁻ᵏ and 2⁻ˡ has the floor 2⁻⁽ᵏ⁺ˡ⁾, the root of a number with the floor 2⁻²ᵏ has the floor 2⁻ᵏ, and the quotient of a number with the floor 2⁻ᵏ by a number of size at most 2ˡ has the floor 2⁻⁽ᵏ⁺ˡ⁾. Here 0 ≤ a ≤ b. Then v′ has a floor whatever the double s′ is: for |s′| ≥ 1/2 by these rules, and otherwise v′ ≥ m′/2, because h′ ≤ m′. With the floors 2⁻³⁰⁰ for a, b, 2⁻¹³ for u₀, u₁ and 2⁻²⁰⁰ for the numbers of the curves: v′ has 2⁻⁴⁰⁶ and y′ has 2⁻¹¹⁹; the curves lo, hi (a constant, a line cv′ or a circle √(c²−v′²)) have 2⁻⁶³²; ρ′, which is v′ (kind 1) or lo+(hi−lo)y′ (kind 0), has 2⁻⁸⁵⁵. With r′ ≤ 2¹⁰⁰ this gives Q′ ≤ 0 or Q′ ≥ 2⁻⁹⁵⁵ > 10⁻³⁰⁰.
- *The floors and bounds used for kinds 0 and 1.* A row has 0 ≤ a ≤ b, u₀ = 0, u₁ = 1, and curves of kind 0, 1 or 2 (`pieces`, conclusion (b), page `holds/covers.md`); a halving puts the middle between the two ends. Each variable is halved at most 13 times (`MAX_SPLITS` = 14), so u₀, u₁ are multiples of 2⁻¹³. The box sides and the knots that are used are 0 or in [10⁻¹²,10¹²] (test `holds/covers.py:78`). The numbers of the curves are box sides, knots times 1±10⁻¹³, and slopes made from the knots; a positive one is above 10⁻²⁵. The ends of a row are made from such numbers by a few products, quotients, roots, sums and differences, and then by the halvings; a positive one is above 10⁻⁶⁰, far above 2⁻³⁰⁰. *Size:* the slopes are at most 2·10¹², and 0 ≤ a ≤ b are at most a box side. So |v′| ≤ 10¹³, |y′| ≤ 2, every curve that is defined and hence ρ′, z′ are at most 10²⁷ in size, and r′ ≤ 2¹⁰⁰. (On the needed pieces r′ ≤ 10¹⁵, `enclose`, item 8 under "Why"; here all pieces are meant.) ∎

As evidence only: the statement in case (a) was tried with separate code on five cells made by hand, 12 points each, with 50 digits for the exact side; two of them had ρ_t = 2·10⁶. The largest error was 0.017·b for E′ ≥ −230, and 0.5·b for E′ < −230.

**Used by.** `enclose` (:695). `_sampled_deviation` (:345), only for proposals.

**Open.** Nothing.

*Not a hole here: Q′ ≤ 0 at a node.* The last piece of a cell at the origin ends at the angle π/2 + 10⁻¹³ (`holds/covers.py:57`), slightly beyond the axis. If a node lies there, Q′ = cos v′ ≤ 0 is replaced by 10⁻³⁰⁰ (:228). For p_q > 0 then X′ is almost 0 and b does not cover the error. No test excludes such a node. It needs 0 < 1 − z₂/R < 1.8·10⁻⁹, where R is the held first radius of the mesh times 1+10⁻¹³, and then three or more halvings of a piece that is already narrow. Not known whether the certified run has such a node. The assumption Q′ ≥ 10⁻³⁰⁰ leaves it out. `enclose`, item 6 under "Why", proves that its value does no harm.

- **[Lean]** `amplitudes.contract` has the conclusions 2 and 3 under the assumptions above, but with Q and λ_hc asked only per amplitude, and with the conclusions of `_prepare` as hypotheses; `amplitudes.al_of_prepare` gives the one for α and the coefficients. The numbers `idx` and the result None are not in the Lean definition.
- **[Lean]** `amplitudes.contract_node` (`Audit/models/CellModelsPositive.lean`) is `amplitudes.contract` with the assumption Q′ ≥ 10⁻³⁰⁰ replaced by two: Q′ > 0, and Q′ is made in one of the three ways of `positive.NodeQ`. `positive.enclose_Q` shows that such a Q′ is at least 10⁻³⁰⁰. `NodeQ` is a description, written by hand, of how one node of `param_map` and :673-675 make Q′; no theorem connects it with a definition of `param_map` or with the rows of `pieces`. It assumes: rounded arithmetic of the card; for kind 2, ends of size at most 8/5, a zero of size at most 9/8 and a cosine with relative error at most 1/2; for kinds 0 and 1, 0 ≤ a ≤ b with the floor 2⁻³⁰⁰, 0 ≤ u₀ ≤ u₁ with the floor 2⁻¹³, numbers of the curves with the floor 2⁻²⁰⁰, and r′ ≤ 2¹⁰⁰. Item 7 under "Why" shows by hand that the program meets these.

## `orthonormal_legendre` (lines 259-267)

**Assumes.**
- `box` = (ρ₁,ρ₂,z₁,z₂) are finite doubles with ρ₁ < ρ₂ and z₁ < z₂. *Data check in exact fractions: `models/exact_checks.py:236-239`; sizes and sides in [10⁻¹², 10¹²]: `models/exact_checks.py:240-243`.*
- 0 ≤ d ≤ 100. *Test :303 for the size d+1 of the model, before all calls (`cell_deviation`, :751).*
- The given numbers ζ′ are finite doubles. *Caller: `_model_values` (:568), with ρ′, z′ from `param_map` (:673).* How far they may lie outside the box is part of the conclusion. The other call (:353) only makes proposals.
- The number test inside `legendre_values` (`holds/fields.py:94`) has counted no event; the contract of that function assumes it. *Range monitor: started at `models/stage.py:119`; the test counts although the monitor is off at :682-687 (`arith/range_monitor_torch.py:495-498`); 0 events are demanded at `models/stage.py:201` and `final.py:241-243`.*
- The power (hi−lo)^(1/2) of Python has relative error ≤ 8u. *Specification: the power of the C library, 1 ulp, `Common/Assumptions.md`, section 5.* NumPy's root is rounded once. *Specification: the same section.*

**Concludes.** Two outputs, one array for ρ and one for z. Let [lo,hi] be the side of the box and y(ζ) = 2(ζ−lo)/(hi−lo) − 1. Let ζ be a real number for which ζ′ stands. *If* |y(ζ′)| and |y(ζ)| are ≤ 1+2·10⁻⁵, then the entry for ζ′ and the degree a, 0 ≤ a ≤ d, is a finite double N′_a with
|N′_a − N_a(ζ)| ≤ √((2a+1)/(hi−lo)) · (16u + 17u·a² + 1.21·a²·2|ζ′−ζ|/(hi−lo)).
Here N_a(ζ) = √((2a+1)/(hi−lo))·P_a(y(ζ)), with the Legendre polynomial P_a. The N_a are orthonormal on [lo,hi]; it is the basis of the cell models (the same as in `cells/suprema.py`).
For a point farther outside nothing is claimed. Such points occur: a piece may stick out of the box (`holds/covers.md`, `pieces`, "Not concluded"). `_model_values` claims its bound only for |y(ζ′)| ≤ 1+10⁻⁵, so it uses no more than this. That the nodes farther outside do no harm is shown in `enclose`, items 7 and 8 under "Why".

**Computes.** y′ = RN(RN(RN(ζ′−lo)·RN(2/RN(hi−lo))) − 1). P′_a by `legendre_values` (`holds/fields.py:87-98`): k·P_k = (2k−1)·y·P_(k−1) − (k−1)·P_(k−2). Then the product with RN(√(2a+1)) and the quotient by the power.

**Why.** |y′−y(ζ′)| ≤ 9.1u. *Contract of `legendre_values` (page `holds/fields.md`):* |P′_a−P_a(y′)| ≤ 4.1·1.21·u·a(a−1) ≤ 5u·a². The count uses 5.9u·a². On |y| ≤ 1+2·10⁻⁵ we have |P_a| ≤ 1.21 and |P_a′| ≤ 1.21·a². So the shift from y(ζ) to y′ costs ≤ 1.21a²(9.1u + 2|ζ′−ζ|/(hi−lo)). The root, its product, the power (8u, and u/2 from hi−lo) and the quotient (two roundings) give ≤ 12.7u·1.21 ≤ 16u. ∎

**Used by.** `_model_values` (:568). `_sampled_deviation` (:353), only for proposals.

**Open.** Nothing. (Even an error of 1000u in Python's power would do, since `_model_rounding` allows 9007u in all.)

## `quantities` (lines 276-279)

It is described with its part `symmetric_part` (270-273).

**Assumes.**
- The last axis of v has the 24 components in this order: velocity (3), vorticity (3), gradient of the velocity (3×3, row after row), gradient of the vorticity (3×3, row after row). In a matrix the row is the component and the column the direction, in the frame e_ρ, e_φ, e_z. *Caller: v is X′ of `amplitudes` (:697), whose components have the order of the stored records. That order is made in `amplitude_expressions`, `bounds/cell_polynomials.py:58-60`, and kept at `bounds/cell_polynomials.py:189-192` and `bounds/cell_polynomials.py:353-356`. It was compared with the table `PARTS` (:41) in this file; they agree.*
- v is finite. *Caller: conclusion 2 of `amplitudes`.*

**Concludes.** Four outputs:
- W, O, G: the components 0-2, 3-5 and 15-23 of v, unchanged;
- S′: for each pair (a,b) the number RN(D_ab+D_ba)/2, with D the components 6-14. S′ is exactly symmetric.

What the caller needs: let all nine entries of S′ be finite, let v° be exact numbers with |v_c−v°_c| ≤ b_c for each component, and S° the symmetric part of the exact gradient D°. Then |S′−S°| ≤ (Σ_(c=6..14) b_c²)^(1/2) + u·|S′| + 10⁻³²⁰, in the Euclidean norm of the nine numbers. So `enclose` may use the bounds of D for S (:699).
The theorem assumes that S′ is finite; of an S′ that is not finite this bound claims nothing. At `enclose` it is finite: by step 6 of `amplitudes`, |v_c| ≤ 2500·1.02·2⁴⁰³·1.01·e²³⁰ < 2⁷⁵⁰, so no sum overflows (by hand, not in Lean).
The model stores S and G also in the order (component, direction), row after row (:322). If the two orders differed, the computed distance would be large, and the test at `models/stage.py:243-246` would refuse it. A later stage compares G with the gradient of O in both orders (`count/models_check.py:206-207`, `count/models_check.py:292-295`).

**Computes.** Sum with the transposed matrix, one rounding for each real and imaginary part; then half of it, which is exact except below 2⁻¹⁰²².

**Why.** Taking the symmetric part does not enlarge the Euclidean norm of a matrix. The rounding of the sum is ≤ u times the computed sum, entry by entry. a+b = b+a also after rounding, so S′ is symmetric. ∎

**Used by.** `enclose` (:697). `_sampled_deviation` (:356, :357), only for proposals.

**Open.** Nothing.

## `radial_phase` (lines 282-284)

**Assumes.**
- |r′−r| ≤ 24u·r for a real r ≥ 0, and r ≤ 10⁷. *Caller: `enclose` (:687), from `param_map`. For the size: the box ends before the last inner radial knot (test `holds/covers.py:84`), and that knot has 1−t ≥ 10⁻⁵ (data check `defect/ranges.py:57`), so r ≤ L₀·10⁵.* The other call (:355) only makes proposals.
- 0 < β_c ≤ 40, 10 ≤ r_c ≤ 200, L₀ ≤ 100, and they are the numbers of the field Wˢ. *`StatePolynomials.__init__`.*
- A square on the card has relative error ≤ 4u. *Specification: L5, one rounded product; source of PyTorch 2.9.1.* log(1+·) has relative error ≤ 4u. *Specification: N11 with the table of CUDA for `log1p`, `Common/Assumptions.md`, section 3 (that PyTorch uses this function: its source 2.9.1).*

**Concludes.** One output, an array of finite doubles φ′ with |φ′ − φ(r)| ≤ (β_c/2)·(57u + 5.1u·log(1+r²/r_c²)) + 2⁻⁹⁹⁹, and ≤ 4000u < 4.5·10⁻¹³, where φ(r) = (β_c/2)·log(1+r²/r_c²).
So for |w| ≤ 200 the angle wφ is wrong by less than 9·10⁻¹¹. (|w| = |j₁−j₂| ≤ 200 by the data check `defect/ranges.py:80`; `enclose` names it.) The caller allows 10⁻¹⁰ of the size of the amplitude for it (:708), and later doubles this (:716).

**Computes.** RN(RN(β_c/2)·log1p′(RN(RN(r′/r_c)²))); β_c/2 is exact, apart from numbers below the normal range; the term 2⁻⁹⁹⁹ pays all such losses.

**Why.** The quotient has relative error ≤ 26.1u, its square y′ ≤ 56.3u. A relative change e of y changes log(1+y) by at most e·y/(1+y) ≤ e. The function adds 4u and the last product u, relative. With log(1+10¹²) ≤ 27.7 and β_c/2 ≤ 20 this gives 20·(57+141.3)u ≤ 4000u. A square that is too small to be a normal double changes φ′ by less than 10⁻³⁰⁰. ∎

**Used by.** `enclose` (:687). `_sampled_deviation` (:355), only for proposals.

**Open.** Nothing.

## `_frobenius_along` (lines 287-289)

**Assumes.**
- v is an array of real doubles, each ≥ 10⁻¹⁵⁰, or +∞ or "not a number", and the axis has at most 9 entries. *Caller: `majorants` (:497) with 3 or 9 components, each at least 10⁻¹⁴⁰ by the lower limit at :495.* The other two calls (:363, :365) only make proposals.
- PyTorch's square has relative error ≤ 4u. *Specification: L5, one rounded product; source of PyTorch 2.9.1.* An error of 10⁴u would be harmless here, because of the factor 1+10⁻¹⁰ = 1+9·10⁵u.

**Concludes.** One output, the array f′ without this axis. If f′ is finite, then all entries were finite, and |f′ − f| ≤ 8u·f for the exact Euclidean norm f. If an entry is +∞, or if a square is too large for a double, then f′ is +∞. If an entry is "not a number", so is f′. So f′ is never a finite number that is too small by more than 8u.

**Computes.** The rounded squares, their sum in some order, the rounded root.

**Why.** Squares of numbers ≥ 10⁻¹⁵⁰ are ≥ 10⁻³⁰⁰, so they are normal doubles. Squares and sum have relative error ≤ 12.1u, the root halves this and adds u. A sum of numbers ≥ 0 with +∞ is +∞. ∎

**Used by.** `majorants` (:497); the factor 1+10⁻¹⁰ at :515 pays the 8u. `_sampled_deviation` (:363, :365), only for proposals.

**Open.** Nothing.

## `models_as_tensors` (lines 296-323)

*Notation for this and the next eight sections.* It is that of the top of the page, and in addition:

- K = [ρ₁,ρ₂]×[z₁,z₂] is the box of one cell of the count. Its local coordinates are u_ρ = 2(ρ−ρ₁)/(ρ₂−ρ₁) − 1 and u_z = 2(z−z₁)/(z₂−z₁) − 1.
- A *label* h = (n,l) is one harmonic of the state `poly`. The state holds one of each pair ±(n,l), with weight c_h = 1 for (0,0) and 2 otherwise. H is the number of labels.
- A_h is the vector of the 24 exact amplitudes of the label h, each of the form P(ξ,η)·t^p_t s^p_s d^(−p_d) Q^(2p_q) on a mesh cell. The four *quantities* q formed from it are W (3 entries), O (3), S (9, the symmetric part of a 3×3 matrix) and G (9). They are written A_{h,q}.
- φ(r) = ½β_c log(1+r²/r_c²) is the phase, and w_h the whole number that goes with h.
- The *model* of the cell gives for some labels, the *kept* ones, a polynomial p_{h,q}(ρ,z) = Σ_ab p_ab N_a(ρ)N_b(z), 0 ≤ a,b ≤ d. Here N_a are the Legendre polynomials in u_ρ or u_z, made orthonormal on the sides of K. (The degree d of the model has nothing to do with the function d above.)
- The *deviation* is Δ_{h,q} = A_{h,q}·exp(i w_h φ) − p_{h,q} for a kept label and Δ_{h,q} = A_{h,q} for any other label. |·| is the Euclidean norm over the entries.
- E_κ is the ellipse with foci ±1 and sum of half axes κ, with its inside. The program uses κ ∈ {1.6, 2.2, 3.2, 5, 8, 14}, `holds/covers.py:274`.
- FLOOR is the number 10⁻¹⁴⁰ (:38).

**Assumes.**
- `model` gives for each of its labels four complex arrays W, O, S, G. *Data check `data/read.py:954`; a missing one stops the run.*
- The arrays W, O, S, G have 3, 3, 3×3, 3×3 entries before the two indices of the polynomial. *Data check `count/models_check.py:138-139` (the test is made by another stage, for the same files).* Here a wrong number of entries would stop with an error at :707, where the sizes do not fit.
- The state holds one of each pair of labels. *Test :97-99.*

**Concludes.** Two outputs.
1. For each q a complex array [kept labels, entries, d+1, d+1] on the card. It holds the coefficients p_ab of `model` without change.
2. `kept`, the numbers of the kept labels in the state, increasing and without repetition.

If the function returns:
- all arrays have one square size d+1 ≤ 101 (*test :303*);
- each label of the model, or its negative, is a label of the state (*test :304*). This alone does not say that nothing in the model is forgotten: see the next list;
- the model of (0,0) is real (*:313*), and the model of −h is the conjugate of the model of h (*:316*). A NaN in a tested number fails (for (0,0) only the imaginary parts are tested here); a missing −h stops with an error. So the real field of the model is Σ c_h Re(p_h e^{i…}) over the kept labels;
- S is symmetric (*:319*);
- at least one label is kept. With none, the list of arrays is empty and :323 stops with an error. So the branches "nothing kept" at :498, :646, :683 and :710 are never taken.

*What the function does not give.*
- *That the model has h whenever it has −h.* Example: the state holds (1,2), and the model has only (−1,−2). Then :304 passes, the label is not kept, and its polynomial is dropped without a word; the later bounds then speak of A_h alone, not of the distance to the model. The data check `count/models_check.py:119` excludes this: there the labels of the model must be exactly the pairs ±h of a list, with (0,0). It is made in another stage, for the same files.
- *Finite numbers.* NaN fails at :316 for h ≠ (0,0). For (0,0) a NaN in the real part of W, of O or of an entry of G off the diagonal can pass. An infinity can pass everywhere except on the diagonal of G. Then the majorants of this label are +∞ or NaN on every ellipse, and none is usable. The sampled size is then +∞ or NaN too, so the degree becomes NaN and `enclose` stops at :619, where NaN cannot be made a whole number; if the degree is +∞ it stops at :626. (For what this needs from `clamp` see `_truncation`, L6.) The data check `count/models_check.py:102` also refuses such a model.
- *Trace of G exactly 0.* The test at :319 is made with rounding: G₂₂ = −RN(G₀₀+G₁₁). The exact trace can be up to u|G₂₂|. The exact test is `count/models_check.py:142`. Nothing in this file needs the trace.

**Computes.** Comparisons, a change of shape and a copy. The only rounding is in the test of the trace.

**Why.** Read off the tests. For the trace: RN(RN(a+b)+c) = 0 holds only if c = −RN(a+b), because a sum of two doubles that is not 0 does not round to 0.

**Used by.** `cell_deviation` (:751).

**Open.** Nothing.

## `_primitive_bounds` (lines 372-444)

The only caller uses it through `primitive_bounds` (:447), the same function with the range monitor switched off.

**Assumes.**
- Each row of P is a piece as `pieces` makes it: numbers i, j of the mesh cell, the kind, the interval [a,b] of the outer variable, a lower and an upper curve, and the part [u₁,u₂] of [0,1] between them. *Caller `majorants` :458, with the pieces of `enclose` :608 or :621.*
- `param_map` describes the piece by (σ₁,σ₂) ∈ [−1,1]²: it returns ρ, z and r as functions of σ₁ and σ₂, for discs as well as for numbers. *Contract of `holds/covers.py:230-271`.*
- An operation of the class `Disc` returns a disc that encloses the exact results for all points of the discs that went in, or a radius that is not finite ("encloses" and "with reserve" as on the page `holds/covers.md`). The class covers its own rounding: each new radius grows by 4·10⁻¹⁵ times the size of the centre, and a factor 1+10⁻¹⁴ goes over the radius. *Contracts of `holds/covers.py:165-227`, with 0 events of `monitor.disc`: test `models/stage.py:201`.* (`disc` counts also while the monitor is off.)
- *What the class asks of real operands:* a summand is exact, or it is within 10u and the disc encloses with reserve; a factor is within 20u of the exact number. *This function supplies it.* All summands are exact: 1, L₀, the knots t_i and x_j, ρ₁, z₁, and 1−t_(i+1), which is exact where it is used (t_(i+1) > ½; otherwise `select` throws that disc away). The factors: L₀ exact; 1/L₀ within u; 1/r_c² within 3.1u (a power of the C library, 1 ulp, and a quotient); 2/(ρ₂−ρ₁) and 2/(z₂−z₁) within 2.1u; ±1/ĥ_t and ±1/ĥ_x within 3.1u (the half width u, the reciprocal on the card at most two roundings).
- The tables of `grids`: for `check` = 1 the discs cover the upper half of E_κ × [−1,1]; for `check` = 0 they cover the upper half of the boundary of E_κ × [−1,1]. For pieces that start at the origin and the variable σ₁, the second factor is not [−1,1] but the whole of E_2.2 (for `check` = 1) or its whole boundary (for `check` = 0). *Test with exact numbers `models/exact_checks.py:178-201`, called at `models/stage.py:254` when the results are joined.*
- 0 ≤ ρ₁ < ρ₂ and 0 ≤ z₁ < z₂, and the numbers of the geometry lie in [10⁻¹²,10¹²]. *Test `models/exact_checks.py:238`, `:242`.* The half widths of the mesh are > 0: *test :87-89.*
- `amax` hands on "not a number" (:440). *Specification: L6; source of PyTorch 2.9.1.* It is needed in one case only, see "Why", step 6: a piece of kind 2 with a held centre that is exactly 0. The inside is safe: :438 tests each number.
- Errors of the complex functions on the card (modulus, quotient, root, cosine, sine, angle). *Specification: L1; source of PyTorch 2.9.1.* The discs are built for errors of some tens of u; for the angle 4000u would do. The real arc sine at :429 may err by a relative 4000u; the factor 1+10⁻¹² pays it. *Specification: N11 with the table of `Common/Assumptions.md`, section 3, which gives 2 ulp; that PyTorch uses this function: its source 2.9.1.*

**Concludes.** One output, an array [2 variables, 6 ellipses, pieces, 11 numbers] of doubles. Fix the variable σ_a (a = 1 or 2), the ellipse κ and the piece. Then either all 11 numbers are +∞, or all 11 are finite and the following holds.

1. For each value of the other variable in [−1,1], the functions ξ, η, u_ρ, u_z, t, s, Q, 1/t, 1/s, 1/d and log(1+r²/r_c²) of σ_a are analytic in a neighbourhood of E_κ.
2. For σ_a ∈ E_κ and the other variable in [−1,1]:
   - numbers 1 to 4 are bounds ≥ 1 for the sum of half axes of the ellipse with foci ±1 through ξ, η, u_ρ, u_z. So |T_k(ξ)| ≤ (number 1)^k, and the same for Legendre polynomials;
   - numbers 5 to 7 are bounds of |t|, |s|, |Q|;
   - numbers 8 to 10 are bounds of 1/|t|, 1/|s|, 1/|d|;
   - number 11 is a bound of ½·|arg(1+r²/r_c²)|. So |exp(i w_h φ)| ≤ exp(|w_h||β_c|·number 11).
3. *Exception.* For a piece of kind 2 with u₁ = 0 (it starts at the origin), number 8 is 0 and means nothing, and 1/t is not analytic. The caller uses it only for negative powers of t. There are none in such a piece: it lies in the first mesh cell in t, and there p_t ≥ 0 (*test :145*).

**Computes.** With discs, in this order: ρ, z, r from `param_map`; q = 1/(r+L₀), s = L₀q, t = rq; x = z/r and Q = ρ/r (for pieces of kind 2 the sine and cosine of the angle); w = 1+r²/r_c², 1/w; 1/s = (r+L₀)/L₀; 1/t = 1+L₀/r; 1/d = (1/w)·(1/s)²/r_c²; ξ from t if the mesh cell ends at t ≤ ½, otherwise from s; η from x; u_ρ, u_z. Then for each disc a bound of the modulus or of the sum of half axes. The angle is ½(|arg m|+arcsin(δ/|m|))·(1+10⁻¹²) for a disc of centre m and radius δ that lies in the right half plane, and +∞ for any other (:425, :434).
First the discs of the covering (`check` = 1): if all numbers are finite, the functions are analytic. Then the discs of the boundary (`check` = 0): the largest values are returned.

**Why.**
1. *Induction.* Fix a pair of discs from the table. Every disc that is made from it encloses the exact value for all (σ₁,σ₂) in the product of the two discs, or its radius is not finite: `param_map` for ρ, z, r, cosine and sine; then the contracts of `Disc.inv`, `__mul__`, `__add__`, `__sub__` and `select`, step by step. What they ask of real operands stands under "Assumes". If a radius is finite, so are the radii of all operands. So if the 11 numbers of the pair are finite (each comes from `Disc.upper`, `Disc.ellipse`, or for number 11 from w), then all discs that enter are finite. Then no divisor is 0 and each root is taken of numbers with positive real part on the closed product, and Re w > 0 there. So all functions of conclusion 1 are analytic near it, with log w the principal logarithm.
2. *Analytic near E_κ.* The table for `check` = 1 covers the upper half of E_κ times the set Y of the other variable (Y = [−1,1], or the whole E_2.2). If all its numbers are finite, the functions are analytic near this set. All constants are real and all roots principal, so the functions at the conjugate point are the conjugate values. This gives the lower half. If one number is not finite, :441 returns +∞ for the whole row.
3. *Maximum on the boundary.* Fix the other variable in [−1,1]. For f analytic near E_κ the largest |f| over E_κ is taken on the boundary: numbers 5 to 10. Let 𝓔(x) be the sum of half axes of the ellipse with foci ±1 through x. log 𝓔 is continuous, 0 on [−1,1], positive and harmonic elsewhere, so it is subharmonic, and so is log 𝓔(f): numbers 1 to 4. arg w is the imaginary part of log w, so it is harmonic, and |arg w| is subharmonic: number 11. The table for `check` = 0 covers the upper half of the boundary; the conjugate values have the same size, the same 𝓔 and the same |arg|. By the contracts of `Disc.upper` and `Disc.ellipse` each number is at least the largest value on its disc, and :440 takes the largest.
4. *Number 11.* Let w have the disc with centre m and radius δ, δ < Re m by :425. For a point y of the disc |arg y| ≤ |arg m|+arcsin(δ/|m|). The held quotient, with its factor 1+90u, is ≥ δ/|m|; if it is cut at 1, then arcsin 1 = π/2 is still large enough, because δ/|m| < 1. The angle errs by 16u, the arc sine by 5u, sum and products by 4u; the factor 1+9007u pays this.
5. *Pieces that start at the origin.* There r = hi(v)·y with y = 0 in the piece, and x and Q are taken from sine and cosine, so 1/r enters number 8 only. It is set to 0; conclusion 3 speaks of it. For the variable σ₁ the table has σ₂ in E_2.2, and for `check` = 0 on its boundary curve. By 1 and 2 the functions are analytic in both variables near E_κ × E_2.2. For fixed σ₁ on the boundary of E_κ the maximum principle in σ₂ bounds the value at σ₂ ∈ [−1,1] by the values on the curve; then step 3 in σ₁. For the variable σ₂ nothing changes.
6. *"Not a number"* is not lost at :440, but for one case. The centres are finite. If the radius of r or of w is not finite, the comparison at :425 is false, and number 11 is +∞ for this disc. If 1/r fails for a piece where 1/t is used, number 8 is +∞; if 1/(r+L₀) fails, number 6 is; if 1/w fails, number 10 is. A "not a number" in another column (0·∞ in a product, for example in x = z/r) comes only together with one of these. So a maximum that skipped it would still give +∞ in one column, and :442 then fills the row. The case that is left: the held centre of a disc is exactly 0 before 1/r or 1/(r+L₀). For pieces of kind 0 and 1 a finite radius of r excludes it, since the root has a positive real part. For pieces of kind 2 no line excludes it, and there L6 is used. ∎

**Used by.** `majorants` (:458), through :447.

**Open.** Nothing.

- **[Lean]** `_primitive_bounds.contract` (`Audit/models/CellModelsPrim.lean`) has the three conclusions above, and `_primitive_bounds.exists_result` shows that a result exists. It assumes more than the list above names: the facts of the mesh cell from `StatePolynomials.__init__`, 10 ≤ r_c ≤ 200 (data check `defect/ranges.py:75`), the ellipse sizes in (1, 15], the tables of `grids` with their covering property, no event of the monitor `disc`, and `param_map.Sizes` of every piece. No theorem supplies `param_map.Sizes`. No run without an event is shown to exist.

## `majorants` (lines 455-516)

**Assumes.**
- P holds pieces of the cover of K. *Caller :614.*
- `models` and `kept` are the outputs of `models_as_tensors`. *Caller `cell_deviation` :756.*
- The conclusion of `_primitive_bounds`. *Contract above.*
- The prepared mesh cell of `StatePolynomials._prepare` (:124-196) holds: the numbers of the labels, the exponents p_t, p_s, p_d, p_q and numbers A_kl ≥ |c_kl| for the exact coefficients c_kl of P. *Contract of `_prepare`, conclusions 1 and 4.* A label that is not stored in a mesh cell, or a mesh cell that is not stored, means that the amplitude is 0 there. *Contract of the maker of the rows, `bounds/cell_polynomials.py`.*
- p_d, p_q ≥ 0 and |p_t|+|p_s|+p_d+2p_q ≤ 147. *Tests :139, :150.* At most 100 nodes in t and x together, so N_T+N_X ≤ 100 for the sizes of the stored array: *test `bounds/cell_polynomials.py:268`.*
- d ≤ 100. *Test :500, also :303.*
- Each number of the matrix products of cuBLAS at :488 and :514 keeps (B) without loss, in Lean `Common.CheckPassed false`. The Lean theorems assume of it only `Common.CheckedSigned`, which follows from this (`CheckPassed.signed`; see "State" above). *Specification: `Common/Assumptions.md`, section 5, row "Matrix products": for the certified run checked for every number of these products (`checks/cublas/`: script, proof by hand, result: passed); for another run assumed, supported by trials (P4).*
- No digits lost by small results. *Range monitor: all lines except the call at :458 lie between start and stop (`models/stage.py:119`, `:133`); 0 events are demanded at `models/stage.py:201`.* Here an infinite number cannot hide a loss: bases and logarithms are finite, because :461 puts 1 for numbers that are not finite, and no divisor is infinite. So an overflow gives +∞ or NaN in the result.
- `clamp_min` hands on "not a number" (:495). *Specification: L6; source of PyTorch 2.9.1.* **This is the place of this file where it matters most.** No later test would see it here, see the remark under Open.
- Error of the complex modulus (:513). *Specification: L1; source of PyTorch 2.9.1.* Of the powers of real arrays (:486, :487, :511): *L5; source of PyTorch 2.9.1.* Of log and exp (:466, :467, :495, :502): the budget below allows 4u for each logarithm and some u for exp. *Specification: N11 with the table of CUDA in `Common/Assumptions.md`, section 3, which gives 1 ulp for both; that PyTorch uses these functions: its source 2.9.1.*

**Concludes.** One output, an array M [2 variables, 6 ellipses, pieces, H labels, 4 quantities] of doubles. Each entry is ≥ 0, +∞ or NaN. Fix a variable σ_a, an ellipse κ and a piece. If the entries are finite for all labels and quantities, then for each label and quantity
- Δ_{h,q}, as a function of σ_a, is analytic in a neighbourhood of E_κ, for each value of the other variable in [−1,1];
- |Δ_{h,q}| ≤ M on E_κ × [−1,1];
- for a kept label M also bounds |A_{h,q}| alone, because the factor in step 5 is ≥ 1.

If a number of `_primitive_bounds` is not finite, all entries are +∞. For S the bound is larger than needed: the norm of all 9 entries of the gradient is used, not of its symmetric part. The entry is 0 for a label that is neither kept nor stored in the mesh cell.

**Computes.** Let the 11 numbers of `_primitive_bounds` be κ_ξ, κ_η, κ_ρ, κ_z, t̄, s̄, Q̄, t̲, s̲, d̲, α.

1. P̄ = Σ_kl κ_ξ^k κ_η^l A_kl. An error term e·κ_ξ^(N_T−1)κ_η^(N_X−1) is added; e is 0 since :181, because the errors of the coefficients are already in A. If this largest power overflows, the term is 0·∞ = NaN, for every label of the mesh cell.
2. E = p_t·log t̄ or −p_t·log t̲ (for p_t ≥ 0 or < 0), the same for s, plus p_d log d̲ + 2p_q log Q̄.
3. X̄ = max(max(P̄,10⁻¹⁵⁰)·exp(max(E,−230)), 10⁻¹⁴⁰)·(1+10⁻¹⁰).
4. The norm over the entries of W, O, S (from the gradient) and G.
5. For kept labels, times g = exp(|w_h||β_c|α)·(1+10⁻¹⁴), or +∞ if the exponent exceeds 600.
6. For kept labels, plus Σ_ab (Σ_c |p_abc|)·√((2a+1)(2b+1))/√area(K) · κ_ρ^a κ_z^b, where c runs over the entries.
7. Times 1+10⁻¹⁰.

**Why.** Fix a variable σ_a, an ellipse κ and a piece whose 11 numbers are finite, σ_a ∈ E_κ and the other variable in [−1,1].
1. *Exact bounds.* On an ellipse with sum of half axes κ_ξ |T_k| ≤ κ_ξ^k; for Legendre polynomials the same, because P_k is a mean of the T_j, j ≤ k, with weights ≥ 0. So |P| ≤ Σ κ_ξ^kκ_η^l|c_kl| ≤ P̄ by conclusion 4 of `_prepare`. Each power in G is bounded by the number that fits the sign of its exponent: |t^p_t| ≤ t̄^p_t, or ≤ t̲^(−p_t) for p_t < 0; the same for s; d^(−p_d) ≤ d̲^p_d and |Q|^(2p_q) ≤ Q̄^(2p_q), as p_d, p_q ≥ 0. So |A_hc| ≤ P̄·e^E. For pieces that start at the origin p_t ≥ 0, so number 8 is not used.
   The exponents are whole numbers, so by conclusion 1 of `_primitive_bounds` A_hc is analytic near E_κ. The phase factor is exp(iw_h(β_c/2)·log ω), ω = 1+r²/r_c²: analytic there, with modulus exp(−w_h(β_c/2)·arg ω) ≤ exp(|w_h||β_c|α). The model is a polynomial in u_ρ, u_z. So Δ_{h,q} is analytic near E_κ.
   The norm of the symmetric part of a matrix is at most that of the matrix. |p_{h,q}| ≤ Σ_ab (Σ_c|p_abc|)·√((2a+1)(2b+1))/√area(K)·κ_ρ^aκ_z^b. The sum of the bounds in steps 4 to 6 of "Computes" therefore bounds |Δ_{h,q}|, and it bounds |A_{h,q}| alone, because the factor of step 5 is ≥ 1. A label that is not stored has A = 0; step 5 then gives 0 (:503), and only the model part is left.
2. *Rounding of steps 1 to 3.* All terms are ≥ 0, so errors stay relative. P̄: two powers with 5.1u each (L5), two products, at most 2500 terms: ≤ 2513u. E: each radius of `_primitive_bounds` contains 10⁻¹⁴⁰, and :467 puts at least 10⁻³⁰⁰, so the bases lie between 10⁻³⁰⁰ and the largest double, and |log| ≤ 709.8. A logarithm errs by 4u, its product by u, three sums by 3u: E errs by at most 8.1u·147·709.8 ≤ 845200u. Raising E to −230 only enlarges. exp errs by 4u, the products by 3u. Together ≤ 847800u, and the factor 1+10⁻¹⁰ = 1+900719u in step 3 pays it. The two lower limits only enlarge.
3. *Rounding of steps 4 to 7.* The norm errs by 8u (`_frobenius_along`). The exponent of step 5 has three roundings and the factor 1+90u, so it is not too small; exp with its factor 1+90u is not too small either. If the exponent is above 600, +∞ stands there. Step 6: modulus 5u, sum of at most nine entries 8u, two roots and two products 4u, root of the area and quotient 6u; two powers and a product 11.2u; one more product and at most 10201 terms 10202u; the last sum u. Together ≤ 10250u, and the factor 1+900719u in step 7 pays it.
4. *Infinite numbers and "not a number".* If one of the 11 numbers is not finite, the last line gives +∞. Otherwise an overflow gives +∞ or "not a number" in steps 1 to 7; both are handed on by sums and products, and by the lower limits (:495) as L6 says. So a finite entry was formed from finite numbers only. ∎

**Used by.** `enclose` (:614).

**Open.**
- *Why L6 matters here (`clamp_min` at :495).* The case arises whenever a power overflows.
- *How much error would do.* An error
- **[Lean]** `majorants.contract` (`Audit/models/CellModelsEncloseMajAll.lean`) has the rounded entry and the mathematics at one point, for one variable, ellipse, piece, label and quantity; `majorants.exists_result` shows that a result exists. *Joined with `_primitive_bounds`* (`majorants.on_ellipse`, `majorants.amp_on_ellipse`, `Audit/models/CellModelsEncloseMajJoin.lean`): from `PrimConclusion`, for a finite entry and every point of E_κ × [−1,1], the deviation X·phase − model is at most M + τ and |X| ≤ M, where X is any vector within the amplitude part of M (the exact amplitudes are, `amp_on_ellipse`); a label that is kept and not stored has |model| ≤ M + τ. Here τ (`maj_lost`) is the model part of the coefficients with a modulus below 2⁻⁹⁰⁰, and τ = 0 if every coefficient is 0 or at least that (`maj_lost_eq_zero`). *Why τ stays in Lean:* `majorants.contract` counts such a coefficient as 0. Putting the modulus of L1 as documented into `Assume.cuda.abs` (absolute error 3·2⁻¹⁰⁷⁴ below the normal range) would not remove τ: the products and the quotient of :506-514 can lose numbers below 2⁻¹⁰²² in the Lean model, which has no range monitor. So |Δ| ≤ M, as concluded above, rests here, as before, on the proof by hand with the range monitor (Assumes, "No digits lost by small results"). **Missing:** that Δ is analytic is not a Lean statement.

## `_halves` (lines 533-543)

The function cuts a piece into 2 or 4 pieces. `columns` names one or two pairs of places in the row: (3,4), the interval [a,b] of the outer variable, or (9,10), the part [u₁,u₂] between the two curves. For each named pair the interval [a,b] is replaced by [a,m] and by [m,b], where m = RN(RN(a+b)/2). All other entries stay as they are, and the row that went in is not changed.

*Assumption:* a ≤ b and a+b does not overflow. *Supplier: contract of `pieces` (`holds/covers.py:70-125`), whose rows have 0 ≤ a ≤ b for the kinds 0 and 1 and only numbers below 10¹⁵ (its conclusion (b)), and this function itself for later halvings. For kind 2 the ends are neighbours in a sorted list of angles.*

*What the caller uses:* the new pieces together cover the old one. This is exact: rounding is monotone, so 2a ≤ a+b ≤ 2b gives a ≤ m ≤ b, and m is the end of one part and the beginning of the other. That m lies strictly inside is not needed; if m = a, one of the parts is a segment. The curves are not changed, so both parts describe points of the old piece. For the pair (9,10) all midpoints are exact, because at most 13 halvings of [0,1] are made (:610, :626).

Used by `enclose` (:621).

**Open.** Nothing.

## `_truncation` (lines 546-558)

**Assumes.**
- `maj` is the output of `majorants`. *Caller :614.*
- `w_kept`, `w_drop` ≥ 0 are the weights c_h of the kept and of the other labels. *Caller :598-599.*
- `rho_e` and `log_rho` are the six numbers κ and their computed logarithms, off by at most 4u, relative. *Caller :602-603.* *Specification for `log` on the card: N11; source of PyTorch 2.9.1 with the CUDA table. Here even 20u would do, because the exponent at :556 is at most 300 and the factor 1+10⁻¹² allows 9007u.*
- Each entry of `tol` is +∞, NaN or ≥ 10⁻¹⁰. *Caller :601: .02·size + 10⁻⁹, where no entry of `size` is negative, see `enclose`.* It is a guess for the accuracy that is wanted; the next functions add the error that is really made. A negative entry would not do: then every ellipse gets n_κ = 2, one that is not usable can be chosen, and e = 0. (For entries that are +∞ or NaN see the item on `amax` below.)
- No digits lost by small results. *Range monitor, 0 events, `models/stage.py:201`.* Divisors: κ−1, log κ and `tol`. Only `tol` can be infinite, and it acts only on the choice of the degree.
- `amax`, `clamp` and `min` hand on "not a number". *Specification: L6, also for `min` that returns places; source of PyTorch 2.9.1.* Needed only if all eight entries of `tol` are +∞ or NaN.

**Concludes.** Two outputs, for each variable σ_a and each piece.
1. n: a whole number ≥ 2, or +∞, or NaN.
2. e [variable, piece, label, quantity]: doubles ≥ 0.

If n is finite, then one of the six ellipses κ has finite majorants for all labels and quantities, and e_{h,q} ≥ 2M_{h,q}κ^(−n)/(κ−1) with the majorants M of this κ. So, for each value of the other variable in [−1,1],

|Δ_{h,q} − P_nΔ_{h,q}| ≤ e_{h,q} on [−1,1],

where P_n keeps the terms of degree ≤ n of the Chebyshev series in σ_a.

If n = +∞, no ellipse is usable and e means nothing; it can be 0. If n is NaN, nothing is claimed. The caller uses e only for n ≤ 48 (:616). For n = NaN the change to a whole number at :618-619 stops the run.

**Computes.**
1. An ellipse is *usable* if all majorants for this variable and piece are finite (:549); NaN and +∞ are not finite. For other ellipses 0 is put for M and +∞ for the sums.
2. n_κ = max(2, ⌈log(max(1, 2Σ_h c_h M/((κ−1)·tol′)))/log κ⌉), with the largest value over the quantities and the two groups. Here tol′ is `tol` divided by 2 for σ₁ and by 12 for σ₂.
3. n is the smallest n_κ, and κ the ellipse where it occurs.
4. e = 2M/(κ−1)·exp(−min(n log κ, 300))·(1+10⁻¹²). The bound 300 only makes e larger.

**Why.** If |g| ≤ M on E_κ, the Chebyshev coefficients satisfy |g_k| ≤ 2Mκ^(−k). The sum over k > n is 2Mκ^(−n)/(κ−1). For a vector apply this to its product with each fixed unit vector. *Rounding:* n log κ ≤ 300 is off by at most about 1540u, the other steps by less than 20u, and the factor 1+10⁻¹² allows 9007u. *Infinite degrees:* for an ellipse that is not usable the quotient is ∞ if `tol` is finite, so n_κ = ∞, and it is chosen only if no other is usable.

**Used by.** `enclose` (:614).

**Open.** Nothing on this page.

- **[Lean]** `_truncation.contract` does not use the range monitor. It has e_{h,q} ≥ 2M_{h,q}κ^(−n)/(κ−1) − 2⁻¹⁰⁰⁰ and the bound of the tail with e_{h,q} + 2⁻¹⁰⁰⁰.

## `_model_values` (lines 566-575)

**Assumes.**
- (ρ′,z′) are doubles, one pair for each node. *Caller :684, from `param_map` :673.*
- `models` is the output of `models_as_tensors`, d+1 ≤ 101 its size. *Caller; test :303.*
- 0 ≤ ρ₁ < ρ₂, 0 ≤ z₁ < z₂. *Test `models/exact_checks.py:238`.*
- The contract of `orthonormal_legendre` (:259-267).
- Each number of the matrix product (:573), for the real and for the imaginary part, keeps `Common.Checked` (see "State" above) with J = (d+1)². No order of the sums is assumed. *Specification: `Common/Assumptions.md`, section 5, row "Matrix products": for the certified run checked for every number of these products (`checks/cublas/`: script, proof by hand, result: passed); for another run assumed, supported by trials (P4).*

**Concludes.** For each q a complex array V [nodes, kept labels, entries]. For each node whose local coordinates have modulus ≤ 1+10⁻⁵,

|V_{h,q} + p_{h,q}(ρ′,z′)| ≤ 1.102²·u·Σ_ab ω_ab·(10235 + 15.5(a²+b²)) + 10⁻¹⁴⁰, with ω_ab = (Σ_c |p_abc|)·√((2a+1)(2b+1))/√area(K).

If the local coordinates have modulus ≤ 1+10⁻¹², as in the cell at the origin, the bound is 1.0001·u·Σ_ab ω_ab·(10235 + 17(a²+b²)) + 10⁻¹⁴⁰.

So V is the *negative* of the model. The polynomial is taken at the doubles ρ′, z′, not at the exact node. If a number of the model or of V is not finite, nothing is claimed about V (finite but huge numbers can overflow in the sum). (Then r of `_model_rounding` is not finite, and `count/models_check.py:102` refuses the model.)
For nodes farther outside nothing is claimed. A wrong value there can make the bound of *its own piece* too small, because that bound uses all nodes of the piece. This does no harm for another reason: such a node lies only in a piece that is not needed to cover K (`enclose`, items 7 and 8 under "Why").
The index a of the coefficients belongs to ρ and b to z. *This is the convention of the data; the count's own test of the models reads them in the same way (`count/models_check.py:158-165`).*

**Computes.** −Σ_a Σ_b p_ab N_a(u_ρ)N_b(u_z) by one matrix product with (d+1)² ≤ 10201 terms, separately for real and imaginary part. The range monitor is off here (:682). The basis products lose nothing, since each value of a Legendre polynomial that is not 0 is ≥ 2⁻⁴⁰⁰ (number test `holds/fields.py:94`, which counts also while the monitor is off). The products with p_ab lose at most 10201·2⁻¹⁰⁷⁴ in all; the addend 10⁻¹⁴⁰ covers this.

**Why.** Let C = 1.102 in the first statement and C = 1+2·10⁻⁸ in the second. For |y| ≤ 1+e, |P_a(y)| ≤ cosh(a√(2e)), because P_a is a mean of the T_j, j ≤ a: this is ≤ 1.10168 for e = 10⁻⁵ and ≤ 1+1.1·10⁻⁸ for e = 10⁻¹², a ≤ 100. Write ν_a for √((2a+1)/side).
1. *One factor.* `orthonormal_legendre` with ζ = ζ′ gives |N′_a−N_a| ≤ ν_a(16+17a²)u, and |N_a| ≤ Cν_a.
2. *Two factors.* The product errs by at most ν_aν_b·[C(32+17(a²+b²))u(1+10⁻¹⁰) + C²·1.01u], the last part from its own rounding.
3. *Matrix product.* At most 10201 products: by `Checked` the error is at most (10201+1/20)u ≤ 10201.1u times the sum of their moduli, so 10201.1u·ν_aν_bC²|p_abc| for each entry c. For real and imaginary part together this holds by Minkowski's inequality, and the norm over the entries c is at most the sum over c. (√(2a+1)√(2b+1)/√area(K) = ν_aν_b.)
4. *Sum.* For C = 1.102: C²·(10202.2+(32+17(a²+b²))/C) ≤ C²(10231.4+15.43(a²+b²)). For the second statement: 10202.2+32 = 10234.2 and 17, times 1.0001. The losses are paid by 10⁻¹⁴⁰, see "Computes". The change of sign is exact. The order of the indices is the same on both sides of the product: row a(d+1)+b of the coefficients meets column a(d+1)+b of the basis. ∎

**Used by.** `enclose` (:684).

**Open.** Nothing.

## `_model_rounding` (lines 578-587)

**Assumes.**
- `models` and d as in `_model_values`. *Caller :646.*
- 0 ≤ ρ₁ < ρ₂, 0 ≤ z₁ < z₂, sides in [10⁻¹²,10¹²]. *Test `models/exact_checks.py:238`, `:242`.*
- No digits lost by small results. *Range monitor, 0 events, `models/stage.py:201`; the lines are watched.* The divisors are the sides of K and their root, finite by the item before.
- Error of the complex modulus. *Specification: L1; source of PyTorch 2.9.1.* An error up to 10⁻³ would be harmless here because of the reserve in 2r.

**Concludes.** For each q one double r_{h,q} ≥ 0 for each kept label. Let Y = (ρ₂+z₂)/(shorter side of K) and ω_ab as in `_model_values`. Then

r_{h,q} ≥ (1−2·10⁻¹²)·u·Σ_ab ω_ab·(9007 + 90(1+Y)(a²+b²)).

What the caller needs is a bound for |V_{h,q} + p_{h,q}(ρ,z)|, V from `_model_values`, at the real point (ρ,z) for which the node stands:
- pieces of kind 0 and 1, if ρ′, z′ are within 21u, relative, of ρ, z and all local coordinates have modulus ≤ 1+10⁻⁵: it is ≤ **2r_{h,q}** + 10⁻¹⁴⁰;
- pieces of kind 2 (Y = 2), if |ρ′−ρ|, |z′−z| ≤ 24u·ρ₂ and all local coordinates have modulus ≤ 1+10⁻¹²: it is ≤ 2r_{h,q} − 7700u·Σ_ab ω_ab + 10⁻¹⁴⁰.

Both hold for all d ≤ 100. **One r_{h,q} is not enough for this count:** for d = 100 the matrix product has 10201 terms, and 9007 < 10201. The caller adds r to the allowance, and the allowance enters twice (:715-716), so it uses 2r.
If the model is not finite, r is not finite.

**Computes.** Σ_ab (Σ_c |p_abc|)·√(2a+1)√(2b+1)·(10⁻¹² + 10⁻¹⁴(1+Y)(a²+b²)), divided by √area(K). All terms are ≥ 0, so only relative errors of some 10⁴u arise.

**Why.**
1. *Rounding.* The modulus errs by 5u, the sum of at most nine entries by 8u, the product of the roots by 3u, the bracket by 8u (Y is formed by five operations), two products by 2u, the sum over at most 10201 terms by 10200u, the root of the area and the quotient by 6u. Together ≤ 10240u < 1.2·10⁻¹², relative. With 10⁻¹² = 9007.19u and 10⁻¹⁴ = 90.07u this gives the first claim. If a number of the model is not finite, its modulus is not finite, and the sum of numbers ≥ 0 with positive weights is not finite.
2. *Shift.* For |y| ≤ 1+e the derivative of P_a is ≤ Ca², C as in the proof of `_model_values`: P_a′ is a sum of P_k, k < a, with weights ≥ 0, so inside [−1,1] it is ≤ P_a′(1) = a(a+1)/2 ≤ a², and outside it grows by at most the factor for degree a−1.
   Kinds 0 and 1: a relative error of 21u moves u_ρ and u_z by at most 2·21u(ρ₂+z₂)/side = 42uY. So |p(ρ′,z′)−p(ρ,z)| ≤ C²·42.1uY·Σ ω_ab(a²+b²).
   Kind 2: ρ₂ = side, so the shift is ≤ 48u, and the change is ≤ 1.0001·48u·Σ ω_ab(a²+b²).
3. *Sum.* Kinds 0 and 1, with C² = 1.214404: 12430+(19+52Y)(a²+b²) for each ω_ab·u, while 2r has (1−2·10⁻¹²)(18014+180(1+Y)(a²+b²)). Kind 2: 10237+66(a²+b²), while 2r has (1−2·10⁻¹²)(18014.3+540(a²+b²)). The difference is ≥ 7777+470(a²+b²). ∎

**Used by.** `enclose` (:646).

**Open.**
- **[Lean]** `_model_rounding.contract` has the first bound only if each entry of the model is 0 or at least 2⁻⁹⁰⁰ in modulus (`not_tiny`; no theorem supplies it): the shared Lean model of the modulus (`Assume.cuda.abs`) allows an absolute error 2⁻¹⁰⁰⁰, more than L1. Without this condition Lean has the first bound less 10⁻²⁰⁰ (`_model_rounding.contract_any`). The two bounds for |V+p| are proved as stated, without `not_tiny`.

## `enclose` (lines 590-745)

**Assumes.**
- `models`, `kept` are the outputs of `models_as_tensors`. *Caller `cell_deviation` :756, the only one.*
- No entry of `size` is negative (+∞ and NaN may occur). *Caller `cell_deviation` :752-756: each entry is 0 or a maximum of sums of norms with the weights c_h ≥ 0.* They enter only the tolerance :601. For +∞ and NaN see `_truncation`, the item on `amax` under "Assumes".
- `lists`: each list contains only kept labels. *Test :632.* `groups`: one for each list. *Test :634.*
- K is a box as above, it lies inside the last finite mesh knot, and `pieces` with slivers covers it: each point of K with its mesh cell is a point of a piece with this mesh cell. *Contract of `pieces`, `holds/covers.py:70-125`; it tests :84, :87, :105, :162.*
- *A piece that is needed stays at K* (what "needed" means: item 8 under "Why"). The whole piece lies in K enlarged by 66u(ρ₂+z₂), so its local coordinates have modulus at most 1+132uY. For pieces of kind 2: at most 1+4·10⁻¹³. *Contract of `pieces` (`holds/covers.py:70-125`), conclusion (d).*
- The last mesh cell in x begins at x_a ≤ 1−4·10⁻⁴, and the first one in t ends at t₁ ≥ 10⁻³. *Data check `defect/ranges.py:60` and `:57`, for this field by `:298-303`.*
- K is a square of a grid: its sides are equal, and ρ₁, z₁ are multiples of the side. *Data check `assembly/index_checks.py:239-241`, see `_origin_pieces` on the page `holds/covers.md`.*
- The scalars of Wˢ have degree ≤ 36 in x on a mesh cell, and powers kx, kq ≤ 2 of x and q. *Test `bounds/cell_polynomials.py:266-268`; data check `defect/ranges.py:86`.* The degrees and exponents of a stored amplitude are those of `counted_degrees`. *Contract of `mode_on_box`, page `bounds/cell_polynomials.md`.* Needed next to the axis only.
- *Mathematics.* Samples at Chebyshev zeros: N10. A real trigonometric polynomial t of degree ≤ n with |t| ≤ M everywhere has |t′| ≤ nM (Bernstein). *In Lean: `BernsteinMarkov.bernstein_trig` (`Common/BernsteinMarkov.lean`).* The inequalities of Markov and of Chebyshev are derived from it under "Why" (`BernsteinMarkov.markov`, `BernsteinMarkov.abs_eval_le_mul_abs_T`).
- The contracts of `param_map` (for numbers: each step is a rounded operation, sine and cosine have a relative error of a few u), `amplitudes` (:209-242), `quantities` (:276-279), `radial_phase` (:282-284), `majorants`, `_truncation`, `_halves`, `_model_values`, `_model_rounding`.
- |w_h| ≤ 200; 0 < β_c ≤ 40, 10 ≤ L₀ ≤ 100, 10 ≤ r_c ≤ 200. *Data checks `defect/ranges.py:80`, `:74-76`.*
- H ≤ 1200. *Data check `checks/clauses.py:862`. It counts the list `modes` that `bounds/stage.py:72, 78` stores with the potentials; this is the same list that `models/stage.py:61, 79` reads (`bounds/stage.py:54`, `bounds/cell_polynomials.py:405`).* The test `defect/ranges.py:72` does not give 2000: it counts the stored keys (j₁,j₂), and the reader adds a partner to most of them. The factors 1+10⁻¹² would still pay the sums over 4000 labels.
- |ρ|, |z| ≤ 6·10⁴ on K and half sides ≥ 0.625, so Y ≤ 96000. *Data check `defect/projected.py:422-423`, on the same boxes (`data/read.py:838`).* The bound of Y is needed for the shift of the nodes and for `_model_rounding`.
- Each number of the matrix products of cuBLAS at :723, :724 and :729 keeps (B) without loss, in Lean `Common.CheckPassed false`. The Lean theorems assume of it only `Common.CheckedSigned`, which follows from this (`CheckPassed.signed`; see "State" above). *Specification: `Common/Assumptions.md`, section 5, row "Matrix products": for the certified run checked for every number of these products (`checks/cublas/`: script, proof by hand, result: passed); for another run assumed, supported by trials (P4).*
- No digits lost by small results. *Range monitor, 0 events, `models/stage.py:201`,* for the lines that are watched. It is off at :682-687, :696-698, :706-707 and :712-713; the losses there are paid by FLOOR at :702, :714, :715. All divisors are finite: a cosine > 0 at :664, and r′ > 0 at :674-675.
- `amax` and `clamp_min` hand on "not a number" (:702, :714, :731-737). *Specification: L6; source of PyTorch 2.9.1.* For `maximum` it is documented (`Common/Assumptions.md`, section 5).
- Errors of the complex modulus, the complex product and exp(iy) on the card (:698, :707, :713). *Specification: L1; source of PyTorch 2.9.1.* Needed: some hundred u for the modulus (the factor 1+10⁻¹² allows about 9000u in all), and an absolute error up to about 10⁻¹¹ for exp(iy). Of the cosine of NumPy (:521): an absolute error ≤ 100u, *L7 (≤ 5u); source of NumPy 2.5.5 and manual of the GNU C library.* Not much more than 100u would do: it uses 48²·200u·1.32 = 6.1·10⁵u of the 9.0·10⁵u in F. Of the cosine of Python (:530): *L10 (≤ 3u); manual of the GNU C library;* a relative error of 10⁻¹² would do.

**Concludes.** The function returns a dictionary with ten entries. Only `tot` is read by anybody (`models/stage.py:125`), so the contract is about `tot`.

`tot` is an array [lists ℓ, 3, 4 quantities] of doubles. Let Γ_ℓ be the group and Λ_ℓ the list with number ℓ. **If** the entry is finite, then for every point of K:
- `tot`[ℓ,0,q] ≥ Σ c_h|Δ_{h,q}| over the labels in Γ_ℓ ∩ Λ_ℓ;
- `tot`[ℓ,1,q] ≥ Σ c_h|A_{h,q}| over the labels in Γ_ℓ outside Λ_ℓ;
- `tot`[ℓ,2,q] ≥ the sum of both.

In the only call the list is the set of all kept labels, so `tot`[ℓ,2,q] bounds Σ c_h|Δ_{h,q}| over the group. A label that is kept but not in the list does not occur; the second line would hold for it too, since the majorants also bound A_h alone.
On a line between mesh cells G can jump. The bound holds for the values from each side.

*Who tests that `tot` is finite?* Not this function: :739 tests `total` and `per_harm`, not `per_list`. The test is `models/stage.py:230-231`, before `tot` is used. It also refuses a total 0. So an empty cover, which would give 0, cannot pass.

The other outputs: `eps`, `kept`, `drop` (the same bounds for all labels), `harm` (for each label), `sup` (for each label, A_h alone), `raw`, `era` (sizes), `tasks`, `npt` (counts). Nobody reads them. As a side effect mesh cells are prepared and kept in `poly`.

*Ways to return nothing:* 14 rounds of halving are not enough (:626); a degree that is NaN (:619); a list with a label that is not kept (:632); numbers m_i too small (:662); a bound that is not finite (:739); a test in a called function. Nobody catches these errors in this stage (`models/stage.py:132` only stops the monitor).

**Computes.**
*Exact object.* On one piece let σ ∈ [−1,1]² be its variables and D(σ) the family (c_hΔ_{h,q})_h, with the norm Σ_h c_h|Δ_{h,q}|.

1. *Cover.* `pieces`. Up to 14 rounds: `majorants` and `_truncation` give degrees n₁, n₂ and tails e₁, e₂. A piece with a degree > 48 is halved in the variables where this happens, and in both variables if one of the two degrees is > 300 or +∞ (:616).
2. *Tail.* T_h = (e₁ + λe₂)(1+10⁻¹²) with λ = 4+(4/π²)log(n₁+1), a bound for the norm of P_{n₁}. So D = g + (rest), with g a polynomial of degrees ≤ n₁, n₂ and |rest_h| ≤ T_h.
3. *Nodes.* m₁ = 3n₁+2 and m₂ = 3n₂+3 zeros of Chebyshev polynomials in the two variables. `param_map` gives the doubles ρ′, z′, r′; then x′ and Q′, for pieces of kind 2 from sine and cosine. Each node stands for one real point (r,x,Q) of the piece, the image of a point of [−1,1]² next to the exact zeros; item 4 under "Why" says which one. For it r′ is right to 24u, x′ to 46u, relative, and Q′ to 46u or as in case (b) of `amplitudes`, if Q′ > 0. (x′ and Q′ are made here, :674-675, by one quotient of arrays each.) On the needed pieces 10⁻²⁵ ≤ r′ ≤ 10¹⁵ (item 8 under "Why"). This is what `amplitudes`, `radial_phase` and `_model_values` assume about their points. One group of nodes is left over, next to the axis: item 5.
4. *Values.* a_h = max(|Ã_h|, FLOOR) with the allowance ε_h = `amplitudes`' bound·(1+10⁻¹²), and 10⁻¹⁰a_h more for a kept label, for the phase. For a kept label v_h = max(|Ã_h exp(iw_hφ′) + V_h|, FLOOR), and r_h + FLOOR is added to ε_h. For other labels v_h = a_h. For a label that is not stored in the mesh cell, Ã_h is 0: then a_h = 0 and ε_h = 0, and only the model part remains if it is kept.
5. *Raised values.* v_h(1+10⁻¹²) + 2ε_h. The allowance enters twice: once for the error of the amplitude in case (b), and once more because one r_h does not cover the model part (`_model_rounding`).
6. *From nodes to the piece.* F = (1+10⁻¹⁰)/(cos(πn₁/(2m₁))·cos(πn₂/(2m₂))) ≤ 1.32. The bound on the piece is F·(largest sum at the nodes + T) + T, with T = Σ_h c_hT_h, raised by 1+10⁻¹² after each sum.
7. *All pieces.* `tot` is the maximum over the pieces, starting from 0.

*Rounding of the sums.* At most 1200 terms ≥ 0, so a relative error below 1300u; each factor 1+10⁻¹² allows 9007u.

**Why.** *Names.* v and y are the outer and the inner variable of a piece, lo and hi its curves, w = lo+(hi−lo)y, Φ the exact map with the numbers of the row as held (`param_map`), J = b−a. Fix a list ℓ, a quantity q and one of the three lines of the conclusion. N(p) is the sum that this line bounds, at a real point p: Σ c_h|Δ_{h,q}|, or |A_{h,q}| in place of |Δ_{h,q}| for labels outside Λ_ℓ. Fix a mesh cell M that meets K. To show: N ≤ `tot` on K∩M. Items 7 and 8 say which pieces are needed; they are used from the start. A needed piece of M is *good* if Q′ > 0 at all its nodes or if it has kind 0 or 1. S is the largest value of N over K∩M and the images Φ([−1,1]²) of all good pieces of M. (If K has the origin as corner, K∩M is taken in the coordinates (r,v), so the origin counts with every angle v of M.)

*Two inequalities.* Let p be a real polynomial of degree ≤ n, n ≥ 1, with |p| ≤ M on [−1,1].
- *Markov:* |p′| ≤ n²M on [−1,1]. (On an interval of half length h it is n²M/h.) Bernstein's inequality for p(cos θ) gives |p′(cos θ)|·sin θ ≤ nM. If |x| ≤ cos(π/(2n)), this sine is ≥ sin(π/(2n)) ≥ 1/n. For larger |x| ≤ 1 interpolate p′, of degree ≤ n−1, at the zeros x_k = cos θ_k of T_n. There |T_n′(x_k)| = n/sin θ_k, so |p′(x)| ≤ Σ_k |p′(x_k)|·(sin θ_k/n)·|T_n(x)/(x−x_k)| ≤ M·Σ_k |T_n(x)/(x−x_k)|. All x−x_k have the same sign, so the last sum is |T_n′(x)| = n|U_(n−1)(x)| ≤ n². *In Lean: `BernsteinMarkov.markov`.*
- *Chebyshev:* |p(x)| ≤ M|T_n(x)| for |x| > 1. Suppose |p(x₀)| > M|T_n(x₀)| and put c = p(x₀)/T_n(x₀), so |c| > M. Then cT_n−p has alternating signs at the n+1 extreme points of T_n in [−1,1]. This gives n zeros, and x₀ is one more. So p = cT_n, and |p(1)| = |c| > M, a contradiction. *In Lean: `BernsteinMarkov.abs_eval_le_mul_abs_T`, for |x| ≥ 1.*

1. *Tail.* For P_n as in `_truncation`, P_ng(cos a) = (1/π)∫ g(cos(a+τ))·k(τ) dτ over [−π,π], with k(τ) = ½+Σ_(j≤n) cos jτ = sin((n+½)τ)/(2 sin(τ/2)). So |P_ng| ≤ L·max|g|, L = (2/π)∫₀^(π/2) |sin((2n+1)τ)|/sin τ dτ, in any norm. On (0,π/2] 1/sin τ ≤ 1/τ+1−2/π, because 1/sin τ − 1/τ increases. ∫|sin s|/s ds is ≤ π over [0,π] and ≤ 2/(jπ) over [jπ,(j+1)π]. So L ≤ 1−2/π+2+(4/π²)(1+log n) ≤ 4+(4/π²)log(n+1) = λ. *In Lean: `ChebyshevCut.lebesgue_log`, and `ChebyshevCut.norm_cut_le_log` for the Chebyshev series cut after degree n (`Common/ChebyshevCut.lean`).* Now D−P_{n₁}P_{n₂}D = (D−P_{n₁}D) + P_{n₁}(D−P_{n₂}D), so for each label the rest is ≤ e₁+λe₂ ≤ T_h. The logarithm and the sums err by a few u, and the factor 1+10⁻¹² allows 9007u. As λ ≥ 4.4, also e₂ ≤ T_h/4.
2. *From nodes to the interval.* A polynomial of degree n is at most 1/cos(πn/(2m)) times its largest value at m > n Chebyshev zeros (N10). For the norm Σ_h c_h|·| apply this to the real part of g times a fixed vector of the dual unit ball. In two variables: first σ₁ at fixed nodes in σ₂, then σ₂. n/(3n+2) and n/(3n+3) increase, so for 2 ≤ n ≤ 48 the two factors lie in [1.082, 1.150] and [1.064, 1.148], and their product F₁F₂ is ≤ 1.32.
3. *Phase.* K has r ≤ 8.5·10⁴, so log(1+r²/r_c²) ≤ 18.1. `radial_phase`: φ′ errs by ≤ 20(57+5.1·18.1)u ≤ 2990u, so w_hφ′ by ≤ 598000u. The products add 3u·200·20·18.1 ≤ 217200u, exp(iy) and the last product 19u. Together < 9.1·10⁻¹¹ of |Ã_h|. The allowance 10⁻¹⁰a_h enters twice.
4. *The point of a node.*
   - *Zeros.* The held angle is right to 2.4u, relative (π, product, quotient), and y sin y ≤ 1.82 on [0,π]. With 100u for the cosine the held s₁′, s₂′ are within 105u of the exact zeros. These are at least 5.7·10⁻⁵ away from ±1, since m₁ ≤ 146 and m₂ ≤ 147. So all σ₁, σ₂ below lie in [−1,1].
   - *Inner variable.* u₀ and u₁ are neighbours in a repeated halving of [0,1], so u₀ = 0 or u₀ ≥ u₁−u₀. With h = (u₁−u₀)/2 `param_map` gives |y′−y(s₂′)| ≤ 1.001u(h+y). If u₀ = 0, then y ≤ 2h, and y′ = y(σ₂) with |σ₂−s₂′| ≤ 3.01u. Otherwise h ≤ y/2; take σ₂ = s₂′, and y′ is right to 1.51u.
   - *Outer variable.* |v′−v(s₁′)| ≤ 1.001u(J+|a+b|/2+|v|). *Wide:* a < 0 < b, or one end has at least twice the modulus of the other. Then the bracket is ≤ 9·J/2, and v′ = v(σ₁) with |σ₁−s₁′| ≤ 9.01u. *Narrow:* otherwise. Then the bracket is ≤ 3.5|v|; take σ₁ = s₁′, and v′ is right to 3.51u. (To move σ₁ to v′ here too would be wrong: a piece of width 10⁻¹⁰(ρ₂+z₂) would need a shift of 10¹⁰u.)
   - *Kinds 0 and 1.* The held curves at v′ err by 0, u or, for a circle with c²/lo² ≤ 1/0.2427, by 5.13u. The change of v by 3.51u moves a line by 3.51u and a circle by at most 3.51u·0.7573/0.2427 ≤ 10.96u. Together ≤ 16.1u, relative. If hi ≥ lo at v(σ₁), then (hi−lo)y ≤ w, and `param_map` gives for w′ 16.1u+1.51u+3.01u ≤ 20.7u. If hi < lo, then lo−hi ≤ 13u(ρ₂+z₂) < 2·10⁻¹⁰ (step 1 of the proof of (d) in `pieces`). Then lo ≠ 0, and lo or hi is a side of K or a circle, because of two lines the lower one is below. A side that is not 0 is ≥ 1.25, a circle is ≥ 0.49 of its radius, which is ≥ 0.99L₀t₁ > 9·10⁻³. So w > 4·10⁻³, and the terms with hi−lo are far below 0.01u·w. So ρ′, z′ are right to 21u, r′ to 23.1u, x′ and Q′ to 45.2u. Also Q > 0 and Q′ > 0, because ρ > 0 here: the zeros keep away from ±1, and if a = 0 or lo = 0, then b > 0 and hi > 0. This is case (a) of `amplitudes`. In all, |σ₁−ζ₁|+|σ₂−ζ₂| ≤ 222.1u for the exact zeros ζ.
   - *Kind 2.* Here lo = 0. *Type I:* wide, or J ≥ 1/10. In the second case the bracket is ≤ 2b+J/2 ≤ 64·J/2. So v′ = v(σ₁) with |σ₁−s₁′| ≤ 64.1u; put v\* = v′. *Type II:* narrow and J < 1/10; put σ₁ = s₁′ and v\* = v(s₁′). At `holds/covers.py:235` b−a and all halvings are exact, the product errs by 0.05u, a+b < 4 by 2u before halving, the last sum by u. So |v′−v\*| ≤ 2.05u, and also ≤ 3.51u|v\*|. The point is (r,v\*) with r = hi(v\*)y(σ₂). The held hi errs by 1.001·7.1u, the change from v′ to v\* by 2.1u (hi = c/cos v only up to π/4+283u, c/sin v only from there), y by 1.51u, w′ by 3.01u: r′ is right to 13.8u. sin′ is right to 5.1u for v′ and to 8.7u for v\*, as |v cot v| ≤ 1. And |ρ′−r cos v\*|, |z′−r sin v\*| ≤ 24u·ρ₂: r′ errs by 13.8u, cosine and sine at v′ by 5.1u, the product by u, all relative; the change from v′ to v\* adds at most 2.05u·r sin v\* or 2.05u·r |cos v\*|; and r|cos v\*|, r|sin v\*| ≤ ρ₂(1+1500u) by "Size" of `_origin_pieces` (together 22u·ρ₂). The shifts are ≤ 277.2u for type I and ≤ 213.1u for type II.
   - *Q for kind 2.* For type I cos′ is right to 5.1u, if it is > 0: case (a). For type II let ψ = π/2−v\*. Then |log(Q′/Q)| ≤ 2.06u/ψ+5.2u. By item 5 (b) 2p_q ≤ 8, so for ψ ≥ 1.12·10⁻⁴ λ_hc ≤ 8·(18394u+5.2u) < 1.635·10⁻¹¹: case (b).
5. *Next to the axis:* type II with ψ < 1.12·10⁻⁴. Here Q′ can be wrong by a large relative amount against the point (r,v\*); an example stands in `amplitudes`. Write points as (r,ψ), ψ = π/2−v, x = cos ψ, Q = sin ψ. Let ψ₀ belong to v\* and ψ′ to v′, so |ψ′−ψ₀| ≤ 2.05u, and suppose Q′ > 0. Claim: with Ω_h = Σ_ab ω_ab (`_model_values`, for q) if h enters N with its model, and Ω_h = 0 if not,
   Σ c_h|A_{h,q}(r,ψ′)−A_{h,q}(r,ψ₀)| ≤ 7200u·(S+Σ c_hΩ_h).
   (a) *The arc.* For |ψ₀| ≤ ψ ≤ 0.0282 the point (r,ψ) lies in K∩M. Kind 2 occurs only in the first mesh cell in t. All knots in x but the last are ≤ 1−4·10⁻⁴, so M is the last mesh cell in x, and cos ψ ≥ cos 0.0282 > 1−3.98·10⁻⁴ > x_a. y ≤ 1−3.4·10⁻⁹ at each node, because u₁−u₀ ≥ 2⁻¹³ and the zeros keep 5.7·10⁻⁵ from 1. By "Size" of `_origin_pieces` r cos ψ₀ ≤ z₂(1+1500u)(1−3.4·10⁻⁹) < z₂, so r cos ψ ≤ z₂, and r sin ψ < ρ₂. For the radius R₁ of the mesh: the marks of `_origin_pieces` other than the last end and μ = asin(z₂/`outer`) are ≤ π/2−1/400 (`outer` ≤ 400ρ₂, test `holds/covers.py:87`). Above μ z₂/sin v ≤ `outer`(1+6u). An interval between two marks that reaches v\* and does not lie above μ, or for which there is no μ because z₂ ≥ `outer`, has its middle at least 10⁻³ below π/2; there z₂/sin exceeds `outer` by more than 4·10⁻⁷, and ρ₂/cos is larger still, because the middle lies above π/4. So hi is `outer`. In both cases r ≤ R₁(1+3·10⁻¹³)(1−3.4·10⁻⁹) < R₁.
   (b) *Degree and parity in ψ.* For fixed r, A_hc = Q^(2p_q)·H(x) with a polynomial H, 2p_q+deg H ≤ 46, and 2p_q ≤ 8. To see it, count for each expression of `amplitude_expressions` (`bounds/cell_polynomials.md`) the number n_x+2p_q of its tuple, a factor ρ^p as p. By `join_degrees` and `count_degree` it is the larger one in a sum and adds in a product. It is 1 for x, 2 for q, ±1 for q^(±1/2), 0 for r, 1/r, K, K1, K2, and ≤ 36+2+4−b = 42−b for a jet with b derivatives in x (`leaf_degrees`). So the components U, V, ω, s and −∂_x(qψ), ∂_x(qV) have at most 42 or 43, the velocity 44. ∂_ρ, ∂_z and the division by ρ raise the number by at most 1, by the formulas there: 45 for curl and gradient, 46 for the gradient of the curl. In a sum p_q is the smaller one; so 2p_q ≤ 6 for the velocity, and a derivative raises it by at most 1. The parity of 2p_q is that of the power p of ρ, since all else has whole powers of q. p is odd for v_ρ, v_φ, even for v_z; ∂_ρ and 1/ρ change the parity, ∂_z does not. So the components ab and ba of the gradient have the same parity, and each entry of the symmetric part has one. (In Lean `AmplitudeTrees.count_table` proves the bounds 44, 45, 45, 46 on expression trees written there after the program. It assumes the numbers of the symbols as above and the test of `join_degrees`, and that every scalar of the harmonic is present, with one symbol for each name. The case that scalars are missing, or that several have the same name, is by hand. A trial by program followed these rules through 1568 cases: the same bounds; 2p_q ≤ 6; no clash of parities.)
   (c) *Reflection.* Let f(ψ) be the family (c_hA_{h,q}(r,ψ))_h, defined by the formula in (b) for all real ψ, with the norm Σ_h|·|. By (b) f(−ψ) is f(ψ) with the signs of some entries changed, so |f(−ψ)| = |f(ψ)|. By (a), |f(ψ)| ≤ Z := S+Σ c_hΩ_h for |ψ₀| ≤ |ψ| ≤ ω, ω = 0.0282, because |A_h| ≤ |Δ_h|+|p_h| and |P_a| ≤ 1 in K.
   (d) *Half angles.* Let g(ψ) be the real part of f times a fixed vector of the dual unit ball: a real trigonometric polynomial of degree ≤ n = 46. Put η = sin(ψ/2), s = sin(ω/2), k₀ = cos(ω/2). As cos jψ = T_j(1−2η²) and sin jψ = 2η cos(ψ/2)·U_(j−1)(1−2η²), g = e(η)+cos(ψ/2)·o(η) with an even polynomial e of degree ≤ 2n and an odd one o of degree ≤ 2n−1. For |ψ| ≤ ω |e|+k₀|o| ≤ |e|+cos(ψ/2)|o| = max(|g(ψ)|,|g(−ψ)|). So the polynomial P = e+k₀o has |P(±η)| ≤ max(|g(ψ)|,|g(−ψ)|).
   (e) *The gap.* t(τ) = P(s sin τ) is a trigonometric polynomial of degree ≤ 92. Let G be its largest size and s sin τ₀ = sin(|ψ₀|/2), so 92τ₀ ≤ 0.366. If G is taken at a point with |sin τ| < sin τ₀, then t′ = 0 there and |t″| ≤ 92²G, so at the nearer end ±τ₀ (mod π) Z ≥ |t| ≥ G(1−0.366²/2). In all cases G ≤ 1.0718Z.
   (f) *The change.* From ψ₀ to ψ′ η changes by ≤ 1.025u, τ by ≤ 1.0001·1.025u/s, s ≥ 0.014099, so P by ≤ 92·1.0718·72.71u·Z ≤ 7170u·Z. The rest of g is (cos(ψ/2)−k₀)·o; it changes by less than 2u·Z, because 0 ≤ cos(ψ/2)−k₀ ≤ 10⁻⁴. The fixed vector was arbitrary, and the claim follows. *(d) to (f) in Lean: `AxisArc.arc_change` (`Common/AxisArc.lean`), with values in a real normed space and degree ≤ 46. It takes |g(ψ)| ≤ Z on |ψ₀| ≤ |ψ| ≤ 0.0282 as given; that is (a) to (c).*
6. *Beyond the right angle.* Let Π be a needed piece with a node with Q′ ≤ 0. This item uses 9, the bound B of 10 and the names of 5. It shows: if S is attained at a point of K∩M that lies in Π, then S ≤ the bound of Π.
   (a) *Width.* cos′ has the sign of cos v′, so v′ > π/2 for this node. Every other mark is ≤ π/2−1.49·10⁻⁸: for μ because z₂ < `outer` gives z₂/`outer` ≤ 1−u and cos a ≥ 1−a²/2, for the others by 5 (a). So Π comes from the last interval between marks. This is longer than 1.49·10⁻⁸ and is halved at most 13 times, so J ≥ 1.8·10⁻¹², and only the part that ends at the last mark b ≤ π/2+1.01·10⁻¹³ reaches beyond π/2. As v′ ≤ b−(J/2)(1−s₁′)+4u, (J/2)(1−ζ₁) ≤ 1.03·10⁻¹³ with ζ₁ = cos(π/(2m₁)), so Π has type II. For n₁ ≤ 48 1−ζ₁ ≥ 5.78·10⁻⁵ and J ≤ 3.57·10⁻⁹; for n₁ ≤ 9 1−ζ₁ ≥ 1.466·10⁻³ and J ≤ 1.41·10⁻¹⁰.
   (b) *A good column.* Take the nodes with the least s₁′; it is < 0. For them ψ₀ ≥ J/2−1.02·10⁻¹³ > 7·10⁻¹³, so Q′ > 0 and 9 applies: N ≤ V+7200u·S at their points, with V the largest held sum over **all** nodes of Π. The other held sums are ≥ 0 and can only raise V.
   (c) *Along the column.* Let G(σ₂) be the family D at this v\*. By 1, |G−P_{n₂}G| ≤ Σ c_he₂ ≤ T. As in 10, with one variable and shifts of 108.1u, |P_{n₂}G| ≤ Y := F₂(V+T+7200u·S)(1+4·10⁻¹¹) on [−1,1].
   (d) *The same radius.* Let S be attained at (r\*,ψ\*) ∈ K∩M, a point of Π. On the column the radius r\* belongs to y = r\*/hi(v\*). hi is constant or c/sin v, and both angles are within 3.6·10⁻⁹ of π/2, so y differs from the inner coordinate of the point by a relative 7·10⁻¹⁸, and σ₂ by at most 2·2¹³·7·10⁻¹⁸ < 1.2·10⁻¹³. So |σ₂| ≤ cosh θ with θ ≤ 4.9·10⁻⁷. There |P_{n₂}G| ≤ cosh(48θ)·Y ≤ (1+3·10⁻¹⁰)Y by Chebyshev's inequality. The coefficients of G are ≤ 2Mκ^(−j) (`_truncation`), κ is at least 1.6 (the six numbers κ, `holds/covers.py:274`), and |T_j| ≤ e^(jθ), so |G−P_{n₂}G| ≤ (1+3·10⁻⁵)·Σ c_he₂. So N(r\*,ψ₀) ≤ (1+3·10⁻¹⁰)Y+(1+3·10⁻⁵)T.
   (e) *The change of the angle.* For fixed r\* the family (c_hΔ_h)_h is a trigonometric polynomial in ψ of degree ≤ 200: the amplitudes have degree ≤ 46, the phase is constant, the model has degree ≤ 100 in ρ and in z. For ψ\* ≤ ψ ≤ ψ\*+ω (r\*,ψ) lies in K∩M: z falls, ρ = r\* sin ψ < ρ₂, and cos(ω+4·10⁻⁹) ≥ x_a. Let g be the real part of the family times the vector of the dual unit ball with g(ψ\*) = S, I the interval from min(ψ\*,ψ₀) to ψ\*+ω, and Z′ = max|g| on I. With angles measured from the middle of I, 5 (d) and Markov's inequality for P give |g′| ≤ (2·200²/(s k₀)+0.01)Z′ ≤ 1.14·10⁷·Z′, now with s = sin 0.00705; for g = e+cos(ψ/2)·o has g′ = ½cos(ψ/2)·(e′+cos(ψ/2)·o′)−½η·o, and |e′|+k₀|o′| = max|P′(±η)|. The part of I outside [ψ\*,ψ\*+ω] is shorter than J. So Z′ ≤ S+1.14·10⁷J·Z′, and N(r\*,ψ₀) ≥ g(ψ₀) ≥ (1−δ)S with δ = 0.043, and δ = 0.0017 if n₁ ≤ 9.
   (f) *Sum.* Let Y₀ = F₂(V+T) ≥ T. Then (1−δ−10⁻¹²)S ≤ (1+4·10⁻¹⁰)Y₀+(1+3·10⁻⁵)T. If n₁ ≥ 10, F₁ ≥ 1.133; otherwise F₁ ≥ 1.082. In both cases F₁(1−δ) ≥ 1+δ+0.04, so S ≤ F₁Y₀+T, which is at most the bound of Π.
7. *Pieces that stick out of K.* If a piece is needed for the cover, the values at **all** its nodes must be right, also at those outside K, because step 6 uses all of them. A value that is too small at one node can make the bound of the piece too small. By item 8 the needed pieces stay at K, so their nodes have local coordinates below 1+10⁻⁵, and `_model_values` applies: with item 4 at most 1+200uY ≤ 1+2.2·10⁻⁹ for kinds 0 and 1, and 1+5·10⁻¹³ for kind 2. The other pieces can lie farther out: `pieces` can return a piece that has no point of K and sticks out by 0.25 % of the side (width 10⁻¹⁰(ρ₂+z₂), a line of slope 2500, ρ₂+z₂ = 10⁴ sides). There the held values, and so the bound of this piece, may be too small. This does no harm, because the claim is made only for points of K, and each of them lies in a needed piece, whose bound is right. In the maximum of step 7 a superfluous piece can only raise the result, or it stops the run.
8. *The needed pieces stay at K.* A row of kind 0 or 1 is needed if its interval [a,b] holds the coordinate v of a point of K in the mesh cell; all rows of kind 2 count as needed. *Contract of `pieces` (`holds/covers.md`), conclusions (a) and (d), with proof:* the needed rows cover K, their images leave K by at most 66u(ρ₂+z₂), those of kind 2 have local coordinates of modulus ≤ 1+4·10⁻¹³, and halving keeps this. Item 4 adds the rounding in `param_map`.
   *Size of r on them.* It is above 10⁻²⁵, so far above 2⁻¹⁰⁰⁰.
   - Kinds 0 and 1, ρ₁ > 0 or z₁ > 0: this lower side is a multiple of the side of K, so it is ≥ 1.25. By (d) the coordinate falls below it by at most 66u(ρ₂+z₂), and this is less than 10⁻⁹. So r > 1.
   - Kinds 0 and 1, ρ₁ = z₁ = 0: then i ≥ 1 and the inner radius c is at least 0.99·10⁻¹². If lo is the inner circle, r ≥ c up to some u. If lo is the constant 0, then a ≥ c, since c is a mark. If lo is the line, [a,b] lies beyond its crossing with the circle, so v is at least c times the x, or the sine, at the end of the mesh cell that gives the line, up to some u. These are ≥ 10⁻¹² by the same test.
   - Kind 2: hi ≥ 10⁻¹², and the nodes have w ≥ 3·10⁻⁹·hi, since at most 13 halvings of [0,1] are made and the first of at most 147 nodes lies 2.8·10⁻⁵ of the width inside.
9. *One node.* Let p be the point of a node of a needed piece, with Q′ > 0 for kind 2, and V′ the held sum of this line at the node, times 1+10⁻¹² as in the program. Claim: N(p) ≤ V′, or N(p) ≤ V′+7200u·S next to the axis (item 5).
   - *Amplitude.* `amplitudes` gives an error ≤ 2b for each component against A(p); next to the axis 1.02·b against A(r,ψ′), and item 5 for the rest. By `quantities` this holds for the norm over the entries of q, for S with the nine bounds of D, up to u|S′|. This last part is paid by the factor 1+10⁻¹² of v_h if v_h = a_h. For a kept label v_h can be much smaller than a_h; there it is paid by the rest of the phase allowance (2·10⁻¹⁰a_h, of which item 3 uses 0.91·10⁻¹⁰a_h). The held norm of b errs by 8u, and the factor 1+10⁻¹² in ε_h pays it.
   - *Phase:* item 3. *Model:* `_model_rounding` gives 2r_h+10⁻¹⁴⁰, for kind 2 7700uΩ_h less. This and the FLOOR in ε_h pay the 7200uΩ_h of item 5 and the roundings of the sum in ε_h.
   - *Rounding of v_h.* One sum, the modulus 5u, squares, nine terms, a root: ≤ 12u of v_h. Losses below 2⁻¹⁰²² change the root by less than 10⁻¹⁵². The factor 1+10⁻¹² and FLOOR pay both. So |Δ_h(p)| ≤ v_h(1+10⁻¹²)+2ε_h, as held, up to 3u; for a label without model the same with A_h.
   - A label that is not stored in M has A_h = 0; if it is kept, only the model part remains. *Sums:* see "Rounding of the sums".
10. *One piece.* The held bound of a needed piece is ≥ B := (1+9.9·10⁻¹¹)·F₁F₂(V+T)+T, V the largest held sum at its nodes: the cosines of Python, π, products and quotient err by ≤ 13u, the sums by ≤ 1300u, against 1+10⁻¹⁰ and 1+10⁻¹² (9007u). Let Π be a good piece in which S is attained. Let P = P_{n₁}P_{n₂}D, m = max|P| on [−1,1]², and δ₅ = 7200u next to the axis, else 0. At the point of a node |P| ≤ N+T ≤ V+δ₅S+T. By Markov's inequality in each variable |P| at the exact zeros is larger by at most 48²·277.2u·m. So by 2 m ≤ F₁F₂(V+δ₅S+T+48²·277.2u·m), and 1.32·48²·277.2u ≤ 9.4·10⁻¹¹. If δ₅ = 0: S ≤ m+T ≤ (1+9.5·10⁻¹¹)F₁F₂(V+T)+T ≤ B. If δ₅ > 0, the shifts are 213.1u, and 1.32·48²·213.1u ≤ 7.3·10⁻¹¹, 1.32·7200u ≤ 1.1·10⁻¹²: S(1−1.2·10⁻¹²) ≤ (1+7.4·10⁻¹¹)F₁F₂(V+T)+T, and T ≤ F₁F₂(V+T) gives S ≤ B again.
11. *The cell.* S is attained: these are finitely many compact sets, and N is continuous there (t^p_t with p_t < 0 only for i ≥ 1, where r > 10⁻²⁵ by 8). By `pieces` (a) and `_halves` the needed pieces cover K∩M (the origin with every angle v, because the intervals of `_origin_pieces` follow each other without gap and begin at lo = 0). If S is attained in a good piece, S ≤ its bound by 10. Otherwise it is attained at a point of K∩M, which lies in a needed piece that is not good, and S ≤ its bound by 6. The program takes the maximum over all pieces, and superfluous ones only raise it or stop the run. So N ≤ `tot`. If the entry is finite, all numbers in it are finite, because `maximum` and, by L6, `amax` and `clamp_min` hand on "not a number", and sums of numbers ≥ 0 hand on +∞. ∎

**In Lean.** Parts of items 5 and 6 of the Why are in `Audit/Common/`. Item 5 (b) to (f): `AxisReflection.axis_change`, for entries sin^m ψ·H(cos ψ) with m + deg H ≤ 46. Item 6: (a) `BeyondRightAngle.width_48` and `width_9`; (c) `cheb_zeros_bound` (N10 at Chebyshev zeros, proved there) and `nodes_to_interval`; (d) `growth` and `series_tail`; (e) `markov_arc` and `angle_change`; (f) `sum_step`, `factor_10` and `factor_2`. Not in Lean: item 5 (a), item 6 (b), the rest of item 6 (a) (that the piece comes from the last interval and has type II), in item 6 (d) that the radius r\* belongs to a coordinate with θ ≤ 4.9·10⁻⁷, that the amplitudes have the form above, the degree 200 in ψ, and the joining of these steps.

**Used by.** `cell_deviation` (:756).

**Open.** Nothing.

- **[Lean]** One step only. `enclose.contract` (`Audit/models/CellModelsEncloseStep.lean`) is about lines 618-619, 664, 695-716 (also a kept label that is not stored), 723-725 and 729-731. Its node bounds have the factor 1+10u and tiny terms from the floors; the tail, the sums and the bound of a piece hold up to 2⁻¹⁰⁰⁰. `CellModelsEncloseLink.lean` derives the assumptions of the node statements from the conclusions of `amplitudes`, `quantities`, `_model_rounding` and `radial_phase`, with their conditions, for S only. No theorem supplies: λ ≤ 164·10⁻¹³ (the condition of `amplitudes` on which the node statements rest; item 4 of *Why*), |φ| ≤ 400, and the accuracy and position of the node points (items 4, 7, 8). The rest of *Why* is by hand.

## `cell_deviation` (lines 748-758)

**Assumes.**
- `poly` is a state as `StatePolynomials` makes it, from the rows of the stage `bounds_second_model`. *Caller `models/stage.py:110-111`, :124.*
- `box` is the box of a cell of the count, as four doubles, and `model` is the model of the same cell. *Caller `models/stage.py:121-124`: both are looked up with the same key.* That the later stages use the same box: *test `count/models_check.py:117`.*
- All that `enclose` and `models_as_tensors` assume about box, mesh and constants, with the suppliers named there.

**Concludes.** Two outputs: the dictionary of `enclose`, and the numbers of the kept labels. The caller drops the second one.

In the dictionary `tot` is an array [3,3,4]. The first index is the group of labels: 0 for all, 1 for n = 0, 2 for n ≠ 0. The list is the same for all three, the kept labels. So, if `tot`[k,2,q] is finite, for every point of K

`tot`[k,2,q] ≥ Σ c_h|A_{h,q}exp(iw_hφ) − p_{h,q}| over the kept labels of group k + Σ c_h|A_{h,q}| over the other labels of group k,

for q = W, O, S, G in this order.

*What it means for the fields.* The field q of the second model at a point with angles is the real part of Σ c_h A_{h,q}·exp(iw_hφ)·(a number of modulus 1 that depends on h and the angles). The field of the cell model is the same sum with p_{h,q} over the kept labels. So `tot`[0,2,q] bounds the distance of both fields at every point over K and for all angles, and the groups 1 and 2 bound the parts with n = 0 and n ≠ 0. Nothing is concluded for z < 0: every box lies in z ≥ 0 (test `models/exact_checks.py:238`), and no line of `models/stage.py` uses a symmetry.

*How the caller uses it.* `models/stage.py:229-249` tests shape, finite, ≥ 0 and `tot`[·,2,·] > 0. It then multiplies with RN(1+10⁻⁹) and demands that the product is at most the number that the count uses: group 0 for an ordinary cell, groups 1 and 2 for a far cell that is split.

**Computes.** `models_as_tensors`, the sampled sizes, the two sets n = 0 and n ≠ 0, and one call of `enclose`. No own rounding.

**Why.** The groups are disjoint and exact (comparison of whole numbers with 0). Everything else is the conclusion of `enclose` with Λ = the kept labels.

**Used by.** `run` of the stage `cell_models` (`models/stage.py:124`).

**Open.** Nothing of its own. That the kept labels are all labels of the model is not tested here but at `count/models_check.py:119`; without it the last step above, from `tot` to the distance of the fields, fails.

## Other functions

| function | lines | what it is |
|---|---|---|
| `StatePolynomials.raw` | 109-116 | glue: fetches the stored row of a mesh cell, keeps at most six rows; the numbers of the cell are tested at :110 |
| `StatePolynomials.cell` | 118-122 | glue: keeps the prepared mesh cells; prepares a new one with the range monitor on |
| `cells_of_points` | 245-256 | part of `_sampled_deviation`: sorts sample points into mesh cells |
| `orthonormal_legendre.on` | 263-265 | part of `orthonormal_legendre`: one side of the box |
| `symmetric_part` | 270-273 | part of `quantities`: (M + Mᵀ)/2 |
| `_card_range` | 292-293 | glue: the numbers 0 to n−1 on the card |
| `_sampled_deviation` | 326-366 | proposal: sizes of the deviation at sample points. They enter only the tolerance at :601. A finite size, however wrong, does no harm, because `_truncation` returns the tail that is really missed (:557). If NaN is handed on, a size NaN gives NaN degrees, and :619 stops. For +∞ see `_truncation`, the item on `amax`. So the order in which `einsum` takes its three factors at :362 (L2) does not matter here. Called at :752 as `sampled_deviation` (:369), with the monitor off |
| `_primitive_bounds.column` | 392-393 | part of `_primitive_bounds`: picks the numbers of the chosen pieces |
| `primitive_bounds` | 447 | `_primitive_bounds` with the range monitor off |
| `_log_power_bound` | 450-452 | part of `majorants`: step 2 |
| `_chebyshev_zeros` | 519-521 | part of `enclose`: step 3, the zeros cos(π(k+½)/m) |
| `_grid` | 524-526 | proposal: numbers of nodes; m_i > n_i is tested at :662, and the factor F is computed from the m_i that are used |
| `_half_angle_cos` | 529-530 | part of `enclose`: step 6, cos(πn/(2m)) |
| `_by_group` | 561-563 | part of `enclose`: sums over kept, other and all labels; enters only outputs that nobody reads, and the test :739 |
