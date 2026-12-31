# bounds/second_model_suprema.py

The second model Wˢ is a velocity field in ℝ³. It is a finite sum over labels (n,l) of an amplitude, which depends on the distance to the origin and on the polar angle, times a phase in two further angles.
On each cell of a mesh the amplitudes are given as a known factor times a polynomial with computed coefficients and a bound of the error (`bounds/cell_polynomials.py`).
This file computes, on each piece of a finer mesh, upper bounds for |Wˢ|, for its vorticity ω, for ∇ω, for the largest eigenvalue and the norm of the symmetric part of ∇Wˢ, for Wˢ in a moving frame, and for each single amplitude.
Method: values at Chebyshev points and at equally spaced angles, a factor that passes from the samples to all points, and a bound of what a polynomial of the chosen degree misses.
The results are stored by `bounds/stage.py:78` and `:104`. They go into the weights (`weights/tail.py:77-149`), the exterior region (`exterior/labels.py:144-174`), the plane (`plane/admissible_charge.py:90-101`), the numbers `sup_S` and `sup_curl` (`bounds/second_model_summary.py:28-51`; `final.py:112` reads the first) and the comparisons in `checks/clauses.py:526-535`, `:629-665`, `:857-868`.
**State.** Every contract has its proof, by hand. The proofs of `chebyshev_values`, `extreme_eigenvalues` and `_sub_cell_suprema` have had a second reader (29 December 2026), who changed steps 3 and 5 of the last one so that they need the cosine of NumPy only to 100u. A third reader (29 December 2026) checked this new text, that is steps 3 and 5 and `chebyshev_zeros`, line by line against the source and found it right; only two reasons were added. The assumption on cuBLAS (*Library*) and the parts of steps 0, 4 and 6 that use it were changed after these readings. They were read again on 30 December 2026, with the whole proof of `_sub_cell_suprema`: no error. In Lean (`Audit/bounds/second_model_suprema.lean`): `_up`, `ellipse_arcs`, `bernstein_radius`, `_floor_at_zero`, `t_bounds` and `theta_bounds` (each for one sub-cell), `chebyshev_values`, `chebyshev_zeros`, `extreme_eigenvalues` (for one matrix), the angles of `_Cell.__init__` (:238-241) and one step of `suprema_of_rows`. For `_sub_cell_suprema` the contract is in Lean for all outputs (`Audit/bounds/SubCellFull.lean`), under hypotheses that stand for the majorants of step 1 and the rounding of the values in steps 4, 6, 8, 10 and 11 (see *In Lean* in its section). No Lean yet: `power_bound` (it stands in the definition of `_sub_cell_suprema`, with no theorem of its own), `potential_grid`, `merge_rows`, `check_suprema`. No fault. The facts about libraries (L1, L5, L6, L7, L10, N11) are settled in `Audit/Common/Assumptions.md`, section 8. Of its products of cuBLAS (`_sub_cell_suprema`) only the statement (B) is used (see *Library* there). For (B) see `Audit/Common/Assumptions.md`, section 5, row "Matrix products": for the certified run it was checked for every number of these products (`checks/cublas/`: script, proof by hand, result: passed); for another run it is assumed, supported by trials (P4).

## Notation (used by all sections)

- Words and suppliers as in `Audit/Common/Words.md`; "L7" and the like are the entries of `Audit/Common/Assumptions.md`, section 8. Two letters are used otherwise here: λ is an eigenvalue, η a coordinate.
- Tests that stand in a later stage (`weights/tail.py`, `defect/ranges.py`, `checks/`) are *later tests* (`Words.md`, section 4). Those that supply an assumption look only at the stored grids, labels and exponents and at the data file, never at the bounds made here, so there is no circle. (The tests that read the bounds, for example `weights/tail.py:85, 92-94`, only refuse NaN, infinite and negative numbers.)
- u = 2⁻⁵³. RN is rounding to nearest. c₊ = RN(1+10⁻¹²) = 1+9008u. "Raised" means: multiplied by c₊ in double arithmetic, as in `_up`.
- t = r/(r+L₀) ∈ [0,1], where r is the distance to the origin; s = 1−t; θ ∈ [0,π/2] is the polar angle and x = cos θ. d(t) = L₀²t² + r_c²s². The angles are a₁, a₂. A label (n,l) has j₁ = n−l and j₂ = l. c_h = 1 for the label (0,0), otherwise 2 (only one label of each pair ±(n,l) is listed).
- There are 24 components in four *parts* p: W (3), ω (3), ∇W (9), ∇ω (9). On a *mesh cell* [t0,t1]×[x0,x1] the amplitude of label h and component c is A = t^p_t · s^p_s · d^(−p_d) · (sin θ)^(2p_q) · P(ξ,η), with P(ξ,η) = Σ C_ab T_a(ξ) T_b(η). Here T_k is the Chebyshev polynomial, and ξ, η ∈ [−1,1] are t and x, scaled to the cell.
- *Scaled* amplitude: Â = L₀^o₃ · t^o₁ · s^o₂ · A, with (o₁,o₂,o₃) = (−1,−1,0) for W, (0,−2,1) for ω and ∇W, (1,−3,2) for ∇ω. The scaled field is F_p(t,θ,a₁,a₂) = Σ_h c_h Re(Â_(h,p) e^{i(j₁a₁+j₂a₂)}). So |Wˢ| = t·s·|F_W|, |ω| = s²|F_ω|/L₀, |∇Wˢ| = s²|F_∇W|/L₀, |∇ω| = s³|F_∇ω|/(L₀²t).
- |·| is the Euclidean norm of the vector of components (for matrices the Frobenius norm); |·|_op is the operator norm.
- A *sub-cell* is [ta,tb]×[ha,hb], an interval in t times an interval in θ.
- E_ρ is the ellipse with foci ±1 and half axes a_ρ = (ρ+1/ρ)/2 and b_ρ = (ρ−1/ρ)/2. On and inside E_ρ we have |T_k| ≤ ρ^k. The program uses seven values: 1.35, 1.7, 2.3, 3.2, 5, 8, 14.
- a = β_c/(2m) is the speed of the frame, as a double.
- "Not a number" is written NaN. A failed test means that the call returns nothing. Nobody catches this: `bounds/stage.py:71-78` has only a `finally`, and the unit is not stored.
- *Range monitor*: it runs from `bounds/stage.py:70` to `:75`. It counts an event if a watched operation (product, quotient, power, exponential, complex modulus, sine, matrix product) gives a modulus below 2⁻¹⁰⁰⁰ from factors that are not zero. The count must be 0 (`check_suprema`, test :840). For a complex result it looks at the modulus only: one part can have lost all its digits. It says nothing about differences, infinity and NaN. It does not look at the modulus of a real number (`arith/range_monitor_torch.py:427-428`), so it gives no lower limit for one. No proof here takes such a limit from it: the moduli at :200 have their own number test (:201), and those at :655 are exact; the lower limit 10⁻¹⁰⁰ in step 9 comes from test :845. It does not watch the lines 202-213, 377-391, 405-407 and 554-558, **nor the functions while they are called from there**: `amplitudes` (360-374) with `chebyshev_values` from :380, `choose_degree` (393-403) from :406-407, `rss` from :381-389 and :397-399, `geo` and `cheb_tail` from :396. All these calls serve proposals only.
- In NumPy code the same monitor module makes an underflow in a product or quotient an exception, which stops the unit. **This is not so for the modulus of a complex array** (:80, 113, 122, 123, 157, 161; `Assumptions.md`, section 4). For these six lines the monitor is not a supplier. For :80 see Why of `bernstein_radius`; for the other five the sizes are shown under Why of `t_bounds` and `theta_bounds`.

## `_up` (lines 56-57)

**Assumes.**
- Nothing about size. The argument v is a double, or an array of doubles, and is ≥ 0, +∞ or NaN. *Caller: at all call sites (:74, :81, :82, :96, :115-135, :145, :155-169) v is a modulus, a width, a maximum of such numbers, or a quotient or root of them.*

**Concludes.** One output v′ = RN(v·c₊), for each entry.
1. v′ ≥ v.
2. v′ ≥ (1+9006u)·v if v ≥ 2⁻¹⁰²¹. So v ≥ (1−9000u)·y implies v′ ≥ y, for each real y ≥ 0.
3. +∞ stays +∞ and NaN stays NaN.

**Computes.** The product, rounded once.

**Why.** v·c₊ ≥ v, v is a double, and RN is monotone; this gives 1. For 2 the product has relative error ≤ u, and (1+9008u)(1−u) ≥ 1+9006u. Then (1+9006u)(1−9000u) ≥ 1. ∎

**Lean.** `_up.contract` and `_up.le`, for one entry: conclusions 1 to 3. The bound with y in conclusion 2 is stated for a finite result v′ only; for v′ = +∞ it is clear.

**Used by.** `ellipse_arcs` (:74), `bernstein_radius` (:81, :82), `t_bounds` (:96, :115, :116, :118, :120, :124, :131-135), `theta_bounds` (:145, :155, :160, :161, :164, :167-169).

**Open.** Nothing.

## `ellipse_arcs` (lines 64-74)

**Assumes.**
- ρ is one of the seven numbers of the notation, and the number of arcs is 32. *Caller: `t_bounds` (:107) and `theta_bounds` (:151) loop over the constant list (:25) and use the default 32.*
- NumPy's real sine and cosine have an error of at most 1000u. *Specification: L7; source of NumPy 2.5.5 and manual of the GNU C library (≤ 3u).* The reserve below allows 10⁵ times more.

**Concludes.** Two outputs: 32 complex numbers w_k and one double q. Every point of the upper half of the curve E_ρ (imaginary part ≥ 0) has distance ≤ q − 4.9·10⁻⁶·a_ρ to at least one w_k.

**Computes.** w_k = a_ρ cos φ_k + i·b_ρ sin φ_k with φ_k = (k+½)π/32, and q = a_ρπ/64, raised.

**Why.** Let φ be the parameter of a point of the upper half. Some φ_k has |φ−φ_k| ≤ π/64. The distance of the two points is at most 2a_ρ sin(π/128), because b_ρ ≤ a_ρ. And π/64 − 2 sin(π/128) ≥ 4.92·10⁻⁶. The rounding errors of w_k and q are below 2000u·a_ρ. ∎

**Lean.** `ellipse_arcs.contract`: for 32 arcs and every finite double ρ in [1,14] the outputs are finite and the conclusion above holds; it also bounds q and the two parts of each w_k in terms of a_ρ. The error of NumPy's sine and cosine is an assumption.

**Used by.** `t_bounds` (:107), `theta_bounds` (:151).

**Open.** Nothing.

## `bernstein_radius` (lines 77-82)

**Assumes.**
- The arguments are arrays of complex doubles c and doubles r ≥ 0. *Caller: `t_bounds` (:114), `theta_bounds` (:159); r is a width times a positive number.* The numbers c and r are taken as exact; what they enclose is the caller's matter.
- The modulus of a complex array has relative error ≤ 1000u if it is ≥ 10⁻¹⁵⁰. *Specification: L7; source of NumPy 2.5.5 (≤ 3.25u).* For a smaller modulus the computed value is ≥ 0, and that is all the conclusion needs. That ℓ is finite, which Lean proves for `t_bounds` and `theta_bounds`, needs also: it is ≤ 2·10⁻¹⁵⁰. *Specification: L7 (below 2⁻¹⁰²² an absolute error ≤ 2η).*

**Concludes.** One output, an array of numbers ℓ ≥ 1 (or NaN if an argument is NaN). For all complex z with |z−c| ≤ r and all k ≥ 0: |T_k(z)| ≤ ℓ^k. If the arithmetic overflows, ℓ = +∞, and the statement still holds.

**Computes.** H = (|c−1|+|c+1|)/2 + r; h = max(H raised, 1); ℓ = h + √(h²−1), raised.

**Why.** |z−1|+|z+1| ≤ 2H, so z lies on or inside the ellipse with foci ±1 and sum of half axes H+√(H²−1), and there |T_k| is at most the k-th power of this sum. H ≥ 1 always. H is raised *before* 1 is subtracted, so h²−1 ≥ H²−1 + 15000u (9008u from raising, at most 1000u lost in the moduli, twice); this pays the rounding of h² and of the difference, also near H = 1. Digits lost by a very small modulus do not matter. |c−1|+|c+1| ≥ 2, so at most one of the two moduli is below 10⁻¹⁵⁰. The sum then becomes too small by at most this modulus, which is far below the reserve of 15000u. (If digits are lost only below 2⁻¹⁰²², as in the source of NumPy, the loss is below 2⁻¹⁰²¹.) A sum that is too large does no harm. The last raise pays the root and the sum. ∎

**Lean.** `bernstein_radius.contract`, for one entry: if ℓ is finite, then c and r are finite, ℓ ≥ 1 and |T_k(z)| ≤ ℓ^k for all k and all z with |z−c| ≤ r, with the modulus of NumPy as an assumption. For a result that is not finite nothing is claimed, and it is not stated that ℓ is "not a number" only if an argument is.

**Used by.** `t_bounds` (:114), `theta_bounds` (:159).

**Open.** Nothing.

## `_floor_at_zero` (lines 85-88)

**Assumes.**
- The argument is a matrix of doubles with at least one column. *Caller: `t_bounds` (:118, :120, :123 twice), `theta_bounds` (:164), always 32 columns.*

**Concludes.** One output, for each row a double g ≥ 0, never NaN. If γ ≥ 2⁻¹⁰⁰⁰ is a real number and some entry of the row is ≤ (1+9000u)γ, then g ≤ γ. If some entry of the row is ≤ 0 or NaN, then g = 0. The callers take 1/g, and 1/0 = +∞ there (division by zero is allowed at :105 and :149).

**Computes.** g = RN(max(μ,0)/c₊), where μ is the least entry of the row.

**Why.** NumPy's minimum hands on NaN, and "NaN > 0" is false, so then g = 0. Otherwise μ/c₊ ≤ γ(1+9000u)/(1+9008u) ≤ γ(1−7u), and one rounding does not pass γ. ∎

**Lean.** `_floor_at_zero.contract`, for one row: all conclusions above. That NumPy's minimum hands on "not a number" is part of the model of the minimum.

**Used by.** `t_bounds` (:118, :120, :123), `theta_bounds` (:164).

**Open.** Nothing.

## `t_bounds` (lines 91-137)

**Assumes.**
- [ta,tb] ⊂ [t0,t1] ⊂ [0,1] for each sub-cell, and ta < tb. *Caller: `_sub_cell_suprema` (:297), from `_Cell.__init__`.*
- (tb−ta)/2 ≥ 1.25·10⁻⁷. *Test :413-415 in the caller. It stands after the call, but before any result is returned.* A pass means κ < 10⁻⁶, and κ ≥ 8·10⁻¹⁵·n_t²/least half width with n_t ≥ 4. NaN fails.
- 10 ≤ L₀ ≤ 100 and 10 ≤ r_c ≤ 200. *Data check `defect/ranges.py:74-76`, run for the second model at `defect/ranges.py:298`; `checks/side_conditions.py:287` checks that the doubles used here are these numbers.*
- The modulus of a complex array has relative error ≤ 1000u, and a modulus below 10⁻¹⁵⁰ is computed as at most 2·10⁻¹⁵⁰. *Specification: L7; source of NumPy 2.5.5 (≤ 3.25u).*
- A complex array divided by a real array or number (:112, :114) has in each part a relative error ≤ 4u, and an absolute error ≤ η near 0. *Specification: L7; source of NumPy 2.5.5 (≤ 2u+u²).* The divisors are half widths, between 10⁻⁷ and 1. The same bound is assumed at :100, where a complex number of Python is divided by the float c₂. This is Python's own quotient, one division in each part, as the imaginary part of the divisor is 0 (*source of CPython 3.13, `Objects/complexobject.c`, `_Py_c_quot`*).

**Concludes.** Two outputs. The first is a table with six arrays (7 ellipses × sub-cells), the second has six arrays (sub-cells). Let T(z) = (ta+tb)/2 + z·(tb−ta)/2, let D_ρ be the closed region bounded by E_ρ, and let mid and half be the centre and half width of [t0,t1]. For all z ∈ D_ρ, with T = T(z):
1. `t_up` ≥ |T| and `s_up` ≥ |1−T|;
2. `t_inv` ≥ 1/|T|, `s_inv` ≥ 1/|1−T|, `d_inv` ≥ 1/|d(T)|, or the entry is +∞;
3. |T_k((T−mid)/half)| ≤ `ellR`^k for all k ≥ 0.

The second output has the same meaning for real T ∈ [ta,tb]; `t_inv` = +∞ if ta = 0, and `s_inv` = +∞ if tb = 1. Its entry `ellR` is read by nobody. No entry is NaN.

**Computes.** Let g be the centre and σ the raised half width of the sub-cell, and (w_k,q) the result of `ellipse_arcs`. Z_k = g+σw_k and R = σq (Z_k are points, T_k stays the Chebyshev polynomial).
- `t_up` = max(|Z_k|+R), raised. `s_up` likewise with 1−Z_k.
- `t_inv` = 1/`_floor_at_zero`(|Z_k|−R), raised, if g−σa_ρ(1+10⁻⁹) > 0, otherwise +∞. `s_inv` likewise, if g+σa_ρ(1+10⁻⁹) < 1.
- d(T) = c₂(T−π₀)(T−π̄₀) with c₂ = L₀²+r_c² and π₀ = r_c(r_c+iL₀)/c₂. `d_inv` = 1/(c₂g₁g₂), raised, where g₁, g₂ are the results of `_floor_at_zero` for the distances to π₀ and π̄₀ — if z₀ = (π₀−g)/σ satisfies |z₀−1|+|z₀+1| > 2a_ρ(1+10⁻⁹), otherwise +∞.
- `ellR` = max_k of `bernstein_radius`((Z_k−mid)/half, R/half).
- On the interval: tb, 1−ta, 1/ta, 1/(1−tb), and 1/d at the point of [ta,tb] that is nearest to Re π₀; all raised.

**Why.** By symmetry the upper half of the curve is enough. Raising σ only makes the region larger. Each point of the curve is within R − 4.9·10⁻⁶a_ρσ of some Z_k, for exact Z_k. This reserve is above 5000u. The rounding of g, σ, Z_k and of the differences costs less than 100u(1+a_ρσ) in absolute size, and the moduli, which are at most 1.5+a_ρσ, cost 1000u times their size; together this is below the reserve. The maximum principle gives 1 and 3. For 2, the inverse is analytic inside if the zero lies outside. If the zero lay inside or on the curve and all distances were positive, it would be more than 5000u away from the curve, and then the test on the half axes or on the foci fails in spite of rounding. No modulus here is lost as a very small number, and this does not rest on the monitor. The half width is ≥ 1.25·10⁻⁷ and b_ρ·sin(π/64) ≥ 0.0149, so each Z_k has an imaginary part ≥ 1.8·10⁻⁹. This settles Z_k and 1−Z_k (:113). The moduli at :80 (from :114) need no such argument, see `bernstein_radius`. At :122 the imaginary part of z₀ is that of π₀, r_cL₀/c₂ ≥ 0.04, divided by σ ≤ 1. At :123 a double of modulus ≥ 0.009 is subtracted from each part, so the difference is 0 or ≥ 10⁻¹⁹. Nothing comes near 2⁻¹⁰²². ∎

**In Lean** (`Audit/bounds/second_model_suprema.lean`). `t_bounds.contract`, for one sub-cell: conclusions 1 to 3 for each of the seven ellipses (ρ is the nearest double) and every z of its region; the same on the interval; `t_inv` = +∞ at ta = 0 and `s_inv` = +∞ at tb = 1; also that `ellR` is finite. `t_bounds.exists_result`: there is a result. An example meets the assumptions. *Assumed:* the items under Assumes (`t_bounds.Arguments`, and the models of the library operations), that NumPy's cosine and sine in `ellipse_arcs` have an error of at most 1000u (the contract of `ellipse_arcs` is proved from this), that NumPy's minimum hands on NaN, and 1/(+0) = +∞. *Left out:* the stacking of the sub-cells into arrays. That test :413-415 stands after the call is not modelled.

**Used by.** `_sub_cell_suprema` (:297).

**Open.** Nothing.

## `theta_bounds` (lines 140-171)

**Assumes.**
- 0 ≤ ha < hb ≤ π/2+10⁻¹² and 0 ≤ x0 < x1 ≤ 1. *Caller: `_sub_cell_suprema` (:298), from `_Cell.__init__`.*
- x1−x0 ≥ 10⁻²⁰. *Caller: the half width of a mesh cell is ≥ 3.6·10⁻⁹, see "Mesh cells not too thin" at `_sub_cell_suprema`.* `x0 < x1` alone is not enough: for x0 = 0 and x1 = η the computed half width is 0, the quotients are not finite, and the assumptions here say nothing about `ellR`.
- (hb−ha)/2 ≥ 2.5·10⁻⁷. *Test :413-415, as in `t_bounds`; here κ ≥ 1.6·10⁻¹⁴·n_x²/least half width and n_x ≥ 4.*
- Complex sine, cosine and modulus of arrays, the real cosh, and the real sine and cosine (:167-169) have relative error ≤ 1000u. *Specification: L7; source of NumPy 2.5.5 and manual of the GNU C library (≤ 14u); for cosh on processors with AVX512 only two trials for the certified run (≤ 1.51u).*
- A modulus below 10⁻¹⁵⁰ is computed as at most 2·10⁻¹⁵⁰, and a complex array divided by a number (:159) has in each part a relative error ≤ 4u, and an absolute error ≤ η near 0, as in `t_bounds`. *Specification: L7.*
- The real sine of a number in [0,3] is not below 0 (:167-168). *Specification: L7.*

**Concludes.** Two outputs, both with four arrays. Let Θ(z) = (ha+hb)/2 + z·(hb−ha)/2. For all z ∈ D_ρ, with Θ = Θ(z), mid and half for [x0,x1]:
1. `q_up` ≥ |sin Θ| and `x_up` ≥ |cos Θ|;
2. `q_inv` ≥ 1/|sin Θ|, or +∞;
3. |T_k((cos Θ−mid)/half)| ≤ `ellR`^k for all k ≥ 0.

In the second output `q_up`, `q_inv` and `x_up` have the same meaning for real Θ ∈ [ha,hb], with `q_inv` = +∞ if ha = 0. Its entry `ellR` is 1+10⁻⁹, and conclusion 3 is not claimed for it: no assumption here puts cos Θ into [x0,x1]. Its entries `ellR` and `x_up` are read by nobody. No entry is NaN.

**Computes.** Θ_k = g+σw_k and R = σq, with g, σ, w_k, q as in `t_bounds`. The disc |Θ−Θ_k| ≤ R is mapped by sin and by cos into a disc of radius R′ = R·cosh(|Im Θ_k|+R), raised. Then
- `q_up` = max(|sin Θ_k|+R′), `x_up` = max(|cos Θ_k|+R′), both raised;
- `q_inv` = 1/`_floor_at_zero`(|sin Θ_k|−R′), raised, if g−σa_ρ(1+10⁻⁹) > 0 and g+σa_ρ(1+10⁻⁹) < π, otherwise +∞;
- `ellR` = max_k of `bernstein_radius`((cos Θ_k−mid)/half, R′/half+10⁻¹⁴).
- On the interval: sin at min(hb,π/2), plus 10⁻³⁰⁰; 1/sin(ha); cos(ha); all raised.

**Why.** The derivatives of sin and cos are bounded by cosh of the imaginary part. The rest is as in `t_bounds`: the reserve in R is at least 4.9·10⁻⁶a_ρσ > 10000u, it is multiplied by the same cosh as the size of the values, and so it pays errors of thousands of u. The zeros of sin near D_ρ are 0 and π. No modulus is lost as a very small number, and this does not rest on the monitor. |Im Θ_k| ≥ 2.5·10⁻⁷·0.0149 ≥ 3.7·10⁻⁹, and |sin Θ_k|, |cos Θ_k| ≥ sinh|Im Θ_k| (:157, :161). The moduli at :80 (from :159) need no such argument, see `bernstein_radius`. ∎

**In Lean** (`Audit/bounds/second_model_suprema.lean`). `theta_bounds.contract`, for one sub-cell: conclusions 1 to 3 for each of the seven ellipses and every z of its region; on the interval the bounds `q_up`, `x_up` and `q_inv`; `q_inv` = +∞ at ha = 0; also that `ellR` of the table is finite. `theta_bounds.exists_result`: there is a result. An example meets the assumptions. *Assumed:* the items under Assumes (`theta_bounds.Arguments`, where the half width is ≥ 2.5·10⁻⁷, and the models of the library operations), that NumPy's cosine and sine in `ellipse_arcs` have an error of at most 1000u, that NumPy's minimum hands on NaN, and 1/(+0) = +∞. *Left out:* the stacking of the sub-cells into arrays.

**Used by.** `_sub_cell_suprema` (:298).

**Open.** Nothing.

## `power_bound` (lines 174-178)

**Assumes.**
- U ≥ |z| and I ≥ 1/|z| for a complex number z, with 1/0 = +∞, and U is finite; e is an integer with |e| ≤ 23. *Caller: `prefactor_bounds` inside `_sub_cell_suprema` (:327, :328, :332), from `t_bounds` and `theta_bounds`; the exponents are discussed at `_sub_cell_suprema`.*
- The power on the card has relative error ≤ 5u. *Specification: L5; source of PyTorch 2.9.1 with the CUDA table for `pow`.* (The factor 1+10⁻⁵ of the caller would pay 10⁹u.) w⁰ = 1 also for w = +∞. *Specification: IEEE 754.*

**Concludes.** One output, a number ≥ (1−5u)·|z|^e, or +∞. It is not NaN.

**Computes.** U^e if e ≥ 0, otherwise I^(−e). The program forms both powers with the exponent cut off at 0 and then selects one.

**Why.** Both powers are increasing in the base. The unselected power is w⁰ = 1. ∎ The loss of 5u is paid by the caller: `ellipse_majorants` multiplies by at least 1+10⁻⁵ (:351).

**Used by.** `_sub_cell_suprema` (:327, :328, :332).

**Open.** Nothing.

## `chebyshev_values` (lines 181-187)

**Assumes.**
- |y| ≤ 1+4·10⁻⁶ for all entries y. *Caller: `amplitudes` inside `_sub_cell_suprema` (:364, :365).* The nodes in t lie in the mesh cell. The interval [ha,hb] is larger than the true one by at most 3.5·10⁻¹³ at each end, and its half width is ≥ 2.5·10⁻⁷ by test :415; so cos leaves [x0,x1] by at most 3·10⁻⁶ times the half width h_x of the mesh cell (step 1 of the proof there). To this comes the rounding of y: at most (t1/h_t+4.1)u in t and (6/h_x+4.1)u in x (step 4 there). It is below 2·10⁻⁷, because h_t ≥ 1.25·10⁻⁷ and h_x ≥ 3.6·10⁻⁹ (see "Mesh cells not too thin" at `_sub_cell_suprema`; test :415 alone does not give the second).
- 1 ≤ n ≤ 100. *Test `bounds/cell_polynomials.py:268` (both numbers of nodes together ≤ 100); `bounds/cell_polynomials.py:325` compares the degrees with them.* n = 1 is allowed: the list is cut to its first n entries. For n = 0 the program stops.

**Concludes.** One output: the array has one new last axis of length n, and entry k is a double within 2u·k² of T_k(y).

**Computes.** The recursion T_(k+1) = RN(RN(2y·T_k) − T_(k−1)), starting with 1 and y.

**Why.** Let cosh v = 1+4·10⁻⁶. Then v ≤ √(8·10⁻⁶), as cosh v − 1 ≥ v²/2. For |y| ≤ cosh v and k ≤ 99 we have |T_k(y)| ≤ cosh(kv) ≤ cosh(0.2801) < 1.0395. For the polynomials U_k of the second kind |U_(k−1)(y)| ≤ sinh(kv)/sinh(v) ≤ k·sinh(0.2801)/0.2801 < 1.0132k.
The columns k = 0 and 1 are exact. Let the claim hold up to k. Then the stored T′_j have |T′_j| ≤ 1.0396 for j ≤ k. 2y is exact. The product is ≤ 2.0793 in size, so its rounding costs ≤ 2.0793u + 2⁻¹⁰⁷⁵; the difference is ≤ 1.0396 in size and costs ≤ 1.0396u. So step k makes a new error δ_k ≤ 3.12u + 2⁻¹⁰⁷⁵. The error e_k = T′_k − T_k(y) satisfies e_(k+1) = 2y·e_k − e_(k−1) + δ_k with e_0 = e_1 = 0. Hence e_k = Σ_(j=1)^(k−1) U_(k−1−j)(y)·δ_j, and |e_k| ≤ 1.0132·(k(k−1)/2)·(3.12u + 2⁻¹⁰⁷⁵) ≤ 1.59u·k(k−1) < 2u·k². ∎

**Lean.** `chebyshev_values.contract`, for one entry y: the conclusion above under the two assumptions above. That the caller keeps |y| ≤ 1+4·10⁻⁶ is not in Lean, and the shape of the array is not modelled.

**Used by.** `_sub_cell_suprema` (:364, :365).

**Open.** Nothing.

## `chebyshev_zeros` (lines 190-193)

**Assumes.**
- 10 ≤ m ≤ 513. *Caller: `_sub_cell_suprema` (:378, :379 with m = 10; :428, :429 with m = 8n+1 and 4 ≤ n ≤ 64).*
- NumPy's real cosine has an error of at most 100u. *Specification: L7, which names this line; source of NumPy 2.5.5 and manual of the GNU C library (≤ 3u).* An error of 140u would still do.

**Concludes.** One output, an increasing array y_0,…,y_(m−1) with |y_i + cos((2i+1)π/(2m))| ≤ 105u. The exact values are the zeros of T_m. All |y_i| < 1.

**Computes.** The formula above; the argument φ has relative error ≤ 2.4u (the double nearest to π, one product, one quotient).

**Why.** The error of φ moves the cosine by at most 2.4u·φ·sin φ, and φ·sin φ < 1.82 on [0,π]; the library adds 100u. The last zero is at distance ≥ 4.6·10⁻⁶ from 1, and two neighbours are ≥ 3·10⁻⁵ apart. ∎ Steps 3 and 5 of `_sub_cell_suprema` count with the 105u above; they use 2.83κ of the 4κ in the factor 1+4κ.

**Used by.** `_sub_cell_suprema` (:378, :379: only for proposals; :428, :429: the nodes).

**Open.** Nothing.

## `extreme_eigenvalues` (lines 196-213)

**Assumes.**
- The argument is a list of six arrays of doubles of one shape: the entries S₁₁, S₁₂, S₁₃, S₂₂, S₂₃, S₃₃ of real symmetric 3×3 matrices. *Caller: `_sub_cell_suprema` (:569, :598, :604), always through `sym_part` (:503-505).*
- Square root and the quotient of two arrays are correctly rounded; an array divided by a number (here 3 and 6) is rounded twice. The power 2 of an array is one rounded product (L5). cos and arccos on the card are wrong by at most 2 units in the last place, that is by a relative error ≤ 5u. *Specification (`Audit/Common/Assumptions.md`, sections 1, 3 and 5); that PyTorch uses these functions of the card is N11; source of PyTorch 2.9.1.*
- The cut-off function of PyTorch hands on "not a number". *Specification: `Audit/Common/Assumptions.md`, section 8, L6; source of PyTorch 2.9.1.*

**Concludes.** Outputs: two arrays λ⁺, λ⁻, and possibly one event in the range monitor. For each matrix S let M = |S|_op. If λ⁺ is finite, then |λ⁺ − (largest eigenvalue)| ≤ 5.3·10⁻⁸·M + 10⁻¹³⁹. The same holds for λ⁻ and the smallest eigenvalue. No bound on the size of S is needed: λ⁺ and λ⁻ are both finite or both not; if not, λ⁺ is +∞ or NaN and λ⁻ is −∞ or NaN. NaN in S gives NaN, provided that the cut-off function of PyTorch hands on NaN (L6; source of PyTorch 2.9.1). The event is noted if the largest modulus of *all* entries of the call is positive and below 10⁻¹⁰⁰; one small matrix among larger ones is not noted.

**Computes.** For S with trace 3μ let B = (S−μI)/p with p = max(√(tr((S−μI)²)/6), 10⁻³⁰⁰), and φ = arccos(det(B)/2)/3, where det(B)/2 is cut to [−1,1]. Then λ⁺ = μ+2p·cos φ and λ⁻ = μ+2p·cos(φ+2π/3). The range monitor is off in these lines.

**Why.** A prime marks a stored number; "≤ ku" includes products of errors.

*The formula.* Let μ = tr(S)/3, p² = tr((S−μI)²)/6 and, for p > 0, B = (S−μI)/p. Then tr B = 0, tr B² = 6, and the characteristic polynomial of B is λ³ − 3λ − det B. For λ = 2cos ψ it is 2cos 3ψ − det B. So |det B| ≤ 2, and with φ = arccos(det(B)/2)/3 ∈ [0,π/3] the eigenvalues are 2cos φ (the largest), 2cos(φ+2π/3) (the smallest) and 2cos(φ−2π/3). For p = 0 all eigenvalues of S are μ. Also p ≤ 2M/3: 6p² is a convex function of the eigenvalues in [−M,M], so it is largest at a corner, and there it is 0 or (8/3)M².

*Values that are not finite.* If μ′ = ±∞ or NaN, a difference S_ii−μ′ is infinite or NaN, so p′ is +∞ or NaN, S₁₁−μ′ divided by p′ is NaN, and both results are NaN. If μ′ is finite and p′ = +∞, each entry of B′ is 0 or NaN; so det′ is 0 or NaN, φ′ is π/6 or NaN, and the results are +∞ and −∞, or NaN. If p′ is NaN, so are both results; this is the case if S₁₂, S₁₃ or S₂₃ is NaN. If μ′ and p′ are finite, all entries of S are finite and p′ ≤ 10¹⁵⁴. Then the results are finite, unless det′ is NaN; then both are NaN. (With a very small p′ the products in det′ can overflow. If det′ is ±∞ it is cut to ±1; step 2 allows every φ′.) From now on both results are finite.

*Example with squares that underflow.* For matrices with entries near 10⁻¹⁷⁰ the squares underflow, p becomes 10⁻³⁰⁰, and the determinant can be ∞−∞. Then the result is NaN and claims nothing. Example: (S₁₁, S₁₂, S₁₃, S₂₂, S₂₃, S₃₃) = (1, 1, 1, 1, 1, −2)·10⁻¹⁷⁰. The trace is 0, all entries divided by p are ±10¹³⁰ or −2·10¹³⁰, and the three terms of the determinant are −3·10³⁹⁰, +3·10³⁹⁰ and 0 in exact numbers, held as −∞, +∞ and 0.

*Step 1, mean and p.* The two sums lose ≤ 5uM, the quotient by 3 loses 2.01uM: |μ′−μ| ≤ 3.7uM+2⁻¹⁰⁷⁴. Let S₀ = S−μ′I without rounding, and p₀² = tr(S₀²)/6 = p² + (μ′−μ)²/2. Each stored entry of S₀ has relative error ≤ u, also when it is very small. The squares lose 3u, the sums 5u, the quotient by 6 2.01u, half of this and the root give |p′−p₀| ≤ 6.1u·p₀; lost very small squares change p₀² by at most 2⁻¹⁰⁷¹, so p′ by at most 10⁻¹⁶¹; and p′ ≥ 10⁻³⁰⁰.

*Step 2, small p.* Let p₀ ≤ 1000uM + 10⁻¹⁵⁰. The eigenvalues are within 2p ≤ 2p₀ of μ. The results are within 2p′(1+10u) + 2uM of μ′. The difference is ≤ 4.1p₀ + 6uM + 10⁻¹⁵⁰ ≤ 5·10⁻¹³M + 10⁻¹⁴⁹.

*Step 3, the determinant.* Let p₀ > 1000uM + 10⁻¹⁵⁰. Now p₀² > 10⁻³⁰⁰, the lost squares count for less than 0.1u, and |p′−p₀| ≤ 6.2u·p₀. Let B₀ = S₀/p₀, with diagonal a and o = (B₀₁₂, B₀₁₃, B₀₂₃), so |a|²+2|o|² = 6. Up to the common factor (p₀/p′)³ each of the six products of three entries has an error ≤ 11.1u (three entries with 2.01u each, five operations; what the products lose as very small numbers is below 2⁻¹⁰⁶⁰ and is contained). The sum of their moduli is ≤ (|a|/√3)³ + |a||o|² + 2(|o|/√3)³. With |a| = √6·c, |o| = √3·s, c²+s² = 1 this is √8·c³ + 3√6·cs² + 2s³ ≤ √8 + 3√6·2/√27 < 5.66, as c³+s³ ≤ 1 and cs² ≤ 2/√27. The common factor changes det B₀ by ≤ 18.7u·|det B₀|, and |det B₀| ≤ √8 (the product of three numbers with sum of squares 6). Together ≤ 63u+53u; so det′/2 is within 59u of det(B₀)/2.

*Step 4, the wrong mean.* p₀B₀ = p(B+XI) with X = (μ−μ′)/p. As p ≥ 999uM, |X| ≤ 3.71uM/p ≤ 0.0038. det(B+XI) = X³−3X+det B, and (p/p₀)³ = (1+X²/2)^(−3/2) lies in [1−0.75X², 1]. So |det B₀ − det B|/2 ≤ 1.51|X| ≤ 5.61uM/p. The argument of arccos is therefore wrong by at most d = (59+5.61M/p)u ≤ 0.0057, and cutting to [−1,1] does not enlarge this, as |det B| ≤ 2.

*Step 5, arccos.* For 0 ≤ α ≤ β ≤ π, cos α − cos β = 2sin((α+β)/2)·sin((β−α)/2) ≥ 2sin²((β−α)/2). So two arguments at distance ≤ d have values of arccos at distance ≤ 2arcsin√(d/2) ≤ 1.001√(2d). With the library (5πu) and the quotient by 3: |φ′−φ| ≤ 0.334√(2d) + 7.4u.

*Step 6, the results.* On the way from φ to φ′ the sine of φ, or of φ+2π/3, is ≤ 0.8661. So the first part of the error of φ moves the results by ≤ 2p·0.8661·0.334·√(2d) = 0.5786·√(2u)·√(59p²+5.61Mp) ≤ 0.5786·1.4902·10⁻⁸·√(26.3+3.74)·M ≤ 4.73·10⁻⁸M. All the rest (7.4u of φ, 8u for 2π/3 and the sum, 5u of the cosine, 6.2u of p′, the products, 3.7uM of μ′ and the last sum) is ≤ 50uM. The total is < 5.3·10⁻⁸M.

*The event.* `need` notes a call whose largest modulus is not 0 and below 10⁻¹⁰⁰ (its contract on the page `arith/range_monitor_torch.md`). ∎

**In Lean** (`Audit/bounds/second_model_suprema.lean`). `extreme_eigenvalues.contract`, for one matrix: a NaN entry gives two NaN results; both results are finite or neither is; a result that is not finite is +∞ or NaN for λ⁺ and −∞ or NaN for λ⁻; finite results come from finite entries and are within 5.3·10⁻⁸·M + 10⁻¹³⁹ of the largest and smallest eigenvalue. `extreme_eigenvalues.exists_result`: there is a result. *Assumed:* the items under Assumes, as models of the operations. *Left out:* the event of the range monitor, and the shapes of the arrays. The bounds of the single steps under Why are not the ones that Lean uses; only the final bound is checked.

**Used by.** `_sub_cell_suprema`: :569 (field of the centres), :598 (deviation from the centres), :604 (values at the nodes).

**Open.** Nothing.

## `_Cell.__init__` (lines 225-243)

**Assumes.**
- The meshes in t and x are strictly increasing and lie in [0,1]; i, j are the numbers of one mesh cell. *Data check `checks/data_conditions.py:844-847`, and test :751 for the ends 0 and 1; the numbers come from the loop in `suprema_of_rows` (:774, :775).*
- The two grids are strictly increasing. *Caller: `suprema_of_rows` hands on the result of `potential_grid`; test `weights/tail.py:82`.*
- arccos has an absolute error ≤ 9·10⁻¹⁴ (800u). *Specification: L7; on processors with AVX512, as in the certified run, two trials (≤ 1.55u), otherwise the manual of the GNU C library (≤ 3u).*

**Concludes.** Outputs: the fields of the new object.
1. L₀, r_c, t0, t1, x0, x1: the given doubles. `cell`: the given cell, read by nobody. `dev`: the device.
2. ta, tb: the consecutive grid points in [t0,t1]. The intervals [ta,tb] have positive length and cover [t0,t1] without gaps. `ns` ≥ 1 is their number.
3. ha, hb: for consecutive grid points x_l < x_r in [x0,x1], in increasing order of x: [arccos x_r, arccos x_l] ⊂ [ha,hb]; each end is moved by ≤ 3.5·10⁻¹³; 0 ≤ ha and hb ≤ π/2+3.5·10⁻¹³; ha = 0 if x_r = 1. `nx` ≥ 1 is their number.

**Computes.** ha = max(arccos(x_r)(1−10⁻¹³)−10⁻¹³, 0), and hb = arccos(x_l)(1+10⁻¹³)+10⁻¹³, cut at π/2+10⁻¹². Test :235: the selected grid points begin and end with the corners of the mesh cell. If no grid point is selected, the program stops with an index error.

**Why.** Each shift is at least 10⁻¹³, more than the error of arccos and of the roundings (together below 9.1·10⁻¹⁴), and at most 2.58·10⁻¹³. The cut at π/2+10⁻¹² is above every exact value. ∎

**Lean.** `_Cell.__init__.contract` covers lines 238-241 for one pair x_l ≤ x_r in [0,1]: the bounds on ha and hb of conclusion 3, with the error of arccos as an assumption. Conclusions 1 and 2, the number and order of the pairs and the test :235 are not in Lean.

**Used by.** `_sub_cell_suprema` (:260). The object is never seen outside it.

**Open.** Nothing.

## `_sub_cell_suprema` (lines 249-725)

**Assumes.**
- *Mesh.* 0 ≤ t0 < t1 ≤ 1, 0 ≤ x0 < x1 ≤ 1, and the grids contain the corners. *`_Cell.__init__` and its test :235.*
- *Coefficients.* The stored numbers C̃ and e ("`e`") satisfy Σ_ab |C̃_ab − C_ab| ≤ 0.901·e for each label and component, with exact C as in the notation. The degrees are smaller than the axes of the array. A label that is not listed for the cell vanishes there. No label is listed twice. *Caller: `suprema_of_rows` (:777) hands on what `bounds/stage.py:54-67` takes from `cell_polynomial_unit`; this is "an entry holds" on the page `bounds/cell_polynomials.md`, in the sharper form of conclusions 1 and 2 of `cell_entry`: each coefficient is wrong by ≤ 0.9·δ, and e ≥ (number of coefficients)·δ·(1−2⁻³⁸).* (The factor 0.9 is needed in step 4: at a node |T_aT_b| can be 1.04.) **One exception, named there:** if the counted degree is n_t = −2, which can happen only in the cell at the origin, then A = 0 and C̃ = 0, but e is a tiny negative number, and the inequality fails. No line here tests the sign (:290-293). *It is harmless.* e enters the bounds at :341-342 and :433 only (at :292 it is only compared with 0). As C̃ = 0, all numbers made from this component are e times a factor ≥ 0. Each of them is squared in a root of a sum of squares (`rss` at :397, :399, :538, :683, :707, :709, :718; `frob` at :621, :629, :630, :684) before anything is added to it. So the component adds an amount ≥ 0, which is right for A = 0, and no bound becomes smaller. The bound can become larger than with |e|: the minimum over ρ (:358, :683, :707, :709) now takes the number of largest modulus. If the factor of one ellipse is +∞, this is −∞, and its square makes the bound +∞. Then the sub-cell is not `ok`, or `gradomega_unscaled` is infinite, and the run stops, at the latest at `weights/tail.py:85` or `:92-94`. A wrong bound does not arise. (On the first ring p_t ≥ 0, by `counted_degrees`. The scaled power p_t+o₁ is ≥ 0 for ω, ∇W and ∇ω; for W, with o₁ = −1, this is not needed: if a power of 1/t were left at t = 0, the bound would be +∞.)
- C̃ is an array of complex doubles. *Test :286.* All C̃ and e are finite. For a component whose largest node value is > 0 this value lies in [2⁻⁴⁰⁰, 2⁴⁰⁰]; if it is 0, all C̃ of the component are 0. *Test `bounds/cell_polynomials.py:487-488`, with the counts of :444-451.*
- *Exponents.* p_t, p_s, p_d and 2p_q are integers and p_d ≥ 0. *Caller, as before: conclusion of `counted_degrees` on the page `bounds/cell_polynomials.md`.* |p_t|+|p_s|+|p_d|+2|p_q| ≤ 20. *Data check `checks/data_conditions.py:664`, `:860`.*
- *Labels.* All are distinct, (0,0) is one of them, and not both of ±(n,l) are present. *Test `weights/tail.py:87-89`.* |j₁|, |j₂| ≤ 100. *Data check `defect/ranges.py:80`, for this field by `:298`.* At most 1200 labels. *Test `checks/clauses.py:862`, on the stored list `modes`.* (The test `defect/ranges.py:72` does not give 2000: it counts stored keys, and the reader adds a partner to most of them, `bounds/second_model_state.py:133-134`. Up to 4000 labels the reserves here would still do.)
- *Sizes.* The two axes of C̃ have together at most 100 entries. *Test `bounds/cell_polynomials.py:268`.* 3 ≤ m ≤ 20, 0 < β_c ≤ 40, so 0 < a ≤ 6.7; 10 ≤ L₀ ≤ 100, 10 ≤ r_c ≤ 200. *Data check `defect/ranges.py:74-76`.*
- *Sub-cells not too thin.* The least half widths are finite and positive, and κ < 10⁻⁶. *Tests :413 and :415; NaN fails.* So the half widths are ≥ 1.25·10⁻⁷ in t and ≥ 2.5·10⁻⁷ in θ.
- *Mesh cells not too thin.* The half widths of the mesh cell are h_t ≥ 1.25·10⁻⁷ and h_x ≥ 3.6·10⁻⁹. They are divisors in ξ, η. *The first from the item before, since a sub-cell lies in the mesh cell. The second from it together with test `weights/tail.py:72-73`: each grid point x < 1 has 1−x ≥ 10⁻⁴.* If x1 = 1, then h_x ≥ 5·10⁻⁵. If x1 < 1, both angles are ≥ 0.01414. Half their difference is ≥ 2.55·10⁻⁷, because κ < 10⁻⁶ even gives half widths > 2.56·10⁻⁷ in θ, of which the widening of [ha,hb] takes 3.5·10⁻¹³. So h_x ≥ sin(0.01414)·sin(2.55·10⁻⁷) ≥ 3.6·10⁻⁹. Without the second test h_x could be 7·10⁻¹⁴ next to x = 1; then the bound for the rounding of η is near 0.01, and the term b²·4·10⁻¹⁶/h_x of step 4 does not cover it for large b.
- *Enough samples.* *Tests :454-456: more angles than twice the largest j, more nodes than the degree, factors in [1,2).*
- *Values not too small.* In each sub-cell the larger of `sampled_lam_max` and `sampled_lam_min` is ≥ 10⁻¹⁰⁰. *Test :845 in `check_suprema`, after all calls. NaN and −∞ fail.*
- *No loss through underflow* in the products, powers and exponentials outside the four free blocks. *Range monitor (see Notation), test :840.* The monitor misses a loss that comes from an infinite operand, for example 1/∞ = 0. This does not occur in the watched lines:
  - *Divisors* are fixed numbers, half widths, numbers of angles, cosines of fixed angles, ρ−1 and L₀²t, all finite. The divisors in `t_bounds` and `theta_bounds` are half widths, distances, values of d and sines, also finite.
  - *Bases and exponents.* The bases at :178 and :329 can be +∞, but the exponents are ≥ 0: they are cut off at 0 in :176-177, and p_d ≥ 0. So ∞ gives 1 or ∞, never a small number. The bases at :349-350 are ≥ 1, perhaps +∞, with exponents ≥ 0; squares and cubes have a fixed exponent > 0; ρ and L₀ are finite.
  - *Exponentials* (:370, :373, :495) have finite arguments: the nodes lie strictly inside (0,1) in t and (0,π) in θ, so the logarithms are finite.
  - *The free blocks:* two contain only proposals (:377-391, :405-407), one the means over nodes, which may be any numbers (:554-558), and one is `extreme_eigenvalues`, whose conclusion carries its loss.
- *Library.* Sums (`torch.sum`) are sums in some order. Of the matrix products of cuBLAS (:349, :350, :366, :496, :500) nothing is assumed about how they are formed. Only (B) is used, of each number C of them (`Common/CheckedProduct.lean`, `CheckPassed`). For one part of C (C itself, or its real or imaginary part) let a_k·b_k be its J real products (J is twice the number of terms if both factors are complex), Σ their exact sum and S = Σ|a_k b_k|. If C is finite, then all factors are finite, |C−Σ| ≤ (J+1/20)u·S, and C = 0 if S = 0. If C = −∞, then some a_k·b_k < 0. If C is not finite, then some factor is not finite or S ≥ (1−2⁻²⁸)·2¹⁰²². No loss by very small numbers is allowed on these lines. *Specification: `Common/Assumptions.md`, section 5, row "Matrix products": for the certified run checked for every number of these products (`checks/cublas/`: script, proof by hand, result: passed); for another run assumed, supported by trials (P4).* On the card exp and log have a relative error ≤ 3u, sin, cos and powers ≤ 5u; a square is one rounded product. *Specification: `Assumptions.md`, sections 3 and 5; that PyTorch uses these functions is N11, the powers are L5; source of PyTorch 2.9.1.* By the counts of steps 1, 4, 6 and 10 a relative error of 10u for each of them would do. A complex product has relative error ≤ 3u, a complex modulus ≤ 900u (L1 gives 5u), exp(iy) for real y an error ≤ 40u (L1 gives 16u), and the maximum, minimum and cut-off functions hand on NaN (L6). *Specification; source of PyTorch 2.9.1 with the CUDA table.* Python's `math.cos` (:416, :417, :451, :452, :479, :480) has an error ≤ 4u. *Specification: L10; manual of the GNU C library (≤ 3u); 1000u would do, because c₊ pays.*
- *Theorem on samples*, and Bernstein's inequality |t′| ≤ m·max|t| for a trigonometric polynomial t of degree m. *Specification (mathematics): N10; the first is derived in `cells/suprema.md`, section `CellSuprema.sup`.*

**Concludes.** Five outputs; events in the range monitor; the arrays of the caller are not changed.
**(I)** Ten arrays with one number for each sub-cell. Let `ok` be true for the sub-cell, let the number be finite, and let the assumptions hold. Then for all t ∈ [ta,tb] with 0 < t < 1, all θ ∈ [ha,hb] and all angles a₁, a₂:

| name | conclusion |
|---|---|
| `omega_sup` | ≥ \|F_ω\| |
| `gradomega_sup` | ≥ \|F_∇ω\| |
| `gradomega_nonmean_sup` | ≥ \|F_∇ω without the label (0,0)\| |
| `g0` | ≥ \|Â_(0,0),∇ω\|; it is 0 if (0,0) is not listed for the cell |
| `lam` | ≥ 0 and ≥ the largest eigenvalue of the symmetric part of F_∇W |
| `strain_opnorm` | ≥ \|symmetric part of F_∇W\|_op |
| `W_sup` | ≥ t·s·\|F_W\| = \|Wˢ\| |
| `V_plus`, `V_minus` | ≥ \|t s² F_W + L₀t·(½ sin θ, ∓a sin θ, ½ cos θ)\| = s·\|Wˢ + r·(½ sin θ, ∓a sin θ, ½ cos θ)\|, minus sign for `V_plus` |
| `gradomega_unscaled` | if t0 = 0: ≥ Σ_h c_h \|A_h,∇ω\| (not scaled). If t0 > 0 it is 0 and claims nothing; the readers use it as a bound only where t_lo = 0 (`weights/tail.py:57`, `:61`, `plane/admissible_charge.py:97`, `:100`, `checks/clauses.py:613`) |

`V_plus` and `V_minus` have a reserve: the conclusion also holds with a replaced by any a′ with |a′−a| ≤ 100u·a. `weights/tail.py:446-447` and `plane/admissible_charge.py:170-171` need 4u.

**(II)** For each part p and listed label h: a number ≥ |Â_(h,p)| on the sub-cell, if it is finite. "None" if no label is listed.
**(III)** `ok`: true where seven of the ten numbers are finite. The other three: `strain_opnorm` is tested at `bounds/second_model_summary.py:48`, `gradomega_unscaled` at `weights/tail.py:92-94`; `W_sup` is used only inside V (:701), where the smaller of two bounds is taken (`checks/clauses.py:657` only asks whether it is finite).
**(IV)** Eight arrays of values at the samples. Only `lam_max` and `lam_min` are used, only for test :845; nothing is claimed for the others.
**(V)** The four numbers n_t, n_x, m_t, m_x: information only.

The branches:
- *No label is listed* (:275-280). The field is 0, and V is bounded by L₀·tb·√(¼+a²). The conclusions hold. But the samples stay 0, and test :845 refuses the run.
- *Labels are listed, but none is sampled* (:539-540). Then V misses the motion of the frame. The eigenvalue bound is NaN, so `ok` is false, and also test :845 fails. Such a result is refused.
- *All sampled labels have l = 0* (called "single"). Two bounds are formed, and the smaller one is taken. Both hold.
- *Other values of l are sampled.* Only the first bound is formed, with one more term for the second angle.
- *First ring*, t0 = 0: the last array is computed in addition.

**Computes.**
*Choices.* The degrees n_t, n_x ∈ {4,6,…,64}, the largest sampled |l| (0, 1 or 2) and the set Σ of sampled labels are proposals. All other listed labels are the *rest*. A component with C̃ = 0 and e = 0 gets the exponents (1,3,0,0); it is 0 for all exponents.

1. *Majorants.* On D_ρ in t, with θ ∈ [ha,hb]: |Â| ≤ M_t(ρ)·f_x. Here M_t(ρ) = w·f_t(ρ)·Σ_a R_a·`ellR`^a, R_a = Σ_b |C̃_ab|(1+10⁻¹³), with e added to the last R_a. f_t(ρ) is the bound of L₀^o₃·|T|^(p_t+o₁)·|1−T|^(p_s+o₂)·|d|^(−p_d) from `t_bounds` and `power_bound` (the last factor is `d_inv`^p_d, formed directly; this needs p_d ≥ 0); f_x is the bound of (sin θ)^(2p_q) on the interval. w = max(1+10⁻⁵, 1+2.4·10⁻¹²·N²/min(h_t,h_x)), with N the longer axis of C̃, pays rounding and the shift of η. The same with t and θ exchanged gives M_x(ρ).
2. *What degree n misses.* τ_t = min over ρ of 2M_t(ρ)ρ^(−n_t)/(ρ−1), raised; E1 = τ_t·f_x. Likewise τ_x and E2. For fixed θ, Â is a polynomial in t of degree ≤ n_t plus an error ≤ E1; likewise for E2.
3. *Nodes.* m_i = 8n_i+1 Chebyshev zeros in [ta,tb] and in [ha,hb]; an angle below 10⁻³⁰⁰ would be replaced by 10⁻³⁰⁰ (:436). κ = 2·10⁻¹⁵·((2n_t)²·max(1, 1/least half width in t) + (2n_x)²·max(1, 2/least half width in θ)).
4. *Values.* Â at a node is the double sum of C̃_ab T_a T_b times exp(Σ exponent·log(base)). Its error is at most E0 = max f_t · max f_θ · (4Σ|C̃_ab|g_ab + 10⁻¹²Σ|C̃_ab| + e). This is a bound for the modulus of the complex error. Of the products at :374 only this is used, so it does no harm that one part of a product may have lost its digits: the later steps take |Â|, or the real part of Â times a phase, whose error is at most the modulus of the error of Â. The sum has three factors (:366). Its order is not known and does not matter here: the axes have together at most 100 entries, so in the worst order one sum has 2500 terms and costs less than 5300u·Σ|C̃_ab| (step 4 of *Why*). The two terms with 10⁻¹² allow 45000u. Here f_t and f_θ are the factors at the nodes, and g_ab = 10⁻¹² + (4·10⁻¹⁶t1/h_t+10⁻¹⁵)a² + (4·10⁻¹⁶/h_x+10⁻¹⁵)b², with the half widths h_t, h_x of the mesh cell.
5. *From nodes to all points.* EZ(v,E0,E1,E2) = c₊·(z_t(z_x(v+E0+E2)+E2+E1)+E1), with z_t = c₊(1+4κ)/cos(πn_t/(2m_t)) and z_x = c₊/cos(πn_x/(2m_x)). If v is the maximum at the nodes, this bounds the supremum. For each single label it gives (II).
6. *Angles.* N₁ = 24·max|j₁| values of a₁ and N₂ = 10·max|l| values of a₂ (one value if the maximum is 0). A trigonometric polynomial of degree J is at most 1/cos(πJ/N) times its maximum at N > 2J equal steps; z₁ and z₂ are these two factors, raised.
7. *Fields.* e0, e1, e2 are the sums Σ c_h E0, Σ c_h E1, Σ c_h E2 over Σ, and "out" is the sum of c_h times (II) over the rest. First bound: EZ(z₁((v+q₂)(1+10⁻¹¹)+e0), 0, e1, e2) + out. Here v is the maximum of the computed field at all samples, and q₂ = (z₂−1)·(D(1+10⁻⁹)+e0), with D the largest distance of the field from its part with l = 0. The term e0 pays, besides the error of each amplitude, the rounding of the phases and of the sum over the labels: E0 ≥ 5·10⁻¹²·Σ|C̃_ab|·max f_t·max f_θ, that is 45000u, and this rounding needs less than 6800u.
8. *Second bound, only "single".* Subtract from each amplitude a number that is constant on the sub-cell (the mean over the nodes). The field of these constants is bounded with 8N₁ values of a₁, and the difference as in 7. The bound is the sum of both, plus out; 10⁻¹¹Σ c_h max|Â_h| pays rounding.
9. *Eigenvalue.* Let λ⁺ be the largest and λ⁻ the smallest eigenvalue over all samples, as computed. With the centre c = (λ⁺+λ⁻)/2, each sampled matrix minus c·I has norm at most (λ⁺−λ⁻)/2. Step 7 is applied to this norm, and c is added. 2·10⁻⁷(|λ⁺|+|λ⁻|) pays the error of `extreme_eigenvalues`, twice; its absolute part 10⁻¹³⁹ is paid because one of the two numbers is ≥ 10⁻¹⁰⁰ (test :845). In the second bound that test does not cover the matrices of the centres and of the differences. There 10⁻¹³⁹ is paid by 10⁻¹¹Σ c_h max|Â_h| over the nodes, which is ≥ 10⁻¹¹² by the same test. `strain_opnorm` uses max(λ⁺,−λ⁻)·(1+4·10⁻⁷) instead. `lam` is the smallest of the first bound, of the first bound for `strain_opnorm` and, if "single", of the second bound, but at least 0.
10. *Speeds.* `W_sup` is the bound of step 7 times the maximum of t(1−t) on [ta,tb]. V is treated as one field, and L₀t·(½ sin θ, ∓a sin θ, ½ cos θ) is added at the nodes. Its majorants on the ellipses use the factor √(½+a²), and 10⁻¹²L₀ pays its rounding. The result is compared with (1−ta)·`W_sup` + L₀·tb·√(¼+a²), the last term raised, and the smaller one is taken. *The reserve:* changing a by 100u·a moves the field by at most 100u·a·L₀t ≤ 670u·L₀t. Of 10⁻¹²L₀ = 9007u·L₀ the rounding uses less than 300u·L₀; of the raise 9008u of the last term it uses less than 100u, and L₀·tb·√(¼+a²) ≥ a·L₀t.
11. *First ring.* Steps 1 to 5 for each label, without the powers o₁, o₂, o₃; the values at the nodes are multiplied by s³/(L₀²t). Then the sum over all listed labels with c_h.

**Why.** The numbers that the steps under Computes name (M_t, f_x, τ_t, E0, e0, v, D, z₁, …) are meant as stored. For values and fields a prime marks the stored one: Â′, F′; without a prime they are exact. "≤ ku" includes products of errors, and k is rounded up. Relative errors on the card (specifications above): logarithm and exponential 3u; sine, cosine and powers 5u, squares u; an array divided by a number 2.01u; a complex product 3u; a complex modulus 900u. exp(iy) has an error ≤ 40u. b_t and b_θ are the half widths of the sub-cell. Â is the formula of this mesh cell, also for the points of [ha,hb] that lie up to 3.5·10⁻¹³ beyond its ends. A component with e < 0 is 0 and is treated under *Coefficients*; below e ≥ 0.

*0. Infinite values, NaN, very small numbers.* Each number formed below is an upper bound, or +∞, or NaN. Sums, roots, maxima, products with numbers ≥ 0 (0·∞ is NaN) and the smaller one of two bounds keep this, and all of them hand on NaN (L6). An amplitude with a part that is not finite has modulus +∞ or NaN (L1) and gives samples that are infinite or NaN; then the squares are +∞ or NaN, and `extreme_eigenvalues` gives +∞ or NaN for λ⁺ and for −λ⁻. So if a number is finite at the end, everything it was made from is finite, except values +∞ that a minimum left out. From now on all numbers are finite. In the watched lines no result loses digits by being very small, so each operation has its relative error (monitor). The lines that are not watched are proposals, the means of step 8, and `extreme_eigenvalues`. For a matrix product of cuBLAS (B) gives: each finite part is wrong by at most (J+1/20)u times the sum of the moduli of its J real products, with no loss. For two complex factors J is twice the number of terms (:366, :496). At :366 half of these products have a factor that is exactly 0; they add nothing to that sum, but they count in J.

*1. Majorants.* Fix θ ∈ [ha,hb], ρ and z ∈ D_ρ; T = T(z).
- ξ and η: |T_a(ξ)| ≤ `ellR`^a with `ellR` ≥ 1, by conclusion 3 of `t_bounds`. η is real and |η| ≤ 1+y with y ≤ 3.5·10⁻¹³/h_x, because the cosine moves by at most the shift of the angle. Also y ≤ 3·10⁻⁶: let θ₁ < θ₀ be the angles of x1 and x0. Then h_x = sin((θ₀+θ₁)/2)·sin((θ₀−θ₁)/2) ≥ ½sin θ₀·sin(b_θ−3.5·10⁻¹³), the cosine moves by ≤ 3.5·10⁻¹³(sin θ₀+3.5·10⁻¹³), and θ₀ ≥ 4.9·10⁻⁷.
- With cosh v = 1+y, v ≤ √(2y): |T_b(η)| ≤ cosh(bv) ≤ K := 1+1.005N²y for b < N.
- So |P| ≤ Σ(|C̃_ab|+|C_ab−C̃_ab|)|T_a(ξ)T_b(η)| ≤ K·Σ_a R_a·`ellR`^a, since Σ|C−C̃| ≤ e stands at the highest power.
- *Rounding.* 1+10⁻¹³ is stored as 1+900u and pays the modulus of C̃. The rest is ≤ 240u: sums and matrix product with ≤ 100 terms each, the powers of `ellR` 5u, f_t with four powers and three products 24u, the last products. *Payment:* w−1 ≥ 10⁻⁵ and w−1 ≥ 2.4·10⁻¹²N²/h_x ≥ 6.8(K−1), so w ≥ (1+8.5·10⁻⁶)K.

Hence M_t(ρ)·f_x ≥ (1+8·10⁻⁶)·|Â(T,θ)|. The same holds for M_x: there t ∈ [ta,tb] is real, |T_a(ξ)| ≤ 1, and |T_b(η)| ≤ `ellR`^b by conclusion 3 of `theta_bounds`.

*2. What degree n misses.* If M_t(ρ) is finite, no factor of Â with a negative exponent vanishes on D_ρ (conclusion 2 of `t_bounds`; for θ of `theta_bounds`). So g(z) = Â(T(z),θ) is analytic in a neighbourhood of D_ρ, with |g| ≤ M := M_t(ρ)f_x there. Put z = (ζ+1/ζ)/2. Then G(ζ) = g(z) is analytic for 1/ρ ≤ |ζ| ≤ ρ. The coefficient of T_k in the Chebyshev series of g is 2 times the Laurent coefficient of ζᵏ in G; by Cauchy's integral over |ζ| = ρ it is ≤ 2Mρ^(−k) in size. Let P₁Â be the part of the series up to k = n_t, a polynomial in t. On the sub-cell |Â−P₁Â| ≤ Σ_(k>n_t) 2Mρ^(−k) = 2Mρ^(−n_t)/(ρ−1). This holds for each ρ, so for the minimum, taken for each component. P₂Â is the same in θ. Rounding ≤ 10u is paid by c₊. So τ_t f_x ≥ (1+8900u)|Â−P₁Â| and τ_x f_t ≥ (1+8900u)|Â−P₂Â|. For a part p E1 and E2 are the roots of the sums of squares over its components; they lose ≤ 12u.

*3. Nodes.* A stored zero is wrong by ≤ 105u (`chebyshev_zeros`). The stored centre and the last sum lose ≤ 2u in t and ≤ 3.2u in θ, the half width and the product 2.1u·b_t or 2.1u·b_θ. Measured in half widths a node is displaced by δ_t ≤ 2u/b_t+107.1u and δ_θ ≤ 3.2u/b_θ+107.1u. In κ, 4·2·10⁻¹⁵ = 72.05u, and the two maxima are ≥ 1, ≥ 1/b_t and ≥ 2/b_θ. So the quotients are ≤ 109.1/72.05 in t and ≤ 108.7/72.05 in θ: n_t²δ_t+n_x²δ_θ ≤ 1.52κ ≤ 1.6·10⁻⁶. As n ≥ 4, δ ≤ 10⁻⁷, while the outermost zero is ≥ 4.6·10⁻⁶ away from ±1. The stored nodes lie inside the sub-cell, at a distance ≥ 4.5·10⁻⁶ half widths from its ends. Hence t′, 1−t′ ≥ 5.6·10⁻¹³ and θ′ ≥ 1.1·10⁻¹² (the cut at 10⁻³⁰⁰ does nothing), and the logarithms of t′, 1−t′, sin θ′ are ≤ 28.3 in modulus; 50 ≤ d ≤ 4·10⁴.

*4. Values.* Let (t′,θ′) be a stored node and Â the exact amplitude there, for one label and component. Q = Σ|C̃_ab|; f_t, f_θ are the exact factors; G is the product of their largest values over the nodes of the sub-cell.
- |ξ′−ξ| ≤ (t1/h_t+4.1)u and |η′−η| ≤ (6/h_x+4.1)u: middle of the cell, cosine, difference, half width, quotient.
- T_a has the derivative aU_(a−1), ≤ 1.0132a² here (Why of `chebyshev_values`). With the 2ua² of that function the stored T_a is within (1.02t1/h_t+6.2)a²u of T_a(ξ), and the stored T_b within (6.1/h_x+6.2)b²u of T_b(η). As |T_a(ξ)| ≤ 1 and |T_b| ≤ 1.0404, the product T_aT_b is wrong by ≤ (1.07t1/h_t+6.5)a²u+(6.1/h_x+6.2)b²u. The program allows 4g_ab, that is (14.4t1/h_t+36)a²u+(14.4/h_x+36)b²u+36028u. So this error uses ≤ 0.43 of the parts with a² and b².
- The double sum. In the worst order T_aT_b is formed first, and then one sum with C̃ with J = 5000 real products in each part, which errs by ≤ 5000.05u (B); T_aT_b errs by ≤ 2.05u more if it is a product of cuBLAS itself. With terms ≤ 1.0405|C̃_ab| this is ≤ 1.0405·5003u·Q ≤ 5250u·Q. (In the two other orders each of the two products has J ≤ 200.)
- The factors. |p_t+o₁|+|p_s+o₂|+p_d+2|p_q| ≤ 24. The exponents Σ exponent·log are wrong by ≤ 24·28.3·6.01u (logarithm, product, two sums) + 24·6.2u (error of 1−t′, d, sine) ≤ 4300u. With two exponentials, the power of L₀ and the products: relative error ≤ 4320u. The stored sum is ≤ 1.05Q, so this costs ≤ 4540u·Q.
- The coefficients: Σ|C−C̃||T_aT_b| ≤ 1.0404·0.901e ≤ 0.94e.

Together |Â′−Â| ≤ G·(0.43·(parts with a², b²) + 9800u·Q + 0.94e), and |Â′| ≤ 1.05GQ. E0 is ≥ (1−7000u)·G·((parts with a², b²) + 45035u·Q + e): 2520u for its sums, 4320u for the factors. As 9800+9000·1.05 ≤ 0.43·45035, this gives (4.1):
 **(4.1)** |Â′−Â| + 9000u·|Â′| ≤ 0.95·E0.
For a part p the same holds for the roots of the sums of squares (Minkowski); E0 then loses 6u.

*5. From nodes to all points.* Let c_t = 1/cos(πn_t/(2m_t)) ≤ 1.0196, c_x likewise, and EZ°(v,E1,E2) = c_t(1+4κ)(c_x(v+E2)+E2+E1)+E1.
 **(5.1)** Let f be continuous on the sub-cell with values in a normed space, |f−P₁f| ≤ E1 and |f−P₂f| ≤ E2, with P₁f a polynomial in t of degree ≤ n_t for each θ, and P₂f one in θ of degree ≤ n_x for each t. If |f| ≤ v at the stored nodes, then |f| ≤ EZ°(v,E1,E2) on the sub-cell.
- *One variable.* Let q be a polynomial of degree n on [−1,1], real (else apply a real linear functional of norm 1), H its maximum in size, and |q| ≤ v at the displaced zeros, which lie in [−1,1] by step 3. Then |q′| ≤ 1.82n²H on [−1,1] for n ≥ 4: q(cos φ) changes at most at the rate nH (Bernstein, in N10), so |q′(cos φ)|·sin φ ≤ nH; at the zeros of T_(2n) sin φ ≥ sin(π/(4n)) ≥ 0.993·π/(4n), so |q′| ≤ 1.283n²H there; q′ has degree n−1, and by N10 its maximum is at most 1/cos(π/4) times larger. (Markov's inequality gives n²H, but it is not needed.) So |q| ≤ v+1.82n²δH at the true zeros, and N10 gives H ≤ c(v+1.82n²δH), H ≤ cv/(1−1.86n²δ).
- *Both.* Fix a stored node t′. For P₂f(t′,·) this gives |f(t′,θ)| ≤ c_x′(v+E2)+E2 for all θ. Then for each θ apply it to P₁f(·,θ): |f| ≤ c_t′(c_x′(v+E2)+E2+E1)+E1. Here c_t′c_x′ ≤ c_tc_x/(1−1.86·1.52κ) ≤ c_tc_x(1+4κ), as 1.86·1.52 < 2.83 and κ < 10⁻⁶, and c_t′ ≤ c_t(1+4κ).
- *Rounding.* z_t, z_x are ≥ (1+8990u) times their exact values, and the eight operations of EZ lose ≤ 8u. So
 **(5.2)** EZ(v,E0,E1,E2) ≥ (1+8900u)·EZ°((1+9000u)(v+E0),E1,E2).

*(II)* At the stored nodes |Â_p| ≤ |Â_p′|+0.96E0 ≤ (1+910u)(v+E0), with v the stored maximum of the norms (modulus 900u, squares and root 7u). (5.1) and (5.2) give (II), with 8900u left. The sums over ≤ 1200 labels below lose 1200u of these.

*6. Angles.* Fix a stored node. Let F be the exact field of a part p over Σ, also without the label (0,0), and F⁰ its part with l = 0. Let ẑ₁ = 1/cos(πJ₁/N₁), ẑ₂ = 1/cos(πL/N₂) with J₁ = max|j₁|, L = max|l|.
 **(6.1)** If |F| ≤ v and |F−F⁰| ≤ D at all sampled angles, then |F| ≤ ẑ₁(v+(ẑ₂−1)D) for all angles.
Proof: fix a sampled a₁ and a real linear functional h of norm 1. g = h(F) is a trigonometric polynomial in a₂ of degree ≤ L, and h(F⁰) does not depend on a₂. Let U and V be the maximum and minimum of g at the samples. Then |g−(U+V)/2| ≤ (U−V)/2 there, so by N10 g ≤ (U+V)/2+ẑ₂(U−V)/2 = U+(ẑ₂−1)(U−V)/2 for all a₂. U ≤ v and U−V ≤ 2D. Now fix a₂ and apply N10 in a₁. ∎ (Tests :454-456 give the conditions of N10.) z₁ and z₂ are ≥ (1+8990u) times ẑ₁ and ẑ₂, or exactly 1 if J₁ = 0 or L = 0; z₂−1 is formed without error.
*Rounding of the field.* S = Σ_(h∈Σ) c_h|Â_h′| at the node; the counts hold for each component, so for the norms by Minkowski. A stored angle a₁ is wrong by ≤ 3.4u·2π ≤ 21.4u, the phase j₁a₁ by ≤ 100·21.4u+629u, with the exponential ≤ 2810u. The sums over the labels with one l have ≤ 2400 products in each part: ≤ √2·2401u ≤ 3396u in modulus. cos(la₂) and sin(la₂) are wrong by ≤ 61u, the last matrix product has ≤ 10 terms: ≤ 98u. Together ≤ 6400u·S. The other part of the error is ≤ Σc_h|Â_h′−Â_h|, and e0 ≥ (1−1210u)Σc_hE0_h. So (4.1) gives, with the exact field F at the exact node (t′,θ′) and the exact angles,
 **(6.2)** |F′−F|+2000u·S ≤ 0.96·e0 at each stored node and sampled angle.
The same holds for F−F⁰ (:584-585): the stored sum for l = 0 is subtracted as it stands in F′, so only the labels with l ≠ 0 and the last product count (if no label has l = 0, F⁰ = 0 and 0 is subtracted). It holds for F without (0,0) (:602): the stored Re Â′ of this label is subtracted.

*7. Fields.* The norms are stored with relative error ≤ 8u. So at the samples |F| ≤ v(1+8u)+0.96e0 and |F−F⁰| ≤ D(1+8u)+0.96e0. By (6.1) |F| ≤ ẑ₁((v+q₂)(1+8u)+0.96e0) for all angles at each stored node. The program has (v+q₂)(1+10⁻¹¹)+e0 with 10⁻¹¹ = 90072u; this pays its few roundings, also if z₁ = 1. For fixed angles F−P_iF is ≤ e_i (step 2, triangle inequality). (5.1) and (5.2) give the bound over Σ on the whole sub-cell. A label of the rest adds at most c_h times its (II). This proves `omega_sup`, `gradomega_sup`, `gradomega_nonmean_sup` ((0,0) is never in the rest, :443) and `g0`.

*8. Second bound.* All l are 0, so of the angles F depends on a₁ only. v_c and D_c are the stored maxima of the field of the constants and of the difference. Let Ā_h be the stored means; they may be any numbers. F_c = Σ c_h Re(Ā_h e^{ij₁a₁}) is constant on the sub-cell. |Ā_h| ≤ 1.002·(stored maximum of |Â_h|): the mean of ≤ 513² numbers loses < 5·10⁻¹¹, and 2⁻¹⁰⁷⁰ at most is lost by underflow, while the maximum is 0 or > 2⁻¹⁰⁰¹. Rounding as in step 6 makes the stored F_c wrong by ≤ 6400u·1.002·Σc_h max|Â_h| ≤ 0.08·err, with err = 10⁻¹¹Σc_h max|Â_h|.
At 8N₁ (or one) angles |F_c| ≤ v_c(1+8u)+0.08err, and N10 gives the first summand. At the nodes |F−F_c| ≤ D_c(1+8u)+0.96e0+0.08err; the up to three differences are in the 2000u·S and in err. F−F_c differs from F by a constant in (t,θ), so it has the same e1, e2, and steps 6 and 5 give the second summand. |F| ≤ |F_c|+|F−F_c|. Without (0,0) one more stored constant is subtracted in F_c and added in F−F_c.

*9. Eigenvalue and norm.* Let Ŝ be the symmetric part of a matrix F, |Ŝ|_op ≤ |F|. One rounding for each entry changes the eigenvalues by ≤ 2u|Ŝ|_op. Let B = max(λ⁺,−λ⁻) ≥ 10⁻¹⁰⁰ (test :845), q = 2·10⁻⁷(|λ⁺|+|λ⁻|) ≥ 1.99·10⁻⁷B.
- Take the symmetric part of the stored F′ at a sample, before its rounding; let M′ be its norm. By the contract of `extreme_eigenvalues` its eigenvalues are in [λ⁻−ε, λ⁺+ε] with ε = 5.31·10⁻⁸M′+10⁻¹³⁹. So M′ ≤ B+ε, and ε ≤ 5.4·10⁻⁸B ≤ 0.28q.
- *First bound.* Let x be a unit vector, c = (λ⁺+λ⁻)/2 and g = x·Ŝx−c. At the samples |g| ≤ (λ⁺−λ⁻)/2+ε+0.96e0, and the part of g with l ≠ 0 is ≤ D(1+8u)+0.96e0 there. (6.1) and (5.1) hold for g: a constant changes neither degrees nor e1, e2. With q̂₂ = (ẑ₂−1)(D(1+8u)+0.96e0) ≤ q₂ we get x·Ŝx ≤ c+EZ°(ẑ₁((λ⁺−λ⁻)/2+ε+0.96e0+q̂₂),e1,e2). The program has q in place of ε, cuts (λ⁺−λ⁻)/2 at 0, which only enlarges it, and adds q once more outside; this pays the rounding of c and of the outer sums, ≤ 4u(|λ⁺|+|λ⁻|).
- *Norm.* At the samples |Ŝ|_op ≤ B(1+5.4·10⁻⁸)+0.96e0 ≤ B(1+4·10⁻⁷)+0.96e0. (6.1), with q₂ as before, and (5.1) for matrices with this norm give `strain_opnorm`, and it is ≥ the largest eigenvalue. The rest adds its (II).
- *Second bounds.* Some sample has M′ ≥ 0.99·10⁻¹⁰⁰, so Σc_h max|Â_h| ≥ 0.9·10⁻¹⁰⁰ and err ≥ 10⁻¹¹². For the matrices of the centres and of the differences ε ≤ 5.4·10⁻⁸·(their stored norm)+2·10⁻¹³⁹; the second part is below 10⁻²⁶err. The rest is as before, with Ŝ = Ŝ_c+(Ŝ−Ŝ_c) as in step 8. Where z = 1, the unused 0.9err, the 4·10⁻⁷ and the outer q pay the roundings.

*10. Speeds.* Y = t s²F_W+Y₀ with Y₀ = L₀t(½sin θ, ∓a sin θ, ½cos θ), |Y₀| ≤ 6.8L₀; w₂ is the stored maximum of t(1−t)², which is attained at an end or at 1/3. (1/3 as a double is so near that c₊ pays.)
- *At the samples.* The factor t s² is wrong by ≤ 5.1u, Y₀ by ≤ 8.1u·6.8L₀, the sums and differences cost ≤ 4u times the sizes. With (6.2): |Y′−Y| ≤ 0.96e0·w₂+300u·L₀+8u|Y′|. The differences from the centre have 0.08err·w₂ more, and a loss ≤ 2⁻¹⁰⁶⁰ from the means of t s²Â_W, formed while the monitor is off. The program allows e0·w₂, err·w₂, 10⁻¹²L₀ = 9007u·L₀ and 10⁻¹¹|Y′|. The part with l ≠ 0 is t s²(F_W−F_W⁰), so w₂ times the bound of step 7.
- *In t.* Y₀ is a polynomial of degree 1 in t, so P₁ keeps it; the term added for it is not needed. t s²Â_W has on D_ρ the bound `t_up`·`s_up`²·M_t(ρ). This sum has no c₊ of its own; the 8·10⁻⁶ of step 1 pays its ≤ 1300u.
- *In θ.* For t s²Â_W the bound of step 2 times w₂. For Y₀ on D_ρ in θ: |(½sin Θ, a sin Θ, ½cos Θ)| ≤ max(|sin Θ|,|cos Θ|)·√(½+a²), and t ≤ tb; step 2 for this function. The factor 1.4143 is not needed.
- (6.1), (5.1), (5.2) and step 8 give the first bound. The rest adds ≤ w₂·Σc_h(II).
- *The other bound.* |Y| ≤ s|Wˢ|+L₀t√(¼+a² sin²θ) ≤ (1−ta)·`W_sup`+L₀tb√(¼+a²). |Wˢ| = t s|F_W| ≤ `W_sup`, since t(1−t) is largest at an end or at 1/2.
- *The reserve.* Changing a by ≤ 100u·a moves Y by ≤ 670u·L₀ at the samples, and 300+670 < 9007. In the second bound it moves only the difference from the centre, since the centre is a stored constant. In the bounds in θ and in the other bound it is a factor ≤ 1+100u, paid by c₊. Without any label only the last bound is used.

*11. First ring.* A = Â·s³/(L₀²t) by the definition of Â. The stored factor is wrong by ≤ 8u, the product by 3u; (4.1) has room for 11u|Â′|. The same factor stands in E0. So (4.1) holds for A, step 2 holds with the powers of A itself, and (5.1), (5.2) give c_h·sup|A_h| for each label. As p_t ≥ 0 on this ring (`counted_degrees`), no power of 1/t is left; if one were, `t_inv` = +∞ would make the bound +∞.

*(III)* is read off :722-723. ∎

**In Lean** (the files `Audit/bounds/SubCell*.lean`). `bounds.second_model_suprema._sub_cell_suprema.contract` (`SubCellFull.lean`) is the contract for one sub-cell of one mesh cell: all ten arrays of (I), and (II), with and without labels, and also where "single" occurs. It is relative to hypotheses that stand for steps of the proof above; they are named below. It assumes `ok`; `W_sup`, `strain_opnorm`, `gradomega_unscaled` and (II), which `ok` does not test, are bounded only where they are finite. The sub-cell is described by its local variables ξ, η ∈ [−1,1].

| output | in Lean |
|---|---|
| (II), each label and part | `label_bound` (`SubCellBound.lean`) |
| (I) `omega_sup`, `gradomega_sup`, `gradomega_nonmean_sup` | `field_run` (`SubCellFull.lean`): `first_run_bound` where "single" is false; `first_part` and `centred_part` (`SubCellSingle.lean`) for the two bounds of the case "single" (steps 7, 8) |
| (I) `W_sup` | the same with `w_sup_low` (`SubCellWsup.lean`) |
| (I) `g0` | `g0_low`; also that it is 0 if (0,0) is not listed |
| (I) `lam`, `strain_opnorm` | `lam_run`, `lam_run_single` (`SubCellLamRun.lean`; step 9, with the error of `extreme_eigenvalues`) |
| (I) `V_plus`, `V_minus` | `speed_run` with `speed_first`, `speed_second` (`SubCellSpeedRun.lean`; step 10, with the reserve for a); without labels `noLabel_speed` |
| (I) `gradomega_unscaled` | `unscaled_sum` (`SubCellUnscaled.lean`; step 11), for t0 = 0 |
| (III) `ok` | a definition (`Ok`), assumed by the theorem |
| (IV), (V) | nothing is claimed |

*Hypotheses that rest on the proof by hand.* No Lean theorem supplies them.
- `Step1`: step 1. Where the stored majorant is finite, the exact amplitude is analytic on the ellipse and its modulus there is at most the modulus of the stored product M·f. (The modulus covers the exception e < 0.) For step 11 the same for the majorants without powers.
- `Step4`: (4.1) of step 4, the error of the computed amplitudes at the nodes. `Step4U`: the same for the values times s³/(L₀²t).
- `Good` and `GoodDev`: (6.2) of step 6, the error of the values of the field, and of their deviations from the part with l = 0, at the samples. Where "single" occurs the program forms no deviations and takes 0 for their maximum; that is the case of deviations 0.
- `GoodCtr` and `GoodDif`: step 8, the error of the stored field of the constants and of the stored differences from it.
- `GoodV`, `GoodVC`, `GoodVD`: step 10, "At the samples", for the values with the term L₀t(½sin θ, ∓a sin θ, ½cos θ).
- `ctrBig`: step 9, "Second bounds": err ≥ 10⁻¹¹² for ∇W.

So the step from (B) for the products of cuBLAS to the error of the values is by hand only, and no theorem above uses (B). The definition states what it takes of the products of :349, :350 and :366 (`CheckedSigned`, `CheckedC`, `Common/CheckedProduct.lean`; assumed, `Assumptions.md`, section 5, row "Matrix products"). For :366 it covers two of the three orders of the three factors, those that form one of the two real factors with C̃ first (L2). The products of :496 and :500 are outside the definition. The exact amplitude is a free function in Lean: the formula of the notation is not defined there, and only `Step1` and `Step4` tie it to the data; so it is by hand too that the amplitudes of step 11 are those of ∇ω times s³/(L₀²t). The theorem requires the tables of `t_bounds` and `theta_bounds` to be results of the models of these functions with arguments in their range (`TabOk`); that the numbers made from C̃ and e are those of the program is not required, and whoever proves `Step1` or `Step4` has to assume it.

*Other hypotheses* (`Limits`, `Shared`, `Run`, `FirstNum`, `SecondNum`, `SpeedFirst`, `SpeedSecond`, `UnscRun`): the sub-cell is wide enough (`SubCellOk`); 10 ≤ L₀ ≤ 100 and 0 ≤ a ≤ 7; degrees from 4 to 64; at most 1200 labels, all distinct; (0,0) is sampled if listed; |j₁| ≤ 200 and |l| ≤ 100 for the sampled labels; the tests of κ and of the factors; test :845 (`big`); `fac_fine` finite and ≥ 1, which no test says; and the range monitor (`NoLoss`, `NoLossF`, `Kept` and the names that end in `Kept`, `TailU`).

*Not modelled:* `_Cell.__init__`; the loops, shapes, chunks and batches of angles; the card moves; the proposals (degrees and sampled labels, taken as arguments); the means over the nodes (step 8 allows any numbers in their place); the values of the field at the samples (:482-618; arguments, about which the hypotheses by hand speak; the maxima, eigenvalues and norms made from them are modelled); the statements on events of the range monitor and on the arrays of the caller.

*Examples.* `no_label_holds` (`SubCellFullExample.lean`) meets all hypotheses of the contract in the branch without labels. For a run with labels **no example shows that all hypotheses hold together**. For the part that `partial_contract` needs there is one (`hypotheses_hold`, `SubCellExampleRun.lean`): one label (0,0), coefficients 0, amplitude 0, L₀ = 1, "single" not used.

**Read a second time** (30 December 2026). Steps 0 to 11 were done again by hand against the source, with the parts of steps 0, 4 and 6 that use (B); 53 constants were calculated again. All hold, no error.

**Used by.** `suprema_of_rows` (:777).

**Open.** Nothing in the proof. Of the products :349, :350, :366, :496 and :500 of cuBLAS only (B) is used (see *Library* under Assumes); for the certified run it was checked for every number of these products (`checks/cublas/`: script, proof by hand, result: passed); for another run it is assumed (`Assumptions.md`, section 5, row "Matrix products"; [P4](../Common/Sources.md#p4)).

## `potential_grid` (lines 733-737)

The function returns two arrays of doubles, the finer grids in t and in x. Each is the sorted set, without repetitions, of the mesh points, of one double between each two neighbours of the mesh (the rounded midpoint b_k + RN(RN(b_(k+1)−b_k)/2)), and of the break points of the weights; in x only break points ≥ 0 are taken. Nothing is rounded except the midpoints, and no conclusion needs their exact place. Callers use: the grid is strictly increasing, contains the corners of each mesh cell, and contains the break points. The first and third need no assumption. All properties are tested again where they are used: corners at :235, order and ends at `weights/tail.py:82` and `bounds/second_model_summary.py:34-38`, break points at `weights/tail.py:81` and `checks/side_conditions.py:666-670`. A break point outside [0,1] is cut away by `suprema_of_rows` (:758, :759), and then the test on the break points fails. NaN cannot stand in the mesh (`checks/data_conditions.py:844-847`). Used by `bounds/stage.py:62`.

**Open.** Nothing.

## `suprema_of_rows` (lines 740-803)

**Assumes.**
- The meshes begin with 0 and end with 1. *Test :751; NaN fails.* They are strictly increasing. *Data check `checks/data_conditions.py:846`.*
- The given rows are consecutive numbers of the mesh in t, and at least one is given. *Test :756; an empty list stops at :754 with an index error. `bounds/stage.py:54` makes the rows; numbers beyond the mesh stop with an index error at :758.*
- The grids are as in `potential_grid`. *Caller `bounds/stage.py:62`.*
- For each listed cell the coefficients, exponents and labels are as in `_sub_cell_suprema`. *Caller `bounds/stage.py:54-67`, from `cell_polynomial_unit`.*
- m and β_c are as in `_sub_cell_suprema`. *Data check `defect/ranges.py:74-76`.*
- The range monitor runs. *Caller `bounds/stage.py:70`.*

**Concludes.** Two outputs.
1. `t_grid`, `x_grid`: the grid points from the first to the last corner of the given rows, and those in [0,1]. `modes`: the labels, unchanged. `degrees`: information only. The grids have 64 bits: the break points are made so at `bounds/stage.py:60-61`, and the mesh at `bounds/cell_polynomials.py:271`.
2. Ten arrays (sub-cells in t × sub-cells in x). For each sub-cell the number is the one from `_sub_cell_suprema` for the mesh cell that contains it; a sub-cell that no call covers keeps NaN, and `finite` = false. For all others `finite` is the value `ok`. All ten arrays, `gradomega_unscaled` among them, hold 64-bit doubles: they are made so (:764) and filled entry by entry (:783). So a reader may multiply them with relative error u (`checks/clauses.py:427`).
3. Four arrays of 32-bit numbers X_p (labels × sub-cells in t × sub-cells in x). If `float32_below` = 0, then X_p ≥ |Â_(h,p)| on the sub-cell where the number is finite. For a label that is not listed in the cell, X_p = 0, and the amplitude is 0. The arrays are made with 32 bits (:766) and filled entry by entry (:788), so each finite entry is below 2¹²⁸. (Both are used in `weights/tail.py`, page `weights/tail.md`, `tail_enclosures`, the second one in step 1a of its Why.)
4. Eight arrays `sampled_…`; a cell without labels leaves 0 there.
5. Counts: the number `float32_below` of entries in 3 that are smaller than the 64-bit bound; the number of all entries; the least positive bound of a single label, for information only.
6. The speed a in the conclusions for V is the double RN(RN(β_c)/(2m)). *The same expression is stored at `bounds/stage.py:82`, and `checks/side_conditions.py:288` compares it with the exact quotient.* The reserve stated below table (I) is kept: `V_plus` and `V_minus` hold for every a′ with |a′−a| ≤ 100u·a. The ends of the frequency interval that `weights/tail.py:446-447` and `plane/admissible_charge.py:170-171` write, and `final.py:528-530` reads, are rounded by up to 4u; the reserve covers this.

**Computes.** The loop over all given rows and all columns. X_p = RN₃₂(RN(bound·(1+10⁻⁶))), where RN₃₂ rounds to 32 bits; then the comparison with the bound. A NaN is not counted, but `weights/tail.py:93` refuses it.

**Why.** By test :235 each cell covers a block of consecutive sub-cells, and the search for the corners gives its first index. The blocks of all cells are disjoint and cover the grid. The rest is the conclusion of `_sub_cell_suprema`. ∎

**Used by.** `bounds/stage.py:72`.

**Open.** Nothing.

## `merge_rows` (lines 809-835)

The function gets the stored results of all units and puts them together in the order of their first grid point in t. Test :812-815: the first part begins with 0, each part begins with the last grid point of the part before, and the last part ends with 1; so no row is missing or counted twice (NaN fails). The grid points are joined without the repeated corners. The ten arrays, `finite`, `degrees` and the `sampled_…` arrays are joined along t, and the four arrays of single labels along their second axis, which is t. All other arrays (`x_grid`, `modes`) must be equal in all parts, test :829. No entry is changed, and no number format: the grids and the ten arrays still have 64 bits, since only arrays of 64 bits are joined (:817, :827), and the four arrays of single labels still have 32 bits, since only such arrays are joined (:824-825). The second is used by `tail_enclosures`, page `weights/tail.md`, step 1a. So the output has the conclusions of `suprema_of_rows` for all sub-cells of [0,1]², the reserve in a included. It assumes that the stored arrays are the ones that were written (*caller* `bounds/stage.py:91-100`, through the store) and that all parts have the same names; a name of the first part that is missing in a later one stops with a key error. A name that is missing in the first part is dropped without a message. This can happen only for the `sampled_…` arrays, if no cell of the first unit has a label, and then `check_suprema` stops with a key error at :844. One more number is added, the largest `gradomega_unscaled` on the sub-cells with ta = 0; nobody reads it. Used by `bounds/stage.py:100`.

## `check_suprema` (lines 838-847)

**Assumes.**
- `arrays` is the result of `merge_rows`. *Caller `bounds/stage.py:100-101`.*
- `counts`, `events` and `ops` come from all units: sums of `float32_below` and of the events, and the least number of watched operations of a unit. *Caller `bounds/stage.py:91-98`.*
- The monitor sees each operation it is said to watch. *Contracts of `report` and `_DispatchMonitor.__torch_dispatch__` on the page of `arith/range_monitor_torch.py`; for finite operands only.*

**Concludes.** One output, or no return at all. If the function returns, then
1. in each unit at least one operation was watched, and no event was counted;
2. all 32-bit numbers of `suprema_of_rows` are at least the 64-bit bounds, except where a bound is NaN;
3. on each sub-cell the larger of `sampled_lam_max` and `sampled_lam_min` is ≥ 10⁻¹⁰⁰. The returned number is the least of these. So each mesh cell has at least one sampled label.

NaN fails test :845, because the maximum and minimum of NumPy hand on NaN. Point 1 says nothing about infinite values, about differences and about the lines where the monitor is off.

**Computes.** Three comparisons, and the minimum over all sub-cells of the maximum of two arrays. No rounding.

**Why.** Reading the three tests. For the last sentence of 3: without a sampled label the two arrays hold 0 (no label listed) or −∞. ∎

**Used by.** `bounds/stage.py:101`. The number of events is tested again at `final.py:241-243`.

**Open.** Nothing.

## Other functions

| function | lines | what it is |
|---|---|---|
| `_card` | 60-61 | glue: copies an array to the card |
| `_between` | 216-217 | part of `_Cell.__init__`: the grid points in a closed interval |
| `_Cell.zeros` | 245-246 | glue: an array of zeros |
| `_with_midpoints` | 728-730 | part of `potential_grid` |
| `_sub_cell_suprema.as_t` | 267-268 | glue |
| `_sub_cell_suprema.zero_grid` | 270-271 | glue |
| `_sub_cell_suprema.rss` | 308-310 | part of `_sub_cell_suprema`: root of a sum of squares |
| `_sub_cell_suprema.geo` | 312-314 | part, step 2: ρ^(−n)/(ρ−1) for the seven ρ |
| `_sub_cell_suprema.prefactor_bounds` | 316-333 | part, step 1: bounds of the powers |
| `_sub_cell_suprema.prefactor_bounds.expand_to` | 323-324 | glue: shape |
| `_sub_cell_suprema.ks` | 335-336 | glue: 0, 1, …, n−1 as doubles |
| `_sub_cell_suprema.ellipse_majorants` | 344-352 | part, step 1 |
| `_sub_cell_suprema.cheb_tail` | 356-358 | part, step 2 |
| `_sub_cell_suprema.amplitudes` | 360-374 | part, step 4; also used for proposals (:380) |
| `_sub_cell_suprema.choose_degree` | 393-403 | proposal: a degree from 4 to 64. Every such degree is allowed, because :408, :409 add what this degree misses, and :415, :455, :456 test the rest |
| `_sub_cell_suprema.ehlich_zeller` | 421-423 | part, step 5 |
| `_sub_cell_suprema.frob` | 425-426 | part: norm of one part |
| `_sub_cell_suprema.alpha2_table` | 482-488 | part, step 6: cos and −sin of l·a₂ |
| `_sub_cell_suprema.alpha1_sums` | 493-496 | part, step 6: sum over the labels with one l |
| `_sub_cell_suprema.torus_values` | 498-501 | part, step 6: the field at the angles |
| `_sub_cell_suprema.sym_part` | 503-505 | part, step 9: the six entries of the symmetric part |
| `_sub_cell_suprema.enlarge` | 507-508 | part: replaces a stored maximum by a larger one; hands on NaN |
| `_sub_cell_suprema.peak` | 510-512 | part: maximum over angles and nodes |
| `_sub_cell_suprema.peak_rss` | 514-515 | part: maximum of the norm |
| `_sub_cell_suprema.top_rss` | 517-518 | part, step 8: maximum of the norm over angles |
| `_sub_cell_suprema.sq3` | 520-521 | part, step 10: sum of three squares |
| `_sub_cell_suprema.weighted` | 624-625 | part: sum over labels with the factors c_h |
| `_sub_cell_suprema.field_bound` | 635-643 | part, steps 7 and 8 |
| `_sub_cell_suprema.lam_bound` | 653-656 | part, step 9 |
| `_sub_cell_suprema.sub_max` | 671-674 | part, step 10: maximum of t(1−t) or t(1−t)² on [ta,tb] |

The sizes of the amplitudes at 10×10 nodes (:377-391) and the choice of the sampled labels (:439-448) are proposals inside `_sub_cell_suprema`. The deciding step is that the labels not chosen are added through (II).
