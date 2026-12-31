# plane/check_bernstein.py

A *patch* is a rectangle D = [ρ₁, ρ₂] × [0, H] that touches the plane z = 0, with a function b > 0 on it that is constant on finitely many rectangles, and two stored matrices H_t and L_t.
This file tests the inequality g\*(H_t + L_t)g ≤ ∫_D b|v|² r dr dz for all vector fields v with divergence 0 of one angular frequency k. Here g is the list of moments of v_z on z = 0.
So the integral on the right, which the modes with |l| > L can pay (`plane/admissible_charge.py`), is worth a quadratic form in the data on the plane. The final system adds this form as a *credit* (`assembly/final_map.py:352-367`, `assembly/final_system.py:463-465`).
The matrices are proposals from `plane/credit_matrices.py`. Two independent tests must pass: this one and `plane/check_dual.py` (`plane/patches_stage.py:95-96`). For the inequality one of them is enough.
The tests use fractions without error and Arb balls with 320 bits. This file makes no rounded doubles. No card, no streams.

## Notation

":n" means line n of this file. r is here the distance to the axis, z the height.

- *Segments:* [a_s, c_s], s = 0, …, S−1, with a₀ = ρ₁, c_s = a_{s+1}, c_{S−1} = ρ₂.
- *Layers:* for each segment intervals [z₁, z₂] that fill [0, H], each with a number b > 0. So b(r, z) is defined on D except on finitely many lines.
- P_j is the Legendre polynomial of degree j. On the segment s put w_s = c_s − a_s and P_{s,j}(r) = √((2j+1)/w_s)·P_j((2r − a_s − c_s)/w_s). For j = 0, …, q+1 these are an orthonormal basis of the polynomials of degree ≤ q+1 in L²(a_s, c_s).
- *Fields:* v = (v_r, v_φ, v_z), complex functions in H¹(D) with ∂_r(r v_r) + i k v_φ + r ∂_z v_z = 0.
- *Moments:* g is the vector with the entries g_{s,j} = ∫_{a_s}^{c_s} v_z(r, 0) P_{s,j}(r) dr, in the order s(q+2) + j. The length is S(q+2).

## `check_patch` (lines 41-126)

The list calls this function exact. It decides something, so it is written like a contract.

**Assumes.**
- `segments` are pairs of exact fractions, S ≥ 1. *Caller: `plane/patches_stage.py:41-43`; `Audit/plane/patches_stage.md`, conclusions of `test_bernstein`.* a₀ > 0 and c_s = a_{s+1}. *Test: :54-56, exact.*
- a_s < c_s. *Data check: the segments are the sides on z = 0 of cells of the count (`plane/patches_stage.py:60-66`, in fractions; conclusions 1 and 3 of `test_dual` in `Audit/plane/patches_stage.md`, whose verdict is demanded too), and each cell has r₁ < r₂ (`models/exact_checks.py:236-238`, called at `models/stage.py:255-256`; also `cells/skeleton.py:28-30`).* The function does not test it. It could not pass otherwise: a_s = c_s is a division by 0, and for a_s > c_s the root at :92 is "not a number".
- There is one list of layers for each segment. *Caller `test_bernstein`: test `plane/patches_stage.py:44-45`.* The layers of a segment begin at 0, end at H, are adjacent, and have z₁ < z₂ and b > 0. *Test: :65-71, comparisons of doubles; NaN fails, b = ∞ stops at :24 with an error.* So H > 0.
- H, the ends of the layers and b are doubles, taken with their exact values. *Caller: `plane/patches_stage.py:38-46`, from the data file (`data/read.py:1094-1097`).* The function `exact` first converts to a double; a double is not changed, and a whole number below 2⁵³ is not changed.
- k and q are whole numbers, q ≥ 1. *Caller `test_bernstein`: `plane/patches_stage.py:46, 77`: k = |n|·m, and q is the degree of the count. Later test: 3 ≤ q ≤ 6, `checks/side_conditions.py:458-464, 655`.* For q < 1 the matrices cannot be formed and the call stops. The sign and the size of k do not matter.
- `upper` = H_t and `lower` = L_t have the order S(q+2) and are symmetric. *Test: :106-108; NaN fails.* Infinite entries are not refused by this test. *Entries finite: later test `assembly/final_map.py:363-364`, before the matrices are used.* An entry −∞ on the diagonal of L_t can pass here; the conclusion is meant for finite entries.
- Fractions, polynomials and matrices of fractions of FLINT are exact. An Arb ball contains the exact result; `solve` gives balls around the exact solution or raises an error; a comparison of balls is true only if it holds for all their points, and it is false for NaN. *Specification: `Audit/Common/Assumptions.md`, section 5, and for `solve` section 8, L16.*

That the numbers b are allowed charges is **not** assumed here. It is a separate test, `assembly/index_checks.py:1530-1542`.

**Concludes.** One output, a pair (verdict, whole number). No argument is changed; the ball precision is set back at the end (`arith/precision.py:7-15`).
- (True, n): n = S(q+2), and for every field v as in the notation, g\*(H_t + L_t)g ≤ ∫_D b|v|² r dr dz. It holds for the very doubles in H_t and L_t.
- (False, j): nothing is claimed; the pivot j was not shown to be positive. The caller stops then (`plane/patches_stage.py:95`), before anything is stored (`plane/patches_stage.py:97`).
- An error or a failed test: no result. Nobody catches it and goes on.

**Computes.** *The exact object:* W = YᵀG⁻¹Y − H_t − L_t, with
- functions φ_{i,v}(r, z) = f_i(r)·h_v(z), v = 0, …, 5. h_v(z) = C(6, v)(z/H)^v (1 − z/H)^{6−v}, the Bernstein polynomials without the last one. On the segment s, f_i is the Bernstein polynomial number j of degree q, where i = sq + j − 1. The first one on the first segment and the last one on the last segment are left out. So there are Sq − 1 functions f_i.
- G, the symmetric matrix with entries Σ_s { [∫ r f_i′f_i′′ dr + (k²/a_s)∫ f_i f_i′ dr]·Σ (1/b)∫ h_v h_w dz + ∫ r f_i f_i′ dr·Σ (1/b)∫ h_v′h_w′ dz }. Here i and i′ are two indices, the integrals in r run over the segment s, the inner sums over its layers.
- Y, with the entries ∫ r f_i(r) P_{s,j}(r) dr in the rows with v = 0, and 0 in the other rows.

*Steps.* G is formed in fractions, without error. Y is formed in fractions times a ball for √((2j+1)/w_s). Then balls for G⁻¹Y, for YᵀG⁻¹Y and for the lower triangle of W (:103, :111). Then Gauss elimination of W in balls without exchange of rows (:115-124). The verdict is True if every pivot ball lies above 0.

**Why.**
1. The balls contain the numbers of the exact elimination of the symmetric matrix W. All pivots > 0, so W is positive definite.
2. Let φ = Σ c_{i,v} φ_{i,v} and |∇_kφ|² = |∂_rφ|² + |∂_zφ|² + k²|φ|²/r². Then c\*Gc ≥ ∫_D |∇_kφ|² r/b, as 1/a_s ≥ 1/r. So c\*Gc = 0 only for φ constant, hence 0 (φ = 0 at z = H), and c = 0: G is invertible.
3. Let φ be any complex function on D that is Lipschitz and is 0 for r = ρ₁, r = ρ₂ and z = H. The φ of 2 is one: on each segment it is a polynomial in r and z; at a joint of two segments both sides have the same coefficient, so it is continuous; and it is 0 on the three sides. (So are the functions of `Audit/plane/check_dual.md`, step 2.) Write ∇_kφ = (∂_rφ, ikφ/r, ∂_zφ) and ⟨a, v⟩ = ā_r v_r + ā_φ v_φ + ā_z v_z. Then

   (∗) −∫_{ρ₁}^{ρ₂} r φ̄(r, 0) v_z(r, 0) dr = ∫_D ⟨∇_kφ, v⟩ r dr dz.

   Here v_z(r, 0) is the trace of v_z on the side z = 0, a function in L²(ρ₁, ρ₂); the moments g are formed of it.
   - *Theorem* (Gauss–Green formula in H¹; Grisvard, *Elliptic problems in nonsmooth domains*, Theorem 1.5.3.1): for a bounded domain D with Lipschitz boundary and f, h in H¹(D), ∫_D (∂_j f)h = −∫_D f ∂_j h + ∫_∂D f h n_j, with the traces on ∂D and the outer normal n.
   - *Its hypotheses.* D is a rectangle. r is smooth and ρ₁ = a₀ > 0, so r v_r and r v_z are in H¹(D) and 1/r is bounded. φ is Lipschitz, so it is in H¹(D) and its trace is its restriction. The trace of r v_z on z = 0 is r times that of v_z.
   - *The r-part.* f = φ̄, h = r v_r, j = r. The boundary term lives on r = ρ₁, ρ₂, where φ = 0. So ∫_D (∂_rφ̄) r v_r = −∫_D φ̄ ∂_r(r v_r).
   - *The z-part.* f = φ̄, h = r v_z, j = z. The boundary term lives on z = 0, where n_z = −1, and on z = H, where φ = 0. So ∫_D (∂_zφ̄) r v_z = −∫_D φ̄ r ∂_z v_z − ∫ φ̄(r, 0) r v_z(r, 0) dr.
   - *The φ-part* is ∫_D conj(ikφ/r) v_φ r = −∫_D φ̄ ik v_φ.
   - *Sum.* The integrals over D add to −∫_D φ̄ [∂_r(r v_r) + i k v_φ + r ∂_z v_z] = 0, since the divergence is 0 (an equation in L²(D)). What is left is (∗).

   b > 0 takes finitely many values, so b and 1/b are bounded. At almost every point 2 Re⟨∇_kφ, v⟩ ≤ |∇_kφ|²/b + b|v|², where |v|² = |v_r|² + |v_φ|² + |v_z|². Multiply by r, integrate and use (∗):

   (∗∗) −2 Re ∫ r φ̄(r, 0) v_z(r, 0) dr ≤ ∫_D |∇_kφ|² r/b + ∫_D b|v|² r.
4. r φ_{i,v}(r, 0) has degree ≤ q+1 on each segment, h₀(0) = 1, h_v(0) = 0 for v ≥ 1. So ∫ r φ_{i,v}(r, 0)v_z(r, 0) dr = (Yg)_{i,v}. Take c = −G⁻¹Yg: ∫_D b|v|² r ≥ 2g\*YᵀG⁻¹Yg − g\*YᵀG⁻¹Yg ≥ g\*(H_t + L_t)g. ∎

**Used by.** `test_bernstein` (`plane/patches_stage.py:46`), called at `plane/patches_stage.py:93`. The verdict is required at `plane/patches_stage.py:95`, and that of `plane/check_dual.py` at `plane/patches_stage.py:96`, both before anything is stored (`run`, conclusion 1, in `Audit/plane/patches_stage.md`); the number n is only recorded (`plane/patches_stage.py:98`). The tested matrices are stored there (`plane/patches_stage.py:97`), copied by `merge` (`plane/patches_stage.py:101-116`) and read by `assembly/final_system.py:626-628`.

**Open.** Nothing.

## Other functions

| function | lines | what it is |
|---|---|---|
| `exact` | 22-24 | part of `check_patch`: the exact fraction of a double; an error for NaN and ±∞ |
| `bernstein` | 27-32 | part of `check_patch`: the q+1 Bernstein polynomials of a given degree on [a, c], in fractions |
| `integral` | 35-38 | part of `check_patch`: the exact integral of a polynomial with rational coefficients over [a, c] |
