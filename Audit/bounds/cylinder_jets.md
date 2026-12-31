# bounds/cylinder_jets.py

This file holds formulas and does no arithmetic of its own. It takes functions of the distance r and of x = cos θ, together with their derivatives, and builds formulas for the derivatives in cylinder coordinates ρ, φ, z, up to the nine entries of the gradient of a vector field.
A formula is a tree of named symbols, exact numbers, sums and products. It is evaluated later, with error bounds, by the class `FusedKernel` in `arith/balls.py`. So nothing is rounded here. Only one test was found that a wrong sign could fail: `bounds/cell_polynomials.py:359` compares the values at the nodes with the counted degree. The count looks at the form of the tree, not at signs. Only on the first radial cell does it rely on a cancellation, that of the powers of 1/t. Nothing was found that would notice a wrong sign or factor on the other cells.
The only user is `amplitude_expressions` in `bounds/cell_polynomials.py:40-60`, which forms the velocity of the second model Wˢ, its curl, and the gradients of both.

**Notation.** q = 1−x², ρ = r·q^(1/2), z = rx, and D = r·∂_r. A *table of order n* of a function f(r,x) holds F_ab = Dᵃ∂_xᵇf for all a, b ≥ 0 with a+b ≤ n. An object `RhoJets` is a pair (p, F) with an integer p. It *stands for* the function ρᵖf, if F is the table of f. An entry that is exactly 0 is the exact number 0 and stays it in products (`arith/balls.py:400-401`).

**The phase.** In the program each function carries a factor exp(iwΦ(r)), which is left out of the table. Then D has to be read as r∂_r + iwK with K = rΦ′. All rules below use only two facts, and both hold for this D as well: D commutes with x and with ∂_x, and D(rⁿf) = rⁿ(D+n)f.

**Assumptions common to all functions of the file.**
- *(T)* The given objects stand for the functions that the section names. *Caller:* for the three objects at the start `bounds/cell_polynomials.py:45-48`, with p = 0 and order 2, by the contract of `mode_components` (page `bounds/traced_modes.md`); for all others the section on this page of the function that made them.
- *(P)* At the point 0 < r < ∞ and 0 < x < 1, so ρ > 0 and q > 0, and the functions have all derivatives that occur. *Caller:* `bounds/cell_polynomials.py:81-82`: the nodes lie strictly inside the cells, so 0 < t < 1 and 0 < x < 1 (concluded on the page `bounds/cell_polynomials.md`, section `ChebyshevGrid.__init__`). There the functions are made by sums, products and derivatives from polynomials in t and x, powers of t, 1−t, x and q, and the functions r and K = β_c·r²/(r²+r_c²), with t = r/(r+L₀). All of these are smooth for 0 < r < ∞ and 0 < x < 1.

## `RhoJets.times_x` (lines 32-34)

For the table F of f the function returns the table of x·f, with the same p and the same order. Its entries are ∂_xᵇ(x·f) = x·f_b + b·f_(b−1), with Dᵃ in front (f_b means ∂_xᵇf; the last term is absent for b = 0). This is the product rule. *Assumptions:* (T); the argument is the symbol of x (*callers* `CylinderCalculus.d_rho` :81, `CylinderCalculus.d_z` :87, `bounds/cell_polynomials.py:52, 54`, all with `CylinderCalculus.x`).

## `RhoJets.times_q` (lines 36-39)

For the table of f the function returns the table of q·f = (1−x²)f, with the same p and order. The entries are ∂_xᵇ(q·f) = q·f_b − 2b·x·f_(b−1) − b(b−1)·f_(b−2), with Dᵃ in front; terms with a negative index are absent. This is the product rule with q′ = −2x, q″ = −2, q‴ = 0. *Assumptions:* (T); the two arguments are the symbols of x and of q (*callers* `CylinderCalculus.add` :73, :75, `CylinderCalculus.d_z` :87, `bounds/cell_polynomials.py:54`). That the symbol q has the value 1−x² at the same node is given at `bounds/traced_modes.py:262-263`.

## `RhoJets.times_r_power` (lines 41-45)

For the table of f and an integer n, also negative, the function returns the table of rⁿf, with the same p and order. The entries are Dᵃ(rⁿf_b) = rⁿ·Σ_(c=0..a) binom(a,c)·n^(a−c)·Dᶜf_b, because D(rⁿg) = rⁿ(D+n)g. The coefficients are whole numbers. *Assumptions:* (T); the second argument has the value rⁿ. *Callers, with* `CylinderCalculus.r_power`: n = 2 (:73, :75), n = −2 (:82), n = −1 (:87, and `bounds/cell_polynomials.py:52, 53` by the name set at `:50`). In each call n and the key agree.

## `RhoJets.shifted_D` (lines 47-49)

For a table F of f of order n ≥ 1 the function returns the table of Df, of order n−1, with the same p: entry (a,b) is F_(a+1,b). *Assumptions:* (T); n ≥ 1, *callers* `CylinderCalculus.d_rho` (:81) and `CylinderCalculus.d_z` (:87): the velocity has order 2 and its curl order 1 (section `CylinderCalculus.gradient`).

## `RhoJets.shifted_x` (lines 51-53)

The same for ∂_xf: entry (a,b) of the result is F_(a,b+1), the order is n−1, and p stays. *Assumptions and callers* as for `RhoJets.shifted_D` (:81, :87).

## `RhoJets.scaled` (lines 55-57)

For a number c that does not depend on r and x the function returns the table of c·f, with the same p and order. *Assumptions:* (T); c is an exact number. *Callers:* the whole number p (:83), and −1 and iμ in `CylinderCalculus.gradient` (:93, :95). For c = 0 all entries are the exact 0.

## `CylinderCalculus.__init__` (lines 63-68)

The constructor names the symbols and sets four fields. `x` and `q` are the symbols of x and q. `r_power`[n] has the value rⁿ for n = 1, 2, −1, −2; the negative powers are made from a symbol of its own for 1/r. `rho_power`[1] has the value ρ = r·q^(1/2), and `rho_power`[−1] has the value 1/ρ, from symbols for q^(1/2) and q^(−1/2). *Assumption:* later each symbol gets the value that belongs to its name, at one common node. *Caller:* `ri`, `Q`, `iQ` are 1/r, q^(1/2), q^(−1/2) at `bounds/cell_polynomials.py:88-90`; `r`, `x`, `q` are set at `bounds/traced_modes.py:258, 262, 263` (sections `ChebyshevGrid.__init__` and `TileGrid.__init__` of their pages conclude both, at the same exact nodes); `node_amplitudes` puts them in by name, functions of r as columns and functions of x as rows (`bounds/cell_polynomials.py:174-177`). The class is made at `bounds/cell_polynomials.py:43`.

## `CylinderCalculus.add` (lines 70-77)

For two objects that stand for ρᵖf and ρˢg, and c = ±1, the function returns an object that stands for ρᵖf + c·ρˢg. Its power is min(p, s), its order the smaller of the two orders. As long as the powers differ, the object with the larger power is rewritten by ρᵖf = ρ^(p−2)·(r²q·f), because ρ² = r²q. The arguments are not changed. *Assumptions:* (T); p−s is even, *test* :76. If p−s is odd, the two loops leave powers that differ by 1, and the test stops the call. *Callers:* :81, :83, :87, :93, and `bounds/cell_polynomials.py:52, 54, 56`.

## `CylinderCalculus.d_rho` (lines 79-83)

For an object that stands for ρᵖf, of order n ≥ 1, the function returns one of order n−1 that stands for the derivative with respect to ρ at fixed z:
∂_ρ(ρᵖf) = ρ^(p+1)·r⁻²·(Df − x∂_xf) + p·ρ^(p−1)·f.
Its power is p−1, or 1 if p = 0, where the last term is absent. *Why:* r² = ρ²+z² and x = z/r give ∂_ρr = ρ/r and ∂_ρx = −xρ/r². So ∂_ρf = ρr⁻²(Df − x∂_xf), and the product rule gives the rest. *Assumptions:* (T), (P). *Caller:* `CylinderCalculus.gradient` (:96).

## `CylinderCalculus.d_z` (lines 85-87)

For an object that stands for ρᵖf, of order n ≥ 1, the function returns one of order n−1 with the same power that stands for the derivative with respect to z at fixed ρ:
∂_z(ρᵖf) = ρᵖ·r⁻¹·(xDf + q∂_xf).
*Why:* ∂_zr = x and ∂_zx = 1/r − z²/r³ = q/r. *Assumptions:* (T), (P). *Caller:* `CylinderCalculus.gradient` (:96).

## `CylinderCalculus.gradient` (lines 89-96)

**Assumes.**
- (T) and (P) for three objects v₀, v₁, v₂ of order ≥ 1. They stand for the components of a vector field in the directions e_ρ, e_φ, e_z, without the factor exp(iμφ). *Caller:* `bounds/cell_polynomials.py:55` for the velocity (order 2), `:57` for its curl (order 1).
- The second argument is the exact number iμ, with the μ of this factor. *Caller:* `bounds/cell_polynomials.py:49`: μ = j·m with whole numbers j and m.
- The powers of v₀ and v₁ have the same parity. *Test* :76, in `CylinderCalculus.add`, if μ ≠ 0; if μ = 0 it is not needed.

**Concludes.** One output, a 3×3 list of objects. Entry (a, b) stands for the component a of the derivative in direction b, that is, of ∂_ρ, (1/ρ)∂_φ, ∂_z for b = 0, 1, 2, again without the factor exp(iμφ). The columns 0 and 2 have an order one lower than v, column 1 has the order of v.

**Computes.**
- Column 0: ∂_ρv_a by `CylinderCalculus.d_rho`. Column 2: ∂_zv_a by `CylinderCalculus.d_z`.
- Column 1: ρ⁻¹·(iμv₀ − v₁, iμv₁ + v₀, iμv₂). The factor ρ⁻¹ lowers the power by 1.
- For μ = 0 the branch :95 writes (−v₁, v₀, 0) at once. Both branches give the same formulas.

**Why.** ∂_φe_ρ = e_φ, ∂_φe_φ = −e_ρ and ∂_φe_z = 0. So ∂_φ of (v₀e_ρ+v₁e_φ+v₂e_z)·exp(iμφ) is ((iμv₀−v₁)e_ρ + (iμv₁+v₀)e_φ + iμv₂e_z)·exp(iμφ). The derivatives with respect to ρ and z do not act on the three vectors. *Orders and powers in the two uses:* the velocity has the powers 1, 1, 0 and order 2. Its curl has the powers −1, 1, 0 and order 1. The gradient of the curl needs entry (0,0) of each table only, so order 0 is enough. All sums have equal parity. ∎

**Used by.** `amplitude_expressions` (`bounds/cell_polynomials.py:55, 57`).

**Open.** Nothing.

## `CylinderCalculus.value` (lines 98-103)

For an object that stands for ρᵖf the function returns a formula for the number ρᵖf itself: the entry F₀₀, multiplied |p| times by ρ or by 1/ρ. If F₀₀ is the exact 0, the result is the exact 0. *Assumptions:* (T), (P); the values of ρ and 1/ρ from `CylinderCalculus.__init__`. *Callers:* `bounds/cell_polynomials.py:58-60`, for all 24 amplitudes, with −2 ≤ p ≤ 1.

## Other functions

| function | lines | what it is |
|---|---|---|
| `axis_symbol` | 16-18 | part of `CylinderCalculus.__init__`: a real named symbol, marked as a function of x or of r |
| `RhoJets.__init__` | 24-27 | glue: stores p and the table; the order is the number of rows minus 1 |
| `RhoJets.build` | 29-30 | glue: makes the entries (a,b) with a+b ≤ n from a rule and keeps p |
