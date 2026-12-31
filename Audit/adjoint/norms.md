# adjoint/norms.py

The box is the set of fields W(q) = W₀(q) + Σ qᵢWᵢ with |qᵢ| ≤ rᵢ. W₀ is the centre, W₁, …, W_k are the tangents. This file bounds from above the norms that the final inequalities need: the L² and L³ norms of the k adjoint fields ζⱼ, the L² norms of the k forces b_l, the L³ norms of the gradients ∇Wᵢ, the L³ norm of Σ qᵢ∇Wᵢ over the box, and the change of ∇W₀ when the exponent of growth β moves by κ.
All integrals are Gauss sums over the cells of a grid in t = R/(R+L0) and x. The card adds them cell by cell; 16 parts share the cells.
`adjoint/norms_stage.py` stores the sums and merges them. `final.py` reads five results (:106-107): bounds for ζ in L² and L³, for b, for the box and for one more field W^s. Before use it adds 10⁻²⁰ to each (:554, :570-572, :586).

**Notation.** A line number without a file belongs to the file named last before it in the same item, or else to this file. u = 2⁻⁵³, RN is rounding to nearest. UP is the double nearest to 1+10⁻⁹ (`adjoint/adjoint_defect.py:26`); this is 1 + 9.007·10⁶ u. A *ball* (h, l, r) *encloses* z as in `Common/Words.md`, section 2; here only |z−h−l| ≤ r for finite h, l, r is used. "L1" to "L10" are the entries of `Common/Assumptions.md`, section 8.

**Fields.** R > 0 is the radius, x in [0,1] the cosine of the polar angle, q = 1−x², dμ = R² dR dx. A field is a real sum of modes: F = Σ mult(k)·Re(F_k(R,x)·e^{i(k₁a₁+k₂a₂)}) over a finite set K of *keys* k = (k₁,k₂). Here mult(0) = 1 and mult(k) = 2 otherwise. The angles a₁, a₂ depend on time and on the azimuth; at a fixed time each of them runs evenly over the circle, and a₁−a₂ does not depend on the azimuth. They also contain a phase that depends on R (Θ on the page `orbit/defect_program.md`), added to a₁ and subtracted from a₂; for a fixed R it only shifts the angles. F_k is meant without this phase, but the derivatives take it into account. An x < 0 is the mirror image, which gives the same norms.

**Class of a cell.** The cut-off χ is 0 on cells of class 0, 1 on class 1, a polynomial that is not constant on class 2 (`orbit/cell_grid.py:125`). κ enters only where χ ≠ 0.

**Sizes.** Several sections use these limits, called (Z):
- at most 10⁴ nodes in a cell, 10⁵ cells, 2000 keys, |k₁|, |k₂| ≤ 100, 1000 fields;
- weights of the rules between 10⁻³⁰ and 10⁶⁰; 1/R ≤ 10⁴ and R ≤ 10¹⁴ at the nodes; 1/q ≤ 10⁸;
- at most 1000 directions, and 10⁻¹² ≤ rᵢ ≤ 1.

*Data check: `defect/ranges.py:236-244`, called at :366, and :256, :260, called at :369. It stands in a later stage. That stage builds the same grid again with `prepare` (:337), for all cells and with the same 8 nodes per worker. `final.py` needs its result (`driver/stages.py:77-79`). The comparisons fail for "not a number".*

There is **no range monitor** in this file. So each conclusion carries the absolute loss that very small numbers can cause (`Common/Words.md`, section 3).

## `gradient_frame` (lines 33-66)

**Assumes.**
- For each node, each key and each s = 0, …, 15: |z_s − m_s| ≤ rad_s + 2⁻¹⁰⁷², where z_s is the exact component s of the field and m, rad are the two arrays handed on, and each rad_s is a number ≥ 0 or +∞. *Caller (rad_s ≥ 0): `amplitudes` forms rad as a rounded product of numbers ≥ 0. Caller: `cell_norms` at :243 (from `amplitudes`, :241) and at :253 (from `centre_amplitudes`, :252). `amplitudes` (`adjoint/adjoint_defect.py:206-226`) concludes exactly this; see also "The loss in `amplitudes`" below. `centre_amplitudes`, conclusion 1, hands it on.*
- The meaning of the 16 components, with D = R∂_R and h the azimuthal wave number: 0, 1, 2 are A, DA, ∂ₓA; 3, 4, 5 the same for B; 6, 7, 8 the same for C; 10 and 11 are ihB and ihC; 15 is ihA/q. Component 9 and 12 to 14 are not read. *Caller: the plan of kind 'W' (:73, :75-76), `adjoint/adjoint_defect.py:89-100`.*
- x̂ and q̂ are the high words of the balls of x and q = 1−x² at the node, with |x̂−x| ≤ 1.01u·x, |q̂−q| ≤ 1.01u·q and 0 ≤ x ≤ 1. *Caller: :202, from `node_symbols` (`orbit/box.py:97-104`) and `node_ball` (`orbit/cell_grid.py:208-249`). Low word and radius are dropped here, and that section gives the bound only if the radius is below 2⁻⁶⁰ of the number. No line tests this. Specification: L4; a count in the source of FLINT 3.6.0 gives less than 2⁻²⁶².* If all else is as stated, an error of 4u would still do in this function.
- The modulus of a complex array on the card has a relative error of at most 5u. *Specification: L1 (5u+4u²); source of PyTorch 2.9.1 with the CUDA table for `hypot`. An error of 1/4 would already do in this function.*
- A real number times a complex one (:49-52) is rounded once in each part. PyTorch first turns the real number x into x+0i; for finite numbers this changes nothing. *Specification: L1, error ≤ 3u; source of PyTorch 2.9.1.* If all else is as stated, an error of 4u would do.

**Concludes.** There are two outputs, `frame` and `radii`, each with 9 components. Nothing is changed. Put

f = (DA, DB, DC, ∂ₓA + B, ihA/q − C, A + xB − q∂ₓB, xC − q∂ₓC, ihB − xC, ihC + A + xB).

1. |f_c − frame_c| ≤ radii_c + 2⁻¹⁰⁷⁰ for each c, if frame_c and radii_c are finite.
2. If a number that enters component c is infinite or not a number, then frame_c or radii_c is not finite, and nothing is claimed.

What the caller uses: f is R times the gradient in the moving frame, and

R²·|(∇F)_k|² = |f₁|² + q(|f₂|²+|f₃|²+|f₄|²+|f₅|²) + |f₆|²+|f₇|²+|f₈|²+|f₉|².

This agrees term by term with the formula from which the degrees are planned (`adjoint/field_algebra.py:38-43`).

**Computes.** The nine sums above with the held numbers: each product with x̂ or q̂ rounded once, each addition rounded once, in the real and in the imaginary part. The radius: e_s = RN(rad_s + RN(8u·|m_s|)); radii_c = RN(UP · the rounded sum of the e_s that occur in component c).

**Why.** A summand m_s of a component meets one factor x̂ or q̂ (error 1.01u), at most one product and two additions: at most 5u|m_s|. The program charges 8u|m_s| with a computed modulus (error 5u). For x, q ≤ 1 the radii of the products are at most rad_s. The sums of the radii lose at most 4u, and UP pays them. A product that is too small loses at most 2⁻¹⁰⁷⁵ in each part. In a component there are at most two complex products, three products 8u·|m_s| and the last one with UP: at most (2√2+4)·2⁻¹⁰⁷⁵ < 2⁻¹⁰⁷² together. The entries bring at most 3·2⁻¹⁰⁷² more, since a component has at most three of them and x, q ≤ 1. That is 2⁻¹⁰⁷⁰ in all.

*The loss in `amplitudes`.* There mid = h and rad = RN(RN(|l|+ρ)·(1+8u)), with a rounded modulus |l| (`adjoint/adjoint_defect.py:223-226`). The ball (h, l, ρ) encloses z without a loss. In the normal range the factor 1+8u pays 5u for the modulus and two roundings. Below 2⁻¹⁰²² the modulus can lose a few 2⁻¹⁰⁷⁴ and the product 2⁻¹⁰⁷⁵; the sum loses nothing. With at most 3·2⁻¹⁰⁷⁴ for the modulus this gives |z − mid| ≤ rad + 2⁻¹⁰⁷². The size of z does not enter, so **no limit for the derivatives of the cut-off χ is needed here**. L1 has a clause for this case (at most 2.5·2⁻¹⁰⁷⁴, and the modulus of 0 is 0). Any loss up to 10⁻³⁰⁰ in `amplitudes` would leave all numbers under `l3_bound`, `cell_norms` and `norm_bounds` as they are.

**In Lean.** `gradient_frame.contract` (`norms.lean`), for one node and one key. Each radius is ≥ 0 or +∞. If frame_c and radii_c are finite, then all numbers that enter component c are finite and conclusion 1 holds. Assumed: 0 ≤ x ≤ 1 and q = 1−x²; x̂ and q̂ within 1.01u; rad ≥ 0 or +∞; |z−mid| ≤ rad + 2⁻¹⁰⁷² where mid and rad are finite (`amplitudes`); the modulus of the card has a relative error of at most 5u, or an absolute one of 3η below 2⁻¹⁰²² (L1). L1 itself gives 5u+4u², so the theorem asks a little more than L1; by hand an error of 1/4 would do (see Assumes). Not in Lean: the meaning of the 16 components and the formula for R²|(∇F)_k|².

**Used by.** `cell_norms` (:243, :253).

**Open.** Nothing.

## `plan_cell` (lines 69-118)

This function computes with whole numbers and formal polynomials only. Its doubt is high, because no other line of this stage checks its result with a longer rule. So it is written like a contract function.

**Assumes.**
- `grid` stands at a cell (i, j); the keys are numbered; the fields carry their families. *Caller: `prepare` (:276), after `number_keys` (:268).*
- For each component of each field that is not zero on the cell, `plan_slots` and `plan_families` return the component with a valid degree tuple. *Valid* means: the component is a polynomial of the stated degrees in t and x, times the stated powers of t, 1−t, 1−x, 1+x and of the quadratic d(t) that belongs to R²+r_c². *Caller: `adjoint/adjoint_defect.py:175-203`, `orbit/box.py:59-77`, `orbit/defect_program.py:239-265`. Those sections conclude it (`plan_slots`, conclusion 3; `plan_families`, conclusion 2; `slot_degrees`).*
- `count_degree` gives a valid tuple for a formal polynomial, if its leaves have valid tuples. *Caller: `orbit/polynomials.py:109-137`; that section concludes it.*
- `gradient_square` is R²|∇F|² in the components. *Caller: `adjoint/field_algebra.py:38-43`; that section concludes it.*
- There is at least one tangent. *Test `adjoint/adjoint_stage.py:47`: for k = 0 the minimum of an empty list stops the run. Without tangents line 75 would leave out the centre, and `far` would be 0.*
- The tangents and the centre depend on κ only through the ball κ on cells of class ≠ 0. *Caller: argument 'ball' at :73 and :76; `orbit/defect_program.py:83-100`.*
- The fields carry no pressure. *Test: `adjoint/norms_stage.py:47-49` for the test fields; for the others it is removed at :32, :35, :41.*

**Concludes.** The output is a dictionary p, or nothing (`None`). Side effects are entries in caches only (`grid.fams`, `grid.cache`, compiled programs).
1. *p has* the slots of the tangents, of the test fields (ζⱼ and b_l) and of the centre; the centre only on cells of class ≠ 0.
2. *Degrees.* p['int_deg'] has a valid degree tuple for each of these integrands that is not formally zero, for each fixed κ and for each group of keys: |∇Wᵢ|², |∇Wᵢ|⁴, |v|², |v|⁴ for the test fields v, and R²|∇W₀|⁴.
3. *Nodes.* p['nodes'] = (N₁, N₂), and 2N−1 is at least the degree that the weight rule needs, in t and in x. The program tests this once more when the weights are formed (`orbit/cell_grid.py:284-287`). An integrand with a pole on the cell stops the run (`orbit/cell_grid.py:267-273`).
4. *κ in the test fields.* On a cell of class ≠ 0 each key of a test field that is present has k₁ = k₂ (test :80-81). Such an amplitude does not depend on κ. So planning the test fields without κ (:74) is right.
5. *None* is returned only if all five integrands are formally zero. Then the test fields and the gradients of the tangents vanish on the cell. The gradient of the centre vanishes there, too, or it is not needed (class 0).
6. p['cost'] is a positive number for sharing out the work. Nothing rests on it.

A degree tuple with only zeros is kept, because a tuple that is not empty counts as true (:109).

**Computes.** The formal polynomials are Σ over the nine squares of the section above, divided by R²; their squares; |v|² = |v₁|² + q(|v₂|²+|v₃|²) and its square; R² times the square for the centre. For each: the degree tuple, then N = 4·⌊(⌊d/2⌋+4)/4⌋ with the needed degree d, the largest over the integrands. This gives N ≥ ⌊d/2⌋+1, so 2N−1 ≥ d.

**Why.**
- *Conclusion 1.* Read off :70-77. The centre is planned if the class is not 0 and there are tangents, which is assumed. Otherwise its list of fields is empty, and `plan_slots` gives an empty plan.
- *Conclusion 2.* For a tuple T let L(T) be the set of functions on the cell for which T is valid. It is a vector space, closed under complex conjugation; products of functions of L(T) and L(T′) lie in L(T+T′); L(T) and L(T′) lie in L of the joined tuple. So the tuple that `count_degree` finds for a formula stays valid if in each summand every symbol is replaced by any function of its space, with constant complex factors, and if finitely many results are added. For fixed κ the slots of all fields and keys of a side lie in L of their tuple. By `gradient_square` the nine entries of R∇F have the squares in :99-100, so |∇F|² = R⁻²·(this sum); this holds for a group of keys, since sums of modes with constant factors stay in the spaces, and for the products of a mode with a conjugate mode. |v|² = |v₁|² + q(|v₂|²+|v₃|²) for v = (v₁, sv₂, sv₃). The other three formulas are products of these. For the centre R²·(R⁻²·…)² is R²|∇W₀|⁴. At :87 the second index of a test slot, the power of κ, is dropped. No entry is lost: the test fields are planned without κ (:74), so only the empty power occurs.
- *Conclusion 3.* `weight_rule` gives the needed number of nodes, or an error for a pole. `rounded_rule` takes N as under Computes: with k = ⌊d/2⌋, 4⌊(k+4)/4⌋ ≥ k+1, so 2N−1 ≥ 2k+1 ≥ d. The maximum is taken over all integrands and for each axis.
- *Conclusion 4.* In the formulas κ occurs only with the factor k₁−k₂ (`Audit/orbit/defect_program.md`, `DefectFormulas.__init__`), and the test is on all keys of the plan.
- *Conclusion 5.* A symbol is the exact 0 only for a slot that is in no group. A formal sum with a term that is not the exact 0 is never the exact 0, whatever the terms are (`Audit/arith/balls.md`, `Ball.__add__`), and a product is the exact 0 only if a factor is. So a slot that is present makes its linear form, the square and the whole sum different from the exact 0. So if |∇W_i|² is formally 0, all slots that it reads are missing, and the exact gradient is 0; the same for |v|² and for the centre. On class 0 the centre is not needed: χ is 0 there, and κ changes nothing.
- *Conclusion 6.* The number is ≥ 10⁶. ∎

The stage `adjoint` computes some cells again with a longer rule (`adjoint/adjoint_defect.py:640-652`). This stage does not, and a degree that is too small would not be noticed. So conclusion 2 rests entirely on the pages of `orbit/defect_program.py` and `orbit/polynomials.py`.

**Used by.** `prepare` (:276). Through it `defect/ranges.py:337` builds the same plans.

**Open.** Nothing.

## `l3_bound` (lines 125-179)

**Assumes.**
- For each node, each component c and each key k in K: |z_{c,k} − mid| ≤ rad + 2⁻¹⁰⁷⁰. *Caller: `cell_norms` at :233 (from `amplitudes`, :226; loss 2⁻¹⁰⁷² by `gradient_frame`, **Why**) and at :244 (from `gradient_frame`, :243, conclusion 1).*
- The numbers cw, w₂, w₄ are ≥ 0 and at least as large as the exact numbers c_c(n), W₂(n), W₄(n) ≥ 0 at the node n. *Caller: `cell_norms` (:205, :210-211). Test of the sign: :206; "not a number" fails; +∞ passes, and then the result is not finite.*
- The keys are distinct, and K never has both k and −k for k ≠ 0. *Caller: `cell_norms` (:218, :237). For the stored fields: `_half_families`, conclusions 1 and 2, on the page `data/read.md`. Each key stands in one group: tested at `adjoint/adjoint_defect.py:199` for the tangents; for the test fields the section `plan_families` (`orbit/box.py:59-77`) concludes it. With both k and −k, line 168 of this file would overwrite one of them.*
- K is not empty. *Caller: :217 and :236; an integrand is planned only if a component is present. For an empty K the call stops with an error.*
- The sizes (Z). So the width w below is at most 201, and there are at most 102 groups. *Data check, see the top of the page.*
- The error of a sum or of a matrix product of n terms is at most that of n rounded additions in some order. *Specification for sums: `Common/Assumptions.md`, section 5. Matrix product: the bound (P) on the page `arith/fma_products.md`, switched on at `driver/stages.py:75`; a test at `adjoint/norms_stage.py:76` shows that a product of size 2⁻²⁰⁰ is not set to 0.* The modulus and the powers 2 and 1/3 on the card have relative errors of at most 5u (10⁻¹⁰ would do). *Specification: L1, L5; source of PyTorch 2.9.1 with the CUDA table.*
- The held roots of unity are within 1.01u of the exact ones in each part. *Caller: `twiddle` (:156), from `orbit/torus.py:28-35`. The radius of the roots is dropped, and that section gives this bound only if the radius is below 10⁻²⁰ (L4) and if `float` of an Arb number gives the nearest double (L3). No line tests it. Both are settled: L4 by a count in the source of FLINT 3.6.0 (radius below 2⁻²⁵⁵), L3 by the source of python-flint 0.9.0 and documents of FLINT.* An error of 10u would still do.

**The exact number.** Take all modes ±k with k in K, and z_{−k} = the conjugate of z_k. Put them into groups λ:
- λ = 0: all modes with k₂ = 0, both signs; the angle is a₁.
- λ = −1: all modes with k₁ = 0 and k₂ ≠ 0, both signs; the angle is a₂.
- λ = l ≥ 1: all modes (k₁, l) with k₁ ≠ 0; the angle is a₁.

A mode with k₁ ≠ 0 and k₂ < 0 is left out; it is the conjugate of a mode that is kept. Let g_{λ,c}(n, a) be the sum of z_{c,k}·e^{i·(the k of the angle)·a} over the group. For p = 2 and 4 let I_p(λ) = Σ_n W_p(n) · mean over the circle of (Σ_c c_c(n)|g_{λ,c}(n,a)|²)^{p/2}. Then

**v = I₂(0)^{1/6}I₄(0)^{1/6} + I₂(−1)^{1/6}I₄(−1)^{1/6} + 2·Σ_{l≥1} I₂(l)^{1/6}I₄(l)^{1/6}.**

**Concludes.** One output, the returned number v̂. No argument is changed.
1. If v̂ is finite, then v ≤ v̂ + 4.5·10⁻³⁰.
2. If an entry of mid, rad, cw or a weight is infinite or not a number, then v̂ is not finite. Each key belongs to a mode that is kept, so no entry is overlooked.
3. The argument `memory` changes only the size of the blocks. Conclusion 1 holds for each value.

*What the caller makes of it.* Let the W_p be weights for which Σ_n W_p(n)G(n) ≥ ∫G dμ over the cell, for the integrands G ≥ 0 planned in `plan_cell`. Then for each time the L³ norm of the field over the cell and its mirror image is at most (4π)^{1/3}·v.

**Computes.** All modes, their group and their place j = 0, …, w−1 in the group; N = 2w−1. For each node:
- samples g = E·z with E_{sj} = e^{2πi·sj/N};
- error per group: e = UP · RN(√(max_c cw_c)) · Σ_c Σ_k (rad + (4w+20)·1.1u·|mid|), a key counted as often as it occurs in the group;
- F = (UP·√(Σ_c cw_c|g_c|²) + e)², then the means of F and F² over the N samples, times w₂ and w₄, summed over the nodes;
- v̂ = UP · Σ_λ (1 or 2)·(√(I₂I₄))^{RN(1/3)}.

A factor e^{i·j₀·a}, which moves the lowest place to 0, does not change |g|.

**Why.** *Norm.* ∫|g|³ ≤ (∫|g|²)^{1/2}(∫|g|⁴)^{1/2}, and the norms of the groups are added; |g_λ| depends on one angle only. *Samples.* |g|⁴ has degree at most 2(w−1) < N in e^{ia}, so the mean over N samples is exact. *Rounding.* Transform and roots need at most (2√2·w+3)u·Σ|z|, charged are 1.1(4w+20)u. The exponent RN(1/3) is smaller than 1/3 by 1.9·10⁻¹⁷; this changes the root by less than 1.4·10⁻¹⁴ of its value. The sums over nodes, samples and groups need less than 4000u in v̂ after the root, UP has 9·10⁶u. *Small numbers.* A group with all sizes below 10⁻⁵³ gives at most 2.2·10⁻³²; above that the loss is relatively below 10⁻¹³; an underflow of I₂I₄ costs at most 6·10⁻⁵²; times 2·102 groups. The loss 2⁻¹⁰⁷⁰ in each entry is included: a group with an entry above 10⁻⁵³ does not feel it, a smaller group stays below the 2.2·10⁻³². This count uses only the sizes (Z), no upper limit for the entries: if one is so large that something overflows, v̂ is not finite and the merge stops.

**In Lean.** `l3_bound.contract` (`NormsCellBound.lean`; the definition is in `NormsCell.lean`; that there is a result: `l3_bound.exists_result`, `NormsCellAll.lean`). If v̂ is finite, then every entry of mid, rad, cw and of both weights is finite, v̂ ≥ 0, and conclusion 1 holds for every field within rad + 2⁻¹⁰⁷⁰ and for all exact factors and weights between 0 and the held ones; v is taken with the integrals over the circle. The first part is conclusion 2.

- *Assumed in the theorem:* at most 9 components, 10⁴ nodes and 2000 keys, at least one key, |kᵢ| ≤ 100, keys distinct and never k and −k; the held roots within 2u in modulus (1.01u in each part gives this); rad, cw and the weights ≥ 0 or +∞; where finite, cw ≤ 10²⁰ and 10⁻³⁰ ≤ w₂, w₄ ≤ 1.1·10⁶⁰ (the sizes (Z) with :205 and :210-211); the conditions of `product.contract` on the reports of failures (`arith/fma_products.lean`).
- *The library facts in the definition:* the modulus with 5u (`torch_modulus`, `adjoint/adjoint_defect.lean`; L1 itself gives 5u+4u², so Lean asks a little more than L1); the mean and the power 1/3 (`torch_mean`, `torch_power`, `NormsCellGroup.lean`; the power only from below, with 6u and 2⁻¹⁰⁰⁰); sums (`Assume.torch.sum`); the two matrix products (`product` of `arith/fma_products.lean`).
- *By hand:* conclusion 3. The definition calls each matrix product once for all nodes; the program calls it for one block of nodes after the other. The proof takes from a product only the bound for each entry, which holds in each call, and adding the sums of the blocks is one more order of the same sum.
- *Not in Lean:* the arrays as objects, the call of `twiddle` (the roots are an argument) and the stop for an empty K.

**Used by.** `cell_norms` (:233, :244).

**Open.** Nothing.

## `centre_amplitudes` (lines 182-191)

**Assumes.**
- The plan was made with κ as a ball. *Caller: `cell_norms` (:252), plan from :75-76.*
- `amplitudes` encloses each component for each κ in the ball with centre 0 and radius `grid.kappa_bound` that `grid` holds at that moment. *Caller: `adjoint/adjoint_defect.py:206-226`, up to the loss 2⁻¹⁰⁷²; `node_ball`, name "bb", on the page `orbit/cell_grid.md`. The centre is 0, because no line of the program sets `kappa_centre`.*
- The cell has class ≠ 0. *Caller: :251; the integrand of the centre is planned only there (:75).*

**Concludes.** Outputs: the two arrays mid and rad, 16 components, one field. Two fields of `grid` are touched.
1. |z_s(κ) − mid_s| ≤ rad_s + 2⁻¹⁰⁷² for **every κ in [−1, 1]**, each component s of the centre W₀, each node, each key.
2. Afterwards `grid.kappa_bound` has its old value, and the stored ball of κ is dropped, so that the next use forms it again. This holds also if the computation stops with an error, for example for lack of memory.

*What it is for.* The interval [−1,1] is much larger than the true range |κ| < 0.05. `norm_bounds` needs the supremum over [−1,1] to bound the difference between κ and 0 (number `far`).

**Computes.** Sets the radius of the κ ball to 1, drops the stored ball, computes the amplitudes, restores.

**Why.** Conclusion 1 is the assumption on `amplitudes` with radius 1; for the loss see `gradient_frame`, **Why**. The stored ball is dropped before the computation, so the old radius cannot be used; and after it, so the new radius cannot survive. The restoring lines stand in a `finally` block.

**Used by.** `cell_norms` (:252).

**Open.** Nothing.

## `cell_norms` (lines 194-257)

**Assumes.**
- p is the plan of this cell, and `grid` stands at this cell with the nodes of the plan. *Caller: `prepare` (:290) and `evaluate` (:313).*
- For each planned integrand G ≥ 0: Σ_n W(n)G(n) ≥ ∫G dμ over the cell, with exact numbers W(n) that the weight balls enclose. *Caller: `orbit/cell_grid.py:280-300`, called in line 196 of this file with `signed` = 0. Then the tables hold a majorant of the singular factor (`orbit/tables.py:271-275`, :311-315). It is conclusion 1 of `CellGrid.weights` (page `orbit/cell_grid.md`), with the degrees from `plan_cell`.*
- The high word of each weight ball is ≥ 0. *Data check: `defect/ranges.py:234-236`, in the later stage `ranges`; the lower ends of all radial and angular weights are > 0. The program takes the high word here without its modulus. For a negative high word the sum in line 205 of this file could cancel, and the factor UP would not pay the rounding.*
- After :205 the weights are ≥ 0. *Test: :206; "not a number" fails, +∞ passes and gives sums that are not finite.*
- `amplitudes` encloses the components of the fields, for each κ with |κ| ≤ `grid.kappa_bound`, up to an absolute loss of 2⁻¹⁰⁷². *Caller: `adjoint/adjoint_defect.py:206-226`; the size of the loss: `gradient_frame`, **Why**.*
- All keys have k₁+k₂ ≥ 0, no two keys are k and −k, and each key stands once in a plan. *Caller: as in `l3_bound`.*
- The modulus of a complex array on the card has a relative error of at most 5u. x**2 and x**3 of an array are rounded products, one and two. *Specification: L1, L5; source of PyTorch 2.9.1 with the CUDA table.* The results are multiplied by 1+10⁻⁹ or by a larger reserve.
- Line 227, `torch.sqrt(sq) @ to_group`, is a matrix product on the card. It has the bound (P) of the page `arith/fma_products.md`, like the two products of `l3_bound`. *Specification: that page, switched on at `driver/stages.py:75`.*
- The high words x̂, q̂, r̂ of the balls of x, q and R (:202) have relative errors of at most 1.01u; for q̂ and r̂ in the factors (:210-211) 10⁻¹⁰ would do. *Caller: `orbit/cell_grid.py:208-249`, since the dropped radii are small: L4; a count in the source of FLINT 3.6.0 gives less than 2⁻²⁶² of the number.*
- Each rᵢ is 0 or at least 10⁻²⁵⁰, their sum is at most 1000, and there are at most 10⁴ directions. *Data check: `defect/ranges.py:250-263` (rᵢ in [10⁻¹², 1], at most 1000 directions), in the later stage `ranges`; the field W^s has r = 0 (`adjoint/norms_stage.py:57`).*
- Each weight ball (h, l, r) that the card holds is finite, h ≥ 0, r ≥ 0, h+|l|+r ≤ 10⁶⁰, and the exact weight W at its node is ≥ 10⁻³². *Supplier: `defect/ranges.md`, `check_factor_sizes`, conclusions 4 and 5, for the held numbers (the held weight W′ = UP·(h+|l|+r) is between weight_min ≥ 10⁻³⁰ and weight·(1+10⁻¹²)+2⁻⁴⁰ ≤ 10⁶⁰·(1+10⁻¹²)+2⁻⁴⁰, so h+|l|+r ≤ 10⁶⁰, since UP is about 1+10⁻⁹). For W: the test of `defect/ranges.py:234-237` is on the factor balls, low ≤ RN(RN(RN(h−|l|)−r)/UP), where each factor of W lies between h+l−r and h+l+r; `weight_floor` (`NormsCellWeights.lean`) gets W ≥ 10⁻³² from it, without any smallness of the radii.*
- The sizes (Z). *Data check, see the top of the page.*
- In the run that counts, the entries of S are 0 at the start. *Caller: `with_memory_retry` (`adjoint/adjoint_defect.py:564-575`) hands on new zeros for each attempt.*

**Concludes.** The function returns nothing. **Dry run** (`grid.dry`, call at :290): it only notes which tables are needed; S and D stay as they are.

**Real run** (call at :313). Outputs are the changed arrays in S and, if tangents are planned, one new last row in D['tangent_l3']. Write S_k(v) = ∫(|v₁|²+q|v₂|²+q|v₃|²) dμ over the cell for the mode k of a test field v, and v_c(F) for the number v of `l3_bound` for the field F on this cell. All numbers are for this cell. If they are finite, then:

| entry | is at least |
|---|---|
| zeta_sq[j] + 10⁻²⁴⁰ | Σ_k mult(k)·S_k(v_j) |
| (zeta_sup_sq[j])^{1/2} + 10⁻¹²³ | the root of (Σ_{k₁+k₂=0} mult(k)S_k^{1/2})² + 2Σ_{n>0}(Σ_{k₁+k₂=n}S_k^{1/2})² |
| (zeta_cube[j])^{1/3}·(1+2u) + 5·10⁻³⁰, for j < k | v_c(ζ_j) |
| row[i] + 4.5·10⁻³⁰ | v_c(∇Wᵢ), for each κ with \|κ\| ≤ `grid.kappa_bound` |
| (grad_cube[i])^{1/3}·(1+2u) + 5·10⁻³⁰ | the same number |
| (box_cube)^{1/3} + 5·10⁻²⁷ | Σᵢ rᵢ·v_c(∇Wᵢ) |
| centre_fourth[k] + 10⁻²³⁰ | the supremum over \|κ\| ≤ 1 of ∫R²·\|(∇W₀)_k(κ)\|⁴ dμ |

- Entries of fields or keys that are not planned on the cell get nothing; there the exact number is 0.
- The line for ζ_j is skipped if all its squares are exactly 0 (:232). Then v_c(ζ_j) ≤ 10⁻⁸⁰. "Not a number" is not skipped.
- *Not finite.* If a number of `amplitudes` that is read here is infinite or not a number, then an entry of S, and for tangents also of the row, is not finite. The tests at :345 and :349 then stop the merge. (The slots 9 and 12 to 14 are not read.)
- The number `memory` changes only the size of the blocks.
- *Fault word.* Line 257 stops the run if the fault word is set. No kernel of this stage was found that sets it. All work here runs on the default stream. Nothing on this page rests on this line.

**Computes.**
- Weights: ŵ = RN(UP·RN(RN(h+|l|)+r)). Factors of the components: (1, q̂, q̂)·UP for the test fields; (1, q̂, q̂, q̂, q̂, 1, 1, 1, 1)·UP/r̂² for gradients.
- Test fields: S_k as Σ_nodes ŵ·Σ_c factor·(UP|m|+rad)²; from it the two sums of the table; the cube of `l3_bound`.
- Tangents: `gradient_frame`, then v̂ᵢ of `l3_bound`; v̂ᵢ³; the row (v̂₁, …); (Σᵢ RN(rᵢ)·UP·v̂ᵢ)³.
- Centre: G = Σ_c factor·(UP|frame|+radii)²; then Σ_nodes G²·r̂²·ŵ.

**Why.** *Modulus.* |z| ≤ |m|+rad, and UP pays the 5u of the modulus. *Sums.* A sum over 10⁴ nodes and 2000 keys loses less than 1.3·10⁴u, and each of the factors ŵ, UP/r̂² and UP|m| has 9·10⁶u to spare. *Same time.* Modes with the same n = k₁+k₂ have the same dependence on the azimuth and can add up; modes with different n are orthogonal. This gives the second line, for every time. *Box.* |Σ qᵢ∇Wᵢ|₃ ≤ Σ rᵢ|∇Wᵢ|₃ on the cell. *Small numbers.* A square loses at most 2.5·10⁻²⁵⁹ in S_k. The loss 2⁻¹⁰⁷² of an entry m changes its square by about 2⁻¹⁰⁷¹|m|: for |m| ≥ 10⁻²⁰⁰ this is relatively below 10⁻¹²⁰, and UP pays it; for smaller |m| it is below 10⁻⁵⁰⁰.

**In Lean.** `cell_norms.contract` (`NormsCellAll.lean`) has the seven rows of the table for the real run, for finite entries, with these losses. The definition is in `NormsCellNorms.lean`. The parts are `cell_tests.contract` (`NormsCellTests.lean`), `cell_tangents.contract` and `cell_centre.contract` (`NormsCellGrad.lean`). `cell_norms.exists_result` shows that there is a result (there for at most 10⁴ test fields; data check `defect/ranges.py:244`). `gradient_frame` enters as `FrameContract`, which `NormsCellFrame.lean` proves from `gradient_frame.contract`. An example there meets all hypotheses of the contract at once, with one test key (0,0) and one tangent key (1,0), so with N = 1 and N = 5; its modes and their radii are 0. The test fields and the tangents have their own numbers of samples N, so the theorem takes a table of roots for every N.

- *Two differences in form from the table.* S_k in Lean is the sum over the nodes, Σ_n W(n)·Σ_c factor·|z|². That the integral over the cell is at most this sum (second item under Assumes) is used by hand, here and in the last row. The second row is written with the kinds k₁+k₂ as the code forms them; with k₁+k₂ ≥ 0 it is the expression of the table.
- *Assumed in the theorem:* the sizes (Z) as far as they concern one cell (at most 10⁴ nodes and 2000 keys, |kᵢ| ≤ 100, 10⁻⁸ ≤ q, 10⁻⁴ ≤ R ≤ 10¹⁴, the weight balls and the radii rᵢ as under Assumes); at least one tangent key; the conditions on the keys, for both sets; x̂, q̂, r̂ within 1.01u; the roots within 2u; rad ≥ 0 or +∞; the enclosures with the loss 2⁻¹⁰⁷²; the conditions of `product.contract` on the reports of failures. The library facts are those of `l3_bound`.
- *Not finite.* A finite entry of zeta_sq, zeta_sup_sq, row or centre_fourth means that the numbers that enter it are finite. That a finite grad_cube needs a finite row entry is not stated (a finite rounded product has finite factors).
- *Skipped line.* The bound of the third row holds in the theorem also for a skipped field.
- *By hand:* the blocks of fields and of nodes (`memory`). The theorem about the test fields is for one call of line 227; it holds for the fields of each block, where the adjoints come first. Inside `l3_bound` see its conclusion 3.
- *Not in Lean:* the dry run, the plan (a part that is not planned has no fields), the test of line 206 (it follows from the weight balls), the fault word of line 257, the arrays S and D as objects (the theorem gives what is added to S, and the new row).

**Used by.** `prepare` (:290, dry run), `evaluate` (:313).

**Open.** Nothing.

## `prepare` (lines 260-292)

**Assumes.**
- 4 to 64 nodes per worker, and float64 matrix products on the card pass a test with known answers. *Test: :263, :264.*
- D has the centre, the tangents, the test fields, the cut-off χ and `kappa_bound`, a fraction ≥ 0; all fields have the same m, β, L0, r_c. *Caller: `run` (:328) with D from `adjoint/norms_stage.py:52-63`, and `defect/ranges.py:335-337`. Same parameters: test `adjoint/norms_stage.py:62-63`. The k tangents have the χ of the centre: :37-38. The χ of W^s and of the test fields is not compared. It is not needed: for W^s only κ = 0 counts, and the test fields do not depend on κ.*
- |κ| ≤ `kappa_bound` for every q in the box, κ = Σ 2m·aᵢqᵢ. *Test: `adjoint/norms_stage.py:125-127`, exact, in the merge; again at `final.py:265-266` for the smaller of two bounds (:196).*
- `CellGrid` makes breaks 0 = t₀ < … < 1 that contain all breaks of the fields and of χ; χ is a polynomial on each cell; the classes are 0, then 2, then 1. *Test: `orbit/cell_grid.py:95-100`, :126-131; rest: section of that class.*
- `deal_cells` gives the same answer in each part. *Test: `cover` (:333) stops the merge if a cell is missing or stands twice. (The function has no random step: `orbit/torus.py:237-245`.)*

**Concludes.** Outputs: a dictionary with the grid, the plans of all cells, the cells of this part, the busy ones among them, and R_m. Changed: D['tangent_l3'] is a new empty list.
1. `grid.kappa_bound` is a double kb ≥ 0 with kb < 0.05 (test :274, "not a number" fails) and `kappa_bound` ≤ kb. χ is present, or kb = 0. For a bound that is not 0 but below 2⁻¹⁰²² only `kappa_bound` ≤ kb + 2⁻¹⁰⁷⁴ holds. No test excludes such a bound; the fields are polynomials in κ, so 2⁻¹⁰⁷⁴ changes no norm by more than a tiny part of the 10⁻²⁰ in `final.py`.
2. Each cell (i, j) of the grid has a plan or `None`, with the conclusions of `plan_cell`.
3. The cells of the parts 0, …, 15 cover each cell once. The busy cells are those with a plan.
4. R_m is an exact fraction, R_m > 0, and χ(R) = 0 for all R ≤ R_m. It is the left end, as a radius, of the first cell of class ≠ 0. This cell is not the first of the grid (`orbit/cell_grid.py:127`).
5. The grid is no longer dry, and the tables for the busy cells are filled.

*Branches not taken in the certified run:* no `kappa_bound` in D (:271-272), since `adjoint/norms_stage.py:60` always sets it; no cell of class ≠ 0, where line 282 of this file would give R_m = 10³⁰, since χ is required (`adjoint/norms_stage.py:34`) and is 1 on the last cell.

**Computes.** kb = RN(RN(bound)·UP). R_m = min L0·t/(1−t) over the left ends t of the cells of class ≠ 0, in fractions. The rest is bookkeeping: grid, numbering of the keys, plans, cost, share, dry run, tables.

**Why.** RN(bound) ≥ bound(1−u) for a bound ≥ 2⁻¹⁰²², and UP pays u and the second rounding; for bound = 0 both are 0. `Fraction` of a double is its exact value, and t < 1 at each left end. A cell of class 0 lies left of all others, by the order of the classes.

**In Lean.** `prepare.contract` (`norms.lean`) has conclusions 1 and 4, for lines 269-275 and 278-282: kb, the test of line 274, and R_m. In place of χ = 0 it says that each R ≤ R_m has R/(R+L0) not beyond the left end of any cell of class ≠ 0. Assumed: the bound is ≥ 0, L0 > 0, and the left end of a cell of class ≠ 0 lies in (0,1). `prepare.exists_result`: there is a result if the tests can be passed. Not in Lean: the other lines, so conclusions 2, 3 and 5 (plans, cover, grid).

**Used by.** `run` (:328); `defect/ranges.py:337`, which uses only the grid, its tables and its keys.

**Open.** Nothing.

## `evaluate` (lines 295-324)

**Assumes.**
- `prepared` comes from `prepare` with the same D, and D['tangent_l3'] is empty. *Caller: `run` (:328), the only one; it is called once per process and part (`adjoint/norms_stage.py:77`).*
- `with_memory_retry` calls the attempt with new zeros each time and returns the arrays of the attempt that did not fail. *Caller: `adjoint/adjoint_defect.py:564-575`. After 60 failed attempts it stops with an error, and there is no result.*
- At most 10⁵ cells. *Data check, see (Z).*
- The exact R_m of `prepare` lies in [0.01, 10³⁰]. *It is L0·t/(1−t) for an inner knot t of χ (`prepare`, conclusion 4), with L0 in [10, 100] (data check `defect/ranges.py:75`). The inner knots of χ lie between the first and the last inner break of the grid of the stage `defect` (`checks/side_conditions.py:632-637`, a later test; it reads the data file again, so `Common/Assumptions.md`, section 8, N9 enters), and these breaks lie in [10⁻³, 1−10⁻⁵] (data check `defect/ranges.py:170`). So 0.01 < R_m < 10⁷. Without a cell of class ≠ 0 it is 10³⁰.*

**Concludes.** Output: a dictionary. Changed: D['tangent_l3'], and stored tables of the grid are dropped, which costs only time.
1. *S.* Each entry times (1 + 2·10⁻¹¹) is at least the sum over the busy cells of this part of the entries that `cell_norms` gives for the cell. Infinite values and "not a number" are handed on.
2. *tangent_l3.* One row for each busy cell with planned tangents, in the order of the cells, exactly as `cell_norms` made it. **Different rows belong to different cells:** a call of `cell_norms` adds at most one row (:239), each busy cell is taken once (:287-288, 304), and an attempt that failed leaves no row (:312). On every other cell of the part all ∇Wᵢ are 0, by conclusion 5 of `plan_cell` and because an integrand is left out only if it is formally zero.
3. *kappa_bound* and *keys*: those of the grid.
4. *R_m* is a double with 0 < R_m ≤ (1 − 9·10⁻¹³)·(the exact R_m of `prepare`).
5. *cells* are all cells of the part, also those without a plan; *n_cells* counts the whole grid; the breaks are those of the grid.

**Computes.** S = the rounded sum over the busy cells, one cell after the other. R_m = RN(RN(R_m)·RN(1−10⁻¹²)).

**Why.** A sum of at most 10⁵ numbers ≥ 0 loses at most 10⁵u = 1.2·10⁻¹¹ of its value; sums do not underflow. For R_m the three roundings cost 3u, which is less than 10⁻¹³. The κ ball is right also after a failed attempt, by `centre_amplitudes`. A table that was stored half filled when the memory ran out (`orbit/cell_grid.py:187-194`) stops the next attempt with an error; it gives no wrong number.

**In Lean.** `evaluate.contract` (`norms.lean`) has conclusions 1 and 4, for lines 316-317 and 322. If the entries of all cells are ≥ 0 or +∞, so is S, and a finite S comes only from finite entries; that "not a number" is handed on is not stated. The sum over the cells is a sum in some order. Assumed: at most 10⁵ cells and 0.01 ≤ R_m ≤ 10³⁰. Not in Lean: the loop with its new attempts, the call of `cell_norms`, the rows of `tangent_l3` and the dictionary (conclusions 2, 3 and 5).

**Used by.** `run` (:328).

**Open.** Nothing.

## `norm_bounds` (lines 331-383)

**Assumes.**
- `parts` are the results of `evaluate` for all parts of the same input, stored and read back exactly. *Caller: `adjoint/norms_stage.py:107-123`.*
- Each cell stands in exactly one part, and the breaks agree. *Test: `cover` at :333.*
- The parts agree in keys, kappa bound, R_m and number of adjoints; all sums and rows are finite and ≥ 0; the cubes of the rows add up to grad_cube, up to 10⁻⁹ relatively. *Test: :353 with :337-351; "not a number" and infinity fail.*
- For each key (a,b) with a+b ≠ 0 the key (b,a) is present. *Test: :364.*
- 0.01 ≤ R_m ≤ 10³⁰, for the double that `evaluate` returns. *The bounds on the exact number are those under `evaluate`, Assumes. That section concludes that the double is at most the exact number; the factor 1−10⁻¹² leaves it above 0.01.*
- The mode k of the centre at −x has the modulus of the mode (k₂,k₁) at x. *Caller: `_half_families`, conclusion 3, on the page `data/read.md`.*
- |κ| ≤ kb = `kappa_bound` < 0.05 for all q in the box; χ = 0 for R ≤ R_m; 0 ≤ χ ≤ 1. *Caller: `prepare`, conclusions 1 and 4, `evaluate`, conclusion 4; test `orbit/cell_grid.py:118-122`.*
- (∇W₀)_k is a polynomial in κ of degree at most 2, times a phase factor e^{i(k₁−k₂)κ·f(R)} with |f(R)| ≤ ln(R/R_m) for R > R_m and f = 0 below. *Caller: `orbit/defect_program.py:97-100`, :112-117, :146-154; those sections conclude it.*
- Powers with the exponents 1/3, 1/4, 1/12 have a relative error of at most 10⁻⁸. *Python's own power: specification of the C library (`Common/Assumptions.md`, section 5). NumPy (≤ 3u): L7; on processors with AVX512, as in the certified run, two trials (≤ 1.19u for powers), otherwise the manual of the GNU C library.* The factor 1+10⁻⁶ leaves at least 2.5·10⁻⁷ after the root.

**Concludes.** The output is a dictionary with 8 entries. Nothing else is changed. A failed test gives no result. All norms are over the whole space, at each time.

| entry | the exact number, at most the entry + 10⁻²¹ |
|---|---|
| zeta_L2[j] | (mean over all pairs of angles (a₁,a₂) of ‖ζ_j‖₂²)^{1/2} |
| zeta_L2_sup[j] | sup over the times of ‖ζ_j‖₂ |
| zeta_L3_sup[j] | sup over the times of ‖ζ_j‖₃ |
| beta | (Σ_l sup over the times of ‖b_l‖₂²)^{1/2} |
| b_L2[l] | the same mean for b_l |
| T3[i] | sup of ‖∇Wᵢ‖₃ over the times and \|κ\| ≤ kb; for i = k this is W^s |
| far | sup over \|κ\| ≤ kb of ‖∇W₀(κ) − ∇W₀(0)‖₃ |
| g3 | sup over the box of ‖Σ qᵢ∇Wᵢ + ∇W₀(κ) − ∇W₀(0)‖₃ |

The entries are finite for the finite sums that pass the tests, or the next step stops (`adjoint/norms_stage.py:98`). The absolute loss 10⁻²¹ is paid by the 10⁻²⁰ in `final.py` (:554, 570-572, 586). **It needs no limit for the derivatives of the cut-off χ,** apart from the case of a κ bound below 2⁻¹⁰²² that is not 0 (`prepare`, conclusion 1). For the results of the stage `adjoint` none is needed either (`adjoint/adjoint_defect.md`, `cell_bounds`, Why (m)).

*What is used later.* The merge replaces g3 by a number from the rows and `far` (`adjoint/norms_stage.py:129-132`), so the g3 of this function has no reader. `final.py` reads zeta_L2_sup, zeta_L3_sup, beta, g3 and T3[k] (as gradWs_L3). It does not read zeta_L2, b_L2 and the other T3; only a test of positive entries does (`checks/data_conditions.py:1391`).

**Computes.** S = RN of 4π(1+10⁻⁶)·Σ over the parts. Then
- the square roots of zeta_sq and zeta_sup_sq, and the root of the sum over the forces;
- UP·(zeta_cube)^{1/3} and UP·(grad_cube)^{1/3};
- H₀ = (4π/(3R_m³))^{1/12}, H₁ = H₀·(12!/3¹²)^{1/12};
- X_k = ((s_{(k₁,k₂)}+s_{(k₂,k₁)})/2)^{1/4} with s = centre_fourth in S, or s_k^{1/4} if k₁+k₂ = 0;
- far = UP·kb·Σ_k mult(k)·X_k·(3.01·H₀ + |k₁−k₂|·H₁);
- g3 = UP·((box_cube)^{1/3} + far).

**Why.** *Far.* For a polynomial p of degree 2 and |κ| ≤ 0.05: ‖p(κ)−p(0)‖ ≤ 1.1|κ|·sup over [−1,1] of ‖p‖; the program takes 3.01. The phase gives |k₁−k₂||κ|ln(R/R_m). Then ‖F‖₃ ≤ ‖R^{1/2}F‖₄·‖R^{−1/2}‖₁₂ for R > R_m; the two integrals are H₀¹² and, with ln¹², 4π·12!/(3¹³R_m³) = H₁¹². *Rounding.* The sums need 1.2·10⁻¹¹, the factor 1+10⁻⁶ pays them; the four entries without UP use the same factor. *Loss.* At most 108·5·10⁻²⁷ in the cube roots, 2·10⁻¹¹⁷ in the square roots, 10⁻⁴⁹ in far (for R_m ≥ 4·10⁻⁵; 10⁻⁸⁰ would do). *Data check: R_m ≥ 10⁻².* R_m = L0·t/(1−t) for an inner knot t of χ. This knot is not below the first inner break of the grid of the stage `defect` (`checks/side_conditions.py:632-637`, a later test; it reads the data file again, so `Common/Assumptions.md`, section 8, N9 enters), that break is ≥ 10⁻³ (`defect/ranges.py:170`), and L0 ≥ 10 (`defect/ranges.py:75`).

**In Lean.** `norm_bounds.contract` (`norms.lean`, helpers `norms_round.lean`, `norms_far.lean`). Put Q = 4π·(the sum over the parts) of an entry of S. If the call returns, each finite entry is, up to 10⁻²¹, at least: the square root of Q for `zeta_L2`, `zeta_L2_sup`, `b_L2`, and of the sum of the Q over the forces for `beta`; Q^{1/3} for `zeta_L3_sup` and `T3`; for `far` the number kb·Σ mult(k)·X_k·(3.01·H₀ + |k₁−k₂|·H₁) with X_k formed from Q; for `g3` that number plus Q(box)^{1/3}. Assumed: at most 16 parts, 1000 forces and 2000 keys, |k₁−k₂| ≤ 200, 0.01 ≤ R_m ≤ 10³⁰, 0 ≤ kb ≤ 1; the powers of Python and NumPy have a relative error of at most 10⁻⁸, or 2⁻¹⁰²¹ near 0. The tests that all sums are finite and ≥ 0, before and after the sum, and that each partner key is present, are part of the definition. Not in Lean: `cover` and the other tests of `agrees`; that the sums bound the integrals over the cells and that these numbers bound the norms of the table. The example of the file has no parts.

**Used by.** `adjoint/norms_stage.py:123`.

**Open.** Nothing.

## Other functions

| function | lines | kind | remark |
|---|---|---|---|
| `plan_cell.V` | 90-91 | part of `plan_cell` | the symbol of a component, or 0 if it is not planned |
| `plan_cell.leaf` | 93-94 | part of `plan_cell` | the degree tuple of a symbol |
| `plan_cell.degree` | 96-97 | part of `plan_cell` | the degree tuple of a formal polynomial, nothing for 0 |
| `_host` | 121-122 | glue | copies an array from the card, exactly |
| `cell_norms.field_index_blocks` | 213-215 | part of `cell_norms` | splits 0, …, n−1 into blocks that cover each index once |
| `evaluate.attempt` | 311-313 | part of `evaluate` | one attempt for one cell; removes the rows of a failed one first |
| `run` | 327-328 | glue | `evaluate` after `prepare`; called at `adjoint/norms_stage.py:77` |
| `norm_bounds.agrees` | 337-351 | part of `norm_bounds` | the test that a part fits the first one |

No function of this file is a proposal, and none is never called.
