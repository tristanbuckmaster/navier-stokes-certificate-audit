# adjoint/adjoint_defect.py

For each of the k adjoint fields ζ_j this file computes a number `delta_j`: an upper bound for the size of the defect of ζ_j, measured in a dual norm, for all parameters in a box |q_i| ≤ r_i.
The defect is written as a sum of simple parts (gradients and divergences of given potentials Θ, Φ, f, and a remainder). Each part is bounded by an integral of a square.
The integrals are done cell by cell with Gauss rules in two variables and a finite Fourier sum on a torus of two angles. Every error of rounding is meant to be added as an upper bound.
Order of work: `plan_cell` counts degrees, `cell_bounds` adds ten sums for a cell, `evaluate` adds the cells of one of 16 parts, `dual_norm_bounds` joins the parts.
The results go through `adjoint/adjoint_stage.py:189, 224-226` to `final.py:569, 636` (`delta_adj`) and, as the ten norms, to `checks/clauses.py:131-157, 226-234`.
`adjoint/norms.py` uses five of these functions too.

## Notation (used by all sections)

- u = 2⁻⁵³. RN is rounding to nearest. UP is the double next to 1+10⁻⁹. ":n" means line n of this file.
- R = |y|, x = cos θ, s = sin θ, q = 1−x², D = R∂_R. The radial variable is t = R/(R+L₀), so R = ∞ is t = 1.
- Two angles a = (a₁,a₂); a key is h = (h₁,h₂) ∈ ℤ². The azimuthal number of h is o = m(h₁+h₂), and w = h₁−h₂ is its frequency in time. K₊ is the set of keys with h₁+h₂ > 0, or h₁+h₂ = 0 and h₁ ≥ 0. mult(0) = 1, and mult(h) = 2 for the other keys. A real field is F = Re Σ_(h∈K₊) mult(h) F_h(R,x) e^{ih·a}.
- A vector field is written (A, sB, sC) in the directions e_R, e_θ, e_φ. The numbers A, B, C of each key, their derivatives and combinations are called slots.
- Fields: base state W₀, tangents W_i with weights ρ_i > 0, adjoints ζ_j, pins Φ̂_l with real couplings c_jl, potentials Θ_j, Φ_j (vectors), f_j (matrix), pressures π_j. The potentials are given by the parts +, −, z, where V_± = V₁ ± iV₂.
- κ is the change of the rotation number. It enters only beyond a radius R_m, through a cut-off χ. Every number below must hold for all |κ| ≤ κ_b.
- A mode is *enclosed* by (m, ρ) if |z − m| ≤ ρ. If m or ρ is infinite or not a number, nothing is claimed. (This is a *disc* in `Audit/Common/Words.md`, section 2. "The ball (h, l, ρ) encloses" is used as defined there.)
- I(G) = ∫₀^∞ ∫₀¹ (mean of G over the torus) R² dx dR, and I_c is the part over one cell c. For the fields here, integration over ℝ³ and one period gives 4π·I.
- For a vector field G with modes (g₁, s·g₂, s·g₃) plus parts (s·u₊, s·u₋, u_z), let C_± = g₁ + x g₂ ± i g₃ + u_± and C_z = x g₁ − q g₂ + u_z. H(G) = R² Σ_(h∈K₊) mult(h)·[ (q/2)|C₊|²/(|o+1|+½)² + (q/2)|C₋|²/(|o−1|+½)² + |C_z|²/(|o|+½)² ]. The weights come from a Hardy inequality.
- η₀ = 2⁻¹⁰⁷⁴, the smallest double > 0.
- **Loss λ.** A product, quotient or root that is not 0 but below 2⁻¹⁰²² has no small relative error. λ is the total effect of all such losses on a result. No range monitor runs in this stage. `final.py:24, 569` and `checks/clauses.py:233` add 10⁻²⁰ to the final numbers for it. That is enough: by `cell_bounds`, Why (m), and `dual_norm_bounds` each of the ten norms loses at most 2·10⁻³⁵ and `delta` at most 10⁻³¹, in a run in which the stage `ranges` passed. **No limit for the derivatives of the cut-off χ has to be tested:** the knots of χ are doubles, and this alone gives |Dχ| ≤ (degree of χ)·2⁵³.
- All kernels of this stage run on one stream. The kernels used here do not write into the fault word (the writers in `arith/balls.py` are at :1020 and :1146 there, in functions that this stage does not call). They report trouble by a radius that is not finite. (The other writers, in `arith/residue_product.py`, are not called here either.)
- A failed test means that the call returns nothing and the unit stops. The only failure that is caught is lack of memory, in `with_memory_retry`.

## `AdjointFormulas.slots` (lines 45-125)

**Assumes.**
- `kind` is "W", "AL", "X" or "U" followed by w₀ as a fraction. *Caller: `_program` (:155) from `plan_slots`, called at :265-270 and at `adjoint/norms.py:73, 75` ("W").*
- The parent class gives the jets D^a ∂_x^b of each scalar with the phase of its key included, and the slots A, B, C of a field with divergence 0 and its time and transport term Λ. *Caller: `orbit/defect_program.py:102-126, 128-132, 134-154`; concluded on `Audit/orbit/defect_program.md`, sections `jets` and `spherical`.* Here Λζ = (1/P)∂_σζ + ½ζ + ½(y·∇)ζ, with P the period and σ the time.
- The formulas are used only where R > 0 and q > 0. *Caller: Gauss nodes lie inside the cells.* The data check `defect/ranges.py:242` tests R ≥ 10⁻⁴ and q ≥ 10⁻⁸ at all nodes.
- A ball formula encloses its exact value. *Caller: `arith/balls.py:510-674`.*

**Concludes.** One output, a list of (slot, power of κ, ball formula). A slot that is missing is exactly 0. For each key the slots are:
- "W" (velocities): 0-8 are A, DA, A_x, B, DB, B_x, C, DC, C_x. 9-11 are io·(A, B, C). 12-14 are R·curl, second and third part divided by s. 15 is io·A/q.
- "AL" (adjoints, and pressures alone): 0-11 as in "W". 12-14 are curl curl ζ − Λζ − ½ζ + ∇π, second and third part divided by s. If the only family is a pressure, 12-14 are ∇π and the others are missing.
- "X" (pins): only 12-14, equal to curl curl Φ̂, second and third part divided by s.
- "U"w₀ (potentials), in the order +, −, z; for ± a factor s is taken out: 0-2 are ΔΘ + w₀ΔΦ − div f. 3-5 are Θ. 6-8 are DΦ. 9-11 are q∂_xΦ − xΦ for ±, and ∂_xΦ for z. 12-14 are o′Φ with o′ = o+1, o−1 for ±, and oΦ/q for z. 15-17 are the radial part of f. 18-20 are the θ-part of f, with a factor q taken out for ± and s for z.

All four kinds are covered. No other output, no field is changed.

**Computes.** With r⁻¹ and q⁻¹ as balls, exactly these formulas:
- R·curl(A, sB, sC) = (−∂_x(qC) − ioB, s(ioA/q − C − DC), s(DB + B + A_x)).
- For w = R·curl: R²·curl curl = (−(q∂_x w₃ − 2x w₃) − io w₂, s(io w₁/q − D w₃), s(D w₂ + ∂_x w₁)).
- R·∇π = (Dπ, −s π_x, s·ioπ/q).
- R²Δ(s·g e^{io′φ}) = s e^{io′φ}·[D²g + Dg + q g_xx − 4x g_x − 2g + (1−o′²)g/q], and for z: D²g + Dg + q g_xx − 2x g_x − o²g/q.
- R·div f for ± with parts (s·a, q·b): s[(D+2)a − q b_x + 3x b]; for z with parts (a, s·b): (D+2)a − q b_x + 2x b.

**Why.** Write each mode as F = f(R,x)·e^{iwΘ+ioφ}; D, ∂_x, ∂_φ act on the whole mode. The tables of `jets` and `spherical` hold these derivatives without the factor e^{iwΘ+ioφ}, so every identity below may be read with it left out. ∂_φ is the factor io, ∂_θ = −s∂_x, ∂_x s = −x/s, D = R∂_R. For two of the parts of a potential o′ stands in place of o, since V₊ carries e^{iφ} and V₋ carries e^{−iφ} besides the key.
- *Curl.* In spherical coordinates R·curl(a₁,a₂,a₃) = ( (∂_θ(s a₃) − ∂_φa₂)/s, ∂_φa₁/s − (1+D)a₃, (1+D)a₂ − ∂_θa₁ ). Put (A, sB, sC). First part: ∂_θ(qC)/s = −∂_x(qC), and ∂_φ(sB)/s = ioB. Second: ioA/s = s·ioA/q. Third: −∂_θA = sA_x. This is the formula of w. In the program ∂_x(qC) is `dx_q` with b = 1.
- *Second curl.* Apply this to (w₁, s w₂, s w₃)/R. As D(w/R) = (Dw − w)/R, the term 1 in 1+D cancels: (1+D)(w/R) = Dw/R. So R²·curl curl = ( −∂_x(q w₃) − io w₂, s(io w₁/q − D w₃), s(D w₂ + ∂_x w₁) ), and −∂_x(q w₃) = −(q∂_xw₃ − 2x w₃). The four numbers that the program needs are the derivatives of w term by term: ∂_xw₁ = −∂_x²(qC) − ioB_x (`dx_q` with b = 2), Dw₂ = ioDA/q − D²C − DC, Dw₃ = D²B + DB + DA_x, ∂_xw₃ = DB_x + B_x + A_xx. They need at most two derivatives of A, B, C in D or x, which `spherical` has.
- *"AL".* The frame e_R, e_θ, e_φ does not depend on R, so (y·∇) of a vector is D of its three components; Λ of the components is the last output of `spherical`. Subtracting it and half of (A, B, C) gives the slot. ∇π = (∂_Rπ, ∂_θπ/R, ∂_φπ/(Rs)) = R⁻¹(Dπ, −sπ_x, s·ioπ/q). If only a pressure is there, the velocity part is skipped (:83) and ∇π is left.
- *Laplacian.* R²Δ = D² + D + s⁻¹∂_θ(s∂_θ) + s⁻²∂_φ², and s⁻¹∂_θ(s∂_θ) = ∂_x(q∂_x). For a part without s: ∂_x(q g_x) = q g_xx − 2x g_x, and ∂_φ² gives −o²g/q. For s·g: q∂_x(sg) = s(q g_x − x g). Its derivative in x is −(x/s)(q g_x − xg) + s(q g_xx − 3x g_x − g) = s(q g_xx − 4x g_x − g + x²g/q). With x²/q = 1/q − 1 this is s(q g_xx − 4x g_x − 2g + g/q), and ∂_φ² adds −s·o′²g/q.
- *Divergence.* For a vector (v₁, v₂, 0): R·div = (D+2)v₁ + s⁻¹∂_θ(s v₂) = (D+2)v₁ − ∂_x(s v₂). With v₁ = s a and v₂ = q b: ∂_x(s³b) = s(q b_x − 3x b). With v₁ = a and v₂ = s b: ∂_x(q b) = q b_x − 2x b. The third column of f is 0, because the data have no such part (`Audit/data/read.md`, `potentials`).
- *The other slots of "U"* are single jets with the factors named above.
- *Order 0.* For a key with h₁+h₂ = 0 the program puts the exact 0 for io, and o′ = 1, −1, 0. So 1−o′² = 0 for ±, and no quotient by q is formed; this is right, since the exact factor is 0.
- *Missing slots.* A formula is left out only if it is the exact number 0. A ball formula never becomes 0 by adding (`Audit/arith/balls.md`, `Ball.__add__`); only a factor that is exactly 0 does this. So a missing slot is 0.

For each slot the list holds the coefficients of the powers of κ (`BoxPolynomial.of`). ∎ (The identities for curl, second curl, Laplacian and divergence were also checked by a small symbolic calculation of our own.)

**In Lean.** `AdjointFormulas.slots.contract` (`Audit/adjoint/AdjointBoundsSlots.lean`). It is about the exact formulas, at every point off the axis, for jets that are true derivatives of one another. "W": slots 12-14 are R·curl and slot 15 is io·A/q. "X": slots 12-14 are curl curl. "AL": slots 12-14 are curl curl ζ − Λζ − ½ζ + ∇π, where Λζ is given; with no field but pressures they are ∇π. "U": slots 0-2 are ΔΘ + w₀ΔΦ − div f. (In each case with the factors s named above taken out.) All other slots are values of the jets, some of them times io, o′, x, q or 1/q, as listed under Concludes; this is read from the definition. Not in Lean: that the balls of the program enclose these formulas; the list with the powers of κ that the function returns (`BoxPolynomial.of`); and that the formulas for curl, Laplacian, divergence and gradient in spherical coordinates, which Lean takes as their meaning, agree with the Cartesian ones.

**Used by.** `_program` (:155).

**Open.** Nothing in the formulas. What Lean leaves out is named under In Lean.

## `potential_batches` (lines 128-148)

It returns groups of keys for the potentials on the current cell: one group for the keys with h₁+h₂ ≠ 0 and one for h₁+h₂ = 0, each left out if empty. A group has the keys at which some potential has a nonzero coefficient on this cell, all families (scalar, function spaces) of its type, the fields that belong to each family, and for each family three numbers (g, h, v): degrees g in t and h in x, and an order v at t = 0. Assumed: the marks "active" are true wherever a basis function with a stored coefficient ≠ 0 lives on the cell, the degrees bound the true ones, and on the first radial cell the polynomial is divisible by t^v (*caller* `families_of`, `orbit/defect_program.py:285-310`, from `data/read.py:314-324`). The two groups have no key in common, because a family has one type; `plan_slots` tests this again (:199). Degrees below 3 are replaced by 3, which only makes them larger; v is handed on unchanged. The caller `plan_slots` (:178) uses: a potential is 0 on the cell at every key that is in no group, and (g, h, v) are right for every field and key of the family. This is what `slot_degrees` (`orbit/defect_program.py:253-261`) assumes.

## `_program` (lines 151-167)

Glue, but it supplies one property. **Assumes.** Two calls with the same type, names, kind, kind of κ and class of χ need the same formulas. *Caller: the formulas use only the name and the position of a family (`orbit/defect_program.py:102-126`).* **Concludes.** The returned entry holds the compiled formulas of `slots`, the list of slots, and the jets that they need. Every slot is complex, and none is a polynomial in κ (*test* :156-157). So κ can enter only as a ball. The entry is kept in `PROGRAMS` for later calls. **Used by.** `plan_slots` (:183). **Open.** Nothing.

## `plan_slots` (lines 175-203)

**Assumes.**
- The grid stands on a cell. *Caller: `plan_cell` (:265-270) from `prepare` (:600), and `adjoint/norms.py:73, 75`.*
- `cell_batches` and `potential_batches` list every key at which a field is nonzero on the cell. *Caller: `orbit/defect_program.py:313-355` and the section above.*
- `slot_degrees` gives a valid tuple for each slot formula, if the degrees and powers of the families that it gets are right. `join_degrees` gives a tuple that is valid for both arguments. *Called functions: `orbit/defect_program.py:239-265`, `orbit/polynomials.py:88-103`; their sections conclude it.*
- On the last radial cell (it ends at t = 1) every potential of a family is (1−t)^g times a polynomial, where g is the smallest stored `order_one`. *Caller: `data/read.py:577-584, 673`.*
- The first and the last radial cell are different. *Test `orbit/cell_grid.py:98`.*

**Concludes.** One output, a dictionary; no field is changed (tables of families and formulas are kept).
1. `all_keys` has each key once. *Test :199.* `vel_keys` are its first entries, because the groups with a velocity come first (:180). For potentials all groups count as velocity.
2. A field of the list is 0 on the cell at every key outside `all_keys`.
3. `slot_deg` has an entry for each slot that is not missing. The entry is a *valid tuple* for this slot, in the sense of `Audit/orbit/polynomials.md`: on the cell the slot is a polynomial of at most the stated degrees in t and x, times the stated powers of t, 1−t, d(t), 1−x and 1+x. One tuple holds for each field, each key and each allowed κ. A slot without entry is 0. (`adjoint/norms.py`, `plan_cell`, needs this and not only a bound of the degree.)
4. `vel_jmax`, `all_jmax`: the largest |h₁| and |h₂| over `vel_keys` and `all_keys`, or 0 if there is no key.
5. `key_groups` and `programs` belong together in the same order, and `n_fields` is the number of fields.

**Computes.** Integers only. At t = 1 for potentials: the degree d in t becomes d−g′, and the exponent of (1−t) grows by g′, with g′ = min(g, d).

**Why.** *Conclusion 1.* The sorting key is 0 for groups with velocity and 1 for the others, and Python's sorting keeps the order within each kind. `vel_keys` and `all_keys` are joined from the same list in the same order, so the first is the beginning of the second. Test :199 excludes a double key. In `potential_batches` every group is marked as velocity (:147).
*Conclusion 2.* Kinds "W", "AL", "X": conclusion 1 of `cell_batches`. A pressure counts only if the kind contains the letter L, so for "AL"; in "W" and "X" no formula contains it, and these fields have none (test `adjoint/adjoint_stage.py:74-77`). Kind "U": the section `potential_batches`.
*Conclusions 4 and 5.* `_max_abs_keys` takes the maximum of the integers |h₁|, |h₂| over the list, started with 0. `programs` gets one entry for each group in the loop over the groups. For an empty list of fields (`adjoint/norms.py:75`) there is no group, all lists are empty and the maxima are 0. The fields are only read.
*Conclusion 3.* In the loop :194 each slot of a program meets its own tuple, because `slot_degrees` keeps the order of the program. A slot that is missing in one group is 0 there, and every tuple is valid for 0. `slot_degrees` gives a valid tuple for each formula (`Audit/orbit/defect_program.md`), and `join_degrees` keeps it valid for both groups (`Audit/orbit/polynomials.md`). No slot is a polynomial in κ (*test* :156-157), so one tuple for each slot is enough. The changed numbers at t = 1 are right for `slot_degrees`: let P be the polynomial of a field and key, of degree ≤ d and divisible by (1−t)^g. If P ≠ 0, then g ≤ d, so g′ = g and P = (1−t)^g′·P′ with P′ of degree ≤ d−g′. The minimum over the fields (:188) makes this true for each of them. The order v is not used there, since the last cell is not the first one.

**Used by.** :265-270; `adjoint/norms.py:73, 75`.

**Open.** Nothing.

## `amplitudes` (lines 206-226)

**Assumes.**
- The balls (h, l, ρ) of `slot_values` enclose the slots at each node, for every |κ| ≤ κ_b if the plan has a ball for κ. *Caller: `orbit/box.py:80-89` and `orbit/defect_program.py:358-406`; concluded in `evaluate_batch`, conclusion 2, on `Audit/orbit/defect_program.md`.* The case there of a place that is written several times (`orbit/defect_program.py:387`) does not arise in this stage. It needs a coefficient at a key outside its batch. For all families but the pressure the test :384 there excludes this. A pressure is used only in the kind "AL", and there only for the fields `potential_pressures`. These have no velocity (`Audit/data/read.md`, `potentials`), and the other fields have no pressure (*test* `adjoint/adjoint_stage.py:74-77`). So there is one batch for each type, and it has every key at which a pressure has a coefficient on the cell.
- `slot_plan` is a result of `plan_slots` for the cell on which the grid stands, and `n_slots` is larger than each slot number. *Caller: :428, 445, 468, 477, 490, 494, 495 (16 for "W", 15 for "AL" and "X", 21 for "U"); `adjoint/norms.py:241` (16) and `:188` (16, with κ_b set to 1). At `adjoint/norms.py:226` the plan comes from `orbit/box.py:59-77` with 3 slots.*
- `which` has no repetition. *Caller: the same lines pass ranges of integers.*
- The modulus of a complex array has relative error ≤ 5u+4u². *Specification: `Audit/Common/Assumptions.md`, section 8, L1; source of PyTorch 2.9.1 with the CUDA table for `hypot`.* For a modulus below 2⁻¹⁰²² L1 has a clause of its own: an absolute error of at most 3η₀, and the modulus of 0 is 0. Here an error of 2⁻¹⁰⁵⁶ would do.
- The radius of every slot that is present is at least 2⁻¹⁰⁰⁰, if it is finite. *Called functions:* a slot formula is a sum of terms with one jet each. The jets come from `band_apply`, whose radius has the summand 2⁻¹⁰⁰⁰, rounded upwards (`Audit/arith/balls.md`, Computes). Each later step keeps this: a sum has at least the radius of each summand, minus and factor i keep the radius, and a product or a scaling adds 2⁻¹⁰⁰⁰ again (`Audit/arith/kernels/balls.md`: `ball_add_RR`, `product_radius`, `ball_scale2_R`). This holds for all fields and keys of the group, also where the coefficients are 0.

**Concludes.** Two outputs, arrays with the indices slot, field (in the order of `which`), node, key (in the order of `all_keys`):
- |z − mid| ≤ rad for the exact slot z, if `mid` and `rad` are finite. No loss of small numbers remains.
- *Floor.* If a slot is present in the group of a key, then rad ≥ 2⁻¹⁰⁰⁰ there, or rad is not finite; otherwise mid = rad = 0 exactly. Where a slot is missing for a group of keys, both are 0, and the exact value is 0. Where only a field is missing at a key of a group, the exact value is 0 and is enclosed.
- If a ball is not finite, `mid` or `rad` is not finite there. Every such entry that is used makes a sum in `cell_bounds` infinite or not a number, and the test at :666 stops the stage. For the calls in `adjoint/norms.py` the page of that file must say which test does this.

**Computes.** mid = h, and rad = RN(RN(|l|+ρ)·(1+8u)), with |l| rounded.

**Why.** |z−h| ≤ |l|+ρ. The held number is at least (1−5u−4u²)(1−u)²(1+8u)(|l|+ρ) ≥ (1+u−50u²)(|l|+ρ) ≥ |l|+ρ, as long as |l| is not below 2⁻¹⁰²². *Small numbers:* if |l| < 2⁻¹⁰²², the modulus is wrong by at most 3η₀ ≤ 2⁻⁷²ρ, since ρ ≥ 2⁻¹⁰⁰⁰. So the held number is ≥ (1−u)²(1+8u)(|l| + ρ − 2⁻⁷²ρ) ≥ |l|+ρ as well. The product by 1+8u is of a number ≥ 2⁻¹⁰⁰¹ and has only its relative error. And rad ≥ |l|+ρ ≥ 2⁻¹⁰⁰⁰. Each key belongs to one group, and the groups fill columns next to each other, so each place is written at most once. By `plan_slots` the places that are not written belong to values that are exactly 0. ∎

*The rest at :225.* The 5u of the modulus leave only about u there. **But the bounds do not hang on this small rest.** This is a count by hand, not a proof. Let the modulus have the relative error θ. Then `rad` is too small by at most about θ|l| ≤ 2θu|mid|, since ρ is added without a modulus. Every user adds more than it needs:
  - THETA, PHI, FLUX and the test fields of `adjoint/norms.py:227` have a factor with the reserve 10⁻⁹;
  - `synthesis` adds 1.1(4s₂+4s₁+40)u·A₀ and needs (2.83s₂+2.01s₁+4.1)u·M;
  - `hardy` adds 16uΣ|G_i| and needs about 6u; `add` adds 8u|m|; the pins (2n+12)u|m|; the potentials 4u|u′|;
  - `gradient_frame` in `adjoint/norms.py` adds 8u|m| and needs 5u|m|; `l3_bound` there (:171, for the test fields directly from here) adds 1.1(4w+20)u|m| and needs (2.83w+3)u|m|, with w the number of places in a group.
  - For a modulus below 2⁻¹⁰²² L1 has its own clause, from the same source. Here 2⁻¹⁰⁵⁶ in place of 3·2⁻¹⁰⁷⁴ would do, because the radius is at least 2⁻¹⁰⁰⁰.
  So at :225 even θ = 1/4 would do. The other places of this file need the 5u only inside 8u, or have a reserve of 10⁻⁹ or 10⁻⁶.

**In Lean.** `amplitudes.contract` (`Audit/adjoint/adjoint_defect.lean`), for each place (slot, field, node, key) by itself. It proves for one place what stands under Concludes: |z − mid| ≤ rad if both are finite; rad is never negative; rad ≥ 2⁻¹⁰⁰⁰ or not finite where a ball is written; 0 where none is written; and a ball that is not finite makes `mid` or `rad` not finite. Its hypotheses: the balls of `slot_values` enclose the slots; their radii are ≥ 2⁻¹⁰⁰⁰ if finite; a place without a ball belongs to a value that is exactly 0. `amplitudes.batch_contract` (`Audit/adjoint/AmplitudesBatch.lean`) supplies the first two from `evaluate_batch` with `band_apply` and `band_kernel`, assuming the compiled kernel (`KernelContract`) and the accuracy of the tables (`TableFits`); it still assumes the third. It takes the balls from one call of `evaluate_batch`, so it covers a plan with one batch; a plan whose slots come from several batches is not covered by it. The third is proved only by hand (`plan_slots`). Not in Lean: into which place the program writes each ball, and that it writes no place twice.

**Used by.** :428, 445, 468, 477, 490, 494, 495; `adjoint/norms.py:188, 226, 241`.

**Open.** Nothing in the proof by hand. What Lean leaves out is named under In Lean.

## `twiddle` (lines 229-233)

**Assumes.**
- N ≥ 1, and a, b are lists of integers with |a·b| < 2⁶³. *Caller: :250, 252, 393, 394, 434, 435 with N ≤ 401 (≤ 403 in the second calculation of `evaluate`) and |a|, |b| ≤ 402, since keys are ≤ 100 in size (data check `defect/ranges.py:244`) and N = 2J+1 with J ≤ 200. Also `adjoint/norms.py:156`.*
- The first entry of `roots_of_unity`(N) is the table of the high words of cos and sin of 2πc/N, 0 ≤ c < N, made with Arb. *Caller: `orbit/torus.py:27-35`.*
- Each part of this table is within 1.01u of cos or sin. *Caller: conclusion 3 of `roots_of_unity` (`Audit/orbit/torus.md`). It rests on `Audit/Common/Assumptions.md`, section 8, L3 (source of python-flint 0.9.0) and L4 (a count in the source of FLINT 3.6.0: radius below 2⁻²⁵⁵).* The high word alone is used, and no line tests the dropped low words and radii. With an error of 2u in `float` in place of u the complex error would be below 3u, and the margins of `synthesis` and `cell_bounds` would still be enough.
- The remainder of an integer array has the sign of the divisor. *Specification (PyTorch).*

**Concludes.** One output, a complex array T with |T_(a,b) − e^{2πi ab/N}| ≤ 2u. Negative a or b are allowed. The low words and radii of the table are dropped, and nothing tests them here; the bound 2u contains them if the assumption above holds.

**Computes.** The table at the index ab mod N.

**Why.** e^{2πi c/N} depends only on c mod N, and the index lies in [0, N). Each part of the table is within 1.01u of cos or sin, so the complex error is at most √2·1.01u < 2u. ∎

**Used by.** `synthesis` (:250, 252), `cell_bounds` (:393, 394, 434, 435), `adjoint/norms.py:156`.

**Open.** Nothing.

## `synthesis` (lines 236-257)

**Assumes.**
- `mid`, `rad` enclose modes z_h, one column for each row of `keys`. *Caller: `amplitudes`, at :430, 449, 511, 514.*
- No `rad` is negative or −∞. *Caller: `amplitudes` (`amplitudes.contract`, conclusion 1).*
- The keys are distinct. *Caller: `plan_slots`, conclusion 1.*
- There are at most 2000 keys, and h₁ and h₂ each run over at most 201 values. *Data check `defect/ranges.py:244` (all keys of the grid, |h_i| ≤ 100).*
- A matrix product of inner length K has in each entry an error ≤ 1.0001·Ku·Σ|x_k y_k|; for complex numbers 2K in place of K, for each part. *Caller: `arith/fma_products.py:80-128`, statement (P) of its page; it replaces the product of PyTorch in this stage (`driver/stages.py:74`, `driver/worker.py:189-191`).* The library's product would give the same bound for real factors, and for complex ones if it uses the four real products; with three it would not (`Assumptions.md`, section 5, (C1); section 8, L15).
- `sum` is a sum in some order. *Specification.*
- The modulus of a complex array has relative error ≤ 5u+4u² (called 5u below; the difference is paid by the margins). *As in `cell_bounds`: `Audit/Common/Assumptions.md`, section 8, L1; source of PyTorch 2.9.1 with the CUDA table for `hypot`.*
- The matrix product keeps exact zeros: if every term of an entry has finite factors of which one is 0, the entry is 0. *Proved from the steps of the product: `product_zero` in `Audit/Common/ZerosStay.lean`, under the same two conditions on launches as (P); (P) alone allows 2Kη.* The number model of the Lean has only one zero. That the card gives +0 is read off by hand (w = 0, w ← RN(x·y + w)); no caller reads the sign. Needed only for a field and node whose `mid` and `rad` are all 0.
- `twiddle` as in its section.
- For each field and node: some `rad` is ≥ 2⁻¹⁰⁰⁰, or all `mid` and `rad` are 0. *Caller: `amplitudes`, floor.* So nothing is lost by small numbers, see Why.

**Concludes.** Three outputs. Let f(a) = Re Σ_h mult(h) z_h e^{ih·a}.
1. `samples` g with the indices field, n₁, node, n₂: |g − f(2πn₁/N₁, 2πn₂/N₂)| ≤ e, if g is finite.
2. A bound A for each field and node with |f| ≤ A at all sample points, and |g| ≤ A where g is finite.
3. The error e itself, for each field and node.

That g is finite is **not** claimed: (P) speaks only of finite results, and no page shows that the two products cannot overflow while e is finite. The caller needs finite samples and gets them by refusal: a value that is not finite makes its sums not finite (`cell_bounds`, Why (l)), and these are refused (`dual_norm_bounds`, :666).

Without keys all three are 0, and f = 0. The function does not need N₁ or N₂ to be large; that is a matter of the caller.

**Computes.** With s₁, s₂ the numbers of values of h₁ and h₂: first the sum over h₂ (a complex product), then the real part of the sum over h₁ (a real product of length 2s₁). A₀ = RN(Σ mult|mid|)·UP, e = RN[(Σ mult·rad + 1.1(4s₂+4s₁+40)u·A₀)·UP], A = RN(A₀+e).

**Why.** Let M = Σ mult|mid|. The input error adds at most Σ mult·rad. The first product has the error ≤ 2.83s₂uM, and its table 2uM. The second has ≤ 2.01s₁uM, and its table 2uM. Together (2.83s₂+2.01s₁+4.1)uM, below 1.1(4s₂+4s₁+40)uA₀. The two factors UP pay the at most 2000 additions and the modulus (5u). The factor mult is 1 or 2, so its product is exact.
*Small numbers.* If all `mid` and `rad` of a field and node are 0, the samples, A and e are exactly 0. Otherwise e ≥ 2⁻¹⁰⁰⁰. The absolute part of (P) is at most 4s₂η₀ ≤ 804η₀ for each part of the first product; the second adds up at most 2s₁ ≤ 402 of these and loses 804η₀ itself, together less than 3.3·10⁵η₀ < 0.4u·2⁻¹⁰⁰⁰. The moduli and the product with A₀ lose at most 2·10⁴η₀. One of the factors UP pays this too. So e > 0 is a true bound, without a further loss. ∎

**In Lean.** `synthesis.contract` (`Audit/adjoint/adjoint_defect.lean`) has the three conclusions. It does not prove that the samples are finite, except for a field and node with all modes 0, where they are 0. This is a condition of its statements, and `cell_bounds` supplies it as said above. For a field and node with all modes 0 it shows that e is 0 if e is finite; that e is finite there is seen by hand (all terms are 0).

Its hypotheses are the assumptions above. What it asks of `mid` and `rad` has the form of `amplitudes.contract`, but the two theorems are not joined. That the table of `twiddle` is finite and within 2u has no theorem, only the proof by hand in that section. That the keys are different, few and small comes from a test and a data check. That a failed launch of a kernel is reported is taken as on the page `arith/fma_products.md`. For a mode that is not finite the definition in Lean multiplies each part by mult, while the card multiplies by the complex number mult+0i and may give "not a number". In both cases e is not finite, and nothing is claimed.

**Used by.** `cell_bounds` (:430, 449, 511, 514).

**Open.** Nothing in the proof by hand. What Lean leaves out is named under In Lean.

## `plan_cell` (lines 260-332)

**Assumes.**
- D holds the fields of `adjoint/adjoint_stage.py:51-99`: no pressure in base state, tangents, adjoints and pins (*test* `adjoint/adjoint_stage.py:74-77`), base state and tangents have the same χ (*test* :66-67 there), all fields have the same constants (*test* :68-71 there). The χ of the other fields is not tested there and not needed, by conclusion 2.
- `plan_slots` as in its section.
- The degree of a sum or product of functions is bounded by `join_degrees` and `count_degree`, and the degrees of x, q, r are those of the table. *Caller: `orbit/polynomials.py:88-137`, `orbit/defect_program.py:39-52`.*
- `field_algebra` gives the same formulas for symbols here and for samples in `cell_bounds`. *Caller: one source for both, `adjoint/field_algebra.py:10-52`.*

**Concludes.** One output, `None` or a dictionary p.
1. `None`: every adjoint, pin, potential and pressure is 0 on the cell. So each of the ten sums of `cell_bounds` would be exactly 0.
2. On the cells where χ is not 0, base state and tangents are planned with a ball for κ, and all keys of adjoints, pins, potentials and pressures have w = 0. *Test :271-274.* So κ enters only through the amplitudes of W₀ and W_i.
3. `int_deg` has the degrees of the integrands "remainder", "theta", "phi", "flux", "value", "gradient", "sharp" (the last only if `n_sharp` > 0). An integrand is missing only if it is exactly 0 on the cell. "value" and "gradient" are missing together, because a scalar that gives A, B or C also gives their derivatives; the test at :424 of `cell_bounds` uses this. If p is not `None`, "remainder" is there, since it contains a slot of each of the four test sides. The degree bounds what `cell_bounds` sums under this name, for every fixed κ: for "remainder" also the sum GROWTH, because the values of ζ are added at :300; for each mode |C₊|²q, |C₋|²q, |C_z|² separately. All integrands are sums of squares, or products of two such sums, with factors R², R⁻² and q; so they are ≥ 0, as the upper weights demand.
4. `nodes`: a rule of this length passes the length test of the grid (`orbit/cell_grid.py:284-287`) for each degree in `int_deg`.
5. `jmax` = J with J ≥ |h_i| for all keys of adjoints, pins, potentials, pressures, and J ≥ the largest key of W₀·ζ and W_i·ζ. `torus` = 2J+1 in each direction.
6. `cost` is only used to share out the cells.
7. *Limits for degrees and exponents.* Take a scalar of a pin, of a potential or of a potential's pressure that has a coefficient ≠ 0 on the cell. Let g and h be its degrees there in t and x, e₀ and e₁ its exponents of t and 1−t, b₁ and b₂ those of x and q. Then **g+e₀+e₁ ≤ 100 and h+b₁+2b₂ ≤ 99**. So on this cell at most 101 of its basis functions in t and at most 100 in x have a coefficient ≠ 0. For the pins, which are the stored generators, the exponent γ = e₁ is at most 100. *Data check `defect/ranges.py:238`: at most 100 nodes in each direction, on every cell with a plan (:337, 342 there make the same grid again).* So conclusion 7 holds only for a run in which the later stage `ranges` has a result. A scalar without any coefficient ≠ 0 is 0, and nothing is said about its exponents.

**Computes.** Integers and fractions. J = max(J(W₀), J(W_i)) + J(ζ), then the maximum with the keys of the four test sides. Nodes: the needed number rounded up to a multiple of 4.

**Why.** *Conclusion 7.* For a tuple (n_t, p_t, p_s, p_d, n_x, p_y, p_v) put T = n_t+p_t+p_s−2p_d and X = n_x+p_y+p_v. In a product T and X add up; in a sum they are the largest ones of the summands (`orbit/polynomials.py:88-103, 126-129`). The symbols of R, 1/R and the phase have T = 0 and X = 0. A jet has T ≥ g+e₀+e₁, and X ≥ h+b₁+2b₂−b after b derivatives in x (`orbit/defect_program.py:257-261`). The numbers that `potential_batches` and `plan_slots` change make T and X larger or leave them. If a scalar named above has a coefficient ≠ 0 on the cell, the cell has a plan. The scalar then stands in at least one of the slots 12-14, or 0-2 for potentials, with T ≥ g+e₀+e₁ and X ≥ h+b₁+2b₂; this was read off from the formulas (:61-125), for each name of a scalar once. "remainder" contains the squares of these slots, with factors that make neither T nor X smaller. So this integrand has T ≥ 2(g+e₀+e₁) and X ≥ 2(h+b₁+2b₂). The needed degrees are at least T−2 in t and X in x (`orbit/cell_grid.py:267-277`; the measure brings t² and (1−t)⁻⁴). They are at most 2N−1 ≤ 199 (test :284-287 there). ∎ (for 7)

*Conclusion 1.* `None` is returned if the four test sides have no slot at all (:275). Suppose that a group of keys exists on some side. It has a family that is active on the cell, and each name of a scalar gives a slot that is a ball formula: for the adjoints slot 0, 3 or 6 (a velocity) or 12-14 (a pressure); for the pins one of 12-14; for a potential one of 0-2 and also one of 3-20. A ball formula is never removed (`slots`, Why, last point). So without slots there is no group, and by `plan_slots`, conclusion 2, all these fields are 0 at every key. Each of the ten integrands has a factor from these fields: it is 0.
*Conclusion 2.* `mv` is "ball" exactly on cells whose class is not 0 (:263). The four other calls leave κ out, so they stand for κ = 0. In every formula κ comes with the factor w (`DefectFormulas.__init__`), and by the test all keys of these fields have w = 0 there. So their amplitudes do not depend on κ. On a cell of class 0 the numbers χ, Dχ, D²χ are 0, so κ is only in the time term of Λ (`Audit/orbit/defect_program.md`, `__init__`). "W" has no such term. For the adjoints this term is −(i/2)wκζ; it is left out here, and `cell_bounds` bounds it in the column GROWTH.
*Conclusion 3.* For a tuple T let L(T) be the set of all functions on the cell for which T is valid. By the definition of "valid" L(T) is a vector space over the complex numbers and is closed under complex conjugation; products of functions of L(T) and L(T′) lie in L(T+T′); and L(T) and L(T′) lie in L(`join_degrees`(T, T′)). So the tuple that `count_degree` finds for a formula stays valid if in each summand every symbol is replaced by *any* function of its space, with any complex numbers as factors, and if finitely many such results are added. For fixed κ and fixed angles the slots of each field and key lie in L of their tuple (`plan_slots`, 3). So |C₊|² = C₊·(conjugate of C₊), the modes of a product (sums of products of one mode of each field), and the squares of samples lie in L of the counted tuple. Now compare with `cell_bounds`:
 - "remainder": R²·[q·(…)² + (…)²] with (…) = C₊ or C₋ (parts G₀, xG₁, G₂, u₊, u₋) and C_z (parts xG₀, qG₁, u_z). G_i holds the advection term over R with W₀, the slots 12-14 of ζ, pins and pressures, and the slots 0, 3, 6 of ζ. The last ones are for GROWTH.
 - "theta", "phi", "flux": the formulas under Computes of `cell_bounds`, term by term; for "phi" the slots 9, 12 and 10, 13 stand without q and 11, 14 with q.
 - "value", "gradient": |W_i|²|ζ|² and R²|∇W_i|²|ζ|². "sharp": q·|C±|² + |C_z|² of R(∇W_i)ᵀζ, without the factor R², as at :455.
 An integrand is left out only if its formula is the exact 0. Sums of balls are not 0, so then each summand has a factor that is a missing slot, and the integrand is 0. "value" and "gradient" are 0 together: `gradient_square` contains the slots 0, 3 and 6, and if A, B, C are all missing, no scalar of a tangent is active and the other slots are missing too. If p is not `None`, some test side has a group. By the proof of conclusion 1 it has a slot of kind 12-14 or, for the potentials, 0-2; hence "remainder" is not 0.
*The list of integrands.* No test of the program compares it with what `cell_bounds` sums; the second calculation in `evaluate` checks this on some cells only. By reading, under Conclusion 3, each integrand fits.
*Conclusion 4.* For the needed degree v ≥ 0 the rule has N = 4⌊(⌊v/2⌋+4)/4⌋ nodes. This is ≥ ⌊v/2⌋+1, because 4⌊(k+4)/4⌋ ≥ k+1. So 2N−1 ≥ 2⌊v/2⌋+1 ≥ v. The maximum over all integrands is taken, and nw is the same later, since `at_cell` sets it from i alone.
*Conclusion 5.* The largest |h_i| of a product of modes, conjugate or not, is at most the sum of the two maxima; only velocity slots enter (`vel_jmax`). The other maxima are joined at :323-324. *Conclusion 6:* nothing rests on it. ∎

What the length 2J+1 of the torus gives is shown in `cell_bounds`, Why (a).

**Used by.** `prepare` (:600).

**Open.** Nothing.

## `cell_bounds` (lines 338-550)

**Assumes.**
- The grid stands on the cell of the plan p. *Caller: `prepare` (:610, 617) and `evaluate` (:636, 644).* In the second calculation of `evaluate` the rule and the torus are longer, which is allowed.
- `amplitudes`, `synthesis`, `twiddle`, `plan_slots`, `plan_cell` as in their sections.
- The weights are upper weights: Σ W·G(node) ≥ I_c(G) for each G ≥ 0 of the given degree. *Caller: `orbit/cell_grid.py:280-300`, conclusion 1 for `signed` = 0; it tests the length of the rule at :284-287 there, and the second result, which is dropped at :340, is 0.* The weight comes as a ball (h, l, r), and RN(RN(RN(h+|l|)+r)·UP) is used. This is ≥ the exact weight, because h > 0 (*data check* `defect/ranges.py:234-236`: each factor is positive, and the product is ≥ 10⁻³⁰). The held weights are not negative: *test* :356; "not a number" fails, +∞ passes and gives sums that are not finite.
- The first numbers of x, q, r at the nodes have relative error ≤ 2u, and those of x and q are ≤ 1. *Caller: `orbit/box.py:97-104`, `orbit/cell_grid.py:208-249`, conclusion 3 there.* That page needs a radius ≤ 2⁻⁶⁰ of the number for it. *Specification: `Audit/Common/Assumptions.md`, section 8, L4; a count in the source of FLINT 3.6.0 gives 2⁻²⁶².* The low words and radii are dropped at :351.
- 1/q ≤ 10⁸, R ≤ 10¹⁴, 1/R ≤ 10⁴ at the nodes. *Data check `defect/ranges.py:242`.*
- At most 2000 keys, |h_i| ≤ 100, at most 10⁴ nodes in a cell, at most 1000 tangents. *Data checks `defect/ranges.py:238, 244, 260`; the first ones again in `checks/side_conditions.py:108-138`.* The stage `ranges` runs after this one and makes the same grid again with `prepare` (`defect/ranges.py:337`); if a test there fails, there is no result for `final.py:267`. A product of two fields has |h_i| ≤ 200, so N₁, N₂ ≤ 401.
- m ≥ 3. *Test `adjoint/adjoint_stage.py:173-175`, data check `data/format.py:189`.*
- Every key of the four test sides lies in K₊. *Test :379.* The keys of W₀ and W_i also do. *Data check `data/read.py:376-377`; `Audit/data/read.md`, `_half_families`, conclusions 1 and 2, also for the partner keys.* The keys are distinct: `plan_slots`.
- ρ_i > 0. *Test `adjoint/adjoint_stage.py:82`.* The held number is RN(RN(ρ_i)·UP) ≥ ρ_i (:447).
- The held couplings are RN(c_jl), and c_jl is 0 or at least 2⁻¹⁰²² in size. *Data check `data/read.py:772-780`, passed on at :1131-1133 there and `adjoint/adjoint_stage.py:90`.*
- |κ| ≤ κ_b is in the ball that the grid uses. *Caller: `prepare` (:596).*
- `S` holds zeros at the start. *Caller: `with_memory_retry` (:568).*
- Matrix products and `einsum` have the error (P). *Caller: `arith/fma_products.py:80-128`.* `sum` is a sum in some order, and an array divided by a number (:393-394, 434-435, 528) is rounded at most twice. *Specification (`Audit/Common/Assumptions.md`, section 5; for the quotient section 8, L5, source of PyTorch 2.9.1).* `@` and `einsum` use only the products that the program replaces. *Section 8 there, L15; source of PyTorch 2.9.1.* The modulus of complex arrays has relative error ≤ 5u+4u² (called 5u below; the difference is paid by the margins), their product entry by entry ≤ 16u. *Section 8 there, L1; source of PyTorch 2.9.1 with the CUDA table for `hypot`.*
- Global values: u and UP (:25-26). The setting `keep_low_parts` (`adjoint/adjoint_stage.py:27`) changes only the text of the kernels; both versions enclose.
- Only for the sizes in Why (m): table entries ≤ 4·10¹⁹, coefficients ≤ 10⁴, |β|+κ_b ≤ 49, m ≤ 50, W ≤ 1.01·10⁶⁰, at most 10⁵ cells, 100 nodes in each variable, ρ_i ≤ 1. *Data checks `defect/ranges.py:233-260`, on the same grid and the same fields.* (Weights and tables are computed again there; that this gives the same doubles, and the modulus of the coefficients, are N8 and N21 of `Audit/Common/Assumptions.md`, section 8, both from sources. The final loss of 10⁻³¹ stands against 10⁻²⁰; this reserve is far larger than any such difference.) The knots of χ are doubles and its coefficients lie in [0, 1]. *Tests `orbit/cell_grid.py:107-124`; `data/read.py:184-186, 563-574`.*

**Concludes.** No returned value. In the dry run (:341-344) the call only registers the tables that are needed. Otherwise the only output is S; the stored tables of the grid may grow. Write E ≲ S for √E ≤ ((1+10⁻⁹)·S)^{1/2} + λ_c. For VALUE and GRADIENT λ_c ≤ 10⁻³⁸, for the other columns λ_c ≤ 10⁻¹¹⁰. For each adjoint j, and for every |κ| ≤ κ_b, the added numbers satisfy (I_c is the integral over this cell):

| column | exact quantity E with E ≲ S |
|---|---|
| THETA | I_c(\|Θ_j\|²) |
| PHI | I_c(\|∇Φ_j\|²) |
| FLUX | I_c(\|f_j\|²) |
| GROWTH | I_c(H(G)) for the field G with the modes w_h ζ_(j,h) |
| REMAINDER and ROUNDING | (\|e′\|+\|e″\|)² ≥ I_c(H(Rem_j)), with two vectors for which \|e′\|² ≲ REMAINDER and \|e″\|² ≲ ROUNDING |
| VALUE | Σ_i ρ_i I_c(\|W_i\|²\|ζ_j\|²) |
| GRADIENT | Σ_i ρ_i I_c(R²\|∇W_i\|²\|ζ_j\|²) |
| SHARP and SHARP_ROUNDING, only j < `n_sharp` | the same with two vectors for Σ_i ρ_i I_c(H(G_i)), where G_i is the part of (∇W_i)ᵀζ_j with the keys (d,−d) |

- Λ is taken with κ = 0 here; its κ-part, −(i/2)(h₁−h₂)κζ_h on cells with χ = 0 and 0 elsewhere, is what GROWTH pays in `dual_norm_bounds`. Rem_j = curl curl ζ − Λζ − ½ζ + (∇W₀)ᵀζ − (W₀·∇)ζ − Σ_l c_jl curl curl Φ̂_l + ∇π + ΔΘ + w₀ΔΦ − div f. The vectors e′ and e″ have one entry for each node, mode and component. Their sum is the vector of the exact values of Rem_j at the nodes, with the weights of H and of the rule; by the property of the upper weights its squared length is ≥ I_c(H(Rem_j)). So the vectors of several cells can be put together, and |e′|², |e″|² add over the cells.
- *Why ∇π may stand in Rem_j.* ∫∇π·v = 0 for every test field v of the dual norm (div v = 0, v in L⁶, ∇v in L²), so ∇π does not change what the defect does to v. *Argument by hand in `Audit/data/read.md`, section `potentials`.* The pressure need not be continuous at the origin for this. For n = 0 it can be discontinuous there: (1−t)²x² passes the reader.
- ROUNDING and SHARP_ROUNDING are also large enough if the weights 1/(|o|+½)² are replaced by the larger 1/(o²+¼). `checks/clauses.py:231` uses this.
- Not finite: an infinite or missing number in an amplitude that is used, or in a weight, makes a sum infinite or not a number, or stops at :356. No comparison or maximum in this function can hide it. `dual_norm_bounds` tests the sums (:666).
- Branches: no tangent, or a tangent product that is exactly 0 (:424): VALUE, GRADIENT and SHARP get nothing, and they are 0. No pin on the cell (:476): the term is 0. `n_sharp` = 0: the two SHARP columns stay 0. Potentials that are 0 (:506): nothing is added.
- `memory` only changes the size of the pieces and with it the order of the sums.
- The fault word is read at the end (:550). In this function nothing sets it.

**Computes.** Let g_A = 1.1u((N₂+8)√N₂ + (2N₁+8)·2√N₁ + 60). The inner functions, each with the property that is needed:
- `analysis`: from samples y with |y| ≤ Y the held modes c′_h, h ∈ K₊, |h_i| ≤ J, with (Σ mult(h)|c′_h − c_h|²)^{1/2} ≤ g_A·Y. Here c_h is the exact finite Fourier coefficient of y. For h₂ < 0 it takes the conjugate of the mode −h.
- `analysis_diagonal`: the same for the keys (d,−d), 0 ≤ d ≤ min(J₁,J₂), with 2g_A in place of g_A.
- `hardy`: from modes G_i enclosed with radii R_i, and parts u enclosed with radii, a number ≳ the weighted sum of H. It takes |C′|(1+8u) + ΣR_i + 16uΣ|G_i| + (radius of u) + 4u|u′| in place of |C|, squares, and multiplies by the weights of the modes and by R²·W.
- `add`: adds modes m with radius ρ into a list of distinct columns, and adds ρ + 8u|m| to the radius there.

The sums:
- THETA, PHI, FLUX: |z| is replaced by |mid|(1+4u) + rad. Then |Θ|² = Σ mult[q(|Θ₊|²+|Θ₋|²)/2 + |Θ_z|²], the same for ∇Φ with slots 6-14 divided by R², and for f with slots 15-20.
- GROWTH: `hardy` of w_h·(slots 0, 3, 6) of ζ, with 2u|·| added to the radii.
- VALUE, GRADIENT: samples of W_i and ζ with errors e. It uses (a+d)² ≤ (1+10⁻⁶)a² + 1.1·10⁶d² for both factors, multiplies the two upper bounds, and takes the mean over the torus. For W_i the error d is 4Σ(e+30uA) over all slots, for ζ it is 2Σ(e+10uA) over the three values.
- REMAINDER: `analysis` of the samples of R·[(∇W₀)ᵀζ − (W₀·∇)ζ]/R; then `add` of the slots 12-14 of ζ, of −Σ c_jl(slots of Φ̂_l) and of ∇π; then `hardy` with u = slots 0-2 of the potentials.
- The pins: Σ_l |c_jl|(ρ_l + (2n+12)u|m_l|)·UP is the radius of the sum over n pins.
- ROUNDING: Σ over nodes of 12η²·W with η = A_v e_a′ + e_v B_a + B_v e_a + e_v′ A_a + (g_A+40u)(A_v B_a + B_v A_a). Here A, e are the bounds and errors of `synthesis` for ζ, and B, e′ those for W₀. The index v means the sum over the slots 0, 3, 6, and a the sum over all slots.
- SHARP: `hardy` with mode weights mult/4.5, mult/4.5, 4·mult (the values for o = 0), times ρ_i·UP. SHARP_ROUNDING: 12(A_v e_a + e_v A_a + (2g_A+40u)A_v A_a)²·W·ρ_i·UP, with A_v, e_v for ζ and A_a, e_a for W_i.

**Why.** Fix κ with |κ| ≤ κ_b; the balls hold for each such κ. Small numbers are left out up to (m).
- **(a) Torus.** N_i ≥ 2J_i+1. For 0 < |k| < N the sum of e^{2πikn/N} over n is 0. So for a trigonometric polynomial of degree ≤ J_i in a_i the finite Fourier sum gives each mode |h_i| ≤ J_i exactly, and for one of degree ≤ 2J_i the mean over the sample points is the mean over the torus. The first is used for the products in REMAINDER and SHARP, the second for |W_i|²|ζ|² and R²|∇W_i|²|ζ|² (`plan_cell`, conclusion 5).
- **(b) Phases and weights.** At a fixed R the key h carries the phase e^{i(h₁−h₂)Θ(R)}. This is the shift a₁ → a₁+Θ, a₂ → a₂−Θ, the same for all fields and for products. Means over the torus and moduli of modes do not change. So the slots without phase may be used. All integrands are ≥ 0 and have a degree ≤ the counted one (`plan_cell`, conclusion 3). So Σ W·G ≥ I_c(G), and it is enough to compare the numbers at the nodes. The three roundings in W cost 3u, and one UP pays them.
- **(c) `analysis`.** Let y be real samples at one node, |y| ≤ Y. An entry of the held tables has an error ≤ 4.0001u/N (2u from `twiddle`, 2u from the division). First product, exact Ŷ(n₁,k) = N₂⁻¹Σ y e^{−2πikn₂/N₂}: by (P) with inner length N₂ the error is ≤ b₁ = (1.0001N₂+4.1)uY. Second product, applied to these errors without rounding: for each k ≤ J₂ Bessel's inequality in h₁ gives a sum of squares ≤ b₁². Each pair (h₁, k) is used for at most one h ∈ K₊ (for h₂ < 0 the conjugate of the mode −h). So the sum with mult is ≤ 2(J₂+1)b₁² ≤ (N₂+1)b₁². Rounding of the second product, (P) with 2N₁ for each part, and its table: ≤ (2.8288N₁+4.1)u·N₁⁻¹Σ_(n₁)|Ŷ′(n₁,k)| ≤ (2.8288N₁+4.1)u·p_k, with p_k² = N₁⁻¹Σ_(n₁)|Ŷ′|². For each k at most N₁ values h₁ occur, and Bessel for real y gives p₀² + 2Σ_(k≥1)p_k² ≤ Y²(1+10⁻¹¹)². Together the root of Σ mult|c′−c|² is at most [ (N₂+1)^{1/2}(1.0001N₂+4.1) + N₁^{1/2}(2.8288N₁+4.1)(1+10⁻¹¹) ]·uY. For all odd N₁, N₂ ≤ 403 this is ≤ 0.9·g_A·Y (calculated for all pairs; the largest quotient is 0.8938). The rest pays the few roundings in the held g_A.
- **(d) `analysis_diagonal`.** First sum as in (c), with k = d: contribution ≤ N₂^{1/2}b₁, since 2 min(J)+1 ≤ N₂. Then a product (≤ 16u) with a table entry (4.0001u) and N₁−1 additions: ≤ (N₁+19.3)u·p_d. The sum is ≤ 0.9·g_A·Y (largest quotient 0.8942); the program charges 2g_A.
- **(e) `hardy`.** Let c be the held number and C the exact one, with |G_i(exact)−G_i| ≤ R_i and |u(exact)−u′| ≤ ρ_u. x̂, q̂ have 2u and are ≤ 1, a product 3u (L1), an addition u. So |C| ≤ |c| + ΣR_i + ρ_u + 7.1uΣ|G_i| + 1.1u|c|. The program adds 8u|c|, 16uΣ|G_i|, 4u|u′|, with moduli that are at most 5u too small and sums of at most 4 terms. So |C| ≤ (1+7u)·(held number). The weights of the modes: |o±1|+½ and |o|+½ are half integers below 10⁵, their squares are exact, one quotient is rounded. The product with R̂² and the two sums lose at most (rows + nodes + 60)u ≤ (80401 + 10⁴ + 60)u < 1.01·10⁻¹¹.
- **(f) `add` and pins.** The columns of one call are distinct, since the keys are. There are three calls. Their additions into G lose ≤ 1.01u(3|G| + 2Σ|m|), into R a few u of R; the 8u|m| and the unused 8.9uΣ|G_i| of (e) pay. Pins, n ≤ 1000: c_jl = ĉ(1+θ), |θ| ≤ 1.01u, and (P) for a real matrix stored as complex. Needed is Σ_l|ĉ_jl|·[ (1+1.01u)ρ_l + (2.0002n+1.01)u|m_l| ]. The program has (2n+12)u|m_l| ≥ (2.0002n+1.01)u|m_l|·(1+10u), and UP pays the n additions.
- **(g) GROWTH.** The product of a mode with w_h has an error ≤ 3u|·|. The program adds 2u|·| to the radius, and 1u comes from the unused part in (e). For κ see `plan_cell`, conclusion 2.
- **(h) THETA, PHI, FLUX.** For V_± = V₁ ± iV₂ one has |V₊|²+|V₋|² = 2(|V₁|²+|V₂|²), mode by mode. By Parseval the mean of a real field squared is Σ_(K₊) mult|F_h|²; for h = 0 it is the square of the real part, which is ≤ |F₀|². With the factors s and q named in `slots` this gives the three sums: ∂_R, R⁻¹∂_θ and (Rs)⁻¹∂_φ of s·Φ_± are R⁻¹ times sDΦ, minus slot 9 (or 10), and io′Φ; those of Φ_z are R⁻¹ times DΦ, −s∂_xΦ and s·ioΦ/q. |mid|(1+4u)+rad with a modulus 5u too small is ≥ |z|(1−3.1u). The sums over at most 2000 keys and 10⁴ nodes and the few other roundings lose less than 12100u < 1.4·10⁻¹².
- **(i) REMAINDER and ROUNDING.** (∇W₀)ᵀζ − (W₀·∇)ζ is R⁻¹(a₁, sa₂, sa₃) with the a_c of `advection_pair` (`Audit/adjoint/field_algebra.md`). A held sample of a_c/R differs from the exact one by at most R⁻¹·[A_v e_a′ + e_v B_a + B_v e_a + e_v′ A_a + 15u·AN], AN = A_v B_a + B_v A_a: 11u from the pair, 3.2u from the division by R̂. By Bessel an error ≤ δ at all samples changes the modes by at most δ in the norm (Σ mult|·|²)^{1/2}; (c) adds g_A(1+10⁻¹⁰)AN/R. So for each c = 1, 2, 3 the errors ε_c of the modes have a norm ≤ η/R.
  Let e″ be the vector that the errors ε give in H, and e′ the vector from the held modes of `analysis` with the exact values of all other parts. The map from (G, u) to the vector is linear, so the exact vector is e′+e″. By (e), (f): |e′|² ≲ REMAINDER.
  *The constant 12.* Put e = (ε₁, ε₂, ε₃) at one mode. |C₊|²+|C₋|² = 2|ε₁+xε₂|² + 2|ε₃|², C_z = xε₁−qε₂. As m ≥ 3, |o±1| ≥ 1 and the weights are ≤ 1/(3/2)² = 4/9 and ≤ 4. With Minkowski over the modes, |e″|² at one node is at most [ (4/9)·g(x) + 4(x+q)² ]·η²·W, g(x) = q((1+x)²+1). Here x+q ≤ 5/4. And g ≤ 5/2: this means (x²+x)² − 2x + ½ ≥ 0, and with y² ≥ 1.12y − 0.3136 the left side is ≥ 1.12x² − 0.88x + 0.1864, which has the discriminant 0.7744 − 0.8351 < 0. So the constant is ≤ 10/9 + 25/4 < 7.4. With 1/(o²+¼) the weights are ≤ 4/5 and 4, and the constant is ≤ 2 + 25/4 = 8.25. The program has 12, and this also pays all roundings in η.
- **(j) VALUE and GRADIENT.** For a, d ≥ 0: (a+d)² ≤ (1+ε)a² + (1+1/ε)d². With ε = 9.9·10⁻⁷, 1+1/ε < 1010103. By `square_norm` and `gradient_square` (their page) |W_i| ≤ √b(1+4u) + e_v and R|∇W_i| ≤ √b(1+7u) + √2Σ(e+6uA), both ≤ √b(1+7u) + 4Σ(e+30uA); and |ζ| ≤ √b(1+4u) + 2Σ(e+10uA). The program has 1+10⁻⁶ and 1.1·10⁶, so a factor 1+10⁻⁸ is free in each of the two. It pays ρ̂_i and the sum over at most 1000 tangents. So at each sample the held product is ≥ the exact one, also after the sum over i. The mean over the samples is exact by (a). The sums over at most 403² samples and 10⁴ nodes lose < 2·10⁻¹¹.
- **(k) SHARP and SHARP_ROUNDING.** As (i), with one more index i in the vectors and the factor √ρ_i. For the keys (d,−d) o = 0, so the weights are 4/9, 4/9 and 4: with mult/2 this is mult/4.5, mult/4.5, 4mult, and UP pays the quotient. (∇W_i)ᵀζ is R⁻¹(b₁, sb₂, sb₃) with the b_c of `gradient_transpose`, so the R² of H cancels. Errors: 9u·A_vA_a from there, and (d). The program charges 40u and 2g_A, and 12 as above, also for 1/(o²+¼).
- **(l) Additions and numbers that are not finite.** S is changed by at most 1000 tangents times 625 pieces (a piece has at least 16 of the at most 10⁴ nodes). With the sums inside, at most 10⁵ cells and 16 parts, no chain has more than 8.3·10⁵ additions, a relative loss below 9.3·10⁻¹¹. With the losses above it stays below 1.3·10⁻¹⁰, and the factor UP in W (1+9.99·10⁻¹⁰) already pays it; the 10⁻⁹ in "≲" is a second reserve. An infinite value or "not a number" goes only through sums, products with finite factors (0·∞ is not a number), squares and quotients by finite numbers. `torch.where` only chooses between a number and its conjugate, and each sample enters all modes. So the sum is not finite.
- **(m) Small numbers.** *Without loss:* `amplitudes` and `synthesis`. Where a slot is present, e ≥ 2⁻¹⁰⁰⁰.
  *THETA to GROWTH, REMAINDER, ROUNDING, SHARP.* Each held modulus or bound loses at most 2⁻¹⁰⁴⁰ (the samples lose 2⁻¹⁰⁷¹, a factor 1/R ≤ 10⁴ follows, and the products of `analysis` add up at most 2·403 terms with their own losses of 4·403η₀), and each square and each product after it at most 10η₀. The factors after it are at most R²W·8 ≤ 8.1·10⁸⁸, or W/R² ≤ 1.1·10⁶⁸, and there are at most 3·80401·10⁴ terms. (SHARP has up to 1000·3·201·10⁴ terms, but there the factor R² is missing.) So the root of the sum loses less than 10⁻²⁶³ + 10⁻¹¹². In `gradient_transpose` the loss 2⁻¹⁰⁷²A_v is ≤ 2⁻⁷²A_v e_a; it is paid by 12 in place of 7.4.
  *VALUE and GRADIENT.* Here a loss is multiplied by the size of the other factor. Let P = Σρ_i|W_i|² or ΣR²ρ_i|∇W_i|² at a sample. By (j) the first held factor is ≥ P − p₀, the second ≥ |ζ|² − y₀, with p₀ = 4·10¹⁰η₀ and y₀ = 4·10⁷η₀: each sum of squares loses ≤ 8η₀, and 1.1·10⁶ and 1000 tangents multiply it. (Before the squares the products xB, q∂ₓB, xC, q∂ₓC of `gradient_square` lose something, too. This changes the length by at most 2⁻¹⁰⁷³ ≤ 2⁻⁷³Σe; (j) pays it, since 4Σe stands there in place of √2Σe.) If P ≥ 10¹²p₀ and |ζ|² ≥ 10¹²y₀, the loss is a relative 2·10⁻¹², which (j) pays. If not, the exact product is itself at most 10¹²p₀Y² + 10¹²y₀·1000Y² ≤ 5·10⁻³⁰¹Y², where Y bounds |ζ|, |W_i| and R|∇W_i|. With Y ≤ 10⁸⁰ and ΣW ≤ 1.01·10⁶⁴ this is at most 5.1·10⁻⁷⁷ in a cell, with a root < 10⁻³⁸. (The products lose another η₀ each; this is far smaller.)
  *The arithmetic of this point in Lean* (`Audit/Common/LostProducts.lean`): `LostProducts.lost_linear` (the columns THETA to GROWTH, REMAINDER, ROUNDING); `LostProducts.lost_any` (SHARP, which has more terms than `lost_linear` allows: at most 10²⁰ terms and a sum of factors at most 10¹⁰⁰, and the root changes by at most 10⁻³⁸, which is enough for the 2·10⁻³⁵ of a norm); `LostProducts.lost_product`, `LostProducts.lost_cell` (VALUE and GRADIENT; the conclusion has the form that `dual_norm_bounds.Contract` assumes). For one adjoint on one cell `cell_bounds.contract` proves the losses of all ten columns from the rounded steps, with the λ named under **In Lean**; Y ≤ 10⁸⁰ and the limits on the sizes are hypotheses there.
  *Y ≤ 10⁸⁰.* |Dχ| ≤ d·2⁵³, with d the degree of χ: χ′ is a sum of B-splines N_j ≥ 0 with sum ≤ 1 and factors d(C_j−C_(j−1))/(T_(j+d)−T_j), |C_j−C_(j−1)| ≤ 1. Where N_j ≠ 0, t ≤ T_(j+d). The two knots are different: an inner knot occurs at most d−2 times, an end knot d+1 times, and the first and the last of these are not in the sum (tests `orbit/cell_grid.py:110-123`). They are doubles, so their distance is ≥ u·T_(j+d). Hence t|χ′| ≤ d/u. And d ≤ 100: in the certified run d = 5 (*fact of the certified run*: `orbit/fields/force_01/index.json`, `chi_m`). For other data there is the following argument, which needs that an adjoint has a slot on the cell too (else the integrand used below is 0). Take a cell where the bound is needed: there Dχ ≠ 0 and a tangent has a slot (without one, VALUE and GRADIENT are exactly 0). Then slot 1, 4 or 7 contains χ, so in the notation of `plan_cell`, Why of 7, the integrand "gradient" has T ≥ 2d; the other terms of T are ≥ 0, because all exponents of t and 1−t of tangents and adjoints are ≥ 0 (tests `data/read.py:385, 433`). The rule needs at least T−2 ≥ 2d−2, and it reaches at most 2·100−1. A field has fewer than 2⁴⁰ coefficients: all of them lie in the memory of the computer at one time (`host` in `orbit/families.py`), and 2⁴⁰ complex doubles need 16 TiB. So the sum over all keys of mult·|jet| is at most 2·2⁴⁰·10⁴·(4·10¹⁹)² < 3.6·10⁵⁵. The slots 0-11 and 15 of kind "W" use the rows 0, 1, 2 of `jets` only. With |w(K+κχ)| ≤ 200·49 and |w(K₁+κDχ)| ≤ 200·(49/2 + 49·101·2⁵³) < 9·10²¹ the factors from the phase are below 9.1·10²¹. The other factors R ≤ 10¹⁴ and |o|/q ≤ 10¹² stand only with the rows 0 and 1, where the phase gives ≤ 9801. So |slot| < 3.3·10⁷⁷, summed over the keys, and R|∇W_i| ≤ √2·12 of these < 10⁷⁹. ζ has w = 0 where χ is not 0, and is smaller. **D²χ is not needed:** it stands only in the third derivatives of the pieces of curl curl ζ, pins and potentials, where w = 0 if χ is not 0.
  *κ_b below 2⁻¹⁰²¹ but not 0:* the grid may use a K smaller than κ_b by η₀ (`prepare`). By the same sizes a slot summed over the keys then changes by at most 10⁸⁰η₀, and the root of each sum over a cell by less than 10⁻¹¹⁰. (For W₀, too: if Dχ enters the products in REMAINDER, the integrand "remainder" has T ≥ 2d, and again d ≤ 100.) ∎ (A second reader calculated (m) again on 29 December 2026.)

**In Lean.** `cell_bounds.contract` (`Audit/adjoint/AdjointCellWhole.lean`): **one adjoint on one cell**, the ten columns. It takes the runs of the parts of the program (the sums over the pieces of nodes written as sums over `Fin C` pieces) and gives numbers E_col ≥ 0 such that each column S_col is ≥ 0 or +∞ and, if finite, √E_col ≤ ((1+10⁻⁹)·S_col)^{1/2} + λ_col. E is the exact quantity of the table above, at the nodes, for THETA, PHI, FLUX, GROWTH, VALUE and GRADIENT; each of the two pairs bounds its quantity by √E + √E′. The second vector of each pair is bounded also with the weights 1/(o²+¼).
**The losses are not all those of this page:** λ = 10⁻³⁸ for VALUE and GRADIENT, 10⁻¹¹⁰ for THETA, PHI, FLUX, REMAINDER and GROWTH, but **2·10⁻¹¹⁰ for ROUNDING** and **10⁻¹⁰⁰ for SHARP and SHARP_ROUNDING** (`cell_bounds.loss`). The parts are also stated separately: `theta_phi_flux`, `hardy`, `growth`, `rounding`, `analysis`, `remainder_rounding`, `value_gradient`, `sharp`, `tables`, `pins`.

*Hypotheses of the theorem that no theorem supplies or that are not joined:* the balls of the amplitudes and potentials and the samples with their bounds (`amplitudes`, `synthesis`); the identities between the slots of W₀ (`field_algebra`); the tables `back1`, `back2` (`cell_bounds.tables.contract` has this form, not joined); **the tables of the diagonal transform** (:434-435), which no theorem gives; the held numbers g_A+40u and 2g_A+40u not below the exact g_A; mode weights and node weights that are not too small; the first numbers of x, q, R with relative error 2u; the limits on the sizes; Y ≤ 10⁸⁰ for the factors of VALUE and GRADIENT. The nodes and weights of the SHARP blocks are not tied to those of the cell. The pins: REMAINDER asks that the balls given to `add` enclose the exact numbers, but `cell_bounds.pins.contract` gives this only for a number within 10¹¹·η of the exact one; the step that carries this difference into the column is not in Lean.

**Narrower than this page.** One adjoint and one cell: the loop over the groups of adjoints, the sum over the cells and the join to `dual_norm_bounds` are not in Lean (the two vectors of REMAINDER and ROUNDING are not put together over cells). The case of a missing integrand is only `cell_bounds.missing_column`; that the exact quantity is then 0 belongs to `plan_cell`. That the sums at the nodes bound the integrals over the cell (the upper weights) is not in Lean. No theorem shows that a run of all parts exists; the hypotheses hold together with all fields 0 (`AdjointCellWholeExample.lean`).

**Read a second time** (30 December 2026). Source, page and the statement in Lean were compared, and the proof by hand was done again: they agree, no error. The constants of the proof were calculated again, the ratios of the node counts for all odd counts up to 403.

**Used by.** `prepare` (:610, 617, dry run only), `evaluate` (:636, 644).

**Open.** In the proofs by hand, nothing. In Lean: what is named under In Lean.

## `cover` (lines 553-561)

It returns nothing. If the test passes, then all parts have the same breaks in t and in x as the first part, and the lists `cells` of all parts together contain each pair (i, j) of a radial and an angular interval exactly once. The comparison is of whole numbers and of doubles, so it is exact. With two or more parts a break that is not a number fails. (The first part is compared with itself, and there Python takes the same object as equal; so for one part alone this would pass. The breaks are tested before, `orbit/cell_grid.py:95-100`.) There must be at least one part (*caller*: `dual_norm_bounds` :664 with 16 parts, `adjoint/adjoint_stage.py:162`; `adjoint/norms.py:333`). What the test does not show: that a listed cell was really evaluated. That is conclusion 1 of `evaluate`, and for cells without a plan conclusion 1 of `plan_cell`. The callers use: a sum over the parts is a sum over all cells of the grid, each once.

## `with_memory_retry` (lines 564-575)

Glue, but the callers use a property.

**Assumes.** `f`(S′, memory) adds its numbers to S′, and every positive `memory` gives a valid result. *Caller: :638, 646 with `cell_bounds`; `adjoint/norms.py:315`.*

**Concludes.** One output: arrays with the shapes of S that started from 0 and then got the result of one complete call of `f`. S itself is not changed. Only lack of memory on the card is caught (:571). Every other exception ends the unit. After 60 tries it stops with an error.

**Computes.** Each try has new zeros. After a failure `memory` is halved, but not below 3·10⁸.

**Why.** What a failed try leaves behind:
- its sums S′ are thrown away;
- the grid keeps tables. A table for a basis is put into the store before it is filled (`orbit/cell_grid.py:187-194`). If memory runs out exactly there, a table without data stays in the store. The next try finds it, and reading a missing part raises an error that is not caught. The unit then stops; no wrong number comes out. The other entries are stored only when they are complete (`orbit/cell_grid.py:149, 158, 245`, `orbit/families.py:95-104`);
- `adjoint/norms.py:311-313` removes its own partial list at the start of a try. ∎

**Used by.** `evaluate` (:638, 646), `adjoint/norms.py:315`.

**Open.** Nothing.

## `prepare` (lines 582-619)

**Assumes.**
- D is made by `inputs` (`adjoint/adjoint_stage.py:51-99`), so the fields share m, χ and the constants. *Caller: `run` (:658) from `adjoint/adjoint_stage.py:112`; `defect/ranges.py:337` with other values for `radius` and `dbeta`, which this function does not read there, because `kappa_bound` is given.*
- 4 ≤ `nodes_per_worker` ≤ 64, `extra` ≥ 0, `recheck` ≥ 0. *Test :585.*
- κ_b ≥ 0. *Test `adjoint/adjoint_stage.py:186-188` in the end; a negative radius stops at `orbit/cell_grid.py:39`.*
- If κ_b > 0, there is a cut-off χ. *Test :597.*
- `float` of a fraction rounds to nearest. *Specification (Python).*

**Concludes.** Outputs:
1. `grid`: the common grid. Its breaks go from 0 to 1, with at least two radial cells (*test* `orbit/cell_grid.py:95-100`). It has the numbers of the keys and `kappa_bound` = K with K ≥ κ_b if κ_b = 0 or κ_b ≥ 2⁻¹⁰²¹. For smaller κ_b only K ≥ κ_b − 2⁻¹⁰⁷⁴; this loss belongs to λ.
2. `plans`: for every cell of the grid the result of `plan_cell`. For the busy cells of this part `nodes` is raised by `extra`. No certified call uses `extra` > 0.
3. `cells`: the cells of this part. `busy`: those of them with a plan. `rechecked`: every `recheck`-th busy cell and the busy corners of the grid; empty if `recheck` = 0. That the parts together have each cell once is not concluded here; `cover` tests it.
4. Changed in D: `rho` is set to `radius` if it is missing (not in the certified call). `couplings` becomes an array on the card with the same doubles, one row for each adjoint.
5. The tables that the dry run asked for are computed. A table that was not asked for is computed when it is needed (`orbit/cell_grid.py:152-159`); nothing fails and nothing is wrong then.

The known-answer test (:586) is a check of the card and supplies nothing.

**Computes.** K = RN(RN(κ_b)·UP). All else is exact.

**Why.** For κ_b ≥ 2⁻¹⁰²¹: K ≥ (1−u)²(1+9·10⁻¹⁰)κ_b ≥ κ_b. For smaller κ_b the first rounding loses at most 2⁻¹⁰⁷⁵, and the product with a factor above 1 is not rounded below its first factor. ∎

**In Lean.** `prepare.contract` (`Audit/adjoint/AdjointBounds.lean`) covers one step, the number K of output 1: K is finite or +∞, K ≥ κ_b − 2⁻¹⁰⁷⁴, K ≥ κ_b if κ_b ≥ 2⁻¹⁰²², and K = 0 if κ_b = 0. Everything else that `prepare` returns or changes has no statement in Lean.

**Used by.** `run` (:658), `defect/ranges.py:337`.

**Open.** Nothing in the proof by hand. Lean covers only the number `kappa_bound`.

## `evaluate` (lines 622-654)

**Assumes.**
- `prepared` is the result of `prepare` for the same D. *Caller: `run` (:658).*
- `n_sharp` ≤ number of adjoints. *Test :625.*
- `cell_bounds` and `with_memory_retry` as in their sections.
- At most 10⁵ cells. *Data check `defect/ranges.py:238`.*

**Concludes.** One output, a dictionary:
1. `S`: k rows and 10 columns. Each entry is the rounded sum, over all busy cells of this part, of the numbers of `cell_bounds`, each cell once. Cells without a plan add nothing. So the statements of `cell_bounds` hold for the union of the cells of the part.
2. `cells`: all cells of the part, also those without a plan. `t_breaks`, `x_breaks`: the breaks of the grid. `n_cells`: the number of all cells of the grid.
3. `n_rechecked`: the number of cells that were calculated a second time.

Nothing is said about finite entries; an entry that is not finite goes on to :666. The stored tables of the grid are changed: those in t are dropped when the radial cell changes.

**Computes.** S ← RN(S + S₁) for each cell. The second calculation, with 3 more nodes in each variable and 2 more points in each angle, is only compared with the first (:647-652): the roots of eight columns agree up to 10⁻⁶ of their sum, 10 times the rounding allowance and 10⁻¹⁴. It never replaces a value. It is a check of the counted degrees on some cells, not a proof; no contract uses it. "Not a number" fails it.

**Why.** The busy cells are different entries of one list. S₁ is one complete result (`with_memory_retry`). The additions are of numbers ≥ 0, and their loss is counted in `dual_norm_bounds`. ∎

**In Lean.** `evaluate.contract` (`Audit/adjoint/AdjointBounds.lean`) covers one step, the sum over the cells: if no term is negative, the sum is not negative, and if it is finite then all terms are finite and it is at least (1−u)ⁿ times their exact sum, for n cells. That no number of `cell_bounds` is negative has a theorem only for THETA, PHI, FLUX, GROWTH and ROUNDING, and these theorems are not joined to this one. That the list holds each busy cell once, the second calculation and all other outputs have no statement in Lean.

**Used by.** `run` (:658). The stored sums are read by `dual_norm_bounds`, and once more by `checks/data_conditions.py:1267-1270`, which tests that the columns 0 to 7, and 8 for j < `n_sharp`, are finite and > 0 after all parts are added.

**Open.** Nothing in the proof by hand. Lean covers only the sum over the cells.

## `dual_norm_bounds` (lines 662-685)

**Assumes.**
- `parts` are the 16 results of `evaluate`, stored and read back unchanged, all for the same data and parameters as D. *Caller: `adjoint/adjoint_stage.py:161-189`; written at :114-121 there.* `n_sharp`, r_i, ρ_i, w₀, dβ_i come in both places from the same parameters (`adjoint/adjoint_stage.py:83-98, 177-185`).
- The parts have the same breaks and contain each cell once. *Test :664, by `cover`.*
- Each S has the shape k × 10 and is finite and ≥ 0. *Test :666-668; "not a number" and infinity fail.*
- r_i > 0. *Test `adjoint/adjoint_stage.py:47`.* ρ_i > 0 and w₀ > 0. *Test `adjoint/adjoint_stage.py:82`, in the runs with the same parameters.*
- m ≥ 3. *Test `adjoint/adjoint_stage.py:173-176`.*
- Σ|dβ_i|r_i ≤ κ_b. *Test `adjoint/adjoint_stage.py:186-188`, exact.*
- NumPy and Python round +, ·, /, √ to nearest, and `hypot` has a relative error of a few u. *Specification.*
- Only for the size of λ in `delta`: w₀ = 39/50 (*clause `checks/clauses.py:334-335`*); r_i² ≤ 1000ρ_i, at most 1000 directions, κ_b ≤ 49 (*data checks `defect/ranges.py:246, 250-260`*); 10⁻¹² ≤ r_i ≤ 1 and 10⁻¹² ≤ ρ_i ≤ 1 (*data check `defect/ranges.py:255-257`*); at most 10⁵ cells and m ≤ 50 (*data checks `defect/ranges.py:238, 246`*, as under `cell_bounds`). Without a lower limit on r_i²/ρ_i conclusion 2 would not hold: a very small r_i²/ρ_i can be rounded to 0 while V is large.

**Concludes.** Outputs, with I now the integral over all cells:
1. `N`, k × 10 doubles, finite or +∞, with N ≥ (4π·E)^{1/2} − λ, λ ≤ 2·10⁻³⁵, for the exact quantity E of each column in the table of `cell_bounds`, summed over all cells. For the pairs REMAINDER, ROUNDING and SHARP, SHARP_ROUNDING: the sum of the two N is an upper bound for the whole part. `checks/clauses.py:131-157` uses these numbers alone.
2. A list with `delta`, `base_state`, `box` for each j, and the array `base`. `base_state` is `base`[j] = the first term below, `box` the second. `delta`_j ≥ Δ_j − 10⁻³¹, where
 - Δ_j = (T² + (w₀P + F + Q)²/w₀)^{1/2} + w₀^{−1/2}·[ρ*·(V + g) + ½Σ|dβ_i|r_i·Γ], with ρ* = (Σ r_i²/ρ_i)^{1/2};
 - T, P, F are the exact norms (4πI)^{1/2} of Θ_j, ∇Φ_j, f_j; Q² = sup_κ 4πI(H(Rem_j)); Γ² = 4πI(H) of the field with the modes w_hζ_h;
 - V² = 4πΣρ_i I(|W_i|²|ζ_j|²), G² = 4πΣρ_i I(R²|∇W_i|²|ζ_j|²). G contains κ through D of the phase; as for Q, the largest value over |κ| ≤ κ_b is meant, also for S_j below. The other norms do not depend on κ (for V: where χ is not 0, ζ_j has only keys with w = 0, so the shift by the phase of W_i does not change the mean of |W_i|²|ζ_j|² over the torus);
 - g = 2G. For j < `n_sharp` it is the smaller of 2G and (S_j² + G²/(m−½)²)^{1/2}, where S_j is the exact quantity of the pair SHARP.

3. *What Δ_j bounds* (mathematics, not rounding; proof by hand under Why, done again step by step by a second reader on 29 December 2026; no Lean). Take |q_i| ≤ r_i, κ = Σdβ_i q_i, W^q = W₀ + Σq_iW_i with the phase that belongs to κ, and Λ^κ, the Λ with this κ. The defect of ζ = ζ_j is, at almost every point and time,
 Z = curl curl ζ − Λ^κζ − ½ζ + (∇W^q)ᵀζ − (W^q·∇)ζ − Σ_l c_jl curl curl Φ̂_l.
 Let v be a real field on ℝ³ with period in time (scaled to length 1), div v = 0, v in L⁶ and ∇v, Δv in L² at almost every time. Let ω ≥ w₀ be a weight function, and let E_v = ∫(‖Δv‖² + ∫ω|∇v|²) over a period be finite. Then **|∫∫Z·v| ≤ Δ_j·√E_v**, so also ≤ (`delta`_j + 10⁻³¹)·√E_v.
 Not shown here: that Z is the adjoint operator that the closing argument needs, applied to ζ_j; and the error of the stored pins Φ̂_l, which `pin_charge` pays (`Audit/final.md`).

The sum of the 16 finite parts could overflow; then `delta` is +∞ or not a number (0·∞ if all dβ_i are 0), and the stage stops at `adjoint/adjoint_stage.py:129`, where the text of the number cannot be read as a fraction.

**Computes.** S = the sum of the parts. N = RN(4π·S·(1+10⁻⁶))^{1/2}. Then the formula for Δ_j with these N, each operation rounded, times UP after the first term and again at the end. r_i²/ρ_i and dβ_i·r_i are exact fractions, rounded once.

**Why.**
- *N.* By `cover` the sum over the parts is a sum over all cells, each once. All numbers are ≥ 0; the additions over cells and parts are counted in `cell_bounds`, (l). So with E summed over the cells and Minkowski over the at most 10⁵ cells: √E ≤ ((1+1.2·10⁻⁹)S)^{1/2} + (10⁵)^{1/2}λ_c. `math.pi` is below π by a relative 3.9·10⁻¹⁷; three products and a root lose ≤ 3u. The factor 1+10⁻⁶ pays all this. The rest is (4π·10⁵)^{1/2}·10⁻³⁸ < 1.2·10⁻³⁵, and products below 2⁻¹⁰²² lose less than 10⁻¹⁶⁰ under the root.
- *Pairs.* Join the vectors e′ of all cells to one vector, and the same for e″. For each κ: (4πI(H(Rem_j)))^{1/2} ≤ (4π)^{1/2}(|e′|+|e″|) ≤ N[REMAINDER] + N[ROUNDING] + 2λ. The right side does not depend on κ, so it bounds the supremum Q. In the same way S_j ≤ N[SHARP] + N[SHARP_ROUNDING] + 2λ. (If the rounding part were left out, g could be too small; :682 adds it.)
- *Formula.* Δ_j grows with each of T, P, F, Q, Γ, V, G, S_j. So the N may be put in. Both arguments of the minimum are upper bounds: 2G always, the second for j < `n_sharp`; there m−½ is exact and `hypot` loses ≤ 2u (`Common/Assumptions.md`, L10).
- *Rounding.* `lin` loses ≤ 5u, `base` ≤ 10u, paid by the UP at :677. The fractions r_i²/ρ_i and dβ_i r_i are rounded once (r_i²/ρ_i ≥ 10⁻²⁴, so its rounding is a relative one), the sums over at most 1000 of them lose ≤ 1010u (L10), a root and the other operations ≤ 12u. The last UP = 1+9·10⁶u pays this. A dβ_i r_i below 2⁻¹⁰²² loses ≤ η₀/2, in all ≤ 500η₀·N[GROWTH] with N ≤ 1.4·10¹⁵⁴: below 10⁻¹⁶⁶. Other small products lose no more.
- *λ in `delta`.* If each N is too small by at most λ, then the first term is too small by at most (1 + (w₀+3)/√w₀)λ < 5.3λ, V+g by at most 3.1λ, so the second by at most (3.1ρ* + 24.5)λ/√w₀. With ρ* ≤ 1000 the sum is < 3600λ < 7.3·10⁻³². ∎ (for 1 and 2)

*Conclusion 3.* Write N(·) for the L² norm over ℝ³ and one period, a = N(Δv), b = N(∇v). Then a² + w₀b² ≤ E_v.
- *Splitting.* By the definition of Rem_j (`cell_bounds`), Z = Rem_j − ∇π − (ΔΘ + w₀ΔΦ − div f) + (κ/2)·iY + Σ_i q_i[(∇W_i)ᵀζ − (W_i·∇)ζ]. Here Y has the modes w_hζ_h on the cells with χ = 0 and is 0 elsewhere (`plan_cell`, conclusion 2). In Rem_j the field W₀ has the phase of κ. This phase differs from that of κ = 0 only for R > R_m, by a shift (g, −g) of the two angles that depends on R alone. There W₀ and the W_i shift together. The adjoints, pins, potentials and pressures have only keys with w = 0 there (`plan_cell`, conclusion 2, *test* :271-274) and do not change. So the moduli of all modes are those that the program bounds for this κ, and |κ| ≤ Σ|dβ_i|r_i ≤ κ_b.
- *The integrals exist.* By "The velocity as a field in space" (`Audit/orbit/defect_program.md`, conclusions 1 to 3, with δ = 0 for W₀, W_i and δ = 2 for ζ and the pins) the terms of Z are bounded near the origin and O(R⁻³) at infinity. The terms with Θ, Φ, f and π are O(R⁻³) at infinity and at most C/R near the origin (next two items). So each term is in L^{6/5}, and v is in L⁶.
- *Potentials.* ∫(ΔΘ + w₀ΔΦ − div f)·v = ∫Θ·Δv − w₀∫∇Φ:∇v + ∫f:∇v. The tests on the data allow this (`Audit/data/read.md`, `potentials`, conclusions 2, 4 and 6). Θ and Φ have continuous first derivatives, also at the axis and at the origin, and locally bounded second ones, which are their second derivatives in the sense of distributions. *Proof,* as in Steps 1 to 4 of "The velocity as a field in space", for the functions V_± and V_z: the depths are at least (2,2), so each amplitude g and Dg, ∂_xg are continuous, and g has bounded second derivatives on each closed cell. Near the axis V_± carries s·q^{k_q}e^{i(o±1)φ} and V_z carries q^{k_q}e^{ioφ}. For o ≠ 0 either k_q ≥ 1, or the amplitude is 0 near the axis (*test* `data/read.py:675-678`). With ϱ the distance to the axis, k_q = 1 gives ϱ³e^{i(o±1)φ}/R³ and ϱ²e^{ioφ}/R². The numerators are homogeneous of degree 3 and 2 in the two horizontal variables and smooth for ϱ > 0, so they are C¹ with bounded second derivatives; more powers of q are smooth factors. For o = 0 the factors are (y₁ ± iy₂)/R and 1, smooth away from the origin. At the origin e₀+v ≥ 2 gives values O(R²), first derivatives O(R) and bounded second ones. f is bounded and C¹ on each closed cell away from the origin and the axis. There ∫(div f)·v = −∫f:∇v plus the boundary terms ∫(f·n)·v. The normal n is ±e_R on a sphere and ±e_θ on a cone. The radial part of f is continuous across the breaks in t (depth ≥ 1 in t) and its θ-part across those in x and across x = 0 (depth ≥ 1 in x), so the boundary terms of neighbouring cells cancel. Now leave out the ball R < r and the cone s < ε around the axis. On bounded sets f is bounded, and v too: v, ∇v and Δv are locally in L², so v is locally in H² and continuous (Sobolev). The areas of the cut surfaces tend to 0 with r and ε, and so do the boundary terms. And |div f| ≤ C/R near the origin, also at the axis, since the formulas for R·div f (`slots`, Computes) have no quotient by s or q. So div f is integrable there, and nothing is left on the axis or at the origin. At infinity Θ and f are O(R⁻²), Φ is O(R⁻¹), and each derivative gains 1/R. So Θ, ∇Φ, f are in L² and ΔΘ, ΔΦ, div f in L^{6/5}. For ηv with a cut-off function η(y/n) the formula is integration by parts. For n → ∞ all terms converge: ηv → v in L⁶, ∇(ηv) → ∇v and Δ(ηv) → Δv in L², because ‖v∇η‖₂ is at most a constant times the L⁶ norm of v on |y| > n, and ‖∇η·∇v‖₂ and ‖vΔη‖₂ are O(1/n). (By Hölder the L² norm of v over n < |y| < 2n is at most C·n times its L⁶ norm there, and the derivatives of η(y/n) of order 1 and 2 are at most C/n and C/n².) So the integral is at most T·a + (w₀P + F)·b.
- *Pressure.* ∫∇π·v = 0 (`Audit/data/read.md`, `potentials`).
- *The inequality behind H.* Let u be a complex function in L⁶ with ∇u in L² and azimuthal order o, that is, a rotation by α about the axis multiplies it by e^{ioα}. Then ∫|∇u|² ≥ (|o|+½)²∫|u|²/|y|². On almost every sphere u has a gradient in L² and is a sum of spherical harmonics of order o, so of degrees l ≥ |o|. Each gives l(l+1), so the angular part of ∇u gives at least |o|(|o|+1)∫|u|²/|y|². The radial part gives ¼∫|u|²/|y|², by Hardy's inequality on a ray. *Its proof:* for almost every unit vector e put g(R) = u(Re). Then g is absolutely continuous on each closed interval in R > 0, and N₁² = ∫|g′|²R²dR and ∫|g|⁶R²dR are finite. As ∫₁^∞|g′|dR ≤ N₁, g has a limit at infinity, and by the second integral it is 0. So |g(R)|² ≤ R⁻¹∫_R^∞|g′|²r²dr, and R|g(R)|² → 0 for R → ∞. For 0 < a < b integration by parts gives X² ≤ b|g(b)|² + 2N₁X with X² = ∫_a^b|g|²dR. Let b → ∞, then a → 0: ∫|g|²dR ≤ 4N₁². As |u|²/|y|² times R² is |g|², this is the claim. The sum is (|o|+½)². Summed over all orders, (|o|+½)² ≥ ¼ gives ∫|v|²/|y|² ≤ 4∫|∇v|².
 **For a field G with modes as in the Notation, |∫∫G·v| ≤ (4πI(H(G)))^{1/2}·b.** With G_± = G₁ ± iG₂ one has G·v = ½(G₊·conj v₊ + G₋·conj v₋) + G_z v_z. The mode h of G₊, G₋, G_z has the order o+1, o−1, o and the modulus s|C₊|, s|C₋|, |C_z|. If the left factor is infinite, nothing is claimed. Split v₊, v₋, v_z into orders: the part of order o is the mean over α of e^{−ioα} times the function rotated by α, so it is in L⁶ again and its gradient in L². Different orders are orthogonal, and Cauchy and Schwarz for each order, with the factors |y|/(|o|+½) and (|o|+½)/|y|, gives the claim: the v-side is at most ½|∇v₊|² + ½|∇v₋|² + |∇v_z|² = |∇v|² after integration. On the G-side keys with the same order have different frequencies in time and are orthogonal over a period. As G is real, |C₋(h)| = |C₊(−h)|, so h and −h together give twice the bracket of H; this is mult. The half x < 0 is the mirror image: it exchanges the order o of + with −o of −, and o of z with −o, and the weights agree. So it gives the factor 2 in 4π.
- *Rem_j and the κ-term.* So ∫∫Rem_j·v is at most Q·b, and the κ-term at most ½Σ|dβ_i|r_i·Γ·b.
- *Second part of the tangents.* W_i and ζ are free of divergence, continuously differentiable on ℝ³, and O(R⁻¹) and O(R⁻³) at infinity (`Audit/orbit/defect_program.md`, "The velocity as a field in space", conclusions 1, 3 and 4, with δ = 0 and δ = 2; the tests run in this stage, `adjoint/adjoint_stage.py:58, 60`). So −∫(W_i·∇)ζ·v = ∫ζ·(W_i·∇)v; the cut-off costs at most (C/n)·‖v‖₆·‖|W_i||ζ|‖_{6/5}, which tends to 0. With Cauchy and Schwarz in the sum over i, the q_i-sum is at most ρ*·V·b.
- *First part of the tangents.* |∫∫(∇W_i)ᵀζ·v| ≤ (∫∫|y|²|∇W_i|²|ζ|²)^{1/2}·(∫∫|v|²/|y|²)^{1/2}, and the last factor is ≤ 2b. The sum over i is at most ρ*·2G·b. Another way, for all i at once: H is a sum over keys, so H(G_i) for G_i = (∇W_i)ᵀζ is the part with h₁+h₂ = 0 plus the rest. In the rest all orders have |o| ≥ m−1, so each weight is ≤ 1/(m−½)², and as ½q(|C₊|²+|C₋|²)+|C_z|² is the squared length of a mode, the rest is at most R²|G_i|²/(m−½)² in the mean over the torus. Multiplied by ρ_i and added this gives S_j² + G²/(m−½)². So the sum over i is at most ρ*·g·b.
- *Together.* |∫∫Z·v| ≤ T·a + (w₀P + F + Q)·b + [ρ*(V+g) + ½Σ|dβ_i|r_i·Γ]·b. The first two terms are ≤ (T² + (w₀P+F+Q)²/w₀)^{1/2}·(a² + w₀b²)^{1/2}, and b ≤ √E_v/√w₀. This is Δ_j·√E_v. ∎ (for 3)

**In Lean.** `dual_norm_bounds.contract` (`Audit/adjoint/AdjointBoundsNormsProof.lean`; the statement is in `AdjointBoundsNorms.lean`). It assumes for every cell and column an exact E ≥ 0 with E ≲ S (λ_c ≤ 10⁻³⁸), and at most 10⁵ cells in all. It proves: every N is ≥ 0 or +∞, and if it is finite then the exact norm is ≤ N + 1.2·10⁻³⁵. It proves conclusion 2, Δ_j ≤ `delta`_j + 10⁻³¹ for finite `delta`_j, under the further assumptions w₀ = 39/50, 3 ≤ m ≤ 10⁶, at most 1000 directions, 0 < ρ_i ≤ 1, r_i ≥ 10⁻¹², r_i² ≤ 1000ρ_i and Σ|dβ_i r_i| ≤ 49. In Δ_j there, Q and S_j are the sums of the two norms of their pairs. `base_state` and `box` are the two terms by definition only. Python's `sum` and `math.hypot` stand in the definition with the errors of `Common/Assumptions.md`, L10.

Not in Lean: the test `cover`; that a cell without a plan has E = 0; the step from the two vectors of a pair to Q and S_j (Why, Pairs); and conclusion 3. No theorem supplies E ≲ S for VALUE, GRADIENT, REMAINDER, SHARP and SHARP_ROUNDING. For THETA, PHI, FLUX and GROWTH there are theorems (under `cell_bounds`), and for ROUNDING one for its last step, but they are not joined to this one. The assumptions on w₀, m, r_i, ρ_i, dβ_i and the number of cells come from tests and data checks of the program.

**Used by.** `adjoint/adjoint_stage.py:189`. From there: `delta` rounded upwards in decimals (:224 there) to `final.py:569, 636`; `N` (:226 there) to `checks/clauses.py:226-231`.

**Open.** Conclusion 3 has no Lean proof; its proof is by hand. The hypotheses of `dual_norm_bounds.contract` that no theorem supplies are named under In Lean.

## Other functions

| function | lines | what it is |
|---|---|---|
| `AdjointFormulas.slots.laplacian` | 64-70 | part of `slots`: the Laplacian of one scalar part |
| `_max_abs_keys` | 170-172 | part of `plan_slots`: largest \|h₁\| and \|h₂\| of a list of keys |
| `plan_cell.V`, `.leaf_degree`, `.degree_of`, `.sq` | 281-291 | parts of `plan_cell`: symbol of a slot, its degree, degree of a formula, square |
| `cell_bounds.at`, `.keys_of`, `.integers`, `.columns` | 358-380 | parts of `cell_bounds`: views, keys of a side, lists of integers, places of keys in K₊ |
| `cell_bounds.analysis` | 398-402 | part of `cell_bounds`, its property is stated there |
| `cell_bounds.hardy` | 404-415 | part of `cell_bounds`, its property is stated there |
| `cell_bounds.chunks` | 417-419 | part of `cell_bounds`: cuts the nodes into pieces of at least 16 |
| `cell_bounds.analysis_diagonal` | 439-442 | part of `cell_bounds`, its property is stated there |
| `cell_bounds.add` | 539-541 | part of `cell_bounds`, its property is stated there |
| `_longer` | 578-579 | glue: 3 more nodes in each variable, for the second calculation only |
| `evaluate.on_rule`, `.on_longer_rule` | 635-636, 643-644 | parts of `evaluate`: `cell_bounds` for one cell |
| `run` | 657-659 | glue: `prepare`, then `evaluate`; called at `adjoint/adjoint_stage.py:112` |
| `_program`, `with_memory_retry` | 151-167, 564-575 | glue; they supply a property and have a section above |
