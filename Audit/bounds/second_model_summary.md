# bounds/second_model_summary.py

The second model Wˢ is a velocity field in ℝ³. The file `bounds/second_model_suprema.py` gives, on each cell of a grid, upper bounds for its vorticity and for the norm of S = symmetric part of ∇Wˢ, each with a known factor taken out.
This file puts the factor back, takes the largest value over all cells, and writes it as a fraction that is not below the exact number. So it gives one upper bound for |curl Wˢ| and one for |S|.
The bound for |S| goes into the final inequalities (`final.py:112`, `:588`). No line was found that reads the bound for |curl Wˢ|.

**Notation.** u = 2⁻⁵³, η = 2⁻¹⁰⁷⁴ (the smallest positive double). RN is rounding to nearest. r is the distance to the origin, t = r/(r+L₀) ∈ [0,1), θ the polar angle, x = cos θ. |S|_op is the operator norm, the largest modulus of an eigenvalue. c₊ = RN(1+10⁻¹²) = 1+9008u.

## `second_model_suprema` (lines 28-51)

**Assumes.**
- The grid points 0 = t₀ < t₁ < … < t_n = 1 and 0 = x₀ < x₁ < … < x_k = 1 are doubles. *Test :34-38; NaN and infinity fail. The rounded difference of two doubles is > 0 exactly if the true one is.*
- Entry (i,j) of `strain_scaled` and `curl_scaled` belongs to the cell [t_i,t_(i+1)]×[x_j,x_(j+1)]. *Caller:* `bounds/stage.py:119-121`, from `merge_rows` (`:100`).
- Let B be such an entry, let B be finite and entry (i,j) of `finite` be true. Then for all points of the cell with 0 < t < 1, and for all angles about the axis: |S|_op ≤ (1−t)²·B/L₀ in the first array, |curl Wˢ| ≤ (1−t)²·B/L₀ in the second. *Caller:* `bounds/stage.py:72, 100, 101`; it is conclusion (I) of `_sub_cell_suprema` for `strain_opnorm` and `omega_sup` (page `bounds/second_model_suprema.md`), after the tests of `check_suprema`.
- `finite` is true for every cell. *Test :39.* It does not cover `strain_scaled`; for that array test :48 does.
- L₀ is the number with which the bounds were made. *Caller:* `bounds/stage.py:55, 80, 108` hands on the L₀ of the first unit. All units read the same data file, *test* `final.py:323`; and the stored number is compared with the data at `checks/side_conditions.py:287`.
- 10 ≤ L₀ ≤ 100. *Data check* `defect/ranges.py:74-76`, *for this field by* `:298-303`. It runs later, so this is true in a run that ended with PASS.
- Python prints a double with 17 digits correctly rounded, and reads the text back as an exact fraction. *Specification: Python.*

**Concludes.** One output, three entries, or no result.
1. `sup_S`: the text p/q of a fraction with p/q ≥ |S|_op at every point of ℝ³ with 0 < t < 1 and z ≥ 0.
2. `sup_curl`: the same for |curl Wˢ|.
3. `sup_S_norm`: the fixed word "operator". It says which norm 1 is about, and this is right for `strain_opnorm`. *Test* `final.py:261`.

The result needs no assumption against underflow: 1 and 2 hold also if the bounds are tiny or 0. For the origin 1 follows by continuity of ∇Wˢ (`orbit/defect_program.md`, "The velocity as a field in space", conclusion 1). For z < 0 it follows from the mirror symmetry of Wˢ: the program evaluates only x ≥ 0 and takes the other half as the mirror image. This is built into the two readers of the data (`bounds/second_model_state.py:118-134`, `data/read.py:403-423`), and both pages conclude it: `bounds/second_model_state.md` ("The mirror rule" and conclusion 3) and `data/read.md` (the rule "Mirror image": the whole field on x < 0 is the mirror image of the field on x ≥ 0). In space this mirror image is a half turn H about a horizontal axis: Wˢ(Hy) = H Wˢ(y) (conclusion 5 of the same section). A rotation changes neither |S|_op nor |curl Wˢ|. If a test fails, no summary is written for the stage (`driver/worker.py:401-409`), and `final.py:806` finds none and stops.

**Computes.** The exact object is the maximum over all cells of E_ij = (1−t_i)²·B_ij/L₀.
- f_i = RN(RN(s²)/L₀) with s = RN(1−t_i), and v_ij = RN(B_ij·f_i).
- Test :48: all v_ij are finite and ≥ 0. NaN and infinity in B fail here.
- V = the largest v_ij. This is a maximum of stored numbers, without error.
- W = the next double above RN(V·c₊), and p/q = the decimal number with 17 digits nearest to W (`_round_up_17`). If RN(V·c₊) or the next double is +∞, the text is "inf", `Fraction` refuses it, and there is no result.

**Why.** On the cell 1−t ≤ 1−t_i, so |S|_op ≤ E_ij, and the cells cover all t in (0,1) and all x in [0,1]. It remains to show p/q ≥ E_ij.
- *Steps before V.* t_i < 1, so 1−t_i ≥ 2⁻⁵³, and s², f_i are far above 2⁻¹⁰²². Four roundings give f_i ≥ (1−u)⁴(1−t_i)²/L₀. The product v_ij loses at most a factor 1−u, or at most η/2. So E_ij ≤ (1+6u)(V+η/2). (B_ij ≥ 0 by the third assumption.)
- *Steps after V.* RN(V·c₊) loses at most a factor 1−u or at most η/2, and the next double is at least η higher. So W ≥ (1+9006u)V+η/2, and W ≥ η. 17 digits change W by at most 5·10⁻¹⁷·W < (u/2)W.
- *V ≥ η:* p/q ≥ (1−u/2)((1+9006u)V+η/2) ≥ (1+6u)(V+η/2), because 8999uV ≥ 8999uη is more than the 6.5u·η/2 that is missing. *V = 0:* p/q ≥ (1−u/2)η ≥ (1+6u)η/2. ∎

NumPy squares s with one rounding (`Audit/Common/Assumptions.md`, section 8, L7: source of NumPy 2.5.5). The factor c₊ would also pay an error of 5000u there.

*Example that satisfies all assumptions:* one cell, t from 0 to 1, x from 0 to 1, B = 1, L₀ = 10. Then p/q is slightly above 0.1.

**Lean.** `bounds.second_model_summary.second_model_suprema.contract`: for 10 ≤ L₀ ≤ 100 and a call that returned, the third output is the word "operator", and a number that at a point (t,x) of [0,1]² is at most (1−t)²·B/L₀ for every cell that holds the point is at most the returned fraction (`sup_S` with B from `strain_scaled`, `sup_curl` with B from `curl_scaled`). That |S|_op and |curl Wˢ| are such numbers for 0 < t < 1 and z ≥ 0 is the third assumption and is not in Lean; the origin, z < 0 and the meaning of the word "operator" are not in Lean either.

**Used by.** `merge` in `bounds/stage.py:119`. `sup_S` is read at `final.py:112` and used at `:584`, `:588` and, for the printed details only, `:666`.

**Open.** Nothing.

## Other functions

| function | lines | what it is |
|---|---|---|
| `_round_up_17` | 21-25 | part of `second_model_suprema`: the steps from V to p/q |
