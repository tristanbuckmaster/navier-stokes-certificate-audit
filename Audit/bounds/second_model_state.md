# bounds/second_model_state.py

The second model Wˢ is a velocity field given by splines. This file reads its coefficients and sorts them by *harmonics* (j, n). The file of the data holds only one half of the coefficients; the other half follows from the mirror symmetry z → −z. This file makes the missing ones, as far as x ≥ 0 needs them. The only operations on numbers are changes of sign and conjugation, so nothing is rounded. The results go only to `bounds/cell_polynomials.py` and, through it, to `bounds/traced_modes.py`.

**Notation.** t, x, q, Φ and *scalar* are as on the page `bounds/traced_modes.md`: a scalar is f = t^e₀(1−t)^e₁·x^kx·q^kq·Σ c_IJ B_I(t)C_J(x), and it stands in the field with the factor exp(iwΦ), w its *weight*. A stored *key* is a pair (j₁,j₂). Its scalars belong to the harmonic (j, n) = (j₁+j₂, j₂−j₁), whose weight is w = j₁−j₂ = −n. The field is real, so each harmonic other than (0,0) stands for itself and for its conjugate (−j, −n). A key is *self-paired* if j₁ = j₂ or j₁+j₂ = 0. "Line 28" is a line of this file; `:28` belongs to the file named last. "Stops" means that a test ends the call without a result; nothing in `bounds/` catches this.

**The mirror rule.** Let s = ±1 be the sign of the field (+1 for u_r, −1 for u_θ, ψ, ω and the swirl) times (−1)^kx. (These signs, line 21, are the same as at `data/read.py:63`.) The reflection x → −x turns C_J into σ_J·C_(J′), with a sign σ_J and a number J′ (the mirror place). Symmetry of the field says: the key (j₂,j₁) has at the place (I,J′) the coefficient s·σ_J·conj(c_IJ). For j₁+j₂ = 0 the key is its own partner and there is no conjugate: c_(I,J′) = s·σ_J·c_IJ.

## `Scalar.coefficient_block` (lines 35-36)

Exact. For a range of consecutive rows and a range of consecutive columns it returns the block of coefficients as a matrix on the card, with error bound 0. The entries are the stored doubles; places without an entry are 0. The caller uses that the matrix *is* the block, in the order of the two ranges. *Assumptions.* (1) Rows and columns are given as ranges (slices). For two lists of numbers SciPy would return single entries, not a block. *Caller* `bounds/cell_polynomials.py:179-181` with `bounds/traced_modes.py:342-345` and `:360-362`, which makes two slices, from the first to the last spline that is not 0 on the tile. (2) The ranges lie inside the matrix. A slice that goes past the end does **not** stop here: it is cut off without a word. *Test* in the function that uses the block: `band_apply` asks that its table does not go past the block (`arith/balls.py:772`). The numbers are finite: *test* line 115, and once more `arith/balls.py:278-283`. Open: nothing.

## `Scalar.block_nonzero` (lines 38-39)

Exact. It says whether the matrix has a stored entry in the block. The block is given by two ranges, by the same caller as above (`bounds/traced_modes.py:360-362`). The matrix has no stored zeros (line 85), so the answer is "no" exactly if all coefficients of the block are 0. The caller uses this direction: with "no" the scalar is left out on the tile, and it is 0 there. *Used by* `bounds/traced_modes.py:367`. Open: nothing.

## `_direction` (lines 51-57)

Exact. For a space of splines in one variable it returns the space, a degree and the number of functions. There are two kinds.
- *Splines* with breaks, parameter p and nl end conditions at each break: the space itself, the degree p+nl−2, and the number (cells)·(p−1)+nl. The page of `bounds/traced_modes.py` uses that the degree of each function is at most this number (`orbit/bases.py:160` tests it) and that the space begins at t = 0 or x = −1 and ends at 1. *Test: `data/read.py:124-128`, called at line 55: 1 ≤ nl ≤ 3, p ≥ nl+1, breaks strictly increasing with these ends, scales finite and > 0.*
- *Constant*: the two knots (0,1) for t or (−1,1) for x, degree 0, one function. *Test, line 56: the space is meant for this variable.*

There is no third kind (`data/read.py:107-117`). *Used by* line 107, for t and for x. Open: nothing.

## `_vanishing_rows` (lines 60-65)

Exact. It returns the number v of rows 0, 1, … without a stored entry, counted up to the first row that has one, and at most nl; for a constant space v = 0. So **the rows 0, …, v−1 of the coefficients are 0, and v ≤ nl**. Row i < nl belongs to the function whose derivative of order i at t = 0 is not 0 while the others below nl are. The caller of the result (`bounds/traced_modes.py:164-166`) uses that on the first radial cell the scalar has a factor t^v beside t^e₀. This follows: every function with number ≥ v has the factor t^v there (values and derivatives at the ends are tested in fractions, `orbit/bases.py:149-153`). *Assumption:* the matrix has at least nl rows, *caller* line 86: it has (cells)·(p−1)+nl. A stored zero would make v smaller, which does no harm. *Used by* line 86. Open: nothing.

## `read_second_model` (lines 68-137)

**Assumes.**
- `field_index` and `field_entries` give what the files hold: the list of scalars with key, name, exponents, spaces, and for each one its piece of three lists (row, column, value). *Contracts of the called functions, page `data/read.md` (`data/read.py:179-205`, `:213-224`).* m is a whole number ≥ 3, *test* `data/read.py:183`.
- The file holds one key of each pair, j₁ ≥ j₂. *Data check: `data/read.py:483`, reached from `data/format.py:113` for all fields, the second model included (`data/format.py:39`, `:196-202`); again `data/read.py:379`. Page `data/read.md`, `full_domain` and `_half_families`, conclusion 1 of each.* The function itself only asks that a key with j₁ < j₂ has its partner, and skips it (lines 99-101). In a certified run this does not happen.
- For a self-paired key the coefficients at the places J′ = J obey the mirror rule, and the key (0,0) is real. *Data check: `data/read.py:515-522` (exact comparison, reached as above) and `:405-415` (reached from `adjoint/second_model_stage.py:17`); page `data/read.md`, `full_domain`, conclusion 4, and `_half_families`, conclusion 4.* **The function does not test it.** It replaces such coefficients by their symmetric part (lines 121-130) and notes the largest change. The two notes go into the output `guards`, beside the smallest values of e₀+v, and into the store (`bounds/cell_polynomials.py:272`, `:407`). No line was found that reads them. By the data check both are 0 and nothing is replaced.
- x = 0 is a break of every spline space in x, and the breaks and scales are symmetric. *Data check: `data/read.py:166-172` (page `data/read.md`, `_x_half`), for the second model reached from `adjoint/second_model_stage.py:17` and `defect/reader_check.py:86` (`:104-106`). The last stage needs both stages (`driver/stages.py:77-80`). The symmetry is also tested in the call itself (`data/read.py:452`, from line 119).* The break at x = 0 is needed for conclusion 3. The later line `bounds/cell_polynomials.py:259` does not test it, since the line before it puts 0 into the list.
- A scalar that is constant in x is the term ψ = x·h(t). *Data check: `data/read.py:390-392`, reached from `adjoint/second_model_stage.py:17`.* For another one the mirror rule could make the coefficient 0 (line 129).
- The function `flip_map` gives J′ and σ_J: C_J(−x) = σ_J·C_(J′)(x). *Contract of the called function, page `data/read.md` (`data/read.py:444-461`). The symmetry of the basis functions is tested in fractions at `orbit/bases.py:154-162`.*

**Concludes.** Five outputs: the state, L₀, r_c, the breaks in t, the breaks in x. Nothing else is changed. If the call returns:
1. *Harmonics.* The table `modes` of the state has these entries and no others. For a stored key (j₁,j₂) with coefficients c, for each of its scalars except the pressure:
   - j₁+j₂ > 0, j₁ > j₂: the harmonic (j₁+j₂, j₂−j₁) with c and the weight j₁−j₂; and the harmonic (j₁+j₂, j₁−j₂) with the coefficients s·σ_J·conj(c_IJ) at (I,J′) and the weight j₂−j₁.
   - j₁ = j₂ > 0: the harmonic (2j₁, 0), weight 0, with c at the places J ≥ J′ and 0 elsewhere.
   - (0,0): the harmonic (0,0), weight 0, in the same way.
   - j₁ = −j₂ > 0: the harmonic (0, 2j₁) with conj(c) at the places J ≥ J′, 0 elsewhere, and the weight −2j₁. This is the conjugate of the harmonic of the key.
2. The weight is −n for every scalar.
3. **For x ≥ 0 each scalar has the value that it has in the field Wˢ. For x < 0 this is false for self-paired keys**, where half of the coefficients is left out.
4. Each matrix has the size (functions in t) × (functions in x) of its spaces, finite entries, no entry twice, no stored zero.
5. Degrees and spaces are those of `_direction`, the number of vanishing rows is that of `_vanishing_rows`. With v this number, e₀+v ≥ 2 for ψ, swirl, u_r, u_θ, and ≥ 1 for ω; for the term x·h(t) of ψ only e₀ ≥ 1 is asked. *Test: lines 87-89.*
6. For j = 0 only ψ, ω, swirl occur, for j ≠ 0 only u_r, u_θ. *Test: line 106.*
7. The two lists of breaks are sorted, without repetition, and contain all breaks of all spaces that occur in 1. The breaks in t go from 0 to 1, those in x from −1 to 1.
8. L₀, r_c, β_c are the stored doubles, m the stored whole number, also kept as an exact fraction. That they are finite and positive is not concluded here (*data check* `data/format.py:96` for finite, `defect/ranges.py:74-76` with `:298-303` for the ranges).

Not in the output: the harmonics (−j, −n). The callers add them (`models/stage.py:207-210`; for the sums see `bounds/second_model_suprema.py`).

**Computes.** For each scalar the piece of the three lists is taken out, and tested: it lies in the file (line 110), no place occurs twice (113), all places are inside (114), all values are finite (115). Then 1 is carried out, with a product with ±1 and a conjugate. Both are exact; only the sign of a zero can change.

**Why.** *Conclusion 3.* For j₁ > j₂ > −j₁ the first harmonic has the stored coefficients, the second is the mirror rule. The page `data/read.md` defines the field by the same rule, with the same signs (`_half_families`, conclusion 3). For a self-paired key: if x = 0 is a break with M cells to its left, then J ≥ J′ holds exactly for the functions that belong to a break ≥ 0 or to a cell to the right of 0. All other functions are 0 for x ≥ 0, so leaving them out changes nothing there. *Conclusion 2:* −n = j₁−j₂. If j = 0 and n < 0, the harmonic is replaced by its conjugate, which changes the sign of n and of the weight and conjugates c (line 83). ∎

**Used by.** `bounds/cell_polynomials.py:398`, the only call, with the field "surrogate". Conclusion 3 is enough: the cells there begin at x = 0 (`bounds/cell_polynomials.py:257-263`, `:276-283`, and `:244` for the list of active cells). Conclusions 2, 4, 5, 6 are used at `bounds/traced_modes.py:164-166`, `:367`, `:420`, `:455-479`. A second program compares the harmonics, not the coefficients: `models/stage.py:211-221`. The coefficients of the field are read a second time by other lines for other uses (`data/read.py:343-441`, compared at `defect/reader_check.py:81-99`); the matrices made here are not compared with them.

**Open.** Nothing.

## `radial_breaks` (lines 140-149)

Exact. It returns the sorted breaks in t of all scalars of the field except the pressure, without repetition; a constant space counts with 0 and 1. The caller (`bounds/cell_polynomials.py:418`) uses the number of cells to test that the fixed list of row ranges covers all of them. For this the list may have more breaks than that of `read_second_model`, not fewer: the rows are cut at the true number (`bounds/cell_polynomials.py:262`). It has all of them, since it also takes the keys that `read_second_model` skips, and those do not occur in a certified run. *Assumption:* the index is that of the same field, *caller* `bounds/cell_polynomials.py:418`, same folder and same name as at `:398`. Open: nothing.

## Other functions

| function | lines | class | remark |
|---|---|---|---|
| `Scalar.__init__` | 30-33 | glue | keeps exponents, degrees, weight, spaces, matrix, vanishing rows of one scalar |
| `SecondModelState.__init__` | 45-48 | glue | keeps m, β_c, the harmonics, `guards`; m and 1 also as exact fractions; an empty store for `bounds/cell_polynomials.py:129-146` |
| `read_second_model.insert` | 79-93 | part of `read_second_model` | puts one scalar under its harmonic, with the change to the conjugate for j = 0, n < 0, and makes the test at the origin |
