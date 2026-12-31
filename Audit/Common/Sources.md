# Sources of the library facts

This page says where the facts stand that the audit takes from libraries, compilers, the card and the literature. The exact statements, and the pages that use them, are in `Assumptions.md`. The rows L1 to L20, N1 to N33 and P1 to P5 of its section 8 have the same names here, and "S3", "S5-sum" and so on are rows of its sections 1, 3, 4, 5 and 6.

**Versions of the certified run.** PyTorch 2.9.1+cu130, CUDA 13.0.1, NumPy 2.5.5 (installed by pip, with OpenBLAS 0.3.34.237.2), SciPy 1.18.1, python-flint 0.9.0 with FLINT 3.6.0, Triton 3.5.1, Python 3.13.5, GNU C library 2.39 (Ubuntu 24.04), cards NVIDIA H200. The driver of the run is not known; the trials on a card H200 named below ran with driver 620.70.10, the trial on a card T4 ([P4](#p4)) with 580.82.07. The records of the original run of the program name no versions, so for that run only the documents speak, not the sources and not the trials.

**Date of reading.** Every address was opened on 29 December 2026. What the text says there is told in our own words. Where a page of another version was read, the version is named. Two readers looked for the places, two others opened them again and decided. A script then asked for every address once more and tested that the page answers and that the named section or the line numbers exist; it does not judge the content.

**What the words mean.**

- **Document**: official documentation of the maker, a standard, a manual, a paper or a book says the fact, or says enough for a short argument that is written here.
- **Source**: no document says it, but the public source text of exactly the version of the certified run shows it. That speaks about this version, not about others.
- **Not needed**: the proofs do without it; the reason is given.
- **Fact of the certified run**: a record or a trial of the certified run shows it. For another run it has to be looked at again.
- **Assumed**: none of these. Only one fact is of this kind: row [P4](#p4), the way of cuBLAS inside a matrix product. Trials support it. The errors of the functions that NumPy takes from Intel's SVML are a fact of the certified run, by two trials; no document and no source gives a bound for them, see [L7](#l7).

**NVIDIA's table of errors is measured, not guaranteed.** The bounds for `hypot`, `exp`, `sin` and the other functions of the card are the largest errors that NVIDIA found in tests. The guide says itself that they are no guaranteed limits. The same holds for the table of the GNU C library. The audit takes them as they stand.

The records of these trials (on the card H200; on the card T4, see [P4](#p4); on the products of the certified run; on compiler and machine) are not part of this repository.

## Rows L1 to L20

### L1

Complex and real functions of PyTorch on the card.

- **Source**, the formulas. PyTorch 2.9.1. Modulus by `hypot`: [`AbsKernel.cu`, 21-31](https://github.com/pytorch/pytorch/blob/v2.9.1/aten/src/ATen/native/cuda/AbsKernel.cu#L21-L31). Product and quotient, the quotient with scaling: [`c10/util/complex.h`](https://github.com/pytorch/pytorch/blob/v2.9.1/c10/util/complex.h), which takes in the file `torch/headeronly/util/complex.h`; there lines 229-282. An array divided by one number is multiplied with its inverse: [`BinaryDivTrueKernel.cu`, 35-54](https://github.com/pytorch/pytorch/blob/v2.9.1/aten/src/ATen/native/cuda/BinaryDivTrueKernel.cu#L35-L54). A number divided by an array: [`_tensor.py`, 1078-1081](https://github.com/pytorch/pytorch/blob/v2.9.1/torch/_tensor.py#L1078-L1081). Inverse and root: [`UnaryFractionKernels.cu`, 74-108](https://github.com/pytorch/pytorch/blob/v2.9.1/aten/src/ATen/native/cuda/UnaryFractionKernels.cu#L74-L108). No document of PyTorch gives these formulas.
- **Document**, the errors of the real functions in them: see [S3](#s3), "Errors".
- **Document**, `hypot` with 0 and ∞. [CUDA Math API 13.0.1, double precision, `hypot`](https://docs.nvidia.com/cuda/archive/13.0.1/cuda-math-api/cuda_math_api/group__CUDA__MATH__DOUBLE.html): no needless overflow or underflow on the way; if a part is infinite, the result is +∞.
- **Document**, the values at 0 that a real argument needs. The same page of the CUDA Math API 13.0.1: `cos(±0)` and `cosh(±0)` return 1, `exp(±0)` returns 1, `sin(±0)` and `sinh(±0)` return ±0.
- **Fact of the certified run**, the modulus of the 12 smallest complex numbers. A trial on a card H200 with the libraries of the certified run took all twelve: each modulus is above 0, the smallest is 2⁻¹⁰⁷⁴.

### L2

`einsum` with three factors multiplies the values with one matrix first.

- **Document.** [PyTorch 2.9, `torch.einsum`](https://docs.pytorch.org/docs/2.9/generated/torch.einsum.html): without the package `opt_einsum` the factors are taken from left to right; this is the good order. With the package the strategy is "auto".
- **Document**, the case with the package. [opt_einsum, "The Optimal Path"](https://dgasmith.github.io/opt_einsum/paths/optimal_path/) (present page, it shows no version): for up to four factors "auto" searches all orders and keeps the one with the smallest estimated count of operations. *Argument:* the bad order costs mrns + 2Tms((n−1)(r−1)−1) operations more (the letters as in `Assumptions.md`). That is above 0 for n, r ≥ 2, and here n, r ≥ 11. *Limit:* how the package counts is in its source, not on this page.
- **Fact of the certified run.** The package `opt_einsum` is not installed in the Python of the certified run (record of 29 December 2026). So the first case is ours.

### L3

python-flint: midpoints, ends of a ball, and the way to a double.

- **Document.** [python-flint 0.9.0, class `arb`](https://python-flint.readthedocs.io/en/stable/arb.html): `mid` gives the midpoint as an exact number; `upper` and `lower` give exact numbers, rounded up and down at the working precision; `man_exp` takes a finite exact number apart into whole numbers.
- **Document.** FLINT 3.6.0, `arf.h`. ["Nearest" means nearest, ties to even](https://github.com/flintlib/flint/blob/v3.6.0/doc/source/arf.rst#L85-L89). [`arf_get_d`](https://github.com/flintlib/flint/blob/v3.6.0/doc/source/arf.rst#L250-L254) rounds in the direction asked for, also where a double overflows or underflows.
- **Source**, that `float` of an Arb number asks for "nearest". python-flint 0.9.0, [`arb.pyx`, 497-498](https://github.com/flintlib/python-flint/blob/0.9.0/src/flint/types/arb.pyx#L497-L498); FLINT 3.6.0, [`get.c`, 48-110](https://github.com/flintlib/flint/blob/v3.6.0/src/arf/get.c#L48-L110). The document of the class has no entry for `float`. Whole numbers go through Python's `float`, fractions through Python's division: [`fmpz.pyx`, 127-128](https://github.com/flintlib/python-flint/blob/0.9.0/src/flint/types/fmpz.pyx#L127-L128), [`fmpq.pyx`, 203-206](https://github.com/flintlib/python-flint/blob/0.9.0/src/flint/types/fmpq.pyx#L203-L206); then [L10](#l10).

### L4

The Arb balls are narrow.

- *What FLINT promises.* [FLINT 3.6.0, "Using ball arithmetic", 460-496](https://github.com/flintlib/flint/blob/v3.6.0/doc/source/using.rst#L460-L496): only that the value is inside. A function that FLINT builds in need not give a tight ball. Of simple operations and many elementary functions it says that the error is in most cases a few units in the last place ([463-474](https://github.com/flintlib/flint/blob/v3.6.0/doc/source/using.rst#L463-L474)); that is a description, not a promise.
- **Fact of the certified run**, the Gauss rules with 2 to 200 nodes. A trial with the libraries of the certified run formed all of them with 300 bits: each of the 40,198 radii is below 2⁻²⁰⁰ of its number, where 2⁻⁶⁰ is needed. The [document of the Gauss function](https://github.com/flintlib/flint/blob/v3.6.0/doc/source/arb_hypgeom.rst#L633-L653) names no radius. The source with a count by two readers agrees: [`legendre_p_ui_root.c`, 125-231](https://github.com/flintlib/flint/blob/v3.6.0/src/arb_hypgeom/legendre_p_ui_root.c#L125-L231); a new ball replaces the old one only if it is narrower. The method: [F. Johansson and M. Mezzarobba](https://arxiv.org/abs/1802.03948).
- **Source** with a count, for roots of unity, for numbers made from the nodes, and for the tables of the basis functions. FLINT 3.6.0: [`sin_cos_pi.c`, 14-122](https://github.com/flintlib/flint/blob/v3.6.0/src/arb/sin_cos_pi.c#L14-L122), [`const_pi.c`, 47-62](https://github.com/flintlib/flint/blob/v3.6.0/src/arb/const_pi.c#L47-L62), [`sin_cos.c`, 401-517](https://github.com/flintlib/flint/blob/v3.6.0/src/arb/sin_cos.c#L401-L517), [`evaluate.c`, 14-32](https://github.com/flintlib/flint/blob/v3.6.0/src/arb_poly/evaluate.c#L14-L32) (Horner's rule). The same count covers the matrix of `bounds/cell_polynomials.py:196-206`: [`arb_cos_pi`](https://github.com/flintlib/flint/blob/v3.6.0/src/arb/sin_cos_pi.c#L69-L122) of a rational number below 100 at 300 bits has a radius of at most 2⁻²⁹⁰, so each entry has one of at most 2⁻²⁸⁹. No trial was made for these. A cheap one: form the roots of unity and the tables of the run once more and print the largest radius relative to the number or to the table.

### L5

Quotients, powers and Euclidean lengths of PyTorch on the card.

- **Document**, the formulas. PyTorch 2.9: [`torch.div`](https://docs.pytorch.org/docs/2.9/generated/torch.div.html), entry by entry a/b; [`torch.pow`](https://docs.pytorch.org/docs/2.9/generated/torch.pow.html), entry by entry the power; [`torch.linalg.vector_norm`](https://docs.pytorch.org/docs/2.9/generated/torch.linalg.vector_norm.html), for order 2 the root of the sum of the squares, for order ∞ the largest modulus.
- **Source**, how often the result is rounded. PyTorch 2.9.1. By a number: inverse, then product, [`BinaryDivTrueKernel.cu`, 35-54](https://github.com/pytorch/pytorch/blob/v2.9.1/aten/src/ATen/native/cuda/BinaryDivTrueKernel.cu#L35-L54). Powers: [`PowKernel.cu`, 151-178](https://github.com/pytorch/pytorch/blob/v2.9.1/aten/src/ATen/native/cuda/PowKernel.cu#L151-L178). Lengths: squares, sum, root, [`ReduceNormKernel.cu`, 22-25](https://github.com/pytorch/pytorch/blob/v2.9.1/aten/src/ATen/native/cuda/ReduceNormKernel.cu#L22-L25), [`SharedReduceOps.h`, 226-238](https://github.com/pytorch/pytorch/blob/v2.9.1/aten/src/ATen/native/SharedReduceOps.h#L226-L238); a line with one entry takes the modulus, [`LinearAlgebra.cpp`, 2813-2877](https://github.com/pytorch/pytorch/blob/v2.9.1/aten/src/ATen/native/LinearAlgebra.cpp#L2813-L2877). No document says how often it rounds.

### L6

Maxima and minima hand on "not a number".

- **Document**, for two of the functions. PyTorch 2.9: [`torch.maximum`](https://docs.pytorch.org/docs/2.9/generated/torch.maximum.html), if one of the two entries is "not a number", so is the result; [`torch.aminmax`](https://docs.pytorch.org/docs/2.9/generated/torch.aminmax.html), the same for a whole array or line.
- **Source**, for `max`, `amax`, `min`, `amin`, `clamp`, whose pages do not mention it. PyTorch 2.9.1. Card: [`ReduceMaxValuesKernel.cu`, 20-57](https://github.com/pytorch/pytorch/blob/v2.9.1/aten/src/ATen/native/cuda/ReduceMaxValuesKernel.cu#L20-L57), [`ReduceMinValuesKernel.cu`, 21-54](https://github.com/pytorch/pytorch/blob/v2.9.1/aten/src/ATen/native/cuda/ReduceMinValuesKernel.cu#L21-L54), [`SharedReduceOps.h`, 420-446](https://github.com/pytorch/pytorch/blob/v2.9.1/aten/src/ATen/native/SharedReduceOps.h#L420-L446), [`TensorCompare.cu`, 61-93](https://github.com/pytorch/pytorch/blob/v2.9.1/aten/src/ATen/native/cuda/TensorCompare.cu#L61-L93). Processor: [`ReduceAllOpsKernel.cpp`, 65-113](https://github.com/pytorch/pytorch/blob/v2.9.1/aten/src/ATen/native/cpu/ReduceAllOpsKernel.cpp#L65-L113), [`TensorCompareKernel.cpp`, 101-165](https://github.com/pytorch/pytorch/blob/v2.9.1/aten/src/ATen/native/cpu/TensorCompareKernel.cpp#L101-L165).
- **Source**, an array without entries stops with an error: [`ReduceAllOps.cpp`, 25-53](https://github.com/pytorch/pytorch/blob/v2.9.1/aten/src/ATen/native/ReduceAllOps.cpp#L25-L53).

### L7

Powers, `hypot`, modulus, product, sine and cosine of NumPy.

- **Source.** NumPy 2.5.5. *Square:* one product of each entry with itself, [`number.c`, 342-395](https://github.com/numpy/numpy/blob/v2.5.5/numpy/_core/src/multiarray/number.c#L342-L395), [`loops_unary_fp.dispatch.c.src`, 26-34](https://github.com/numpy/numpy/blob/v2.5.5/numpy/_core/src/umath/loops_unary_fp.dispatch.c.src#L26-L34) (with vectors the loops further down in this file). *`hypot`* is the function of the C library: [`loops.c.src`, 138-150](https://github.com/numpy/numpy/blob/v2.5.5/numpy/_core/src/umath/loops.c.src#L138-L150), [`npy_math_internal.h.src`, 223-226](https://github.com/numpy/numpy/blob/v2.5.5/numpy/_core/src/npymath/npy_math_internal.h.src#L223-L226). *Modulus of complex arrays:* scaling by the larger part, then the root of the sum of squares, [`loops_unary_complex.dispatch.c.src`, 24-63](https://github.com/numpy/numpy/blob/v2.5.5/numpy/_core/src/umath/loops_unary_complex.dispatch.c.src#L24-L63). *Complex product:* four real products, [`loops_arithm_fp.dispatch.c.src`, 276-285](https://github.com/numpy/numpy/blob/v2.5.5/numpy/_core/src/umath/loops_arithm_fp.dispatch.c.src#L276-L285). *Sine and cosine* of doubles go to the C library: [`loops_trigonometric.dispatch.cpp`, 215-231](https://github.com/numpy/numpy/blob/v2.5.5/numpy/_core/src/umath/loops_trigonometric.dispatch.cpp#L215-L231). *Complex by real:* the divisor counts as g + 0i; Smith's method, which then forms the reciprocal of g and one product in each part, [`loops.c.src`, `@TYPE@_divide`](https://github.com/numpy/numpy/blob/v2.5.5/numpy/_core/src/umath/loops.c.src). The vector file for complex numbers has sum, difference, product, conjugate and square only, [`loops_arithm_fp.dispatch.c.src`](https://github.com/numpy/numpy/blob/v2.5.5/numpy/_core/src/umath/loops_arithm_fp.dispatch.c.src).
- **Source**, the sine of a small number. GNU C library 2.39, [`s_sin.c`, `__sin`](https://github.com/bminor/glibc/blob/glibc-2.39/sysdeps/ieee754/dbl-64/s_sin.c): for abs(y) < 2⁻²⁶ the result is y. For larger y in [0, 3] the sine is in the normal range and not below 0, and a relative error of 3u does not change its sign.
- **Document**, the errors of the C library. [Manual of the GNU C library 2.39, "Errors in Math Functions"](https://sourceware.org/glibc/manual/2.39/html_node/Errors-in-Math-Functions.html), doubles on x86_64: `hypot`, `pow`, `acos`, `asin`, `atan`, `sin`, `cos`, `log`, `exp` 1 ulp; `cosh`, `log2` 2 ulp. These are the largest errors known from tests.
- **Document**, `hypot` with 0, ∞ and "not a number": [C11, draft N1570, F.10.4.3](https://port70.net/~nsz/c/c11/n1570.html#F.10.4.3).
- **Source**, other powers and functions on processors with AVX512, as in the certified run. NumPy takes them from Intel's SVML: [`loops_umath_fp.dispatch.c.src`, 145-207](https://github.com/numpy/numpy/blob/v2.5.5/numpy/_core/src/umath/loops_umath_fp.dispatch.c.src#L145-L207). No document was found that gives a bound for them, and the source files of the five functions name none (those of sine, cosine and tangent say below 1 ulp). The [release notes of NumPy 1.22](https://numpy.org/doc/2.5/release/1.22.0-notes.html), which brought SVML in, give no bound either.
- **Fact of the certified run**, the errors of these functions, by two trials of 29 December 2026. Both ran on the processor model and with the versions of the certified run (Intel Xeon Platinum 8592+, Python 3.13.5, NumPy 2.5.5; NumPy names the loops `X86_V4`, its name for AVX512). Each value was compared with Arb at 200 bits. Largest errors are rounded up.
- **Trial at the arguments of the certified run.** A script formed the arguments of 27 places of the program as the program does, from the data of the certificate and from files of the certified run, and called NumPy on them. Arguments (with repeats) and largest errors: powers, 11 places, 242,656 arguments, 1.16u; `arccos`, 3 places, 343, 1.06u; `arctan2`, 2 places, 5,096, 1.02u; `cosh`, 1 place, 33,376, 1.51u; `log2`, 10 places, 55,733, 0.94u. Beside the 27: powers of single numbers, 2 places (`adjoint/norms.py:369, 382`), 1,652 arguments, 0.83u. Every need that a page names is met. Six places have no need on their page (`checks/clauses.py:613`, `count/conformity_geometry.py:466`, `plane/check_dual.py:175`, `plane/credit_matrices.py:144`, `holds/splines.py:142, 398`); the script asks there only for finite results, and the largest error printed is 1.14u. For `adjoint/norms.py:351` the need 10⁻¹⁰ is the script's own number. Readers compared each place with the program and found none wrong. The output does not name the folders that were read; that they are those of the certified run is the word of those who started the trial. The records are not part of this repository.
- **The 27 places.** *Powers:* `weights/tail.py:57`, `holds/enclosures.py:299, 300`, `adjoint/norms.py:351, 378, 381`, `adjoint/norms_stage.py:131`, `checks/clauses.py:613`, `count/conformity_geometry.py:466`, `plane/check_dual.py:175`, `plane/credit_matrices.py:144`. *`arccos`:* `defect/projected.py:137`, `bounds/second_model_suprema.py:239, 241`. *`arctan2`:* `defect/projected.py:82, 83`. *`cosh`:* `bounds/second_model_suprema.py:155`. *`log2`:* `bounds/cell_polynomials.py:460` (three), `:462`, `checks/data_conditions.py:1527` (two), `:1528, 1532`, `holds/splines.py:142, 398`.
- **Second part of the trial at the arguments of the certified run**, on the same processor model and with the same versions. It repeated the 27 places with the same result. It also took the arguments up to 4 last places away on both sides, where a matrix product, Gauss nodes, or a sine or cosine of the C library enters arguments that the certified run did not store: `adjoint/norms_stage.py:131`, `count/conformity_geometry.py:466`, `bounds/second_model_suprema.py:155`, `bounds/cell_polynomials.py:460, 462`, `checks/data_conditions.py:1527, 1528, 1532`. Largest error 1.51u (`cosh`), every need met; for `count/conformity_geometry.py:466`, whose page names no need, the script took 8u. It tried the powers of −1 too, see [L8](#l8), and printed the libraries that were loaded: GNU C library 2.39 and the Haswell kernels of OpenBLAS. The records are not part of this repository.
- **Check of single powers at the numbers of the certified run**, on the same processor model (Xeon Platinum 8592+), with the same container, C library and package sum. A script ran the program's own methods on the data of the certificate, in the plain form and as the test of small numbers does (`checks/underflow.py`), kept every number that is squared at the lines below, squared it as the program does, and compared with the exact square in fractions. For `defect/projected.py:867` it ran the statements of the program that form the matrices, in the plain form only. For the lines of `cells/` it also formed the set of these numbers a second way from the data files, and both sets agree; for `:867` it did so for their count and for one of the three matrices. *Lines, different numbers, largest error:* `cells/charges.py:289, 290`, 631 each; `:327, 329, 373, 375, 403, 405`, 2,548 each; `:330`, 218; `defect/projected.py:867`, 136 and the 32 doubles on each side: 0.5 units in the last place (two digits). `cells/budgets.py:50, 56`, 14 each; `:139, 140, 144`, 192 each: exact. Every file of the data that was opened has the sum of the run's list. *Limits:* this is a second computation; that the certified run got the same bits follows from the record of its machines, see the entry on powers with a real exponent in this file. The records are not part of this repository.
- **Proof for the power 1/2 of a double**, same check. From the source of `pow` ([`e_pow.c`, 2.39](https://github.com/bminor/glibc/blob/glibc-2.39/sysdeps/ieee754/dbl-64/e_pow.c)) and its two tables, read from the file `libm.so.6` of the container (sum f06f2ce1f183…): |pow(x, 1/2)/√x − 1| ≤ 8.2·10⁻¹² for every finite double x > 0, and 0 for x = 0. The bounds of the tables and polynomials are computed, not taken from the comments. *Assumed:* the machine code in the file is this source; rounding to nearest. *Beside it a sample:* 2,295,266 doubles with every exponent, largest error 0.5 units in the last place to two digits (5,784 of the values are not the nearest double). This proof is by hand and by a script, not in Lean. It serves `cells/suprema.py:145`, where a relative error of 1/4 would do.
- **Trial at random arguments**: 110,616,576 for each of the five functions. Largest errors: powers 1.19u, `arccos` 1.55u, `arctan2` 1.54u, `cosh` 1.51u, `log2` 1.02u; no value of a wrong kind. This is a sample. The output is not part of this repository.
- **What the trials do not cover.** Other data, another processor model and another version of NumPy. A trial speaks for the certified run and not for the original run of the program. Three more limits:
  - *Arguments formed again.* At the places named in the second part the script formed the arguments again and could not compare them with those of the certified run. The trial had the same version of the C library as the certified run and the kernels of OpenBLAS that the records of the certified run name (Haswell), so the same bits are to be expected. If they differ all the same, the neighbours that were tried do not cover it: one last place in a cosine or in a node can move a small argument by 2,000 last places and more, because the program subtracts nearly equal numbers. For that only the random trial speaks, and the large reserve: the pages need only 10⁻⁸, 1000u, 2⁻⁴⁰ or 10⁻³ there, or name no need. At the other places the arguments are stored, or come from stored numbers and the data by basic operations or by FLINT.
  - *Later stages.* The run was not finished at the time of the trial. The script read stored files of two finished stages, `norms` (parts 0 to 15) and `bounds_second_model`. For a later stage the result holds if it runs on the same processor model with the same libraries.
  - *Lines that are not among the 27.* The powers of −1 at `data/read.py:360` and `defect/reader_check.py:41` must be exact; see [L8](#l8). A reader who searched the whole program for further places found none where a bound needs the accuracy of such a function. The other lines that he names: `log1p` of an array at `defect/projected.py:472` (it is not one of the five functions, and nothing here bounds its error), powers at `cells/cell_form.py:746-747` (a proposal for weights that are tested), at `holds/splines.py:230` (compared bit for bit with `ldexp`) and in the start test of the monitor for PyTorch.
- **Remark, a statement of the makers.** In the public discussion of NumPy's pull request 19478, [a comment](https://github.com/numpy/numpy/pull/19478#issuecomment-883748183) whose writer speaks for the makers of SVML says that the high accuracy kind, the one that NumPy calls, errs at most 1 ulp. Later, in pull request 19485, [errors were measured](https://github.com/numpy/numpy/pull/19485#issuecomment-887995864) for a less accurate kind: at most 2.37 ulp for the powers, `arccos`, `log2`, `cosh` and `arctan2`. This is neither a document nor a source, and the row does not rest on it.
- **Document and source**, a power whose exact value is below 2⁻¹⁰²² is held at most as 2⁻¹⁰²¹. C library: [C11, 7.12.1, paragraph 6](https://port70.net/~nsz/c/c11/n1570.html#7.12.1p6), a result that underflows is returned not above the smallest normal number. SVML: the fast way is taken only for results above about 2⁻¹⁰²¹·⁵, all smaller ones go to a way for single numbers that scales down with one last product: [`svml_z0_pow_d_ha.s`, 281-301](https://github.com/numpy/SVML/blob/bd9d46e0c627ab16f3d2641f7cdb1bc15d303ba4/linux/avx512/svml_z0_pow_d_ha.s#L281-L301), [1011-1137](https://github.com/numpy/SVML/blob/bd9d46e0c627ab16f3d2641f7cdb1bc15d303ba4/linux/avx512/svml_z0_pow_d_ha.s#L1011-L1137), [1839-1844](https://github.com/numpy/SVML/blob/bd9d46e0c627ab16f3d2641f7cdb1bc15d303ba4/linux/avx512/svml_z0_pow_d_ha.s#L1839-L1844).

### L8

(−1.0) to a whole power is 1 or −1.

- **Source**, C library. GNU C library 2.39, [`e_pow.c`, 297-379](https://github.com/bminor/glibc/blob/glibc-2.39/sysdeps/ieee754/dbl-64/e_pow.c#L297-L379) with [190-203](https://github.com/bminor/glibc/blob/glibc-2.39/sysdeps/ieee754/dbl-64/e_pow.c#L190-L203): the sign follows from whether the exponent is odd; then log 1 = 0 and exp 0 = 1 come out exactly.
- **Source**, SVML at the commit that NumPy 2.5.5 uses: for the base −1 the result is read from a table with the entries 1 and −1, [`svml_z0_pow_d_ha.s`, 1168-1182](https://github.com/numpy/SVML/blob/bd9d46e0c627ab16f3d2641f7cdb1bc15d303ba4/linux/avx512/svml_z0_pow_d_ha.s#L1168-L1182), [3581-3584](https://github.com/numpy/SVML/blob/bd9d46e0c627ab16f3d2641f7cdb1bc15d303ba4/linux/avx512/svml_z0_pow_d_ha.s#L3581-L3584).
- **A trial agrees** (29 December 2026, processor model and versions of the certified run). NumPy gave exactly 1 or −1, with the right sign, for every whole exponent from −100,000 to 100,000, as whole numbers of 32 and 64 bits and as doubles, in one long array each. For the exponents −300 to 300 it was also tried in arrays of the lengths 1 to 70 and with single numbers. The program uses this at `data/read.py:360` and `defect/reader_check.py:41`; there the exponents fit into 16 bits. The records are not part of this repository.

### L9

**Not needed.** Nothing is assumed on the reports of NumPy inside `@` and `einsum`. The source of NumPy 2.5.5 shows why nothing may be assumed: after a call of the library for matrices the flags are cleared or read, depending on the computer ([`matmul.c.src`, 634-640](https://github.com/numpy/numpy/blob/v2.5.5/numpy/_core/src/umath/matmul.c.src#L634-L640)).

### L10

Python: `float`, `sum`, `math.hypot`, the C library, and equal bits in two processes.

- **Source**, `float` of a fraction or a quotient is the nearest double. Python 3.13.5: a fraction is divided as two whole numbers ([`numbers.py`, 307-316](https://github.com/python/cpython/blob/v3.13.5/Lib/numbers.py#L307-L316)), and this division is correctly rounded, ties to even, also for small results; a result that is too large raises an error ([`longobject.c`, 4487-4746](https://github.com/python/cpython/blob/v3.13.5/Objects/longobject.c#L4487-L4746)). No document promises it. For texts see [N7](#n7).
- **Source**, `sum` of doubles carries a correction term that is added at the end: [`bltinmodule.c`, 2660-2694](https://github.com/python/cpython/blob/v3.13.5/Python/bltinmodule.c#L2660-L2694). The [document of `sum`](https://docs.python.org/3.13/builtins/functions.html#sum) says only that the result is more accurate since version 3.12, without a bound.
- **Document**, [`math.hypot`](https://docs.python.org/3.13/library/math.html#math.hypot): since version 3.10 the largest error is below 1 ulp. *Same bits in two processes* (**source**): [`mathmodule.c`, 2530-2580](https://github.com/python/cpython/blob/v3.13.5/Modules/mathmodule.c#L2530-L2580) uses only operations with one possible result.
- **Document**, sine, cosine, arc functions and logarithm are those of the C library: [Python 3.13, module `math`](https://docs.python.org/3.13/library/math.html), note on the implementation. Their errors: [manual of the GNU C library 2.39](https://sourceware.org/glibc/manual/2.39/html_node/Errors-in-Math-Functions.html), with the [table for x86_64](https://github.com/bminor/glibc/blob/glibc-2.39/sysdeps/x86_64/fpu/libm-test-ulps); measured, not guaranteed. For `tan` and `atan2` the manual has no entry for doubles; the row names its own source.
- **Fact of the certified run**, the same bits for powers with a real exponent in two processes. No document promises it, and in general it is false: `pow` is not the nearest double ([worst error 0.54 ulp by its own comment](https://github.com/bminor/glibc/blob/glibc-2.39/sysdeps/ieee754/dbl-64/e_pow.c#L28-L32)), and its versions with and without FMA differ. The library chooses the version only by whether the processor has FMA and AVX2, or FMA4 ([`ifunc-fma4.h`, 26-39](https://github.com/bminor/glibc/blob/glibc-2.39/sysdeps/x86_64/fpu/multiarch/ifunc-fma4.h#L26-L39), [`e_pow.c` of multiarch, 19-32](https://github.com/bminor/glibc/blob/glibc-2.39/sysdeps/x86_64/fpu/multiarch/e_pow.c#L19-L32)), and the function remembers nothing of earlier calls ([297-379](https://github.com/bminor/glibc/blob/glibc-2.39/sysdeps/ieee754/dbl-64/e_pow.c#L297-L379)). Python calls this function ([`floatobject.c`, 830-838](https://github.com/python/cpython/blob/v3.13.5/Objects/floatobject.c#L830-L838)). *Record of the certified run:* all three machines have the same model of processor, Intel Xeon Platinum 8592+, which has FMA and AVX2; all stages used the same file of the C library (2.39-0ubuntu8.6, one image); no variable GLIBC_TUNABLES was found. So every process took the same version of `pow`. *Limits:* the flags were read on another machine of the same model. Nothing is known about this for the original run of the program.

### L11

`frexp`: the mantissa has a modulus from 1/2 to below 1.

- **Document.** [CUDA Math API 13.0.1, `frexp`](https://docs.nvidia.com/cuda/archive/13.0.1/cuda-math-api/cuda_math_api/group__CUDA__MATH__DOUBLE.html), and [manual of the GNU C library 2.39, "Normalization Functions"](https://sourceware.org/glibc/manual/2.39/html_node/Normalization-Functions.html).
- **Source**, that PyTorch 2.9.1 calls these functions: card [`UnaryOpsKernel.cu`, 264-276](https://github.com/pytorch/pytorch/blob/v2.9.1/aten/src/ATen/native/cuda/UnaryOpsKernel.cu#L264-L276), processor [`UnaryOpsKernel.cpp`, 556-571](https://github.com/pytorch/pytorch/blob/v2.9.1/aten/src/ATen/native/cpu/UnaryOpsKernel.cpp#L556-L571).
- *Do not cite* the pages of `torch.frexp` and `numpy.frexp` for the limit 1/2. They name only the range from −1 to 1.
- The exponent for ∞ is left open by the document of CUDA. The program tests it on every card (`arith/float_checks.py:89-93`).

### L12

Copies that do not wait.

- **Document**, (a) copy to the card from *ordinary* memory, which is given up at once. [CUDA Programming Guide 13.1, 2.3.2.3, note](https://docs.nvidia.com/cuda/archive/13.1.0/cuda-programming-guide/02-basics/asynchronous-execution.html#launching-memory-transfers-in-cuda-streams): `cudaMemcpyAsync` works correctly also with memory that is not pinned; it then falls back to the behaviour of a synchronous copy. [CUDA Runtime API 13.0.1, "API synchronization behavior", Memcpy, Synchronous](https://docs.nvidia.com/cuda/archive/13.0.1/cuda-runtime-api/api-sync-behavior.html): from ordinary memory the call returns when the numbers have been copied to staging memory. *Argument:* so at the return the source has been read, and it may be freed or overwritten. PyTorch agrees. [`Tensor.cuda` 2.9](https://docs.pytorch.org/docs/2.9/generated/torch.Tensor.cuda.html), the call of the program: the option has no effect if the source is not pinned. [Tutorial on `pin_memory` and `non_blocking`](https://docs.pytorch.org/tutorials/intermediate/pinmem_nonblock.html#other-copy-directions-gpu-cpu-cpu-mps) (page of 2.16): such copies are safe without waiting. That PyTorch 2.9.1 calls `cudaMemcpyAsync`: [`Copy.cu`, 402-421](https://github.com/pytorch/pytorch/blob/v2.9.1/aten/src/ATen/native/cuda/Copy.cu#L402-L421).
  *Limits.* The guide exists only from 13.1 on, one minor version newer than the certified run. The page of 13.0.1 says of the asynchronous functions only that such a copy may be synchronous and may be staged. A text on PyTorch's blog for developers (11 August 2026, drafted by an AI) says that NVIDIA keeps the right to read such memory later. So documents say it, but not with one voice. A cheap trial would confirm it for the machines of the certified run: keep the stream busy, copy a small and a large ordinary array without waiting, overwrite the source at once, compare on the card. Leaving out the option in `on_card` would settle it for good.
- **Document**, (a) work given later to the same stream sees the copy. [CUDA C++ Programming Guide 13.0, "Streams"](https://docs.nvidia.com/cuda/archive/13.0.1/cuda-c-programming-guide/index.html#streams): the commands of a stream run in the order given. [PTX ISA of CUDA 13.0.1, 8.9.4](https://docs.nvidia.com/cuda/archive/13.0.1/parallel-thread-execution/index.html#memory-synchronization): this holds also for what the memory shows. [CUDA Programming Guide 13.1, 2.3.5](https://docs.nvidia.com/cuda/archive/13.1.0/cuda-programming-guide/02-basics/asynchronous-execution.html#cuda-stream-ordering): a copy is complete before the next operation of the stream begins.
- **Source**, (a) copy from *pinned* memory of PyTorch, which is given up at once. PyTorch 2.9.1. The copy tells the store of pinned memory which stream reads the block ([`Copy.cu`, 402-421](https://github.com/pytorch/pytorch/blob/v2.9.1/aten/src/ATen/native/cuda/Copy.cu#L402-L421)). When the block is given up, an event is set on that stream ([`CachingHostAllocator.h`, 245-322](https://github.com/pytorch/pytorch/blob/v2.9.1/aten/src/ATen/core/CachingHostAllocator.h#L245-L322)), and the block is given away again only after this event ([554-585](https://github.com/pytorch/pytorch/blob/v2.9.1/aten/src/ATen/core/CachingHostAllocator.h#L554-L585); the event of CUDA: [`CachingHostAllocator.cpp`, 145-162](https://github.com/pytorch/pytorch/blob/v2.9.1/aten/src/ATen/cuda/CachingHostAllocator.cpp#L145-L162)). *Limits:* this protects against giving up the memory, not against writing into it, and only memory from PyTorch's own store.
- **Document**, (b) a copy from the card is complete when a later event of its stream is complete. [PyTorch 2.9, `torch.cuda.Event`](https://docs.pytorch.org/docs/2.9/generated/torch.cuda.Event.html): the event covers all work that was in the stream when it was recorded. [CUDA Runtime API 13.0.1, "Event Management"](https://docs.nvidia.com/cuda/archive/13.0.1/cuda-runtime-api/group__CUDART__EVENT.html) says the same. The program puts the copies and the event on one stream (`cells/block_leaves.py:91-99`).

### L13

Sums of products of signed bytes in Triton, and places in large arrays.

- **Document**, the sums. PTX ISA of CUDA 13.0.1, [`mma`](https://docs.nvidia.com/cuda/archive/13.0.1/parallel-thread-execution/index.html#warp-level-matrix-instructions-mma) and [`wgmma`](https://docs.nvidia.com/cuda/archive/13.0.1/parallel-thread-execution/index.html#asynchronous-warpgroup-level-matrix-instructions-wgmma-mma), integer operations: products of signed 8-bit numbers are added in signed numbers of 32 bits, modulo 2³² without the saturating form. So the sum is exact if no partial sum leaves 32 bits.
- **Source**, that Triton 3.5.1 takes 32 bits for signed bytes: [`semantic.py`, 1523-1526](https://github.com/triton-lang/triton/blob/v3.5.1/python/triton/language/semantic.py#L1523-L1526).
- **Document**, the places. [CUDA Driver API 13.0.1, `cuTensorMapEncodeTiled`](https://docs.nvidia.com/cuda/archive/13.0.1/cuda-driver-api/group__CUDA__TENSOR__MEMORY.html): each size at most 2³², strides multiples of 16 and below 2⁴⁰, addresses with 64 bits. [PTX ISA 13.0.1, `cp.async.bulk.tensor`](https://docs.nvidia.com/cuda/archive/13.0.1/parallel-thread-execution/index.html#data-movement-and-conversion-instructions-cp-async-bulk-tensor): coordinates are signed numbers of 32 bits.

### L14

An array on the card starts at a multiple of 16 bytes.

- **Document.** [CUDA C++ Programming Guide 13.0, "Device Memory Accesses"](https://docs.nvidia.com/cuda/archive/13.0.1/cuda-c-programming-guide/index.html#device-memory-accesses): memory from the driver starts at a multiple of at least 256 bytes. [PyTorch 2.9, notes on CUDA](https://docs.pytorch.org/docs/2.9/notes/cuda.html): sizes inside a segment are rounded to multiples of 512 bytes. So an array that is not a part of another one starts at a multiple of 256.
- **Document**, with the setting "expandable segments". [CUDA Driver API 13.0.1, virtual memory, `cuMemMap`](https://docs.nvidia.com/cuda/archive/13.0.1/cuda-driver-api/group__CUDA__VA.html): the address must be a multiple of the granularity of the allocation. The number itself is not printed there.
- **Source.** PyTorch 2.9.1, [`CUDACachingAllocator.cpp`, 2459-2470](https://github.com/pytorch/pytorch/blob/v2.9.1/c10/cuda/CUDACachingAllocator.cpp#L2459-L2470); offset 0 in the block, [`EmptyTensor.cpp`, 188-193](https://github.com/pytorch/pytorch/blob/v2.9.1/aten/src/ATen/EmptyTensor.cpp#L188-L193).

### L15

`@` and `einsum` on the card use only `mm`, `bmm`, `mv` and `dot`.

- **Source.** PyTorch 2.9.1. `@` is `matmul`: [`python_variable_methods.cpp`, 1287](https://github.com/pytorch/pytorch/blob/v2.9.1/tools/autograd/templates/python_variable_methods.cpp#L1287). `matmul` calls one of the four: [`LinearAlgebra.cpp`, 2032-2168](https://github.com/pytorch/pytorch/blob/v2.9.1/aten/src/ATen/native/LinearAlgebra.cpp#L2032-L2168); it has no kernel of its own for the card: [`native_functions.yaml`, 3808-3812](https://github.com/pytorch/pytorch/blob/v2.9.1/aten/src/ATen/native/native_functions.yaml#L3808-L3812). `einsum` calls `bmm`, or a product entry by entry with sums: [`Linear.cpp`, 141-240](https://github.com/pytorch/pytorch/blob/v2.9.1/aten/src/ATen/native/Linear.cpp#L141-L240), [553-623](https://github.com/pytorch/pytorch/blob/v2.9.1/aten/src/ATen/native/Linear.cpp#L553-L623).
- The document [`torch.matmul` 2.9](https://docs.pytorch.org/docs/2.9/generated/torch.matmul.html) says which product belongs to which shapes, but not which inner functions are called.

### L16

`inv` and `solve` of Arb matrices.

- **Document.** FLINT 3.6.0, [`arb_mat.h`, 471-527](https://github.com/flintlib/flint/blob/v3.6.0/doc/source/arb_mat.rst#L471-L527), and for complex matrices [`acb_mat.h`, 465-507](https://github.com/flintlib/flint/blob/v3.6.0/doc/source/acb_mat.rst#L465-L507): for `solve`, its two ways "lu" and "precond", and `inv`, a result other than 0 means that the matrix is invertible and the exact solution is inside. Otherwise 0 is returned. With the rule that every ball contains the exact result ([S5-arb](#s5-arb)) this holds for every matrix in the balls.
- **Document.** [python-flint 0.9.0, `arb_mat.solve`](https://python-flint.readthedocs.io/en/stable/arb_mat.html#flint.arb_mat.solve): a matrix that cannot be shown to be invertible raises an error, unless the option `nonstop` is set. The way "approx" has no error bounds. The program uses neither.
- **Source**, the link between the two: [`arb_mat.pyx`, 373-436](https://github.com/flintlib/python-flint/blob/0.9.0/src/flint/types/arb_mat.pyx#L373-L436).

### L17

Several threads write the same number to one place.

- **Document**, with an argument. PTX ISA of CUDA 13.0.1. By [8.9.4](https://docs.nvidia.com/cuda/archive/13.0.1/parallel-thread-execution/index.html#memory-synchronization) the 0 written before the kernel comes before the writes of the kernel, and the later copy to the host comes after them. By [8.10.1](https://docs.nvidia.com/cuda/archive/13.0.1/parallel-thread-execution/index.html#coherence-axiom) and [8.10.6](https://docs.nvidia.com/cuda/archive/13.0.1/parallel-thread-execution/index.html#causality-axiom) a read that comes after a write returns nothing older than this write. [8.7.2](https://docs.nvidia.com/cuda/archive/13.0.1/parallel-thread-execution/index.html#mixed-size-limitations) speaks of races between accesses of different size; here all have the same size and place. So the copy sees one of the writes, and all of them write the same bytes.

### L18

Triton starts its kernels on PyTorch's current stream.

- **Source.** Triton 3.5.1 asks PyTorch for the current stream at each start: [`jit.py`, 695-758](https://github.com/triton-lang/triton/blob/v3.5.1/python/triton/runtime/jit.py#L695-L758), [`driver.py`, 52-60](https://github.com/triton-lang/triton/blob/v3.5.1/python/triton/backends/driver.py#L52-L60). PyTorch 2.9.1 answers from the variable of the thread that its own operations use: [`Module.cpp`, 186-196](https://github.com/pytorch/pytorch/blob/v2.9.1/torch/csrc/cuda/Module.cpp#L186-L196), [`CUDAStream.cpp`, 227-241](https://github.com/pytorch/pytorch/blob/v2.9.1/c10/cuda/CUDAStream.cpp#L227-L241), [361-374](https://github.com/pytorch/pytorch/blob/v2.9.1/c10/cuda/CUDAStream.cpp#L361-L374).
- **Document**, that work in one stream keeps its order: [PTX ISA of CUDA 13.0.1, 8.9.4](https://docs.nvidia.com/cuda/archive/13.0.1/parallel-thread-execution/index.html#memory-synchronization).

### L19

NumPy: reports of underflow, `einsum`, `@`.

- **Document**, when underflow is reported: [C11, draft N1570, F.10, paragraph 7](https://port70.net/~nsz/c/c11/n1570.html#F.10p7), if a result is tiny and not exact. **Source**, that NumPy 2.5.5 clears the flags of the processor before a loop and reads them after it: [`ufunc_object.c`, 1009-1034](https://github.com/numpy/numpy/blob/v2.5.5/numpy/_core/src/umath/ufunc_object.c#L1009-L1034).
- **Source**, `einsum`. NumPy 2.5.5: without the option `optimize` its own loops do the work ([`einsumfunc.py`, 1604-1608](https://github.com/numpy/numpy/blob/v2.5.5/numpy/_core/einsumfunc.py#L1604-L1608)); a complex product comes from four real ones, and the terms are added one after the other ([`einsum_sumprod.c.src`, 203-217](https://github.com/numpy/numpy/blob/v2.5.5/numpy/_core/src/multiarray/einsum_sumprod.c.src#L203-L217)).
- **Source**, `@`: each entry is a sum of its own rounded products in some order, and complex products come from four real ones. NumPy 2.5.5 calls the usual functions of its library for matrices or its own loops: [`matmul.c.src`, 448-640](https://github.com/numpy/numpy/blob/v2.5.5/numpy/_core/src/umath/matmul.c.src#L448-L640). The package is built with OpenBLAS 0.3.34.237.2 ([`ci_requirements.txt`, 3-4](https://github.com/numpy/numpy/blob/v2.5.5/requirements/ci_requirements.txt#L3-L4)), which is [this commit](https://github.com/MacPython/openblas-libs/blob/f058496d84f141743822a59b48ecb9fc0e2b3834/openblas_commit.txt). There the way with three real products belongs to a routine of its own, `gemm3m` ([`gemm.c`, 95-119](https://github.com/OpenMathLib/OpenBLAS/blob/1ad90fb122f1e5d06646c40d807c7d48f38f7d9b/interface/gemm.c#L95-L119), [`Makefile`, 2182-2183](https://github.com/OpenMathLib/OpenBLAS/blob/1ad90fb122f1e5d06646c40d807c7d48f38f7d9b/interface/Makefile#L2182-L2183), [document of OpenBLAS on its extensions](https://www.openmathlib.org/OpenBLAS/docs/extensions/)). The kernels of the certified run are those for Haswell ([list](https://github.com/OpenMathLib/OpenBLAS/blob/1ad90fb122f1e5d06646c40d807c7d48f38f7d9b/kernel/x86_64/KERNEL.HASWELL), [complex product](https://github.com/OpenMathLib/OpenBLAS/blob/1ad90fb122f1e5d06646c40d807c7d48f38f7d9b/kernel/x86_64/zgemm_kernel_4x2_haswell.c)); the merge of the stage `holds` uses those for Prescott, with real numbers only. Nothing there is of Strassen's kind. *Limit:* the assembler text was read for its structure, not proved.
  *Record of the certified run:* NumPy was installed by pip and loads OpenBLAS 0.3.34.237.2 with the kernels for Haswell (29 December 2026). So this source is the one of the certified run.

### L20

A plain read of 8 bytes beside atomic operations.

- **Document.** [CUDA C++ Programming Guide 13.0, "Device Memory Accesses"](https://docs.nvidia.com/cuda/archive/13.0.1/cuda-c-programming-guide/index.html#device-memory-accesses): an access of 8 bytes at a multiple of 8 is one instruction. [CUDA Programming Guide 13.1, 2.2.5 "Atomics"](https://docs.nvidia.com/cuda/archive/13.1.0/cuda-programming-guide/02-basics/writing-cuda-kernels.html#atomics) (one minor version newer): while an atomic operation works on a place, no other thread can access it. So the read gets a value that the double has held.
- *Limit.* The formal model ([PTX ISA 13.0.1, atomicity](https://docs.nvidia.com/cuda/archive/13.0.1/parallel-thread-execution/index.html#atomicity-axiom)) does not promise whole values for this kind of read. The row rests on the words of the guide, and has room for a value put together from two halves.

## Rows N1 to N33

### N1

**Document.** [PyTorch 2.9, `Tensor.record_stream`](https://docs.pytorch.org/docs/2.9/generated/torch.Tensor.record_stream.html): the store of memory knows only the stream on which an array was made, and gives its memory again to work of that stream. After `record_stream` the memory is not used again before the work that the other stream had when the array was given up is done.

### N2

**Document.** [CUDA C++ Programming Guide 13.0, "Error Checking"](https://docs.nvidia.com/cuda/archive/13.0.1/cuda-c-programming-guide/index.html#error-checking): each host thread has one variable for the last error, which is overwritten when an error occurs. [CUDA Runtime API 13.0.1, "Error Handling", `cudaGetLastError`](https://docs.nvidia.com/cuda/archive/13.0.1/cuda-runtime-api/group__CUDART__ERROR.html): it returns the last error of the thread and sets the record back. A program with several copies of the runtime has one record in each copy; a library of the program asks its own copy.

### N3

- **Document.** [CUDA C++ Programming Guide 13.0, "Error Checking"](https://docs.nvidia.com/cuda/archive/13.0.1/cuda-c-programming-guide/index.html#error-checking): errors of work that runs beside the host are reported by later calls. [CUDA Runtime API 13.0.1, error codes](https://docs.nvidia.com/cuda/archive/13.0.1/cuda-runtime-api/group__CUDART__TYPES.html) 700, 702, 714, 718 and 719: afterwards all further work of the process returns the same error; 214 is a memory error that cannot be corrected, 710 a failed assertion on the card.
- **Source.** PyTorch 2.9.1 waits for the stream at each copy to the host and turns every error code into an error of Python: [`CUDAScalar.cu`, 31-33](https://github.com/pytorch/pytorch/blob/v2.9.1/aten/src/ATen/native/cuda/CUDAScalar.cu#L31-L33), [`Copy.cu`, 422-424](https://github.com/pytorch/pytorch/blob/v2.9.1/aten/src/ATen/native/cuda/Copy.cu#L422-L424), [`CUDAException.cpp`, 11-45](https://github.com/pytorch/pytorch/blob/v2.9.1/c10/cuda/CUDAException.cpp#L11-L45).

### N4

**Document.** PyTorch 2.9: [`as_tensor`](https://docs.pytorch.org/docs/2.9/generated/torch.as_tensor.html) keeps the data and shares memory where it can; [`contiguous`](https://docs.pytorch.org/docs/2.9/generated/torch.Tensor.contiguous.html) gives the same data without gaps, or the array itself; [`view`](https://docs.pytorch.org/docs/2.9/generated/torch.Tensor.view.html) gives the same data in another shape and shares memory; [`reshape`](https://docs.pytorch.org/docs/2.9/generated/torch.reshape.html) gives the same data, as a view or a copy.

### N5

Between cards.

- **Document**, `all_reduce`: the same bits on all cards. [PyTorch 2.9, `all_reduce`](https://docs.pytorch.org/docs/2.9/distributed.html#torch.distributed.all_reduce) says it of all processes. [NCCL user guide, "Collective communications"](https://docs.nvidia.com/deeplearning/nccl/user-guide/docs/usage/collectives.html) (the page names no version; the certified run has NCCL 2.27.7): every rank gets the identical result. The order of the additions is not known, and no page needs it.
- **Document**, `broadcast` and `all_gather_into_tensor`: copies without change, in the order of the cards. The same page of NCCL: Broadcast copies the buffer of the root to all ranks, AllGather hands every rank the data of all ranks, ordered by rank. [NCCL API, `ncclAllGather`](https://docs.nvidia.com/deeplearning/nccl/user-guide/docs/api/colls.html): the data of rank i stand at place i times the count. PyTorch 2.9: [`broadcast`](https://docs.pytorch.org/docs/2.9/distributed.html#torch.distributed.broadcast), [`all_gather_into_tensor`](https://docs.pytorch.org/docs/2.9/distributed.html#torch.distributed.all_gather_into_tensor).
- **Source**, that PyTorch 2.9.1 calls these functions: [`ProcessGroupNCCL.cpp`, 4528](https://github.com/pytorch/pytorch/blob/v2.9.1/torch/csrc/distributed/c10d/ProcessGroupNCCL.cpp#L4528) and [5669](https://github.com/pytorch/pytorch/blob/v2.9.1/torch/csrc/distributed/c10d/ProcessGroupNCCL.cpp#L5669). The comments of NCCL 2.27.7 say the same as its guide: [`nccl.h.in`, 355-428](https://github.com/NVIDIA/nccl/blob/v2.27.7-1/src/nccl.h.in#L355-L428).

### N6

Exact arithmetic of FLINT.

- **Document.** FLINT 3.6.0: [product of matrices of whole numbers](https://github.com/flintlib/flint/blob/v3.6.0/doc/source/fmpz_mat.rst#L560-L564), [the four operations with fractions](https://github.com/flintlib/flint/blob/v3.6.0/doc/source/fmpq.rst#L400-L407), [polynomials with fractions as coefficients, here the Legendre polynomials](https://github.com/flintlib/flint/blob/v3.6.0/doc/source/fmpq_poly.rst#L1355-L1358), [inverse of a matrix of fractions, 0 if it is singular](https://github.com/flintlib/flint/blob/v3.6.0/doc/source/fmpq_mat.rst#L522-L526), [rank modulo a number with at most 64 bits](https://github.com/flintlib/flint/blob/v3.6.0/doc/source/nmod_mat.rst#L448-L451) (FLINT does not test that this number is prime). [python-flint 0.9.0, `fmpq_mat`](https://python-flint.readthedocs.io/en/stable/fmpq_mat.html): a singular matrix raises an error; that python-flint asks FLINT for it: [`fmpq_mat.pyx`, 286-287](https://github.com/flintlib/python-flint/blob/0.9.0/src/flint/types/fmpq_mat.pyx#L286-L287).
- **Source**, 0⁰ = 1 for a fraction: [`pow_fmpz.c`, 18-28](https://github.com/flintlib/flint/blob/v3.6.0/src/fmpq/pow_fmpz.c#L18-L28), called by [`fmpq.pyx`, 509-536](https://github.com/flintlib/python-flint/blob/0.9.0/src/flint/types/fmpq.pyx#L509-L536). Only a test of the program rests on it, no bound.

### N7

**Document.** ["What's New in Python 2.7"](https://docs.python.org/3.13/whatsnew/2.7.html), kept in the documents of 3.13: on most platforms the conversions between doubles and texts are correctly rounded, in formats, in `float` and in `repr`. The exception is for unusual platforms; x86-64 with the GNU C library is a usual one.

### N8

- *Whole numbers and names:* a choice of the audit, no fact of a library.
- **Source**, python-flint gives equal or neighbouring doubles. FLINT 3.6.0 says that it keeps some numbers, such as π, for each thread, and that doubles and the C library are used to choose parameters, which does not touch the correctness ([`issues.rst`, 126-155](https://github.com/flintlib/flint/blob/v3.6.0/doc/source/issues.rst#L126-L155)). *Argument:* two enclosures of one exact number, each as narrow as in [L4](#l4), have midpoints that nearly agree. So they round to equal or neighbouring doubles.

### N9

A choice of the audit. No library is involved.

### N10

Mathematics with a proof in `Assumptions.md`; nothing is assumed. The same statements stand in the literature:

- *Samples at zeros of Chebyshev polynomials:* F. Piazzon and M. Vianello (2017), [Proposition 1 with proof, Remark 1](https://www.math.unipd.it/~marcov/pdf/opticheb.pdf).
- *Samples at equal angles,* for an even number of angles: M. Vianello (2018), [inequality (5)](https://www.math.unipd.it/~marcov/pdf/optisphere.pdf). For an odd number: the lemma of M. Riesz, T. Erdélyi, [arXiv:2001.08151, Lemma 3.6](https://arxiv.org/abs/2001.08151).
- *Bernstein's inequality and that of Bernstein and Szegő:* S. Kalmykov, B. Nagy, V. Totik, [arXiv:2104.02348, (1) and (14)](https://arxiv.org/abs/2104.02348). *Markov's inequality:* [Encyclopedia of Mathematics](https://encyclopediaofmath.org/wiki/Markov_inequality).

Piazzon and Vianello credit H. Ehlich and K. Zeller, Math. Z. 86 (1964), 41-44. That paper was not read.

### N11

Real functions of PyTorch on the card are the functions of CUDA of the same name.

- **Source.** PyTorch 2.9.1: [`UnaryOpsKernel.cu`, 63-66](https://github.com/pytorch/pytorch/blob/v2.9.1/aten/src/ATen/native/cuda/UnaryOpsKernel.cu#L63-L66) (`exp`), [`UnaryLogKernels.cu`, 42-111](https://github.com/pytorch/pytorch/blob/v2.9.1/aten/src/ATen/native/cuda/UnaryLogKernels.cu#L42-L111) (logarithms), [`BinaryGeometricKernels.cu`, 13-34](https://github.com/pytorch/pytorch/blob/v2.9.1/aten/src/ATen/native/cuda/BinaryGeometricKernels.cu#L13-L34) (`atan2`, `hypot`), and the files of the same kind for sine, cosine, tangent, `cosh` and the arc functions (lines in `Assumptions.md`).
- **Document**, their errors: see [S3](#s3), "Errors".
- **Document**, log2(+∞) = +∞: [CUDA Math API 13.0.1, `log2`](https://docs.nvidia.com/cuda/archive/13.0.1/cuda-math-api/cuda_math_api/group__CUDA__MATH__DOUBLE.html).

### N12

- **Document**, the formula. [PyTorch 2.9, `torch.add`](https://docs.pytorch.org/docs/2.9/generated/torch.add.html): each entry is input + alpha times other.
- **Source**, the rounding and a real entry beside a complex one. PyTorch 2.9.1: [`add.h`, 15-17](https://github.com/pytorch/pytorch/blob/v2.9.1/aten/src/ATen/native/ufunc/add.h#L15-L17), `complex.h` as in [L1](#l1), lines 215-238, [`TypeCast.h`, 64-72](https://github.com/pytorch/pytorch/blob/v2.9.1/c10/util/TypeCast.h#L64-L72) (d becomes d + 0i).

### N13

**Document and source.** [C11, draft N1570, F.3](https://port70.net/~nsz/c/c11/n1570.html#F.3): the conversion between types of real numbers is that of IEEE 754, so to nearest in the usual mode. NumPy 2.5.5 uses the conversion of C: [`lowlevel_strided_loops.c.src`, 1096-1100](https://github.com/numpy/numpy/blob/v2.5.5/numpy/_core/src/multiarray/lowlevel_strided_loops.c.src#L1096-L1100).

### N14

An assignment with a place that occurs twice in the list: the last value stays.

- **Source**, for the one use, a list of places for an array with one axis. NumPy 2.5.5. A comment in the source promises the order of the list for this case ([`mapping.c`, 3088-3094](https://github.com/numpy/numpy/blob/v2.5.5/numpy/_core/src/multiarray/mapping.c#L3088-L3094)). The program hands over reversed arrays. They are not contiguous ([`flagsobject.c`, 107-159](https://github.com/numpy/numpy/blob/v2.5.5/numpy/_core/src/multiarray/flagsobject.c#L107-L159), [`lowlevel_strided_loops.h`, 757-766](https://github.com/numpy/numpy/blob/v2.5.5/numpy/_core/src/common/lowlevel_strided_loops.h#L757-L766)), so the general way runs ([`mapping.c`, 2070-2176](https://github.com/numpy/numpy/blob/v2.5.5/numpy/_core/src/multiarray/mapping.c#L2070-L2176)). It goes through the list once, in one thread, one value for each step ([`lowlevel_strided_loops.c.src`, 1894-2009](https://github.com/numpy/numpy/blob/v2.5.5/numpy/_core/src/multiarray/lowlevel_strided_loops.c.src#L1894-L2009)). NumPy does not turn the list round, because a flag forbids it ([document of the iterator](https://numpy.org/doc/2.5/reference/c-api/iterator.html)).
- *The documents do not agree.* The [quickstart of 2.5](https://numpy.org/doc/2.5/user/quickstart.html#indexing-with-arrays-of-indices) says that the last value stays; the [page on indexing](https://numpy.org/doc/2.5/user/basics.indexing.html#detailed-notes) says that in general no order is promised. So the source of our version decides.

### N15

**Document.** [NumPy 2.5, `searchsorted`](https://numpy.org/doc/2.5/reference/generated/numpy.searchsorted.html): with "right" the place i satisfies a[i−1] ≤ v < a[i]. For a sorted array this is the number of entries ≤ v.

### N16

- **Document.** PyTorch 2.9: [`torch.remainder`](https://docs.pytorch.org/docs/2.9/generated/torch.remainder.html), the result has the sign of the divisor and is smaller than it in size; [`index_put_`](https://docs.pytorch.org/docs/2.9/generated/torch.Tensor.index_put_.html), only repeated places without accumulation have an undefined result, so different places are written as asked. That the sign `%` is this function: **source**, [`python_variable_methods.cpp`, 1268](https://github.com/pytorch/pytorch/blob/v2.9.1/tools/autograd/templates/python_variable_methods.cpp#L1268).
- **Source**, one repeated place. PyTorch 2.9.1 writes each entry by an assignment of its own ([`Indexing.cu`, 286-423](https://github.com/pytorch/pytorch/blob/v2.9.1/aten/src/ATen/native/cuda/Indexing.cu#L286-L423), [`TensorAdvancedIndexing.cpp`, 977-1019](https://github.com/pytorch/pytorch/blob/v2.9.1/aten/src/ATen/native/TensorAdvancedIndexing.cpp#L977-L1019)), so all other places are right.
- **Source**, the negative of whole numbers is the minus sign of C++: [`UnarySignKernels.cu`, 54-57](https://github.com/pytorch/pytorch/blob/v2.9.1/aten/src/ATen/native/cuda/UnarySignKernels.cu#L54-L57).
- **Not needed**, the negative of −128. No document says it. `Audit/elimination/factor.md` shows that another stored number would be noticed.

### N17

Pinned memory.

- **Document**, (a) a copy without the option "do not wait" is complete at the return: PyTorch's page of `copy_`, as said in `Assumptions.md`. (Not opened again for this page.)
- **Document**, (b) the card uses the same address. [PyTorch 2.9, notes on CUDA, environment variables](https://docs.pytorch.org/docs/2.9/notes/cuda.html#cuda-memory-envvars): pinned memory comes from `cudaHostAlloc`, unless `pinned_use_cuda_host_register` is set; the program sets only `expandable_segments` (`driver/worker.py:145`). [CUDA Runtime API 13.0.1, "Unified Addressing"](https://docs.nvidia.com/cuda/archive/13.0.1/cuda-runtime-api/group__CUDART__UNIFIED.html): memory from `cudaMallocHost` or `cudaHostAlloc` has the same address on the host and on every card, except write-combined memory and memory registered afterwards. PyTorch 2.9.1 asks for the usual kind: [`CachingHostAllocator.cpp`, 95-101](https://github.com/pytorch/pytorch/blob/v2.9.1/aten/src/ATen/cuda/CachingHostAllocator.cpp#L95-L101).
- *The test of the program does not show (b).* `cells/elimination.py:105` compares the address with itself: PyTorch takes it out of the dictionary that the program made from the same address and hands it on ([`tensor_numpy.cpp`, 435-448](https://github.com/pytorch/pytorch/blob/v2.9.1/torch/csrc/utils/tensor_numpy.cpp#L435-L448), [511-521](https://github.com/pytorch/pytorch/blob/v2.9.1/torch/csrc/utils/tensor_numpy.cpp#L511-L521)). It shows only that no copy was made.

### N18

Processes and threads of Python.

- **Source**, an error in a helper process is raised again by `map`. Python 3.13.5, `multiprocessing/pool.py`: the helper catches each error and sends it back ([124-136](https://github.com/python/cpython/blob/v3.13.5/Lib/multiprocessing/pool.py#L124-L136)); `map` waits with `get` ([362-367](https://github.com/python/cpython/blob/v3.13.5/Lib/multiprocessing/pool.py#L362-L367)); the first error is kept ([809-831](https://github.com/python/cpython/blob/v3.13.5/Lib/multiprocessing/pool.py#L809-L831)), and `get` raises it ([767-774](https://github.com/python/cpython/blob/v3.13.5/Lib/multiprocessing/pool.py#L767-L774)). The documents say it for [`AsyncResult.get`](https://docs.python.org/3.13/library/multiprocessing.html#multiprocessing.pool.AsyncResult.get), for `map` only by an example.
- **Source**, the same for `imap_unordered`: [906-915](https://github.com/python/cpython/blob/v3.13.5/Lib/multiprocessing/pool.py#L906-L915) and [853-873](https://github.com/python/cpython/blob/v3.13.5/Lib/multiprocessing/pool.py#L853-L873).
- **Document**, a thread: [Python 3.13, `Future.result`](https://docs.python.org/3.13/library/concurrent.futures.html#concurrent.futures.Future.result) raises the error of the call again.
- **Document**, [`os.replace`](https://docs.python.org/3.13/library/os.html#os.replace) puts the file in place in one step. A missing source: the [head of the page on `os`](https://docs.python.org/3.13/library/os.html#module-os) says that its functions raise an error for names that cannot be reached; [POSIX.1-2024, `rename`](https://pubs.opengroup.org/onlinepubs/9799919799/functions/rename.html): the call fails and changes neither file.
- "fork": the documents of Python say that the child is in effect the same as the parent, as named in `Assumptions.md`.

### N19

- **Document**, the two marks. PyTorch 2.9: [`resolve_conj`](https://docs.pytorch.org/docs/2.9/generated/torch.resolve_conj.html) and [`resolve_neg`](https://docs.pytorch.org/docs/2.9/generated/torch.resolve_neg.html) return the numbers with the mark carried out.
- **Document in the source**, the replacement. PyTorch 2.9.1, text of `torch.library`: the kind "IMPL" overrides an existing operation ([`library.py`, 76-94](https://github.com/pytorch/pytorch/blob/v2.9.1/torch/library.py#L76-L94), [287-342](https://github.com/pytorch/pytorch/blob/v2.9.1/torch/library.py#L287-L342)). Source: the new kernel is put before the old one, with one warning ([`OperatorEntry.cpp`, 207-240](https://github.com/pytorch/pytorch/blob/v2.9.1/aten/src/ATen/core/dispatch/OperatorEntry.cpp#L207-L240)). An error comes only if two registrations are both made from Python and the option `allow_override` is not set. The program registers once.

### N20

Taken out; no page uses it.

### N21

**Source.** PyTorch 2.9.1, modulus of complex numbers on the processor: with vectors it calls `hypot` of the library SLEEF, class u05 ([`vec256_complex_double.h`, 140-153](https://github.com/pytorch/pytorch/blob/v2.9.1/aten/src/ATen/cpu/vec/vec256/vec256_complex_double.h#L140-L153), [`vec512_complex_double.h`, 226-243](https://github.com/pytorch/pytorch/blob/v2.9.1/aten/src/ATen/cpu/vec/vec512/vec512_complex_double.h#L226-L243)), else that of the C library ([`zmath.h`, 31-34](https://github.com/pytorch/pytorch/blob/v2.9.1/aten/src/ATen/native/cpu/zmath.h#L31-L34)). **Document**, the errors: SLEEF names 0.5001 ulp for this function; the [manual of the GNU C library 2.39](https://sourceware.org/glibc/manual/2.39/html_node/Errors-in-Math-Functions.html) at most 2 ulp on every machine it lists. Needed is 9·10⁻¹⁰.

### N22

**Document.** [NumPy 2.5, `outer`](https://numpy.org/doc/2.5/reference/generated/numpy.outer.html): entry (i, j) is a[i]·b[j]; arrays with more axes are first written as one list. Each entry is one product, rounded once ([S5-entries](#s5-entries)).

### N23

**Document.** Python 3.13, [`ast.NodeVisitor.generic_visit`](https://docs.python.org/3.13/library/ast.html#ast.NodeVisitor.generic_visit): it visits all inner parts of a node; a node with a rule of its own is not entered unless this rule does it. [`ast.NodeTransformer`](https://docs.python.org/3.13/library/ast.html#ast.NodeTransformer) walks in the same way and puts in the returned nodes.

### N24

`index_add_` and `index_put_` with accumulation.

- **Document**, each number is added once. PyTorch 2.9: [`index_add_`](https://docs.pytorch.org/docs/2.9/generated/torch.Tensor.index_add_.html), [`index_put_`](https://docs.pytorch.org/docs/2.9/generated/torch.Tensor.index_put_.html). [`use_deterministic_algorithms`](https://docs.pytorch.org/docs/2.9/generated/torch.use_deterministic_algorithms.html) lists `index_add` on the card among the operations that get a fixed order. (One example on PyTorch's page "Reproducibility" says the opposite. It contradicts this page and the source and is not cited.)
- **Document**, each of these additions is one rounded addition. [CUDA C++ Programming Guide 13.0, `atomicAdd`](https://docs.nvidia.com/cuda/archive/13.0.1/cuda-c-programming-guide/index.html#atomicadd): reading, adding and writing are one step. [PTX ISA of CUDA 13.0.1, `atom`](https://docs.nvidia.com/cuda/archive/13.0.1/parallel-thread-execution/index.html#parallel-synchronization-and-communication-instructions-atom): the addition rounds to nearest, ties to even; only numbers of 32 bits may lose very small values.
- **Source** for the calls. PyTorch 2.9.1: [`Indexing.cu`, 963-1115](https://github.com/pytorch/pytorch/blob/v2.9.1/aten/src/ATen/native/cuda/Indexing.cu#L963-L1115), [`Atomic.cuh`, 268-270](https://github.com/pytorch/pytorch/blob/v2.9.1/aten/src/ATen/cuda/Atomic.cuh#L268-L270), [`TensorAdvancedIndexing.cpp`, 995-1008](https://github.com/pytorch/pytorch/blob/v2.9.1/aten/src/ATen/native/TensorAdvancedIndexing.cpp#L995-L1008).

### N25

Mathematics with a proof in `Assumptions.md`; nothing is assumed. The same steps stand in J. R. Shewchuk (1997), [Theorems 6, 7, 17 and 18](https://people.eecs.berkeley.edu/~jrs/papers/robustr.pdf), who credits Dekker and Knuth. *Limit:* they leave out overflow and underflow (section 2.1 there). The limits of the row are the audit's own, and its proof covers them. The texts of Dekker and Knuth were not read.

### N26

The marks for "conjugate later" and "change the sign later".

- **Document.** PyTorch 2.9: [`torch.conj`](https://docs.pytorch.org/docs/2.9/generated/torch.conj.html) gives a view of the same memory and flips only the first mark. The example on the page of [`resolve_neg`](https://docs.pytorch.org/docs/2.9/generated/torch.resolve_neg.html) takes the imaginary part of a conjugated array and shows that it has the second mark.
- **Source**, nothing else sets the second mark. PyTorch 2.9.1: new arrays get it as "false" ([`TensorFactories.cpp`, 495-498](https://github.com/pytorch/pytorch/blob/v2.9.1/aten/src/ATen/native/TensorFactories.cpp#L495-L498)); copies carry it out ([`Copy.cu`, 358-363](https://github.com/pytorch/pytorch/blob/v2.9.1/aten/src/ATen/native/cuda/Copy.cu#L358-L363)); the other places work on inner copies ([`BatchLinearAlgebra.cpp`, 4000-4027](https://github.com/pytorch/pytorch/blob/v2.9.1/aten/src/ATen/native/BatchLinearAlgebra.cpp#L4000-L4027)) or are a private function that the program does not call ([`Module.cpp`, 2611-2612](https://github.com/pytorch/pytorch/blob/v2.9.1/torch/csrc/Module.cpp#L2611-L2612)). *Limit:* this is a search, not a promise. It went over the newest state of PyTorch; the lines found were then read at the tag 2.9.1.

### N27

A choice of the audit: the glue hands on the right thing. No library is involved.

### N28

A double made from bits.

- **Document.** [CUDA math API 13.0.1, casting intrinsics](https://docs.nvidia.com/cuda/archive/13.0.1/cuda-math-api/cuda_math_api/group__CUDA__MATH__INTRINSIC__CAST.html): `__hiloint2double` and `__longlong_as_double` reinterpret the bits.
- **Document.** The layout of a double: [Numerical Computation Guide, IEEE arithmetic](https://docs.oracle.com/cd/E19957-01/806-3568/ncg_math.html), table 2-4.

### N29

`fmax` with "not a number".

- **Document.** [CUDA math API 13.0.1, double functions, `fmax`](https://docs.nvidia.com/cuda/archive/13.0.1/cuda-math-api/cuda_math_api/group__CUDA__MATH__DOUBLE.html).

### N30

Fresh anonymous memory.

- **Document.** [mmap(2)](https://man7.org/linux/man-pages/man2/mmap.2.html): with address NULL the kernel chooses the place; with MAP_ANONYMOUS the memory is zero; only MAP_FIXED discards mappings that it overlaps. The program passes no address (`elimination/transport.py:35-36`).

### N31

Exact zeros of the library functions of the card.

- **Document.** [CUDA math API 13.0.1, double functions](https://docs.nvidia.com/cuda/archive/13.0.1/cuda-math-api/cuda_math_api/group__CUDA__MATH__DOUBLE.html): the entries of `sin`, `asin`, `asinh`, `log1p`, `sqrt`, `hypot`, `pow`, `acos`, `log`, `log2` name these values.

### N32

`ascontiguousarray` changes no number.

- **Document.** [NumPy 2.5, `numpy.ascontiguousarray`](https://numpy.org/doc/2.5/reference/generated/numpy.ascontiguousarray.html).

### N33

Neighbouring doubles, whole-number roots, finite numbers, the bits of a double.

- **Document.** Python 3.13, [`math`](https://docs.python.org/3.13/library/math.html): `nextafter`, `isqrt`, `isfinite`; [`struct`](https://docs.python.org/3.13/library/struct.html): "d" uses the format binary64 of IEEE 754 on every platform.
- **Document.** NumPy 2.5, [`nextafter`](https://numpy.org/doc/2.5/reference/generated/numpy.nextafter.html) and [`isfinite`](https://numpy.org/doc/2.5/reference/generated/numpy.isfinite.html); PyTorch 2.9, [`isfinite`](https://docs.pytorch.org/docs/2.9/generated/torch.isfinite.html), which says that a complex value is finite when both parts are.

## Rows P1 to P5

### P1

`-fmad=false` holds for what runs on the card.

- **Document**, the driver runs the machine code that `nvcc` made. [nvcc 13.0.1, `-arch`](https://docs.nvidia.com/cuda/archive/13.0.1/cuda-compiler-driver-nvcc/index.html#gpu-architecture-arch): with the name of a real card, here sm_90a, machine code for this card goes into the library. CUDA C++ Programming Guide 13.0, ["Application Compatibility"](https://docs.nvidia.com/cuda/archive/13.0.1/cuda-c-programming-guide/index.html#application-compatibility) and ["Just-in-Time Compilation"](https://docs.nvidia.com/cuda/archive/13.0.1/cuda-c-programming-guide/index.html#just-in-time-compilation): the driver loads machine code that fits the card, and translates the intermediate text (PTX) only where such code is missing. ["CUDA Environment Variables"](https://docs.nvidia.com/cuda/archive/13.0.1/cuda-c-programming-guide/index.html#cuda-environment-variables): only CUDA_FORCE_PTX_JIT and CUDA_FORCE_JIT make it translate anyway; both are off by default.
- **Document**, functions with the rounding in their name are never merged. [CUDA C++ Programming Guide 13.0, "Intrinsic Functions"](https://docs.nvidia.com/cuda/archive/13.0.1/cuda-c-programming-guide/index.html#intrinsic-functions): sums, differences and products of doubles of this kind are not merged into a fused operation; the fused operation, quotient and root of this kind are one operation of IEEE 754 each. PTX ISA of CUDA 13.0.1, [`add`](https://docs.nvidia.com/cuda/archive/13.0.1/parallel-thread-execution/index.html#floating-point-instructions-add), [`sub`](https://docs.nvidia.com/cuda/archive/13.0.1/parallel-thread-execution/index.html#floating-point-instructions-sub), [`mul`](https://docs.nvidia.com/cuda/archive/13.0.1/parallel-thread-execution/index.html#floating-point-instructions-mul): an operation that names its rounding is left alone when the text is improved.
- **Not needed**, what a second translation would do with plain signs. Plain signs on doubles stand only in `cells/kernels/sampled_bound.cu`, in exact constants, and in a test kernel that would fail. In `sampled_bound` the conclusions hold also if products and sums are merged; the four reasons stand on the page `Audit/cells/kernels/sampled_bound.md`. (By hand, one reader.)
- *A trial agrees* (29 December 2026, compiler and Python environment of the certified run). All 19 texts of the trial were built: the kernels of the program, samples of the generated ones, and one control text with plain signs. The list of what they contain, made over all texts together, names machine code only for sm_90a. With `-fmad=false` all 76,784 sums, differences, products and fused operations in the intermediate text of the program's kernels name their rounding; without the option 1,056 do not. Neither of the two variables was set.

### P2

No option comes in through a variable of `nvcc.profile`.

- **Fact of the certified run.** [nvcc 13.0.1, "NVCC Environment Variables"](https://docs.nvidia.com/cuda/archive/13.0.1/cuda-compiler-driver-nvcc/index.html#nvcc-environment-variables) names only variables that begin with NVCC_. No document speaks of PTXAS_FLAGS, CUDAFE_FLAGS and INCLUDES. *A trial with the compiler of the certified run shows that a value set before is kept and used, for all three.* So this is a real way in for an option, and the program does not look at these names. *Records of the certified run:* none of the three stands in the job files, the programs of the run folder, the outputs, the image or the start files of the user account, nor in the environment of the job as it was built up again for the trial. They are also not set in the shell from which the jobs are handed in, as it is today (29 December 2026); that shell is older than the run. *What is missing:* the run itself did not record its environment.
- *What hangs on it.* [`--ftz`](https://docs.nvidia.com/cuda/archive/13.0.1/cuda-compiler-driver-nvcc/index.html#ftz-true-false-ftz), [`--prec-div`](https://docs.nvidia.com/cuda/archive/13.0.1/cuda-compiler-driver-nvcc/index.html#prec-div-true-false-prec-div) and [`--prec-sqrt`](https://docs.nvidia.com/cuda/archive/13.0.1/cuda-compiler-driver-nvcc/index.html#prec-sqrt-true-false-prec-sqrt) concern single precision only, and [`--use_fast_math`](https://docs.nvidia.com/cuda/archive/13.0.1/cuda-compiler-driver-nvcc/index.html#use-fast-math-use-fast-math) adds only merging to them. The kernels of the program compute with doubles and whole numbers, so of these options only merging could change a number, and by [P1](#p1) it does no harm. What is left is another text that comes in through INCLUDES.
- *For another run:* clear the three variables before the start, or test them.

### P3

PyTorch asks cuBLAS for no shortened or emulated product of doubles.

- **Document.** cuBLAS 13.0.1. [`cublasMath_t`](https://docs.nvidia.com/cuda/archive/13.0.1/cublas/index.html#cublasmath-t) and [`cublasSetMathMode`](https://docs.nvidia.com/cuda/archive/13.0.1/cublas/index.html#cublassetmathmode): the default mode computes with at least as many digits and exponent bits as the type has; the shorter modes concern single precision. ["Floating Point Emulation"](https://docs.nvidia.com/cuda/archive/13.0.1/cublas/index.html#floating-point-emulation): emulation exists only for single precision and only on cards of capability 10.0 and 10.3; the H200 has 9.0. [PyTorch 2.9, notes on CUDA, TF32](https://docs.pytorch.org/docs/2.9/notes/cuda.html#tf32-on-ampere): this switch concerns single precision only.
- **Source**, which mode and which functions PyTorch 2.9.1 takes: the default mode, or TF32 if it is allowed ([`CublasHandlePool.cpp`, 309-317](https://github.com/pytorch/pytorch/blob/v2.9.1/aten/src/ATen/cuda/CublasHandlePool.cpp#L309-L317)); the usual functions for doubles and complex doubles ([`CUDABlas.cpp`, 1032](https://github.com/pytorch/pytorch/blob/v2.9.1/aten/src/ATen/cuda/CUDABlas.cpp#L1032), [1058](https://github.com/pytorch/pytorch/blob/v2.9.1/aten/src/ATen/cuda/CUDABlas.cpp#L1058)).

### P4

How cuBLAS forms a matrix product. For `@` and `einsum` of NumPy see [L19](#l19).

- **Document**, a complex product may come from three real ones. [cuBLAS 13.0.1, `cublasComputeType_t`](https://docs.nvidia.com/cuda/archive/13.0.1/cublas/index.html#cublascomputetype-t): the "pedantic" types also switch off such changes of the algorithm, and the way with three products is the example. So with the usual types it is allowed. The program does not ask for "pedantic". `Assumptions.md` counts both ways (bounds (C1) to (C3)); the pages of the lines of cuBLAS assume four real products, as part of the statement (B) (section 5, row "Matrix products").
- **Assumed, supported by trials** (we take this as an assumption): that each entry is a sum of its own rounded products in some order, and not made by a method of Strassen's kind, which mixes blocks. The document of cuBLAS does not name such methods. [Section 2.1.10](https://docs.nvidia.com/cuda/archive/13.0.1/cublas/index.html#gemm-algorithms-numerical-behavior) says only that some ways cut a product along the inner size and add the pieces. It does not follow from the definition of the product either: the [LAPACK Users' Guide](https://netlib.org/lapack/lug/node108.html) says that a fast library may use Strassen's method. cuBLAS has no public source. It cannot be avoided: the proofs compare the error of an entry with the product of the moduli of its own row and column, and a method that mixes blocks has no such bound.
- *What speaks for it.* A trial on a card H200 with the libraries of the certified run: four shapes, four real products, no mixed blocks.
- *A second trial, 29 December 2026, on a rented card T4* (driver 580.82.07, capability 7.5, 40 units; PyTorch 2.9.1+cu130, CUDA 13.0): 106 products of doubles chosen from the sizes and layouts of the three stages, and 15 others with three long sides (512 to 8192), the largest 8192 × 8192 × 8192 for real and 4096 × 4096 × 4096 for complex factors. The method is the one below under *What would settle it*, with both kinds of planted entries. No entry was wrong, and all complex products came from four real ones. Before, on 15 small shapes, the trial found every wrong method that was planted on purpose. As a control, one level of Strassen's method on the same factors spoiled entries in 113 of the 121 products. The other 8 had no control: 6 have a size 1, so the method cannot be used there, and 2 have too large a result. *Limits:* a trial, not a proof. The T4 is an older kind of card, and cuBLAS may choose its way by the kind of card. The 106 are a choice, not all products of the run. Some sizes of the certified run are not known on the machine where the list was made; there, values from the range were taken, not always its upper end (`bounds/second_model_suprema.py:366`: at most 200 harmonics in the main loop).
- *The trial for the products of the three stages, first part, 29 December 2026,* on one whole card H200 (132 units, driver 620.70.10; the libraries and the program of the certified run, on the data of the certified run). It covers unit 0 of the 91 units of the stage `cell_models`: 8143 cases of program line, type, sizes and layout (5946 different ones without the line), by the method below under *What would settle it*. All passed; the 28 complex cases came from four real products. The arrays that were computed again agree bit by bit with those of the run. Before, the trial found every wrong method that was planted on purpose, wherever the sizes allow such a method. Two readers who had not written the trial went through it and found no fault that touches this result. This trial did not try the other 90 units or the stages `bounds_second_model` and `holds`; for the certified run the check below covers them.
- *Published tests, opened on 29 December 2026.* [Demmel, Henry and others, How to grade the accuracy of the BLAS (2026), sections 3 and 5.3](https://arxiv.org/abs/2609.12307): in all their tests the product of doubles of cuBLAS kept the error of each entry within f(n)·ε times the entry of |A||B|, f(n) < n. This is the kind of bound that the pages use, and by a theorem of Miller (1975), which they cite, no method of Strassen's kind can keep it. *Limits:* these are tests, not a proof; real square matrices of the sizes 32 to 1024 only; version 13.3 on one card B200, not ours; they expect that cuBLAS cuts the inner size only above these sizes. [Schwarz and others, of NVIDIA (2025), section 6](https://arxiv.org/abs/2511.13778): for this product the growth of the error changes at n = 4096, which they take as a change of the algorithm; they do not say of which kind. So these papers speak for the point and do not settle it for the certified run.
- *For the certified run this is settled without a statement on the method.* Every number of every product that the recorder saw in the three stages was checked against a second sum with a proved error, all 108 units with a card passed, and the stored results are equal to the run's bit for bit (`checks/cublas/`). A second comparison of all 12,179,959,356,690 numbers, in ball arithmetic on processors, passed too (`checks/cublas_arb/`).
- *What a trial for another run would have to cover.* A trial for every product that the stages `bounds_second_model`, `cell_models` and `holds` hand to cuBLAS (`bounds/cell_polynomials.py:337`; `bounds/second_model_suprema.py:349, 350, 366, 496, 500`; `models/cell_models.py:223, 229, 231, 362, 488, 514, 573, 723, 724, 729`; `holds/enclosures.py:58, 304-305, 330, 332, 496, 509, 692, 709-711, 741`), with the same type, sizes and layout. All these lines enter a bound except `models/cell_models.py:362`: it gives only a tolerance, and any finite number is allowed there. *No bound of another stage uses a product of cuBLAS directly* (searched in the source by three readers, 29 December 2026; a search, not a proof). Elsewhere the library gives on the card only guesses that are enclosed or tested later (`arith/front.py:349-352`; `elimination/factor.py:65-125, 877-922, 1229-1238`; `cells/elimination.py`; `cells/band_closing.py`; `cells/cell_form.py`) or numbers of a test (`assembly/final_system.py:137-141`; `arith/fma_products.py:185` in the stage `ranges`; the stage `selftest`). The factors are small whole numbers with planted entries 2⁶⁰. If these stand in one row of the one factor and one column of the other, all entries away from this row and this column must be exactly the whole number. That finds a method that mixes rows or columns (Strassen). A method that adds pairs of inner places inside one row and one column (Winograd 1968) needs a second test: at some inner places the first factor is large and the second is 0, at others the other way round; then every entry must be exact. Such a trial has to run on the kind of card of that run. [cuBLAS promises the same bits](https://docs.nvidia.com/cuda/archive/13.0.1/cublas/index.html#results-reproducibility) for the same version, kind of card and number of units, as long as only one stream of the card is active (or each has its own workspace). So the answer would hold for that run.

### P5

`map` of a pool: order, and doubles between processes.

- **Document**, the order. Python 3.13: [`Pool.map`](https://docs.python.org/3.13/library/multiprocessing.html#multiprocessing.pool.Pool.map) is the parallel form of the [built-in `map`](https://docs.python.org/3.13/builtins/functions.html#map), which applies the function to one item after the other and yields the results. [`imap_unordered`](https://docs.python.org/3.13/library/multiprocessing.html#multiprocessing.pool.Pool.imap_unordered) is described as the way with an arbitrary order. The source of 3.13.5 agrees: the arguments are cut into numbered pieces ([`pool.py`, 471-498](https://github.com/python/cpython/blob/v3.13.5/Lib/multiprocessing/pool.py#L471-L498)), and each piece is written at its own place ([809-815](https://github.com/python/cpython/blob/v3.13.5/Lib/multiprocessing/pool.py#L809-L815)).
- **Source**, doubles arrive without change. Python 3.13.5: a double is written as its 8 bytes ([`_pickle.c`, 2243-2254](https://github.com/python/cpython/blob/v3.13.5/Modules/_pickle.c#L2243-L2254), [`floatobject.c`, 2262-2388](https://github.com/python/cpython/blob/v3.13.5/Objects/floatobject.c#L2262-L2388)), and the bytes go through a pipe ([`connection.py`, 202-206](https://github.com/python/cpython/blob/v3.13.5/Lib/multiprocessing/connection.py#L202-L206)). NumPy 2.5.5: an array is written as its raw bytes and read back by copying them ([`methods.c`, 1785-1863](https://github.com/numpy/numpy/blob/v2.5.5/numpy/_core/src/multiarray/methods.c#L1785-L1863), [2031-2235](https://github.com/numpy/numpy/blob/v2.5.5/numpy/_core/src/multiarray/methods.c#L2031-L2235)).

## Rows of sections 1 to 6 of `Assumptions.md`

### S1

Rounded arithmetic on the card. **Document.** [CUDA C++ Programming Guide 13.0, "Floating-Point Standard"](https://docs.nvidia.com/cuda/archive/13.0.1/cuda-c-programming-guide/index.html#floating-point-standard): all cards follow IEEE 754-2008 for binary numbers, with a list of exceptions; none of them touches sum, product, quotient, root and fused operation of doubles. ["Intrinsic Functions"](https://docs.nvidia.com/cuda/archive/13.0.1/cuda-c-programming-guide/index.html#intrinsic-functions): these operations with the rounding in the name. [PTX ISA of CUDA 13.0.1, integer instructions](https://docs.nvidia.com/cuda/archive/13.0.1/parallel-thread-execution/index.html#integer-arithmetic-instructions): whole numbers are computed modulo 2ⁿ.

### S3

The card and its streams. **Document**, CUDA C++ Programming Guide 13.0, one section for each entry of the table:

- *Exchange between 32 threads:* ["Warp Shuffle Functions"](https://docs.nvidia.com/cuda/archive/13.0.1/cuda-c-programming-guide/index.html#warp-shuffle-functions).
- *Numbering of threads, groups of 32:* ["Thread Hierarchy"](https://docs.nvidia.com/cuda/archive/13.0.1/cuda-c-programming-guide/index.html#thread-hierarchy), ["SIMT Architecture"](https://docs.nvidia.com/cuda/archive/13.0.1/cuda-c-programming-guide/index.html#simt-architecture).
- *Barriers and shared memory:* ["Synchronization Functions"](https://docs.nvidia.com/cuda/archive/13.0.1/cuda-c-programming-guide/index.html#synchronization-functions).
- *Atomic operations:* ["Atomic Functions"](https://docs.nvidia.com/cuda/archive/13.0.1/cuda-c-programming-guide/index.html#atomic-functions).
- *Order in a stream:* ["Streams"](https://docs.nvidia.com/cuda/archive/13.0.1/cuda-c-programming-guide/index.html#streams).
- *Size of the arguments of a kernel,* at most 32,764 bytes: ["Function Parameters"](https://docs.nvidia.com/cuda/archive/13.0.1/cuda-c-programming-guide/index.html#function-parameters).
- *Errors:* ["Standard Functions"](https://docs.nvidia.com/cuda/archive/13.0.1/cuda-c-programming-guide/index.html#standard-functions) in the [appendix on mathematical functions](https://docs.nvidia.com/cuda/archive/13.0.1/cuda-c-programming-guide/index.html#mathematical-functions-appendix-standard-functions), table for double precision. Sum, product, quotient, inverse, root and fused operation 0 ulp; `exp`, `log`, `log2`, `log1p`, `cosh` 1 ulp; `hypot`, `sin`, `cos`, `tan`, `asin`, `acos`, `atan`, `atan2`, `sinh`, `pow` 2 ulp; `asinh` 3 ulp. The distance is taken from the correctly rounded result. **The guide says that these numbers come from tests and are not guaranteed.**

### S4-monitor

A function of PyTorch made of several operations reaches the monitor as these operations. **Document.** [PyTorch 2.9, "Extending PyTorch", section on the native API](https://docs.pytorch.org/docs/2.9/notes/extending.html#extending-torch-native-api): functions that are only put together from others are taken apart before the handler is asked; the handler never sees the function itself. The note does not say under which names the parts arrive. This does no harm: the monitor counts every name that is not on its lists as an event (`arith/range_monitor_torch.py:399-400`).

### S5-entries

NumPy, sums, products and quotients entry by entry: one rounding. **Source.** NumPy 2.5.5, [`loops_arithm_fp.dispatch.c.src`, 100-178](https://github.com/numpy/numpy/blob/v2.5.5/numpy/_core/src/umath/loops_arithm_fp.dispatch.c.src#L100-L178): one operation of the processor for each entry; a quotient by one number is divided too, not multiplied with the inverse. **Document**, that one operation of C on doubles is the one of IEEE 754: [C11, draft N1570, F.3](https://port70.net/~nsz/c/c11/n1570.html#F.3). For PyTorch see [L5](#l5) and [N12](#n12).

### S5-maximum

- **Document**, NumPy 2.5: [`maximum`](https://numpy.org/doc/2.5/reference/generated/numpy.maximum.html) and [`max`](https://numpy.org/doc/2.5/reference/generated/numpy.max.html) hand on "not a number".
- PyTorch: see [L6](#l6).
- `torch.equal` of an array with itself. **Document.** [PyTorch 2.9, `torch.equal`](https://docs.pytorch.org/docs/2.9/generated/torch.equal.html): arrays with "not a number" are never equal; the example compares an array with itself. **Source** of 2.9.1 for arrays on the processor: it still looks at the entries ([`ReduceOps.cpp`, 2286-2316](https://github.com/pytorch/pytorch/blob/v2.9.1/aten/src/ATen/native/ReduceOps.cpp#L2286-L2316)). **Warning:** on the card it answers "true" for the same memory without looking ([`Equal.cpp`, 33-43](https://github.com/pytorch/pytorch/blob/v2.9.1/aten/src/ATen/native/cuda/Equal.cpp#L33-L43)), against the document. The program does not use it that way at `cells/columns.py:32, 38`.

### S5-places

`tril`, `diag`, `conj`, `mH`.

- **Document.** PyTorch 2.9: [`torch.tril`](https://docs.pytorch.org/docs/2.9/generated/torch.tril.html), the lower triangle is kept and all other places are 0; [`torch.diag`](https://docs.pytorch.org/docs/2.9/generated/torch.diag.html); [`torch.conj`](https://docs.pytorch.org/docs/2.9/generated/torch.conj.html); [`torch.adjoint`](https://docs.pytorch.org/docs/2.9/generated/torch.adjoint.html) and [`Tensor.mH`](https://docs.pytorch.org/docs/2.9/tensors.html#torch.Tensor.mH), rows and columns exchanged and entries conjugated.
- **Source**, the same for ±∞ and "not a number". PyTorch 2.9.1: `tril` writes the entry itself or the number 0, without arithmetic ([`TriangularOps.cu`, 85-102](https://github.com/pytorch/pytorch/blob/v2.9.1/aten/src/ATen/native/cuda/TriangularOps.cu#L85-L102)); the conjugate changes the sign of the imaginary part ([`UnaryComplexKernels.cu`, 67-97](https://github.com/pytorch/pytorch/blob/v2.9.1/aten/src/ATen/native/cuda/UnaryComplexKernels.cu#L67-L97)).

### S5-sum

`sum` of PyTorch.

- **Source**, n − 1 rounded additions in some order. PyTorch 2.9.1. Card: [`ReduceSumProdKernel.cu`, 30-33](https://github.com/pytorch/pytorch/blob/v2.9.1/aten/src/ATen/native/cuda/ReduceSumProdKernel.cu#L30-L33), [`Reduce.cuh`, 590-685](https://github.com/pytorch/pytorch/blob/v2.9.1/aten/src/ATen/native/cuda/Reduce.cuh#L590-L685); each step is one addition, the start is 0, and partial sums are joined by additions. Processor: [`SumKernel.cpp`, 346-460](https://github.com/pytorch/pytorch/blob/v2.9.1/aten/src/ATen/native/cpu/SumKernel.cpp#L346-L460), additions and nothing else. Adding an exact 0 does not round. No document says it.
- **Source**, without entries the result is set to 0: [`ReduceOps.cpp`, 1229-1231](https://github.com/pytorch/pytorch/blob/v2.9.1/aten/src/ATen/native/ReduceOps.cpp#L1229-L1231).
- Between cards: [N5](#n5).

### S5-mean

`mean` of PyTorch over one axis, real doubles.

- **Source**, on the card: the entries are added as for `sum`, and the result is multiplied with the number of results divided by the number of entries, one rounded quotient. PyTorch 2.9.1: [`ReduceMomentKernel.cu`, 40-45](https://github.com/pytorch/pytorch/blob/v2.9.1/aten/src/ATen/native/cuda/ReduceMomentKernel.cu#L40-L45), [`SharedReduceOps.h`, 162-176](https://github.com/pytorch/pytorch/blob/v2.9.1/aten/src/ATen/native/SharedReduceOps.h#L162-L176). No document says it.
- **Source**, on the processor: sum, then a quotient by the number of entries, [`ReduceOps.cpp`, 1414](https://github.com/pytorch/pytorch/blob/v2.9.1/aten/src/ATen/native/ReduceOps.cpp#L1414).

### S5-products

Matrix products: cuBLAS [P3](#p3) and [P4](#p4); `@` and `einsum` of NumPy [L19](#l19); `@` and `einsum` of PyTorch on the card [L15](#l15) and [L2](#l2). **Document**, for the error of a complex product formed from three real ones, a courtesy: N. J. Higham (1992), [section 2, (2.2) to (2.4)](https://eprints.maths.manchester.ac.uk/348/1/0613043.pdf). For whole products he has the factor n+4, the same as in (C1). He treats one of the 12 ways; the bounds (C1) to (C3) for all 12 and in any order are the audit's own, with a proof in `Assumptions.md`.

### S5-arb

Arb: every ball contains the exact result; a comparison is true only if it holds for all points. **Document.** FLINT 3.6.0, [`arb.h`](https://github.com/flintlib/flint/blob/v3.6.0/doc/source/arb.rst#L6-L12) and ["Using ball arithmetic"](https://github.com/flintlib/flint/blob/v3.6.0/doc/source/using.rst#L11-L28): the result contains the exact result for every choice of points in the balls that go in. [Comparisons](https://github.com/flintlib/flint/blob/v3.6.0/doc/source/arb.rst#L731-L754): 1 only if the relation holds for all points of both balls. [python-flint 0.9.0, "General concepts"](https://python-flint.readthedocs.io/en/stable/general.html): the same for its operations and signs. FLINT names its own conditions: doubles as in IEEE 754, a compiler without unsafe options; and it says that mistakes are possible ([`issues.rst`, 142-215](https://github.com/flintlib/flint/blob/v3.6.0/doc/source/issues.rst#L142-L215)). For the midpoint see [L3](#l3).

### S5-c-library

Errors of the C library: [L7](#l7) and [L10](#l10).

### S5-longdouble

`longdouble` of NumPy has 64 binary digits. **Document.** [NumPy 2.5, "Extended precision"](https://numpy.org/doc/2.5/user/basics.types.html#extended-precision): it is the `long double` of the C compiler; on x86 that is the format of 80 bits, which has 64 binary digits. The program tests it too.

### S6

Python and storage. **Document.**

- [Python 3.13, "Numeric Types"](https://docs.python.org/3.13/builtins/stdtypes.html#numeric-types-int-float-complex): whole numbers have no limit of size. [`fractions.Fraction`](https://docs.python.org/3.13/library/fractions.html#fractions.Fraction): a fraction made from a double has exactly the value of the double.
- `repr` and back: [Python 3.13, tutorial on floating-point numbers](https://docs.python.org/3.13/tutorial/floatingpoint.html) and ["What's New in Python 2.7"](https://docs.python.org/3.13/whatsnew/2.7.html).
- Files .npy hold the numbers in their binary form, with type, shape and order of the bytes: [NumPy 2.5, `numpy.lib.format`](https://numpy.org/doc/2.5/reference/generated/numpy.lib.format.html).
- `float.fromhex` (page `Audit/data/exact.md`): the [document](https://docs.python.org/3.13/builtins/stdtypes.html#float.fromhex) says that it returns the number that the text names. **Source**, that a text with too many digits gives the nearest double: Python 3.13.5, [`floatobject.c`, 1455-1512](https://github.com/python/cpython/blob/v3.13.5/Objects/floatobject.c#L1455-L1512). Nothing rests on it.

### Conformity-geometry

The errors of NumPy's Gauss points, of `cholesky` and of `solve` in comparison 8 of `count/conformity_geometry.py`. **Not needed:** no bound rests on this comparison. No document gives the errors: NumPy 2.5 says of [`leggauss`](https://numpy.org/doc/2.5/reference/generated/numpy.polynomial.legendre.leggauss.html) that it was tested only up to degree 100, and the pages of [`cholesky`](https://numpy.org/doc/2.5/reference/generated/numpy.linalg.cholesky.html) and [`solve`](https://numpy.org/doc/2.5/reference/generated/numpy.linalg.solve.html) name no accuracy.

## Books, papers and other texts

None of these is an assumption: the pages prove what they use, or the text is a theorem of mathematics.

- F. Piazzon, M. Vianello, "A note on total degree polynomial optimization by Chebyshev grids", 13 June 2017. [Text of the authors](https://www.math.unipd.it/~marcov/pdf/opticheb.pdf). Used: Proposition 1, Remark 1 ([N10](#n10)).
- M. Vianello, "Global polynomial optimization by norming sets on sphere and torus", 12 February 2018. [Text of the author](https://www.math.unipd.it/~marcov/pdf/optisphere.pdf). Used: (5) ([N10](#n10)).
- T. Erdélyi, [arXiv:2001.08151v2](https://arxiv.org/abs/2001.08151). Used: Lemma 3.6, the lemma of M. Riesz: near a point θ₀ of largest modulus |T(θ)| ≥ |T(θ₀)|·cos(n(θ−θ₀)), as long as |θ−θ₀| ≤ π/(2n) (`Audit/orbit/suprema.md`).
- S. Kalmykov, B. Nagy, V. Totik, "Bernstein- and Markov-type inequalities", [arXiv:2104.02348v2](https://arxiv.org/abs/2104.02348). Used: (1) and (14) ([N10](#n10)).
- Encyclopedia of Mathematics, ["Markov inequality"](https://encyclopediaofmath.org/wiki/Markov_inequality).
- J. R. Shewchuk, "Adaptive Precision Floating-Point Arithmetic and Fast Robust Geometric Predicates", Discrete Comput. Geom. 18 (1997), 305-363. [Text of the author](https://people.eecs.berkeley.edu/~jrs/papers/robustr.pdf). Used: Theorems 6, 7, 17, 18 ([N25](#n25)).
- N. J. Higham, "Stability of a method for multiplying complex matrices with three real matrix multiplications", SIAM J. Matrix Anal. Appl. 13 (1992), 681-687. [Open copy, MIMS EPrint 2006.169](https://eprints.maths.manchester.ac.uk/348/1/0613043.pdf) ([S5-products](#s5-products)).
- F. Johansson, M. Mezzarobba, [arXiv:1802.03948v2](https://arxiv.org/abs/1802.03948). Used: the way of the Gauss rules in Arb ([L4](#l4)); Proposition 3 has bounds for the first two derivatives of Legendre polynomials on [−1, 1].
- L. N. Trefethen, *Approximation Theory and Approximation Practice*, SIAM. Texts of [chapter 8](https://www.chebfun.org/ATAP/chap8.m) (Theorem 8.1: size of Chebyshev coefficients; Theorem 8.2, (8.3): interpolation in n+1 Chebyshev points errs by at most 4Mρ⁻ⁿ/(ρ−1); `Audit/orbit/tables.md`) and [chapter 19](https://www.chebfun.org/ATAP/chap19.m) (Theorem 19.3, (19.8): the Gauss rule with n+1 points errs by at most (64/15)Mρ⁻²ⁿ/(ρ²−1); compare `Audit/defect/projected.md`).
- NIST Digital Library of Mathematical Functions, version 1.2.9. Gauss rules: [3.5(v)](https://dlmf.nist.gov/3.5#v), zeros [18.2(vi)](https://dlmf.nist.gov/18.2#vi) and [18.16](https://dlmf.nist.gov/18.16). Legendre and Jacobi polynomials: size [18.14](https://dlmf.nist.gov/18.14) with [18.6](https://dlmf.nist.gov/18.6), sum [18.5](https://dlmf.nist.gov/18.5), differential equation [18.8](https://dlmf.nist.gov/18.8). Inequalities of Cauchy and Schwarz, Hölder, Minkowski: [1.7](https://dlmf.nist.gov/1.7). Parseval's formula: [1.8](https://dlmf.nist.gov/1.8). Chinese remainder theorem: [27.15](https://dlmf.nist.gov/27.15).
- J. Dolbeault, M. J. Esteban, A. Figalli, R. L. Frank, M. Loss, [arXiv:2209.08651v5](https://arxiv.org/abs/2209.08651), Introduction: the sharp constant of the Sobolev inequality. For three dimensions it is the number S₃ of `Audit/final.md` (calculated by the reader: 0.42726 in the form used there). For a vector field apply it to its length.
- O. Costin, V. Maz'ya, [arXiv:math/0703116v2](https://arxiv.org/abs/math/0703116), (1.1): Hardy's inequality for smooth vector fields; in three dimensions the factor is 4. `Audit/adjoint/adjoint_defect.md` needs more and proves it itself.
- C11: the committee's draft N1570, read in [this copy](https://port70.net/~nsz/c/c11/n1570.html).

**Not read, so not cited as read:** H. Ehlich and K. Zeller (1964), T. J. Dekker (1971), D. E. Knuth, *The Art of Computer Programming*, vol. 2, M. Riesz (1914), and the literature on B-splines (de Boor, Cox, Ramshaw). The pages prove what they use of them.
