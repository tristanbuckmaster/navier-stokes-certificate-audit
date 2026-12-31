# Every matrix product of the three stages, compared in ball arithmetic

The second check of the products of cuBLAS in the stages `bounds_second_model`, `cell_models` and `holds`. The stages are computed again on the card by the script of [the first check](../cublas/README.md); the factors and results of every product are written out; `cublas_arb.jl` (version 4 of the checker) compares **every** number on processors with an enclosure of the exact sum in ball arithmetic (Arb, part of FLINT, through the Julia package Arblib). The reference does not use the card. The public explanation is `CUDA.md` at the top of this repository (sections (c) and (d)).

## Files

| file | what it is | SHA-256 |
|---|---|---|
| `cublas_arb.jl` | the checker | here `5a6185d29e52d8aa615b0a46e93643db482f7af5c034d39473989152433a3a5b`; the file that is run: `7d4455c17f37046c12c07c206e73016052f044f5b6b2de275e681c45c065712f` |
| `cublas_export.py` | writes the products into bundles, on the card side; byte for byte | `38ef9535b594214384a14c075259465db06108f2ebeb352e85f20c4076906982` |
| `cublas_export_hook.py` | the module that the card check calls after each product; byte for byte | `d7657c4ffbdd8ba725b69bdf32e8cca26b9cfabd3452faafb38a144db1b563a3` |
| [PROOFS.md](PROOFS.md) | what is tested, each rule with its proof and the lines of the checker | |
| [FORMAT.md](FORMAT.md) | the folders, bundles, piece records and result files | |

The published checker differs from the file that is run in comments only; where its comments point to working notes for the proofs, read `PROOFS.md`. The syntax trees, without line numbers, are equal. The checker writes its own checksum into each result, so results of the two files do not mix in one summary.

The card check of the full comparison is the version of `cublas_checked.py` with SHA-256 `835666212e4c906e70488e217a642637a68cbd4fd8b11dcb2027d01ab11885de`; the file in [../cublas](../cublas/cublas_checked.py) is that version with the test of the diagonal at line 741 added and the words of some comments and docstrings changed. The job scripts that copy the files to a machine, start the card processes and the checkers and watch them are not here. They decide no number: the verdict on the numbers is that of the `summary` command.

## What is tested

For one number C (a real or imaginary part) with real products x_k·y_k, k = 1 .. J, and S the sum of their moduli:

    |C − Σ x_k y_k| < (J + 1/20)·2⁻⁵³·S      (+ J·2⁻¹⁰⁷⁵ on the lines with an allowance)

The test is strict; where S = 0 a number passes exactly if C = 0. J is that of the whole call. A number that is not finite is accepted only as the rule of the first check allows. The table `TABLE` in the checker says for each program line which allowance it has and the largest J of its page; a larger J, or a line not in the table, does not pass. Line `models/cell_models.py:362` only makes a proposal: it is reported, nothing is asked.

The steps for one number:

1. A ball T that contains C − Σ x_k y_k, with 128 bits. All doubles enter Arb exactly. Large products may be formed from factors cut to whole numbers; what is cut off goes into the radius.
2. If T is so small against C that the inequality follows, the number passes.
3. Otherwise S is enclosed too, and the number passes if the inequality is certainly true.
4. Otherwise T and S are formed again at 4400 bits, where no operation on these numbers rounds. A finite number whose factors are finite fails only here.

A finite number with a factor that is not finite in its row or column fails at once.

The shortcuts, by the names used in the code:

| rule | statement |
|---|---|
| Z | a place of the inner index may be left out if all numbers of both factors are finite and all of one factor are 0 there; J stays that of the call |
| B | a call may be cut into blocks of rows, columns and places; a sum of balls contains the sum |
| Q | if t ≥ \|T\|, c ≤ \|C\| and (20·2⁵³ + 20J + 1)·t < (20J + 1)·c, the number passes. Reason: S ≥ \|Σ x_k y_k\| ≥ c − t |
| C | factors cut toward 0 to whole numbers, with a bound for what was cut off |
| D | T from the product of the cut factors, with that bound added to the radius |
| L | a lower bound of S from factors cut to 27 bits may take the place of S |

The proofs of these rules, the bound for the cut, the count of bits at 4400 bits, the numbers that are not finite and the properties of Arb that are used are in [PROOFS.md](PROOFS.md). The proofs are by hand, not in Lean. The self-test compares verdicts with exact whole numbers.

## What a pass rests on

- Arb and FLINT are right, including any routine in double precision that FLINT calls for whole numbers small enough to be added exactly; so are Julia and the processor.
- The rules above, as coded ([PROOFS.md](PROOFS.md)).
- The factors are exported completely and the results as cuBLAS returned them. The checker verifies the SHA-256 of every array and the counts, but cannot see a place that was left out wrongly.
- A unit counts only if one execution of it was clean (its stored arrays equal to those of the run), and all its calls are in passed bundles. That is what `summary` asks.

## How to run it

Julia 1.12.6 with a project that holds Arblib 1.7.0 and the standard libraries SHA, Printf, Random, Mmap and Libdl:

    julia -t 1 --project=PROJECT cublas_arb.jl selftest list
    julia -t 1 --project=PROJECT cublas_arb.jl selftest all
    julia -t 1 --project=PROJECT cublas_arb.jl check OUT [--job NAME] [--keep] [...]
    julia -t 1 --project=PROJECT cublas_arb.jl summary OUT --expect cell_models=91,holds=6,bounds_second_model=11

`selftest all` needs no card and no data: on one processor about two minutes and 2.3 GB of memory. It puts numbers at and around the bound, wrong numbers, damaged files and wrong headers through every way of the checker. It passed on the published file (Arblib 1.7.0, Julia 1.12.6, without a card); its last line is `SELFTEST ALL AS WANTED`.

The other commands need exported bundles, so the program, its data, a finished run and a card. To export, put `../cublas/cublas_checked.py` in a folder F, the two export files in F/arb, write F/arb/arb_settings.json (its seven entries are listed at the head of the hook), and call

    python3 -B F/cublas_checked.py DATA WORK PROGRAM --stage NAME --units I:I+1 --after-check F/arb/cublas_export_hook.py

This layout has not been run on a card from this repository. With two made-up products handed to the export hook on a processor, beside the file of `../cublas`, the bundles were written and read: `check` passed them, and refused a number changed by a factor 1 + 10⁻¹⁰.

The names of bundles and pieces, and so the result files and the output of `check`, contain the name of the machine.

## How to read the output

- `check` writes one file `results/<bundle>.txt` in OUT, with one `call` line for each product: the numbers, how many passed by which step (`equal`, `quick`, `sums`), how many needed 4400 bits (`again`), `accepted` (not finite), `failed`, `untested`; `why` lines for what did not pass; the last line `status=PASS` or `FAIL`. A bundle with a failed number is moved to `failed/`. An error is not a result: the bundle stays and `errors/` says why. Exit 0: all passed; 1: a number failed or an error; 2: wrong use; 3: nothing wrong seen, but nothing tested or bundles claimed by another process.
- `summary` prints one line for each program line, then `PROBLEM:` lines, and last `ARB CHECK PASSED for ...` or `ARB CHECK NOT SETTLED for ...`. With fewer units than the three stages have, a pass says `THIS IS NOT THE WHOLE OF P4` (P4 is the assumption on cuBLAS in `Audit/Common/Assumptions.md`).

## What it does not show

- Anything on cuBLAS in general, or for other data, versions, cards or sizes.
- Anything directly on the products of the original run: they were not kept. The link is that the recomputation reproduces the stored arrays bit for bit, which does not prove that every intermediate product was equal.
- The sign of a diagonal number at `holds/enclosures.py`, line 741, where S is about J·2⁻¹⁰⁷⁵ or smaller. Only the first check tests it.
- Independence from the first check in everything: both use the same script to run the stages.

## Result for the certified run

The check passed for all 108 units on 31 December 2026. Every number was compared; the inequality held for each.

| stage | card units passed | program lines with a product | products | numbers compared | outside the bound | not settled |
|---|---|---|---|---|---|---|
| `bounds_second_model` | 11 of 11 | 6 | 442,225 | 8,507,446,086,618 | 0 | 0 |
| `holds` | 6 of 6 | 10 | 790,561 | 2,471,333,260,560 | 0 | 0 |
| `cell_models` | 91 of 91 | 10 | 403,341 | 1,201,180,009,512 | 0 | 0 |
| all | 108 of 108 | 26 | 1,636,127 | 12,179,959,356,690 | 0 | 0 |

A complex entry counts as two numbers. Lines 304 and 305 of `holds/enclosures.py` are counted as two here and as one place in the table of the first check. No number had to be accepted as not finite. The figures include `models/cell_models.py:362`, of which nothing is asked; its numbers passed too. The run used the files whose SHA-256 are in the table at the top of this page (for the checker, the one that runs), Arblib 1.7.0 and Julia 1.12.6.
