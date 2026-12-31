# Format 3 of the exported products (`nsbn-cublas-3`)

Written by the exporter (`cublas_export.py`, `cublas_export_hook.py`), read by the checker (`cublas_arb.jl`).
The checker refuses everything that is not exactly as below. "Refused" means: no result is written, the bundle stays in the queue, `OUT/errors` gives the reason, and the summary cannot say PASSED on the piece that holds it. A later whole execution of the unit may pass; the summary then prints a `NOTE` for each file of `errors` that it finds. A bundle of any other format is refused.

The proofs of the checker's rules are in [PROOFS.md](PROOFS.md). `cublas_checked.py` is in [../cublas](../cublas).

## 1. Folders

    OUT/queue/<bundle>.tmp/       being written; the checker does not look at it
    OUT/queue/<bundle>/           complete (renamed); exactly two files: head.txt and data.bin
    OUT/pieces/<piece>.txt        written at the end of a unit
    OUT/claims, results, failed, errors        made by the checker

A bundle's name is used once and never again. One piece = one execution of one unit on a card.

## 2. data.bin

Doubles of 8 bytes, little-endian, nothing else. The arrays stand one after the other **without a gap**, in the order of the `data` lines. The size of the file is the sum of their sizes. The checker reads the arrays in place (`mmap`).
Each array is in row-major order. A complex number is two doubles, real part first.

| array | shape |
|---|---|
| A | (pairs, M, kept) |
| B | (pairs, kept, N) |
| C | (pairs, M, N) |

These are the shapes of `lifted` in `cublas_checked.py`, but **A and B hold only the places kept** (section 4). C is always whole.

## 3. head.txt

ASCII. Every line ends with one newline (byte 10). No empty line, no other white space than single spaces. Whole numbers are decimal, without sign and without leading zeros. The lines stand in this order, each field in this order:

    format nsbn-cublas-3
    stage <bounds_second_model | cell_models | holds>
    unit <unit>
    piece <piece>
    bundle <name of the folder>
    file name=data.bin bytes=<size of data.bin>
    call line=<file>:<number> n=<n> op=<op> type=<type> pairs=<p> M=<M> K=<K> N=<N> J=<J> kept=<k> places=<list> A=<id> B=<id> C=<id>
    data id=<id> offset=<bytes> bytes=<bytes> sha256=<64 hex digits, small letters>
    end calls=<number of call lines> arrays=<number of data lines>

At least one `call` line; all `call` lines come before all `data` lines.

| field | meaning | the checker refuses |
|---|---|---|
| `line` | place in the program, as `info["line"]` that `cublas_checked.py` hands to its after-check module | (a line outside the table is a **failed** call) |
| `n` | number of the call on this line in this unit, from 1 | the same `line` and `n` twice in a head |
| `op` | `mm`, `bmm`, `mv`, `dot` | `pairs` not 1 if not `bmm`; N not 1 for `mv`; M or N not 1 for `dot` |
| `type` | `real` or `complex` | any other word |
| `pairs` `M` `N` | shape of the call, each at least 1 | 0 |
| `K` | inner size **of the call that cuBLAS got**, before any place is left out | 0; K smaller than `kept` or not above the largest place |
| `J` | real products in one part of one number, **as the card check counted them** (`info["J"]`), not worked out by the writer | J not equal to K (real) or 2K (complex) |
| `kept` | number of places kept, 1 to K | not the length of the list |
| `places` | `all`, or the list of the places kept | see section 4 |
| `A` `B` `C` | ids of the arrays; one array may serve several calls | an unknown id; a size that does not fit |
| `id` | `d1`, `d2`, ... in the order of the lines | a gap; an array that no call uses |
| `offset` | first byte of the array; the first is 0, each next one is the end of the one before | anything else |
| `bytes` | 8 x number of doubles | |
| `sha256` | of the bytes of the array **as written** | a sum that is not that of the bytes read |

A `J` above the largest J of the program's page for this line is not a fault of the head. It is a **failed** call.

**The bound uses `J`, never `kept`.**

## 4. Places kept (rule Z)

A *place* is a value k = 0, 1, ..., K-1 of the inner index, for all pairs of the call together. It may be left out only if

1. **every** number of A and B of the call is finite, in all pairs, also at the places left out, and
2. A is 0 at k for all pairs and rows, **or** B is 0 at k for all pairs and columns (for a complex number: both parts 0; -0.0 counts as 0). The writer asks this of the bits (all bits but the sign are 0), not by a comparison of numbers.

If one number of A or B is not finite, `places=all`. If all places could go, place 0 is kept. The writer need not leave out anything: `all` is always allowed.

`places`:
- `all` if and only if `kept` = K.
- Otherwise the kept places in ascending order, counted **from 0**, as numbers and ranges with commas: `0-3,7,9-12`. A range `a-b` has a < b. Ranges are as long as possible: after a part that ends at b, the next one begins at b+2 or later.
- Refused: a place twice, not in order, K or above, a range that could be joined with its neighbour, another number of places than `kept`.

The checker **cannot see** what was left out. That the left-out places were zero, and all numbers finite, rests on the writer, like the claim that A, B and C are the arrays of the card. What the checker does:
- It refuses a head with places left out if a number of A or B in the file is not finite.
- A place left out by mistake, which was not zero, changes the sum. Its numbers then fail if the change is above the bound.
- It leaves out zero places once more by itself, after a complex product is split into real ones. This changes no head, no J and no verdict.

## 5. The piece record

`OUT/pieces/<piece>.txt`, written only when the unit's `stage.run` has finished, first under the name `<piece>.txt.tmp`, synced, then renamed. The lines:

    format nsbn-cublas-3
    stage <stage>
    unit <unit>
    script <sum>+<sum>    checked <sum>    package <sum>       (three lines: the two export files, the card check, the program)
    piece <piece>
    bundle name=<bundle> head_sha256=<sum of head.txt>                            one for each complete bundle
    line line=<file>:<number> calls=<c> numbers=<z> exported=<list>               one for each line of the program seen
    notexported line=<file>:<number> calls=<list> reason=<words_with_underscores>
    compare <key=value ...>
    memory mode=<mode> errors=<count>
    problem <text>
    clean <0 | 1>
    finished 1

- `calls`: calls of this line in this execution, also those not exported, as the card check counted them.
- `numbers`: numbers of C in all these calls (a complex entry has two), as the card check counted them (the sum of `verdict["numbers"]`). The summary compares it with the numbers that Arb judged. So a wrong M, N or pairs in a head is seen.
- `exported` and `calls` of `notexported`: call numbers from 1, as `1-3,7`.
- The summary settles a unit only by **one** piece with `clean 1`, `memory mode=Enabled errors=0` and `finished 1`, all of whose calls are in passed bundles with the same sum of `head.txt`.
- A piece with a `notexported` line or `package not_read` never settles its unit (another, whole piece may). A `problem` line beside `clean 1` is a `PROBLEM` of the summary.
- The summary asks that every result was made by this very checker and packages (the `made` line), and asks the `J` of each call of the table once more.

## 6. The result of the checker

`OUT/results/<bundle>.txt`: synced to disk before the bundle is deleted.

    format nsbn-cublas-3
    bundle name=<bundle> head_sha256=<sum>
    stage <stage>
    unit <unit>
    piece <piece>
    made script=<sum> arblib=<version> flint_jll=<version> julia=<version> checker=4
    method name=<auto|cut|dot|long|mat> columns=<c> inner=<i> rows=<r> balls=<b> product=<whole|arb>
    call line=.. n=.. op=.. type=.. J=.. K=.. kept=.. places=.. entries=.. numbers=.. passed=.. equal=.. quick=.. sums=.. again=.. accepted=.. failed=.. untested=.. above=<0|1> table=<0|1> products=.. cut=.. dot=.. long=.. mat=.. seconds=..
    why line=.. n=.. <text>
    end calls=<number> status=<PASS|FAIL>

- `places`: places that were still used after the checker's own rule Z, added over all pairs and parts. `products`: `places` x M x N.
- `passed` = `equal` (C is the exact sum) + `quick` (rule Q) + `sums` (S was formed, or a lower bound of it: rule L).
- `again`: those of `sums` that were decided only by the second try at 4400 bits.
- `accepted`: not finite, and possible for IEEE arithmetic. `numbers` = passed + accepted + failed + untested.
- `cut`, `dot`, `long`, `mat`: numbers of the blocks for which each way was chosen (PROOFS.md, section 4). `seconds`: time of the call, with the SHA-256 of its arrays.

## 7. Example of a call line

A call of line 724 with 1130 places, 5 of them kept:

    call line=models/cell_models.py:724 n=17 op=mm type=real pairs=1 M=93972 K=1130 N=3 J=1130 kept=5 places=12-14,90,407 A=d1 B=d2 C=d3

A has 93972 x 5 doubles, B has 5 x 3, C has 93972 x 3. The bound is |C - sum| < (1130 + 1/20) 2^-53 S.
