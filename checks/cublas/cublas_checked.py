"""P4 for the certified run without a statement on cuBLAS: compute the three stages again and check every product.

python3 -B cublas_checked.py DATA WORK PROGRAM [--stage NAME [--units FIRST:END]] [--after-check MODULE_FILE]
python3 -B cublas_checked.py --selftest            (NumPy only, no card, made-up sizes)

DATA     the data of the certificate (the folder that holds orbit/ and count/)
WORK     the output folder of the run (the three stages must be in it, with their arrays)
PROGRAM  the folder nsorbit, or the folder that holds it
--stage  only one of bounds_second_model, cell_models, holds (default: all three, in this order)
OPENBLAS_CORETYPE is set to HASWELL by the script, as in the run.
--units  only these units of the stage (to cut the work into several jobs); the end says what was covered
         (holds: the six units that use a card; "columns" uses none and is taken out before --units is applied)
--after-check MODULE_FILE  after each checked call, hand copies of A, B, C and the verdict to after_check of that file
         (HOOK.md). Nothing that the file does or raises changes the check, the verdict or the exit code.

It only reads DATA, WORK and PROGRAM. It writes nothing there and deletes nothing. It makes one folder of its own on
the node ($TMPDIR or /tmp) for the compiled libraries (a copy of WORK/build) and for the caches, and leaves it there.
One card. Each unit runs in a process of its own, one after the other.

Exit 0: passed. Exit 1: not settled. Exit 2: the check itself does not work on this machine.

What it does (design: CHECKED_DESIGN.md).
Each unit is run by the program's own stage.run. A recorder sees every mm, bmm, mv and dot that PyTorch hands to
cuBLAS (`@`, matmul and einsum arrive there as these four). cuBLAS computes C. Then a reference h + e of the same
product is formed without cuBLAS, with a proved error, and every number of C is tested:
    |C - sum| <= (J + 0.05) u S + allowance,     C = 0 if S = 0,     all factors finite if C is finite.
    C = -infinity only if one of the J products is below 0.
u = 2^-53. "sum" is the exact sum of the J real products of one part (real or imaginary) of the entry, S the sum of
their moduli. J = K for real factors, 2K for complex ones. The allowance for losses near 0 is J * 2^-1075 on the
lines where no range monitor is on, and 0 on the others (table RULES). Then C goes on to the program unchanged.
The table also holds the largest J that the page of each line counts with. A call with a larger J does not pass. At
bounds/cell_polynomials.py:337 the two J of a unit must together be at most 100.
The store of the stage is replaced: it reads WORK, writes nothing, and compares all that the unit would store (arrays
and summaries) with the run's files, bit by bit.
If all passes, the run's files are the results of a computation in which every product of cuBLAS was checked.
Nothing about the method of cuBLAS is then needed for these units of this run.

The reference. Both factors are first multiplied by powers of two (exact), so that nothing in the reference is near
2^-1022. If a call's numbers spread too widely for that, the call is NOT SETTLED; it never counts as passed.
  J <= 32  exact products (Dekker) and exact sums (Knuth), entry by entry in PyTorch: error <= 0.01 u S.
  J >  32  the program's own kernel (arith/kernels/fma_product.cu, through fma_products.batched_product) on at most
           8 pieces of length L = 8 ceil(J/64), added with exact sums: error <= (L + 0.02) u S.
S is formed by the same kernel from the moduli.
The test, in doubles, with rho = 0.01 or L + 0.02:
  t = C - h,  left = |t - e| + 2^-52 |t|,  right = (J + 0.05 - rho) u (1 - 2^-19) S  [+ 0.99 allowance];  left <= right.
At holds/enclosures.py:741 (Y @ Y.T) every diagonal number of C must also be >= 0 (-0.0 is; NaN is not). (B) does not
give this where a loss is allowed, and gram.contract needs it. A diagonal number that is not counts as failed. The table
says how many diagonal numbers were tested; a result on that line without this test does not pass.
A number of C that is infinite or NaN is accepted only if a factor of its row or column is not finite, or if S is at
least 2^1022 (where a sum may overflow; it need not). -infinity is refused if none of its products is below 0: a sum of rounded numbers >= 0 is
>= 0, +infinity or NaN, and the pages use this.

"ratio" in the output is (|C - h - e| + rho u S) / ((J + 0.05) u S + allowance), rounded: the error of C against the
reference plus the error of the reference, over the allowed bound. It is printed only; the test above decides.
"equal to own kernel" counts the entries of C whose bits are those of fma_products.batched_product on the same
factors. It is printed only.

The line models/cell_models.py:362 forms a proposal; the page asks nothing of it. It is tested and printed, and a
number that fails there does not count.

Before the units: a self-test on the card with planted wrong products, and one for the recorder. In the units: at
the first call of each program line, one number of C is changed by twice the allowed bound in a copy, and the copy
must be refused. A unit in which no product is seen does not pass.
The other operations of the recomputation must keep what the pages assume of them. So the script stops before the
start if a version differs from the run's (OF_THE_RUN) or the card does not correct memory errors or has had an
uncorrected one (as driver/worker.py asks it); it asks the card again after the last unit.
"""
import math
import os
import sys
import time

# One thread for the libraries on the processor, as in the workers; this must stand before NumPy is loaded.
os.environ.update(OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1")
# As in the run: the bits of results on the processor can depend on it.
os.environ["OPENBLAS_CORETYPE"] = "HASWELL"

import json

import numpy as np

U = 2.0 ** -53
ETA = 2.0 ** -1074
SMALL = 32                   # up to this J: exact products (way 1); above: the program's own kernel on pieces (way 2)
LARGEST_J = 2 ** 24
BLOCK = 2 ** 26              # numbers of a result that are tested at once
STAGES = ("bounds_second_model", "cell_models", "holds")
MARK = "@@RESULT "
# (stage, line): every diagonal number of the results of this line must be >= 0 (the products are Y @ Y.T).
DIAGONAL = {("holds", "holds/enclosures.py:741")}
ON_CARD = lambda x: x.is_cuda    # is this a factor on the card? Only dry_run.py, which has no card, replaces it.

# (file inside nsorbit, first line, last line, allowance for losses, largest J of the page): every place that hands a
# product to cuBLAS.  Allowance: "none": the page takes no absolute loss there.  "loss": J * 2^-1075.  "type": "none"
# for real factors, "loss" for complex ones (at these lines the complex products are outside the monitor).  "report": a
# proposal, nothing is asked.  Largest J: a number, or (real factors, complex factors) where the pages tell them apart.
RULES = {
    "bounds_second_model": [("bounds/cell_polynomials.py", 337, 337, "loss", 100)]
    + [("bounds/second_model_suprema.py", n, n, "none", top) for n, top in
       ((349, 100), (350, 100), (366, (2500, 5000)), (496, 2400), (500, 10))],
    "holds": [("holds/enclosures.py", a, b, rule, top) for a, b, rule, top in
              ((58, 58, "none", 49), (304, 305, "type", (49, 98)), (330, 331, "type", (49, 98)),
               (332, 332, "none", 49), (496, 496, "none", 2401), (509, 509, "none", 2401), (692, 692, "loss", 169),
               (709, 711, "loss", 2401), (741, 741, "loss", 432000))],
    "cell_models": [("models/cell_models.py", n, n, rule, top) for n, rule, top in
                    ((223, "loss", 2500), (229, "loss", 4), (231, "loss", 4), (362, "report", None),
                     (488, "none", 2500), (514, "none", 10201), (573, "loss", 10201), (723, "none", 1200),
                     (724, "none", 1200), (729, "none", 1200))],
}

# The versions of the run (Audit/Common/Assumptions.md): the pages take the other operations from these.
OF_THE_RUN = (("Python", "3.13.5"), ("NumPy", "2.5.5"), ("PyTorch", "2.9.1+cu130"), ("CUDA of PyTorch", "13.0"),
              ("python-flint", "0.9.0"), ("FLINT", "3.6.0"), ("Triton", "3.5.1"))


def say(*words):
    print(*words, flush=True)


def row_of(stage, where):
    file, _, number = where.rpartition(":")
    for row in RULES.get(stage, ()):
        if file == row[0] and row[1] <= int(number) <= row[2]:
            return row
    return None


def rule_of(stage, where):
    row = row_of(stage, where)
    return row[3] if row else None


def count_of(stage, where, cplx):
    """The largest J that the page of this line counts with (None: no count, or a line that is not in the table)."""
    row = row_of(stage, where)
    top = row[4] if row else None
    return top[int(cplx)] if isinstance(top, tuple) else top


def above_the_sum(lines):
    """bounds/cell_polynomials.py:337, one unit: the page allows 100 roundings for both products together."""
    v = lines.get("bounds/cell_polynomials.py:337")
    if v and v["J_high"] is not None and v["J_low"] + v["J_high"] > 100:
        return "bounds/cell_polynomials.py:337: J %d and %d are together above 100" % (v["J_low"], v["J_high"])
    return None


# ---------------------------------------------------------------------------------------------------------------------
# The few array operations of the check, once for PyTorch and once for NumPy. All else is written once.

class TorchOps:
    def __init__(self, torch, device="cuda"):
        self.xp, self.device = torch, device

    def kind(self, x):
        return "real" if x.dtype == self.xp.float64 else "complex" if x.dtype == self.xp.complex128 else None

    def plain(self, x):                      # the numbers themselves: no "conjugate" or "minus" mark, no gaps
        return x.resolve_conj().resolve_neg().contiguous()

    def cat(self, parts, axis):
        return self.xp.cat(parts, dim=axis)

    def bits(self, x):
        return x.contiguous().view(self.xp.int64)

    def number(self, mask):                  # 1.0 where true, 0.0 elsewhere, in doubles
        return mask.to(self.xp.float64)

    def counts(self, masks):
        return self.xp.stack([m.sum() for m in masks]).tolist()

    def values(self, scalars):
        return self.xp.stack(scalars).tolist()

    def first_true(self, mask, how_many):
        return mask.reshape(-1).nonzero()[:how_many].reshape(-1).tolist()

    def arange(self, n):
        return self.xp.arange(n, device=self.device)

    def copy(self, x):
        return x.clone()

    def full(self, x, value):
        return self.xp.full_like(x, value)

    def zeros(self, x):
        return self.xp.zeros_like(x)

    def put(self, a):
        return self.xp.as_tensor(np.ascontiguousarray(a), device=self.device)

    def get(self, x):
        return x.cpu().numpy()

    def product(self, op, a, b):             # the product under test: cuBLAS
        return getattr(self.xp, op)(a, b)

    def host(self, x):                       # an own copy in the memory of the host, as a NumPy array
        return x.resolve_conj().resolve_neg().detach().to("cpu", copy=True).contiguous().numpy()


class NumpyOps:
    """Stands for the card in the self-test without a card."""
    xp = np

    def kind(self, x):
        return "real" if x.dtype == np.float64 else "complex" if x.dtype == np.complex128 else None

    def plain(self, x):
        return np.ascontiguousarray(x)

    def cat(self, parts, axis):
        return np.concatenate(parts, axis)

    def bits(self, x):
        return np.ascontiguousarray(x).view(np.int64)

    def number(self, mask):
        return mask.astype(np.float64)

    def counts(self, masks):
        return [int(m.sum()) for m in masks]

    def values(self, scalars):
        return [float(x) for x in scalars]

    def first_true(self, mask, how_many):
        return np.flatnonzero(mask)[:how_many].tolist()

    def arange(self, n):
        return np.arange(n)

    def copy(self, x):
        return np.array(x, copy=True)

    def full(self, x, value):
        return np.full_like(x, value)

    def zeros(self, x):
        return np.zeros_like(x)

    def put(self, a):
        return np.ascontiguousarray(a)

    def get(self, x):
        return np.asarray(x)

    def product(self, op, a, b):
        return np.dot(a, b) if op == "dot" else np.matmul(a, b)

    def host(self, x):
        return np.array(x, copy=True, order="C")


def chain(a, b):
    """Stands for the program's own kernel without a card: (n, M, K) by (n, K, N) as one chain of sums. Each term
    passes at most K roundings, as the contract of the kernel says; the operations here are not fused."""
    w = np.zeros((a.shape[0], a.shape[1], b.shape[2]), a.dtype)
    for k in range(a.shape[2]):
        w = w + a[:, :, k:k + 1] * b[:, k:k + 1, :]
    return w


# ---------------------------------------------------------------------------------------------------------------------
# The reference and the test

def times(c, e):
    """c * 2^e, for a number or an array, in two steps of the same sign: |e| may be up to about 2060."""
    half = int(e / 2)
    return c * 2.0 ** half * 2.0 ** (e - half)


def two_sum(a, b):
    """Knuth: s + d = a + b exactly."""
    s = a + b
    t = s - a
    return s, (a - (s - t)) + (b - t)


def split(x):
    t = 134217729.0 * x                      # 2^27 + 1
    high = t - (t - x)
    return high, x - high


def reference(o, kernel, X, Y):
    """X (n, M, J), Y (n, J, N), scaled real factors. Returns h, e and rho with |sum - h - e| <= rho u S."""
    J = X.shape[2]
    if J <= SMALL:                           # way 1: exact products and exact sums
        h = e = None
        for k in range(J):
            x, y = X[:, :, k:k + 1], Y[:, k:k + 1, :]
            x1, x2 = split(x)
            y1, y2 = split(y)
            p = x * y
            q = (((x1 * y1 - p) + x1 * y2) + x2 * y1) + x2 * y2      # Dekker: x y - p exactly (Assumptions, N25)
            if h is None:
                h, e = p, q
            else:
                h, d = two_sum(h, p)
                e = e + (d + q)
        return h, e, 0.01
    L = 8 * -(-J // 64)                      # way 2: at most 8 pieces, each a proved chain
    h = e = None
    for k in range(0, J, L):
        r = kernel(X[:, :, k:k + L], Y[:, k:k + L, :])
        if h is None:
            h, e = r, o.zeros(r)
        else:
            h, d = two_sum(h, r)
            e = e + d
    return h, e, L + 0.02


def test_part(o, kernel, X, Y, C, e2, J, lossy):
    """X, Y: the factors of one part, multiplied by 2^a and 2^b with a + b = e2. C: cuBLAS's numbers, unscaled.
    Returns the three verdicts for each number (they exclude each other and cover all), and what the report needs."""
    xp = o.xp
    h, e, rho = reference(o, kernel, X, Y)
    S = kernel(xp.abs(X), xp.abs(Y))
    C1 = times(C, e2)
    kappa = (J + 0.05 - rho) * U * (1 - 2.0 ** -19)
    # J * eta / 2 must not be formed as a double (eta/2 is none): J * 2^-1015 first, then the rest of the power of two
    loss = times(J * 2.0 ** -1015, e2 - 60) if lossy else 0.0
    t = C1 - h
    left = xp.abs(t - e) + 2.0 ** -52 * xp.abs(t)
    right = kappa * S + 0.99 * loss if lossy else kappa * S
    good = (xp.isfinite(S) & xp.isfinite(C1) & (left <= right) & ((S > 0) | (C == 0))
            & ((S == 0) | (S >= 2.0 ** -961)))
    accepted = ~xp.isfinite(C) & (~xp.isfinite(S) | (S >= times(1.0, max(-1070, min(1020, 1022 + e2)))))
    low = C == -math.inf
    if bool(low.any()):
        # A sum of rounded products can be -infinity only if one product is below 0 (the signs are those of the
        # factors; a product with a factor 0 is none). Counted with the same kernel, from factors that are 0 or 1.
        below = (kernel(o.number(X < 0), o.number(Y > 0)) + kernel(o.number(X > 0), o.number(Y < 0)))
        accepted = accepted & (~low | (below > 0))
    failed = ~(good | accepted)
    numerator = left + rho * U * S
    denominator = (J + 0.05) * U * S + loss
    ratio = xp.where((denominator > 0) & xp.isfinite(numerator), numerator / denominator, o.zeros(S))
    return {"good": good, "accepted": accepted, "failed": failed, "ratio": ratio, "h": h, "e": e, "S": S, "C1": C1,
            "loss": loss}


def extremes(o, parts):
    """Largest and smallest modulus of the finite entries that are not 0 (0 and inf if there is none)."""
    xp, found = o.xp, []
    for p in parts:
        v = xp.abs(p)
        use = xp.isfinite(v) & (v > 0)
        found.append(xp.amax(xp.where(use, v, o.zeros(v))))
        found.append(xp.amin(xp.where(use, v, o.full(v, math.inf))))
    numbers = o.values(found)
    return max(numbers[0::2]), min(numbers[1::2])


def scaling(largest, smallest):
    """The exponent a that brings the largest entry to [2^400, 2^401), and the exponent of the smallest entry."""
    a = 0 if largest == 0 else max(-1000, min(1000, 401 - math.frexp(largest)[1]))
    low = math.inf if smallest == math.inf else math.frexp(smallest)[1] - 1
    return a, low


def lifted(op, a, b, c):
    """The factors and the result with three axes."""
    if op == "bmm":
        return a, b, c
    if op == "mm":
        return a[None], b[None], c[None]
    if op == "mv":
        return a[None], b[None, :, None], c[None, :, None]
    return a[None, None, :], b[None, :, None], c.reshape(1, 1, 1)


def blocks(n, M, N, limit):
    """Cuts of (pairs, rows) so that a block of the result has at most about `limit` numbers."""
    if M * N <= limit:
        step = max(1, limit // (M * N))
        return [(b, min(n, b + step), 0, M) for b in range(0, n, step)]
    step = max(1, limit // N)
    return [(b, b + 1, r, min(M, r + step)) for b in range(n) for r in range(0, M, step)]


def check_product(o, kernel, op, a, b, c, lossy, plant=False, masks=None, limit=BLOCK, diagonal=False):
    """Tests one product c = op(a, b). Every number of c is tested, or the call is not settled.
    plant: additionally change one number of a copy of c by twice the allowed bound; it must be refused.
    masks: if a list is given, (part, first pair, first row, mask of the failed numbers) is appended to it.
    diagonal: the result must be real and square, and every diagonal number of it must be >= 0."""
    out = {"entries": 0, "numbers": 0, "not_finite": 0, "passed": 0, "accepted": 0, "failed": 0, "unsettled": 0,
           "ratio": 0.0,
           "equal": 0, "compared_own": 0, "diagonal": 0, "below": 0, "J": 0, "why": None, "failures": [], "planted": 0, "refused": 0, "type": "?"}
    kinds = (o.kind(a), o.kind(b), o.kind(c))
    if kinds[0] is None or len(set(kinds)) != 1:
        out["why"] = "types in %s: factors %s and %s, result %s" % (op, a.dtype, b.dtype, c.dtype)
        out["unsettled"] = 1
        return out
    cplx = kinds[0] == "complex"
    out["type"] = kinds[0]
    A, B, C = lifted(op, o.plain(a), o.plain(b), o.plain(c))
    n, M, K = A.shape
    N = B.shape[2]
    if tuple(B.shape[:2]) != (n, K) or tuple(C.shape) != (n, M, N):
        out["why"] = "shapes %s: %s, %s, %s" % (op, tuple(A.shape), tuple(B.shape), tuple(C.shape))
        out["unsettled"] = 1
        return out
    J = 2 * K if cplx else K
    parts = 2 if cplx else 1
    out["J"], out["entries"], out["numbers"] = J, n * M * N, parts * n * M * N
    if diagonal and (cplx or M != N):
        out["why"] = "the diagonal test wants a real square result, found %s %s" % (kinds[0], (n, M, N))
        out["unsettled"] = out["numbers"]
        return out

    # For comparison: the program's own kernel on the same factors, the whole product at once.
    # Information only: whatever goes wrong here (memory above all), the call is still tested.
    D = same = None
    try:
        D = kernel(A, B)
        if cplx:
            same = (o.bits(C.real) == o.bits(D.real)) & (o.bits(C.imag) == o.bits(D.imag))
        else:
            same = o.bits(C) == o.bits(D)
        out["equal"], out["compared_own"] = o.counts([same])[0], n * M * N
    except Exception:
        pass
    D = same = None

    if J > LARGEST_J:
        out["why"], out["unsettled"] = "J = %d is above %d" % (J, LARGEST_J), out["numbers"]
        return out
    ea, low_a = scaling(*extremes(o, [A.real, A.imag] if cplx else [A]))
    eb, low_b = scaling(*extremes(o, [B.real, B.imag] if cplx else [B]))
    # Test (T), with the smallest entries taken before the scaling: a small one could become 0 by it.
    if not (low_a + ea >= -900 and low_b + eb >= -900 and low_a + ea + low_b + eb >= -960):
        out["why"] = ("the sizes spread too widely: smallest exponents %s and %s, scaled by %d and %d"
                      % (low_a, low_b, ea, eb))
        out["unsettled"] = out["numbers"]
        return out
    e2 = ea + eb

    planted = False
    for first, end, r0, r1 in blocks(n, M, N, limit):
        Ab, Bb, Cb = A[first:end, r0:r1, :], B[first:end], C[first:end, r0:r1, :]
        if cplx:
            Ar, Ai, Br, Bi = Ab.real, Ab.imag, Bb.real, Bb.imag
            todo = (("real", Cb.real, (Ar, -Ai), (Br, Bi)), ("imag", Cb.imag, (Ar, Ai), (Bi, Br)))
        else:
            todo = (("", Cb, (Ab,), (Bb,)),)
        for part, value, left_factors, right_factors in todo:
            X = (o.cat(left_factors, 2) if cplx else left_factors[0]) * 2.0 ** ea
            Y = (o.cat(right_factors, 1) if cplx else right_factors[0]) * 2.0 ** eb
            v = test_part(o, kernel, X, Y, value, e2, J, lossy)
            if diagonal:                 # on cuBLAS's own numbers (not the scaled ones); NaN >= 0 is false
                at_row = o.arange(r1 - r0)
                on_it = value[:, at_row, r0 + at_row]                 # row i of the block is row r0 + i of C
                bad = v["good"] & False
                bad[:, at_row, r0 + at_row] = ~(on_it >= 0)
                v["good"], v["accepted"] = v["good"] & ~bad, v["accepted"] & ~bad
                v["failed"] = v["failed"] | bad
                out["diagonal"] += on_it.shape[0] * on_it.shape[1]
                out["below"] += o.counts([bad])[0]
            passed, accepted, failed, not_finite = o.counts([v["good"], v["accepted"], v["failed"],
                                                             ~o.xp.isfinite(value)])
            out["not_finite"] += not_finite
            if passed + accepted + failed != (end - first) * (r1 - r0) * N:
                raise RuntimeError("the counts of a block do not add up: %d + %d + %d" % (passed, accepted, failed))
            out["passed"] += passed
            out["accepted"] += accepted
            out["failed"] += failed
            out["ratio"] = max(out["ratio"], o.values([o.xp.amax(v["ratio"])])[0])
            if masks is not None:
                masks.append((part, first, r0, o.get(v["failed"])))
            if failed and len(out["failures"]) < 3:
                for flat in o.first_true(v["failed"], 3 - len(out["failures"])):
                    i, rest = divmod(flat, (r1 - r0) * N)
                    r, j = divmod(rest, N)
                    at = (i, r, j)
                    s, h, err = float(v["S"][at]), float(v["h"][at]), float(v["e"][at])
                    out["failures"].append(
                        "%s pair %d row %d column %d%s: C=%r reference=%r + %r  S=%r  allowed=%r  J=%d  scaled by "
                        "2^%d and 2^%d" % (op, first + i, r0 + r, j, " " + part + " part" if part else "",
                                           float(value[at]), times(h, -e2), times(err, -e2), times(s, -e2),
                                           times((J + 0.05) * U * s + v["loss"], -e2), J, ea, eb)
                        + ("  DIAGONAL not >= 0" if diagonal and r0 + r == j and not float(value[at]) >= 0 else ""))
            if plant and not planted:
                found = o.first_true(v["good"] & (v["S"] > 0), 1)
                if found:
                    planted = True
                    i, rest = divmod(found[0], (r1 - r0) * N)
                    r, j = divmod(rest, N)
                    at = (i, r, j)
                    s = float(v["S"][at])
                    sign = 1.0 if float(v["C1"][at]) - float(v["h"][at]) - float(v["e"][at]) >= 0 else -1.0
                    change = times(2 * ((J + 0.05) * U * s + v["loss"]), -e2)
                    wrong = o.copy(value[i:i + 1, r:r + 1, j:j + 1])
                    wrong[0, 0, 0] = math.nextafter(float(value[at]) + sign * change, sign * math.inf)
                    w = test_part(o, kernel, X[i:i + 1, r:r + 1, :], Y[i:i + 1, :, j:j + 1], wrong, e2, J, lossy)
                    out["planted"] = 1
                    out["refused"] = o.counts([w["failed"]])[0]
    return out


# ---------------------------------------------------------------------------------------------------------------------
# What is kept for each line of the program

SUMS = ("calls", "entries", "numbers", "not_finite", "passed", "accepted", "failed", "unsettled", "unsettled_calls", "equal",
        "compared_own", "shared", "planted", "refused", "above", "diagonal", "below")


def empty_line():
    line = dict.fromkeys(SUMS, 0)
    line.update(ratio=0.0, J_low=None, J_high=None, ops=[], types=[], why=[], failures=[])
    return line


def merge_lines(into, more):
    for key in SUMS:
        into[key] += more[key]
    into["ratio"] = max(into["ratio"], more["ratio"])
    lows = [x for x in (into["J_low"], more["J_low"]) if x is not None]
    highs = [x for x in (into["J_high"], more["J_high"]) if x is not None]
    into["J_low"], into["J_high"] = (min(lows) if lows else None), (max(highs) if highs else None)
    for key in ("ops", "types"):
        into[key] = sorted(set(into[key]) | set(more[key]))
    for key in ("why", "failures"):
        into[key] = (into[key] + [x for x in more[key] if x not in into[key]])[:5]


class Book:
    """Takes each product from the recorder, tests it and keeps the counts."""

    def __init__(self, o, kernel, stage, package=None, hook=None):
        self.o, self.kernel, self.stage, self.package = o, kernel, stage, package
        self.hook = hook                         # --after-check, or None
        self.lines, self.unknown, self.unexpected, self.streams = {}, set(), set(), set()
        self.label, self.planted, self.seconds, self.told = None, set(), 0.0, 0
        self.told_unsettled = 0                  # apart, so that they cannot use up the lines of a failed number

    def line(self):
        if self.label:
            return self.label
        frame = sys._getframe(1)
        while frame is not None:
            name = frame.f_code.co_filename
            if name.startswith(self.package) and not name.endswith("range_monitor_torch.py"):
                return "%s:%d" % (name[len(self.package):], frame.f_lineno)
            frame = frame.f_back
        return "?:0"

    def check(self, op, a, b, c, shared):
        started = time.time()
        where = self.line()
        rule = rule_of(self.stage, where)
        if rule is None:
            self.unknown.add(where)
            rule = "none"
        cplx = self.o.kind(a) == "complex"
        lossy = rule in ("loss", "report") or (rule == "type" and cplx)
        kind = (where, op, cplx)
        try:
            with np.errstate(all="ignore"):              # the monitor of the program has set "raise" for NumPy
                out = check_product(self.o, self.kernel, op, a, b, c, lossy, plant=kind not in self.planted,
                                    diagonal=(self.stage, where) in DIAGONAL)
        except Exception as e:                           # not tested: it counts as not settled, never as passed
            out = dict(empty_line(), J=None, type="complex" if cplx else "real",
                       why="%s: %s" % (type(e).__name__, (str(e).splitlines() or [""])[0]), unsettled=1,
                       failures=[])
        if out["planted"]:
            self.planted.add(kind)
        add = empty_line()
        for key in SUMS:
            add[key] = out.get(key, 0) if key not in ("calls", "unsettled_calls", "shared") else 0
        top = count_of(self.stage, where, cplx)
        above = int(top is not None and out["J"] is not None and out["J"] > top)
        add.update(calls=1, unsettled_calls=int(out["why"] is not None), shared=int(shared), ratio=out["ratio"],
                   above=above,
                   J_low=out["J"] or None, J_high=out["J"] or None, ops=[op], types=[out["type"]],
                   why=[out["why"]] if out["why"] else [], failures=out["failures"])
        merge_lines(self.lines.setdefault(where, empty_line()), add)
        # Printed at once: the unit may stop later (error, memory, time limit), and the finding would be lost.
        finding = bool(out["failed"] or above)
        if rule != "report" and (finding or out["why"]) and (self.told if finding else self.told_unsettled) < 10:
            if finding:
                self.told += 1
            else:
                self.told_unsettled += 1
            say("  AT ONCE %s: numbers failed %d; J %s (the page counts to %s); %s %s"
                % (where, out["failed"], out["J"], top, out["why"] or "", out["failures"][:1]))
        self.seconds += time.time() - started
        if self.hook is not None:                # after the check, its counts and its time
            self.hook.after(self.o, where, op, a, b, c, shared, out, above, top, rule)


class Hook:
    """The module of --after-check (HOOK.md). It gets own copies on the host, so it cannot reach the numbers of the
    computation through them. Its errors are caught, counted and printed. It runs with the dispatch modes (recorder,
    monitor) switched off; the stream, stdout, stderr and NumPy's error settings are put back after it."""

    def __init__(self, path, torch, stage, unit):
        self.torch, self.stage, self.unit = torch, stage, unit
        self.function = self.last = None
        self.calls, self.handed, self.not_exported, self.seconds, self.total = {}, 0, [], 0.0, 0
        try:
            import importlib.machinery
            import importlib.util
            with self.outside():
                before = set(sys.modules)
                loader = importlib.machinery.SourceFileLoader("nsbn_after_check", path)     # any file ending
                spec = importlib.util.spec_from_loader(loader.name, loader, origin=path)
                module = importlib.util.module_from_spec(spec)
                sys.modules[spec.name] = module
                sys.path.append(os.path.dirname(os.path.abspath(path)))
                try:
                    spec.loader.exec_module(module)
                finally:                          # the stages compile some modules of the program on first import
                    new = [n for n in sys.modules if n.startswith("nsorbit.") and n not in before]
                    for name in new:
                        parent, _, leaf = name.rpartition(".")
                        sys.modules.pop(name)
                        if parent in sys.modules:
                            sys.modules[parent].__dict__.pop(leaf, None)
                if new:
                    raise ImportError("the module imports modules of the program: " + ", ".join(sorted(new)))
                function, self.last = module.after_check, getattr(module, "closing", None)
            self.function, self.broken = function, None
        except KeyboardInterrupt:
            raise
        except BaseException as e:
            self.broken = "the module could not be loaded: " + self.text(e)
            say("  not exported: %s/%s, every call: %s" % (stage, unit, self.broken))

    @staticmethod
    def text(e):
        try:
            return "%s: %s" % (type(e).__name__, (str(e).splitlines() or [""])[0][:200])
        except BaseException:
            return "an error without a text"

    def outside(self):
        import contextlib

        @contextlib.contextmanager
        def guard():
            out, err, stream = sys.stdout, sys.stderr, None
            try:
                from torch.utils._python_dispatch import _disable_current_modes as off
            except ImportError:
                off = contextlib.nullcontext
            try:
                stream = self.torch.cuda.current_stream()
            except Exception:
                pass
            try:
                with np.errstate(all="ignore"), off():
                    yield
            finally:
                sys.stdout, sys.stderr = out, err
                if stream is not None and self.torch.cuda.current_stream() != stream:
                    self.torch.cuda.set_stream(stream)

        return guard()

    def lost(self, where, call, why):
        self.not_exported.append([where, call, why])
        if len(self.not_exported) <= 10 and self.broken is None:
            say("  not exported: %s/%s %s call %s: %s" % (self.stage, self.unit, where, call, why))

    def after(self, o, where, op, a, b, c, shared, out, above, top, rule):
        started = time.time()
        call = None
        try:
            call = self.calls[where] = self.calls.get(where, 0) + 1
            self.total += 1
            if self.function is None:
                self.lost(where, call, self.broken)
                return
            with self.outside():
                A, B, C = copies = [o.host(x) for x in (a, b, c)]
                for x in copies:
                    x.flags.writeable = False
                shapes = {"A": A.shape, "B": B.shape, "C": C.shape}
                info = {"stage": self.stage, "unit": self.unit, "line": where, "call": call,
                        "call_in_unit": self.total, "op": op, "J": out["J"] or None, "J_of_page": top,
                        "type": out["type"], "shared": bool(shared), "shapes": shapes}
                verdict = {key: out.get(key, 0) for key in ("numbers", "not_finite", "passed", "accepted", "failed",
                                                            "unsettled", "ratio", "equal")}
                verdict.update(why=out["why"], J_above=bool(above), proposal=rule == "report",
                               ok=not (out["failed"] or out["why"] or above))
                answer = self.function(info, op, A, B, C, verdict)
                del A, B, C, copies
            if isinstance(answer, str):              # outside the guard: stdout is the job's again
                self.lost(where, call, answer[:200])
            else:
                self.handed += 1
        except KeyboardInterrupt:
            raise
        except BaseException as e:
            self.lost(where, call, self.text(e))
        finally:
            self.seconds += time.time() - started

    def closing(self, report):
        """Calls closing(report) of the module. Returns what the job keeps of the hook for this unit."""
        started, error = time.time(), self.broken
        try:
            if self.last is not None and self.broken is None:
                report = dict(report, handed_over=self.handed, not_exported=[list(x) for x in self.not_exported])
                with self.outside():
                    self.last(json.loads(json.dumps(report)))
        except KeyboardInterrupt:
            raise
        except BaseException as e:
            error = "closing: " + self.text(e)
            say("  not exported: %s/%s, %s" % (self.stage, self.unit, error))
        self.seconds += time.time() - started
        say("  after-check %s/%s: %d calls handed over, %d not exported%s; %.0f s in the module"
            % (self.stage, self.unit, self.handed, len(self.not_exported),
               "; " + error if error else "", self.seconds))
        return {"handed": self.handed, "not_exported": len(self.not_exported), "error": error}


def extent(shape, step):
    return 1 + sum((s - 1) * t for s, t in zip(shape, step))


PLAIN = {"mm", "bmm", "mv", "dot"}
COMPOSITE = {"matmul", "einsum", "_einsum", "tensordot", "linalg_matmul", "inner", "matrix_power",
             "linalg_matrix_power", "linear", "chain_matmul", "linalg_multi_dot", "linalg_vecdot"}
OTHER = {"addmm", "addbmm", "baddbmm", "addmv", "addr", "vdot", "_int_mm", "_scaled_mm", "_addmm_activation",
         "_cdist_forward", "_convolution"}


def recorder(torch, book, refused=(), tamper=None):
    """A mode that hands each of the four products of the card to the book and gives the same result on.
    refused: the operators that the program's own install() refuses (further ways to products).
    tamper: only for the self-test, changes the result before the test."""
    from torch.utils._python_dispatch import TorchDispatchMode
    other = OTHER | {(x[:-4] if x.endswith(".out") else x).rstrip("_") for x in refused}

    class Recorder(TorchDispatchMode):
        def __torch_dispatch__(self, func, types, args=(), kwargs=None):
            kwargs = kwargs or {}
            name = func.overloadpacket.__name__
            bare = name[:-1] if name.endswith("_") and not name.startswith("_") else name
            if bare in COMPOSITE:
                with self:
                    return func.decompose(*args, **kwargs)
            if bare in other:
                book.unexpected.add("%s at %s" % (name, book.line()))
            result = func(*args, **kwargs)
            if bare in PLAIN:
                a, b = args[0], args[1]
                if a.numel() and b.numel() and not ON_CARD(a):     # no product of cuBLAS, and no page has it
                    book.unexpected.add("%s on the processor at %s" % (name, book.line()))
                elif a.numel() and b.numel():                      # only these reach cuBLAS
                    ends = [(x.data_ptr(), x.data_ptr() + x.element_size() * extent(x.shape, x.stride()))
                            for x in (a, b)]
                    shared = ends[0][0] < ends[1][1] and ends[1][0] < ends[0][1]
                    if tamper is not None:
                        result = tamper(result)
                    book.streams.add(torch.cuda.current_stream().cuda_stream)
                    book.check(bare, a, b, result, shared)
            return result

    return Recorder()


# ---------------------------------------------------------------------------------------------------------------------
# The store: reads WORK, writes nothing, compares

class ReadStore:
    """Reads the files of WORK and writes nothing (the program's own store would keep a table of sums there)."""

    def __init__(self, work, encode):
        self.work, self.encode = work, encode
        self.place = None                        # (stage, unit) that is computed now
        self.compared, self.different, self.missing, self.notes = set(), [], [], []
        self.events, self.ops = [], []

    def get(self, stage, unit, name):
        folder = os.path.join(self.work, stage, unit or "")
        binary, text = (os.path.join(folder, name + ending) for ending in (".npz", ".json"))
        found = [os.path.isfile(binary), os.path.isfile(text)]
        if not any(found):
            raise FileNotFoundError("not in WORK: %s (were the arrays of the stage released?)" % binary)
        arrays = summary = None
        if found[0]:
            with np.load(binary, allow_pickle=False) as stored:
                arrays = dict(stored.items())
        if found[1]:
            with open(text) as handle:
                summary = json.load(handle)
        return arrays, summary

    def put(self, name, arrays=None, summary=None):
        """Nothing is written. All is compared with the files of the run."""
        for source in (arrays, summary):
            if source is not None and "range_events" in source:
                self.events.append(int(source["range_events"]))
                self.ops.append(int(source["range_ops"]))
        if arrays is not None:
            self.compare_arrays(name, arrays)
        if summary is not None:
            self.compare_summary(name, summary)

    def file_of_run(self, name):
        path = os.path.join(self.work, *self.place, name)
        if not os.path.isfile(path):
            self.missing.append("%s/%s" % ("/".join(self.place), name))
            return None
        self.compared.add(name)
        return path

    def compare_arrays(self, name, arrays):
        path = self.file_of_run(name + ".npz")
        if path is None:
            return
        where = "%s/%s.npz" % ("/".join(self.place), name)
        with np.load(path, allow_pickle=False) as stored:
            for key in sorted(set(arrays) | set(stored.files)):
                x = np.asarray(arrays[key]) if key in arrays else None
                y = stored[key] if key in stored.files else None
                if (x is None or y is None or x.shape != y.shape or x.dtype != y.dtype
                        or x.tobytes() != y.tobytes()):
                    # range_ops counts the operations that the monitor saw; it is no result, the merges ask only > 0
                    self.differs(key, "%s: %s" % (where, key))

    def differs(self, key, text):
        if key == "range_ops":
            self.notes.append(text)
            return
        self.different.append(text)
        if len(self.different) <= 10:          # printed at once: the unit may stop before its end
            say("  AT ONCE differs from the run: " + text)

    def compare_summary(self, name, summary):
        path = self.file_of_run(name + ".json")
        if path is None:
            return
        where = "%s/%s.json" % ("/".join(self.place), name)
        new = json.loads(json.dumps(self.encode(summary), sort_keys=True))
        with open(path) as handle:
            old = json.load(handle)
        for key in sorted(set(new) | set(old)):
            if key not in new or key not in old or new[key] != old[key]:
                self.differs(key, "%s: %s" % (where, key))

    def not_produced(self, listed):
        """The files of the run's unit that the computation did not form. read.json is written by the worker."""
        return sorted(set(listed) - self.compared - {"read.json"})


class Context:
    def __init__(self, data, work, store, stage=None, unit=None):
        self.data, self.params = data, data.params
        self.work, self.store = work, store
        self.stage, self.unit = stage, unit
        self.cards, self.device = ["0"], "cuda"


# ---------------------------------------------------------------------------------------------------------------------
# Facts of the card, of the files and of the run

def card_facts(torch):
    import ctypes
    import platform
    import subprocess
    say("python %s   numpy %s   torch %s   CUDA %s" % (platform.python_version(), np.__version__, torch.__version__,
                                                     torch.version.cuda))
    say("host %s" % platform.node())
    say("card %s, %d visible, %.1f GB" % (torch.cuda.get_device_name(0), torch.cuda.device_count(),
                                          torch.cuda.get_device_properties(0).total_memory / 1e9))
    facts = torch.cuda.get_device_properties(0)
    say("units of the card: %s   capability %s.%s   CUDA_MPS_PIPE_DIRECTORY=%r  CUDA_MPS_ACTIVE_THREAD_PERCENTAGE=%r"
        % (getattr(facts, "multi_processor_count", "?"), getattr(facts, "major", "?"), getattr(facts, "minor", "?"),
           os.environ.get("CUDA_MPS_PIPE_DIRECTORY"), os.environ.get("CUDA_MPS_ACTIVE_THREAD_PERCENTAGE")))
    try:
        q = subprocess.run(["nvidia-smi", "--query-gpu=name,driver_version,uuid,mig.mode.current",
                            "--format=csv,noheader"],
                           capture_output=True, text=True, check=True)
        for line in q.stdout.strip().splitlines():
            say("nvidia-smi: " + line)
    except Exception as e:
        say("driver: nvidia-smi could not be asked (%s)" % e)
    one = torch.ones((2, 2), dtype=torch.float64, device="cuda")
    one @ one                                      # loads cuBLAS
    try:
        with open("/proc/self/maps") as f:
            paths = sorted({line.split()[-1] for line in f if "libcublas" in line.split()[-1]})
        for path in paths:
            lib = ctypes.CDLL(path)
            numbers = []
            if hasattr(lib, "cublasGetProperty"):
                for which in (0, 1, 2):
                    v = ctypes.c_int()
                    numbers.append(v.value if lib.cublasGetProperty(which, ctypes.byref(v)) == 0 else "?")
            say("library %s%s" % (path, "   cuBLAS %s" % ".".join(map(str, numbers)) if numbers else ""))
    except Exception as e:
        say("cuBLAS version: could not be asked (%s)" % e)
    opt = getattr(torch.backends, "opt_einsum", None)    # if there: another order in einsums of three factors
    say("opt_einsum available: %s" % (opt.is_available() if opt is not None else "?"))
    say("CUBLAS_WORKSPACE_CONFIG=%r  NVIDIA_TF32_OVERRIDE=%r  allow_tf32=%s  OPENBLAS_CORETYPE=%r"
        % (os.environ.get("CUBLAS_WORKSPACE_CONFIG"), os.environ.get("NVIDIA_TF32_OVERRIDE"),
           torch.backends.cuda.matmul.allow_tf32, os.environ.get("OPENBLAS_CORETYPE")))


def versions_here(torch, quiet=False):
    """The versions in this process, by the names of OF_THE_RUN."""
    import platform
    tell = (lambda *words: None) if quiet else say
    found = {"Python": platform.python_version(), "NumPy": np.__version__, "PyTorch": torch.__version__,
             "CUDA of PyTorch": torch.version.cuda}
    try:
        import flint
        found["python-flint"], found["FLINT"] = flint.__version__, flint.__FLINT_VERSION__
    except Exception as e:
        tell("python-flint: could not be asked (%s)" % e)
    try:
        from importlib.metadata import version
        found["Triton"] = version("triton")
    except Exception as e:
        tell("Triton: could not be asked (%s)" % e)
    return found


def other_versions(torch):
    """What differs from the versions of the run."""
    found = versions_here(torch)
    say("versions: " + ", ".join("%s %s" % (n, found.get(n, "?")) for n, _ in OF_THE_RUN))
    return ["%s is %s, the run had %s" % (n, found.get(n, "?"), v) for n, v in OF_THE_RUN if found.get(n) != v]


def memory_state(torch):
    """(error correction, uncorrected errors) of the card in use, as driver/worker.py asks them."""
    import subprocess
    try:
        own = str(torch.cuda.get_device_properties(0).uuid)[-36:]
        q = subprocess.run(["nvidia-smi", "--query-gpu=uuid,ecc.mode.current,ecc.errors.uncorrected.volatile.total",
                            "--format=csv,noheader"], capture_output=True, text=True, check=True)
        for line in q.stdout.strip().splitlines():
            uuid, mode, errors = (x.strip() for x in line.split(","))
            if uuid[-36:] == own:
                return mode, errors
    except Exception as e:
        return "not asked", "%s: %s" % (type(e).__name__, e)
    return "card not found", own


SOUND_MEMORY = ("Enabled", "0")


def time_in_run(work, stage, done_name):
    """Card time of a stage in the run, from WORK: the last start of each finished unit to the writing of its list."""
    import calendar
    seconds, units = 0., 0
    folder = os.path.join(work, stage)
    for unit in sorted(os.listdir(folder)) if os.path.isdir(folder) else []:
        done = os.path.join(folder, unit, done_name)
        log = os.path.join(work, "starts", stage, unit + ".log")
        try:
            with open(log) as f:
                last = json.loads(f.read().strip().splitlines()[-1])["time"]
            seconds += os.path.getmtime(done) - calendar.timegm(time.strptime(last, "%Y-%m-%dT%H:%M:%SZ"))
            units += 1
        except (OSError, ValueError, KeyError, IndexError):
            continue
    return seconds, units


def check_files(work, data_root, units, package, file_checksum, done_name):
    """Are WORK, DATA and PROGRAM those of the run? units: (stage, unit) that are computed or read.
    Each file of a unit is compared with the sum in its DONE list; the package and each data file that the unit read
    are compared with what the run recorded in read.json."""
    from concurrent.futures import ThreadPoolExecutor
    problems, wanted, data, released = [], [], {}, []
    for stage, unit in units:
        folder = os.path.join(work, stage, unit)
        try:
            with open(os.path.join(folder, done_name)) as f:
                listed = json.load(f)
            with open(os.path.join(folder, "read.json")) as f:
                record = json.load(f)
            read, recorded = record["read"], record["package"]
        except (OSError, ValueError, KeyError) as e:
            problems.append("%s/%s: no list of the run's files (%s: %s)" % (stage, unit, type(e).__name__, e))
            continue
        gone = [name for name in sorted(listed) if not os.path.isfile(os.path.join(folder, name))]
        marks = [p for p in (os.path.join(folder, "RELEASED"), os.path.join(work, stage, "RELEASED"))
                 if os.path.isfile(p)]
        if gone and marks:                    # driver/store.py: release() marks a folder and then deletes its arrays
            released.append("THE ARRAYS OF %s/%s WERE DELETED BY THE PROGRAM (file %s): %d of its %d files are gone, "
                            "%s first. WORK must be a copy made before that. This is not a pass."
                            % (stage, unit, marks[0], len(gone), len(listed), gone[0]))
        if recorded != package:
            problems.append("%s/%s was computed by the package %s, PROGRAM is %s" % (stage, unit, recorded, package))
        wanted += [(os.path.join(folder, name), digest) for name, digest in sorted(listed.items())]
        for name, digest in read.items():
            if data.setdefault(name, digest) != digest:
                problems.append("two units of the run read different files under the name " + name)

    def one(pair):
        path, digest = pair
        if not os.path.isfile(path):
            return "not there: " + path
        return None if file_checksum(path) == digest else "differs from the file of the run: " + path

    all_files = wanted + [(os.path.join(data_root, name), digest) for name, digest in sorted(data.items())]
    with ThreadPoolExecutor(8) as pool:
        problems += [x for x in pool.map(one, all_files) if x]
    return released + problems, len(wanted), len(data)


def libraries_of(build):
    """Name and sum of the compiled libraries in a build folder (read only)."""
    import hashlib
    found = {}
    for name in sorted(os.listdir(build)) if os.path.isdir(build) else []:
        if name.endswith(".so"):
            with open(os.path.join(build, name), "rb") as f:
                found[name] = hashlib.sha256(f.read()).hexdigest()
    return found


def where_from(records, work):
    of_run = libraries_of(os.path.join(work, "build"))
    same = sum(of_run.get(os.path.basename(r["library"])) == r["library_sha256"] for r in records)
    return same, len(records) - same


# ---------------------------------------------------------------------------------------------------------------------
# The environment of the workers, and one unit

def copy_of_build(build_of_run, to):
    """The libraries of the run, copied for this job and made writable (copytree copies the permissions)."""
    import shutil
    import stat
    shutil.copytree(build_of_run, to, dirs_exist_ok=True)
    for folder, _, names in os.walk(to):
        for path in [folder] + [os.path.join(folder, n) for n in names]:
            os.chmod(path, os.stat(path).st_mode | stat.S_IWUSR)


def outside_program(package):
    """The loaded modules of the program that did not come from the folder PROGRAM."""
    root = os.path.realpath(package) + os.sep
    found = []
    for name, module in sorted(sys.modules.items()):
        if name != "nsorbit" and not name.startswith("nsorbit."):
            continue
        file = getattr(module, "__file__", None)
        for path in [file] if file else list(getattr(module, "__path__", [])):
            if not (os.path.realpath(path) + os.sep).startswith(root):
                if file or name != "nsorbit":          # the bare name may also be seen in other folders
                    found.append("%s from %s" % (name, path))
    return found


def own_sum():
    import hashlib
    with open(os.path.abspath(__file__), "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


def program_paths(program):
    program = os.path.abspath(program)
    if os.path.basename(program) == "nsorbit" and os.path.isfile(os.path.join(program, "driver", "stages.py")):
        program = os.path.dirname(program)
    return program, os.path.join(program, "nsorbit")


def set_environment(program, job):
    """The environment of the workers of these stages (driver/run.py, driver/worker.py), set before PyTorch is loaded.
    The caches and libraries go to the folder of the job, not to WORK."""
    sys.path.insert(0, program)
    from nsorbit.driver.environment import COMPILER_PREFIXES, COUNT_ENV, FIXED_ENV, PRECISION_PREFIXES
    for key in [k for k in os.environ if k.startswith(PRECISION_PREFIXES + COMPILER_PREFIXES)]:
        del os.environ[key]
    os.environ.update(FIXED_ENV)
    os.environ.update(COUNT_ENV)
    os.environ.update(NVIDIA_TF32_OVERRIDE="0", PYTORCH_CUDA_ALLOC_CONF="expandable_segments:True")
    os.environ.pop("CUBLAS_WORKSPACE_CONFIG", None)         # not set for these stages (they are not deterministic)
    if job:
        os.environ["TRITON_CACHE_DIR"] = os.path.join(job, "build", "triton")
        os.environ["CUDA_CACHE_PATH"] = os.path.join(job, "build", "cuda_cache")


def prepare_card(job):
    import torch
    torch.backends.cuda.matmul.allow_tf32 = False
    torch.backends.cudnn.allow_tf32 = False
    from nsorbit.arith import build
    build.set_build_dir(os.path.join(job, "build"))
    return torch, build


def run_unit(data, work, program, stage, unit, job, hook_file=None):
    """In a process of its own: the program's own run of one unit, with every product tested."""
    script_sum = own_sum()                   # of the file that this process was started from
    program, package = program_paths(program)
    set_environment(program, job)
    torch, build = prepare_card(job)
    from flint import ctx as flint_ctx
    from nsorbit.arith import fma_products
    from nsorbit.data import open_data
    from nsorbit.driver.stages import BY_NAME, target
    from nsorbit.driver.store import DONE, encode
    started = time.time()
    flint_ctx.prec = 53
    store = ReadStore(work, encode)
    ctx = Context(open_data(data), work, store, stage, unit)
    book = Book(TorchOps(torch), fma_products.batched_product, stage, package + os.sep)
    run = target(BY_NAME[stage].run)
    if hook_file:
        book.hook = Hook(hook_file, torch, stage, unit)
    store.place = (stage, unit)
    try:
        with recorder(torch, book, fma_products.REFUSED):
            run(ctx, unit)
    except BaseException as e:
        if book.hook is not None:
            book.hook.closing({"stage": stage, "unit": unit, "finished": False, "unit_ok": False,
                               "error": Hook.text(e)})
        raise
    store.place = None
    with open(os.path.join(work, stage, unit, DONE)) as f:
        listed = json.load(f)
    for name in store.not_produced(listed):
        store.different.append("%s/%s: %s is in the run and was not formed again" % (stage, unit, name))
    default = torch.cuda.default_stream().cuda_stream
    from_run, built = where_from(build.library_records(), work)
    result = {"lines": book.lines, "unknown": sorted(book.unknown), "unexpected": sorted(book.unexpected),
              "one_stream": not (book.streams - {default}) and torch.cuda.current_stream().cuda_stream == default,
              "events": store.events, "ops": store.ops, "compared": len(store.compared),
              "different": store.different, "missing": store.missing, "notes": store.notes,
              "from_run": from_run, "built": built, "seconds": time.time() - started, "check_seconds": book.seconds,
              "memory": torch.cuda.max_memory_allocated() / 1e9}
    result["script_sum"] = script_sum        # what THIS process ran, not what the first process saw
    result["versions"] = versions_here(torch, quiet=True)
    result["outside"] = outside_program(package)
    if book.hook is not None:
        found = unit_problems(stage, unit, result)
        result["hook"] = book.hook.closing(
            {"stage": stage, "unit": unit, "finished": True, "error": None, "unit_ok": not found, "problems": found,
             "equal_to_run": not (store.different or store.missing), "compared": len(store.compared),
             "different": store.different, "missing": store.missing, "notes": store.notes,
             "range_events": store.events,
             "lines": {w: {k: v[k] for k in ("calls", "failed", "unsettled_calls", "above", "passed", "accepted")}
                       for w, v in book.lines.items()}})
        say()                                    # the line below starts a line, whatever the module printed
    say(MARK + json.dumps(result))
    return 0


def unit_problems(name, unit, result):
    """Why the result of one unit is no pass (an empty list: nothing)."""
    here = ["%s/%s: %s" % (name, unit, text) for text in
            ["a product at a line that is not in the table: " + x for x in result["unknown"]]
            + ["an operation with products that is not one of the four: " + x for x in result["unexpected"]]
            + ([] if result["one_stream"] else ["more than the default stream was used"])
            + ([] if result["events"] and not any(result["events"]) else
               ["range events of the recomputation: %s" % (result["events"] or "none recorded")])
            + ([] if result["ops"] and min(result["ops"]) > 0 else ["the monitor saw no operation"])
            + ["differs from the run: " + x for x in result["different"]]
            + ["no file of the run to compare with: " + x for x in result["missing"]]
            + ["a module of the program was loaded from outside PROGRAM: " + x for x in result.get("outside", [])]]
    if not sum(v["calls"] for v in result["lines"].values()):
        here.append("%s/%s: no product of cuBLAS was seen in this unit" % (name, unit))
    if above_the_sum(result["lines"]):
        here.append("%s/%s: %s" % (name, unit, above_the_sum(result["lines"])))
    return here


def start_unit(data, work, program, stage, unit, job, hook_file=None):
    """Returns (exit code, result or None)."""
    import subprocess
    command = [sys.executable, "-B", os.path.abspath(__file__), data, work, program, "--child", stage, unit, job]
    if hook_file:
        command += ["--after-check", hook_file]
    process = subprocess.Popen(command, stdout=subprocess.PIPE, text=True, errors="backslashreplace")
    result = None
    for line in process.stdout:
        if line.startswith(MARK):
            try:
                result = json.loads(line[len(MARK):])
            except ValueError:               # a unit killed in the middle of its line: the unit did not finish
                say("  a result line of the unit cannot be read")
        else:
            sys.stdout.write(line)
            sys.stdout.flush()
    return process.wait(), result


# ---------------------------------------------------------------------------------------------------------------------
# Self-tests

def strassen(o, A, B):
    """One level of Strassen's method on (n, 2h, 2g) by (n, 2g, 2w)."""
    h, g, w = A.shape[1] // 2, A.shape[2] // 2, B.shape[2] // 2
    A11, A12, A21, A22 = A[:, :h, :g], A[:, :h, g:], A[:, h:, :g], A[:, h:, g:]
    B11, B12, B21, B22 = B[:, :g, :w], B[:, :g, w:], B[:, g:, :w], B[:, g:, w:]

    def mul(a, b):
        return o.product("bmm", o.plain(a), o.plain(b))

    M1 = mul(A11 + A22, B11 + B22)
    M2 = mul(A21 + A22, B11)
    M3 = mul(A11, B12 - B22)
    M4 = mul(A22, B21 - B11)
    M5 = mul(A11 + A12, B22)
    M6 = mul(A21 - A11, B11 + B12)
    M7 = mul(A12 - A22, B21 + B22)
    return o.cat([o.cat([M1 + M4 - M5 + M7, M3 + M5], 2), o.cat([M2 + M4, M1 - M2 + M3 + M6], 2)], 1)


def made_up(rng, M, K, N, kind):
    """The six kinds of numbers of checked_design_test.py. Returns A, B and whether the allowance for losses is on."""
    A, B, loss = rng.standard_normal((M, K)), rng.standard_normal((K, N)), False
    if kind == 1:                                    # very different sizes
        A = A * 2.0 ** rng.integers(-150, 150, A.shape)
        B = B * 2.0 ** rng.integers(-150, 150, B.shape)
    if kind == 2:                                    # many zeros, whole rows too
        A[rng.random(A.shape) < .7] = 0
        B[rng.random(B.shape) < .7] = 0
        A[0] = 0
    if kind == 3:                                    # factors >= 0
        A, B = np.abs(A), np.abs(B)
    if kind == 4:                                    # products near and below 2^-1022
        A = A * 2.0 ** -520
        B = B * 2.0 ** (-500 - rng.integers(0, 50, B.shape))
        loss = True
    if kind == 5 and K > 1:                          # cancellation
        h = K // 2
        A[:, h:2 * h] = A[:, :h]
        B[h:2 * h] = -B[:h] * (1 + 2.0 ** -40 * rng.standard_normal((h, N)))
    return A, B, loss


def selftest(o, kernel, name):
    """Planted wrong products must be refused, right ones must pass. Returns the list of what was not as wanted."""
    rng = np.random.default_rng(1)
    wrong = []

    def test(what, op, a, b, c, lossy=False, **more):
        out = check_product(o, kernel, op, a, b, c, lossy, **more)
        if out["why"]:
            wrong.append("%s: not settled: %s" % (what, out["why"]))
        elif out["passed"] + out["accepted"] + out["failed"] != out["numbers"]:
            wrong.append("%s: counts do not add up" % what)
        return out

    def passes(what, op, a, b, c=None, lossy=False, **more):
        out = test(what, op, a, b, o.product(op, a, b) if c is None else c, lossy, **more)
        if out["failed"]:
            wrong.append("%s: the right product fails at %d numbers: %s" % (what, out["failed"], out["failures"][:1]))
        return out

    def refused(what, op, a, b, c, number=None, lossy=False):
        out = test(what, op, a, b, c, lossy)
        if (out["failed"] == 0 if number is None else out["failed"] != number):
            wrong.append("%s: %d numbers refused, wanted %s" % (what, out["failed"], number or "some"))

    def own(a, b):
        """The right product by the program's own kernel, for the cases at the edges (not finite, near 0, three
        real products): there this test is about the check, not about cuBLAS."""
        return kernel(a[None], b[None])[0]

    say("self-test with %s" % name)
    off = [n for n in range(-1074, 1024) if 2.0 ** n != math.ldexp(1.0, n)]     # the test takes 2.0 ** n as exact
    if off:
        wrong.append("2.0 ** n is not exact at %d numbers n, first %d" % (len(off), off[0]))
    say("  powers of two from 2^-1074 to 2^1023")
    sizes = list(range(1, 41)) + [49, 98, 129, 140, 169, 300, 550, 1130]
    count = 0
    for K in sizes:
        for kind in range(6):
            M, N = (4, 5) if K < 200 else (2, 3)
            A, B, loss = made_up(rng, M, K, N, kind)
            a, b = o.put(A), o.put(B)
            c = own(a, b) if loss else o.product("mm", a, b)
            out = passes("K=%d kind %d" % (K, kind), "mm", a, b, c, lossy=loss, plant=True)
            if kind in (0, 3) and not out["planted"]:
                wrong.append("K=%d kind %d: no number was planted" % (K, kind))
            if out["planted"] and out["refused"] != 1:
                wrong.append("K=%d kind %d: the planted number was not refused" % (K, kind))
            # every number changed by twice the allowed bound, outwards
            C = o.get(c)
            S = o.get(kernel(o.put(np.abs(A)[None]), o.put(np.abs(B)[None])))[0]
            change = 2 * (K + .05) * U * S + (K * ETA if loss else 0.)
            sign = rng.choice([-1., 1.], C.shape)
            planted = np.nextafter(C + sign * change, sign * np.inf)
            refused("K=%d kind %d, all numbers changed" % (K, kind), "mm", a, b, o.put(planted), M * N, loss)
            count += 1
    say("  %d sizes times 6 kinds of numbers (%d cases): the right product and each number changed by twice the bound"
        % (len(sizes), count))

    # infinity, NaN, overflow, an entry without any term, a range of sizes that is too wide
    A, B = np.ones((3, 40)), np.ones((40, 3))
    A[0, 0], B[1, 1] = np.inf, np.nan
    a, b = o.put(A), o.put(B)
    c = own(a, b)
    passes("infinity and NaN", "mm", a, b, c)
    X = o.get(c).copy()
    X[0, 0] = 5.
    X[2, 2] = np.inf
    refused("wrong finite and wrong infinite entry", "mm", a, b, o.put(X), 2)
    A, B = np.full((2, 40), 1e200), np.full((40, 2), 1e200)
    A[1] = 1.
    a, b = o.put(A), o.put(B)
    out = passes("overflow", "mm", a, b, own(a, b))
    if out["accepted"] != 2:
        wrong.append("overflow: %d numbers accepted as not finite, wanted 2" % out["accepted"])
    # -infinity: refused if no product is below 0 (overflow or a factor +infinity), accepted if one is
    minus = o.put(np.full((1, 1), -math.inf))
    for J in (4, 40):
        A, B = np.full((1, J), 2.0 ** 512), np.full((J, 1), 2.0 ** 511)
        refused("-infinity from factors >= 0 that overflow, J=%d" % J, "mm", o.put(A), o.put(B), minus, 1)
        A[0, 1] = np.inf
        refused("-infinity from factors >= 0, one infinite, J=%d" % J, "mm", o.put(A), o.put(B), minus, 1)
        A = -np.full((1, J), 2.0 ** 512)
        out = passes("-infinity from products below 0, J=%d" % J, "mm", o.put(A), o.put(B), minus)
        if out["accepted"] != 1:
            wrong.append("-infinity from products below 0, J=%d: not accepted" % J)
    a, b = o.put(np.zeros((1, 3))), o.put(np.ones((3, 1)))
    passes("no term, result 0", "mm", a, b, o.put(np.zeros((1, 1))), lossy=True)
    refused("no term, result 2^-1074", "mm", a, b, o.put(np.full((1, 1), ETA)), 1, lossy=True)
    a, b = o.put(np.array([[1e300, 1e-300]])), o.put(np.array([[1.], [1.]]))
    out = check_product(o, kernel, "mm", a, b, own(a, b), False)
    if not out["why"] or out["passed"]:
        wrong.append("too wide a range of sizes: it must be not settled")
    # large factors and no overflow: a C that is not finite must be refused
    for big in (1e4, 2.0 ** 500):
        a, b = o.put(np.full((1, 40), big)), o.put(np.full((40, 1), big))
        for bad in (math.inf, math.nan):
            refused("%r from factors %g that cannot overflow" % (bad, big), "mm", a, b, o.put(np.full((1, 1), bad)), 1)
    say("  not finite, -infinity, overflow, no term, too wide a range")

    # complex: four real products pass, three lose small imaginary parts
    P, Q, R, T = (rng.standard_normal(s) for s in ((6, 9), (6, 9), (9, 6), (9, 6)))
    Q, T = Q * 2.0 ** -45, T * 2.0 ** -45
    a, b = o.put(P + 1j * Q), o.put(R + 1j * T)
    passes("complex with small imaginary parts", "mm", a, b, own(a, b))
    p, q, r, t = (o.put(x) for x in (P, Q, R, T))
    x, y, z = o.product("mm", p, r), o.product("mm", q, t), o.product("mm", p + q, r + t)
    three = o.put(o.get(x - y) + 1j * o.get(z - x - y))
    refused("complex from three real products", "mm", a, b, three)

    # the four kinds of products, with views and conjugates; then one entry changed
    def cplx(shape):
        return rng.standard_normal(shape) + 1j * rng.standard_normal(shape)

    for label, draw in (("real", rng.standard_normal), ("complex", cplx)):
        cases = [("mm", o.put(draw((7, 12))), o.put(draw((12, 5)))),
                 ("mm", o.put(draw((7, 45))), o.put(draw((45, 5)))),
                 ("mm", o.put(draw((12, 7))).T, o.put(draw((5, 12))).conj().T),
                 ("bmm", o.put(draw((3, 7, 20))), o.put(draw((3, 20, 5)))),
                 ("mv", o.put(draw((7, 50))), o.put(draw((50,)))),
                 ("dot", o.put(draw((60,))), o.put(draw((60,))))]
        for op, a, b in cases:
            what = "%s %s %s" % (label, op, "x".join(map(str, a.shape)))
            c = o.plain(o.product(op, a, b))
            passes(what, op, a, b, c, plant=True)
            C = o.get(c).copy()
            A, B = o.get(o.plain(a)), o.get(o.plain(b))
            S = np.atleast_1d(np.abs(A) @ np.abs(B))
            at = S.size // 3
            flat = np.atleast_1d(C).reshape(-1)
            J = (2 if label == "complex" else 1) * A.shape[-1]
            # for complex factors S here is the sum of |x|*|y|, which is not smaller than the S of either part
            change = 2 * (J + .05) * U * S.reshape(-1)[at]
            flat[at] += 1j * change if label == "complex" else change
            refused(what + ", one entry changed", op, a, b, o.put(flat.reshape(C.shape)), 1)
            # the same, cut into blocks of a few numbers
            out = check_product(o, kernel, op, a, b, o.put(flat.reshape(C.shape)), False, limit=11)
            if out["failed"] != 1 or out["passed"] + out["failed"] != out["numbers"]:
                wrong.append(what + ", in blocks: %d refused of %d numbers" % (out["failed"], out["numbers"]))
    say("  mm, bmm, mv, dot, real and complex: right, and one entry changed")

    # one level of Strassen's method on badly scaled factors
    for label, draw, K in (("real", rng.standard_normal, 24), ("real", rng.standard_normal, 128),
                           ("complex", cplx, 64)):
        A, B = draw((1, 16, K)), draw((1, K, 16))
        A[:, :8, :K // 2] *= 2.0 ** 40
        B[:, :K // 2, :8] *= 2.0 ** 40
        a, b = o.put(A), o.put(B)
        passes("badly scaled %s K=%d" % (label, K), "bmm", a, b)
        refused("Strassen, badly scaled %s K=%d" % (label, K), "bmm", a, b, o.plain(strassen(o, a, b)))
    say("  Strassen's method, one level, on badly scaled factors")

    # one term left out
    for K in (7, 32, 33, 200):
        A, B = rng.standard_normal((5, K)), rng.standard_normal((K, 6))
        d = K // 2
        keep = [k for k in range(K) if k != d]
        c = o.product("mm", o.put(A[:, keep]), o.put(B[keep]))
        masks = []
        check_product(o, kernel, "mm", o.put(A), o.put(B), c, False, masks=masks)
        must = np.abs(np.outer(A[:, d], B[d])) > 4 * (K + .05) * U * (np.abs(A) @ np.abs(B))
        if not must.any() or (must & ~masks[0][3][0]).any():
            wrong.append("a dropped term, K=%d: not refused everywhere" % K)
    say("  a term left out")

    # the diagonal of Y @ Y.T (holds/enclosures.py:741). Rows near 2^-545: the allowance for losses lets a diagonal
    # number -2^-1074 pass (B), only the test of the diagonal refuses it.
    a = o.put(np.full((3, 4), 2.0 ** -545))
    b = o.put(np.full((4, 3), 2.0 ** -545))

    def diag(what, c, bad, failed=None, left=a, right=b, **more):
        out = test("diagonal, " + what, "mm", left, right, o.put(c), True, diagonal=True, **more)
        rows = c.shape[0]
        if (out["diagonal"], out["below"]) != (rows, bad) or (failed is not None and out["failed"] != failed):
            wrong.append("diagonal, %s: tested %d, not >= 0 %d, failed %d" % (what, out["diagonal"], out["below"],
                                                                             out["failed"]))
        return out

    def with_(i, j, value, base=np.zeros((3, 3))):
        c = base.copy()
        c[i, j] = value
        return c

    for value in (0.0, -0.0, ETA):
        diag("good %r" % value, with_(1, 1, value), 0, 0)
    for value in (-ETA, -1e-300, -math.inf, math.nan):
        diag("planted %r" % value, with_(1, 1, value), 1, 1)
    if test("-2^-1074 without the diagonal test", "mm", a, b, o.put(with_(1, 1, -ETA)), True)["failed"]:
        wrong.append("diagonal: (B) refuses -2^-1074 here, so the case shows nothing")
    diag("off the diagonal -2^-1074", with_(1, 0, -ETA), 0, 0)
    for limit in (1, 3, 5, 6):                       # the last number of the last block
        diag("last block, limit %d" % limit, with_(2, 2, -ETA), 1, 1, limit=limit)
    diag("one triangle only", np.tril(with_(2, 2, -ETA)), 1, 1)
    diag("upper triangle only", np.triu(with_(0, 0, -ETA)), 1, 1)
    out = diag("place and value", with_(2, 2, -ETA), 1, 1)
    if not out["failures"] or not all(w in out["failures"][0] for w in ("row 2 column 2", "C=-5e-324", "DIAGONAL")):
        wrong.append("diagonal: place and value: %s" % out["failures"])
    y = rng.standard_normal((5, 60))
    y_, yt = o.put(y), o.put(y.T.copy())
    diag("an ordinary Y @ Y.T", o.get(o.product("mm", y_, yt)), 0, 0, left=y_, right=yt)
    say("  the diagonal of Y @ Y.T: 0, -0.0 and tiny pass; below 0 and NaN are refused, in every block and triangle")

    for item in wrong:
        say("FAILED " + item)
    say("self-test: %s" % ("all as wanted" if not wrong else "%d not as wanted" % len(wrong)))
    return wrong


def recorder_selftest(torch, o, kernel, refused):
    """Does the recorder see `@`, matmul, einsum, mv, dot, and refuse a changed result? Does the monitor of the
    program report the same range events with the recorder around it? The operation counts are printed only."""
    from nsorbit.arith import range_monitor_torch as monitor
    wrong = []
    real = o.put(np.random.default_rng(2).standard_normal((40, 40)))
    comp = torch.complex(real, real.T.contiguous())
    stack = real.reshape(4, 10, 40)
    v = real[:, 3].contiguous()
    cases = [("A @ B", 1, lambda: real @ real), ("complex A @ B", 1, lambda: comp @ comp.conj()),
             ("A @ B.T", 1, lambda: real @ real.T), ("batched @", 1, lambda: stack @ real),
             ("batched by batched @", 1, lambda: stack @ stack.transpose(1, 2)),
             ("matmul", 1, lambda: torch.matmul(real, real)),
             ("einsum", 1, lambda: torch.einsum("ij,jk->ik", real, real)),
             ("einsum with three factors", 2, lambda: torch.einsum("mr,irs,ns->imn", real[:8, :10], stack, real[:6])),
             ("einsum, batched", 1, lambda: torch.einsum("kca,rsa->kcrs", stack, stack)),
             ("A @ v", 1, lambda: real @ v), ("v @ v", 1, lambda: v @ v), ("torch.mm", 1, lambda: torch.mm(real, real)),
             ("torch.bmm", 1, lambda: torch.bmm(stack, stack.transpose(1, 2))),
             ("torch.mv", 1, lambda: torch.mv(real, v)), ("torch.dot", 1, lambda: torch.dot(v, v))]

    def tamper(result):
        changed = result.resolve_conj().clone()
        changed.reshape(-1)[0] += 1.0
        return changed

    def one(product, **more):
        book = Book(o, kernel, "selftest")
        book.label = "self-test:1"
        with recorder(torch, book, refused, **more):
            product()
        return book, book.lines.get("self-test:1", empty_line())

    for name, calls, product in cases:
        book, line = one(product)
        if line["calls"] < calls or line["failed"] or line["unsettled_calls"] or book.unexpected:
            wrong.append("recorder, %s: %d calls seen (wanted %d), %d failed, %s"
                         % (name, line["calls"], calls, line["failed"], line["why"] or sorted(book.unexpected)))
        book, line = one(product, tamper=tamper)
        if not line["failed"]:
            wrong.append("recorder, %s: a changed result was not refused" % name)
    book, _ = one(lambda: torch.addmm(real, real, real))
    if not book.unexpected:
        wrong.append("recorder: addmm was not flagged")

    def work():
        x = real @ real
        y = torch.einsum("kca,rsa->kcrs", stack, stack)
        return x.abs().amax(), y.sum(), real @ v

    with monitor.state(True, numpy_raise=False):
        work()
        alone = monitor.report()[:2]
    book = Book(o, kernel, "selftest")
    book.label = "self-test:1"
    with recorder(torch, book, refused):
        with monitor.state(True, numpy_raise=False):
            work()
            around = monitor.report()[:2]
    seen = book.lines.get("self-test:1", empty_line())["calls"]
    if alone[1] != around[1] or seen < 3:
        wrong.append("monitor inside the recorder: range events %d without, %d with it; %d products seen"
                     % (alone[1], around[1], seen))
    say("operations counted by the monitor of the program: %d without the recorder, %d with it" % (alone[0], around[0]))
    for item in wrong:
        say("FAILED " + item)
    say("self-test of the recorder: %s" % ("all as wanted" if not wrong else "%d not as wanted" % len(wrong)))
    return wrong


# ---------------------------------------------------------------------------------------------------------------------

def report_stage(stage, lines):
    say("== stage %s, by line of the program (numbers: a complex entry has two)" % stage)
    for where in sorted(lines, key=lambda x: (x.rpartition(":")[0], int(x.rpartition(":")[2]))):
        v = lines[where]
        say("  %-34s %s %s  calls %d, entries %d, numbers %d, J %s to %s, largest ratio %.4g"
            % (where, "/".join(v["ops"]), "/".join(v["types"]), v["calls"], v["entries"], v["numbers"], v["J_low"],
               v["J_high"], v["ratio"]))
        say("  %34s passed %d, not finite %d (of them accepted %d), failed %d, not settled: %d calls; calls with J above "
            "the page's count: %d; entries with the bits of the own kernel %d of %d; calls with factors in one memory "
            "%d; planted %d, refused %d%s%s"
            % ("", v["passed"], v["not_finite"], v["accepted"], v["failed"], v["unsettled_calls"], v["above"],
               v["equal"],
               v["compared_own"],
               v["shared"], v["planted"], v["refused"],
               "; a proposal, nothing is asked" if rule_of(stage, where) == "report" else "",
               "; diagonal numbers tested %d, not >= 0: %d" % (v["diagonal"], v["below"])
               if (stage, where) in DIAGONAL else ""))
        for text in v["why"]:
            say("  %34s NOT SETTLED: %s" % ("", text))
        for text in v["failures"]:
            say("  %34s FAILS: %s" % ("", text))


def problems_of_stage(stage, lines, complete):
    """(problems, notes) from the counts of a stage."""
    problems, notes = [], []
    for where, v in sorted(lines.items()):
        asked = rule_of(stage, where) != "report"
        if asked and v["failed"]:
            problems.append("%s: %d numbers fail" % (where, v["failed"]))
        if asked and v["unsettled_calls"]:
            problems.append("%s: %d calls not settled" % (where, v["unsettled_calls"]))
        if asked and v["above"]:
            problems.append("%s: %d calls have a J above the count of the page (J to %s)"
                            % (where, v["above"], v["J_high"]))
        if asked and not v["failed"] and not v["unsettled_calls"] and v["passed"] + v["accepted"] != v["numbers"]:
            problems.append("%s: the counts do not add up" % where)
        if (stage, where) in DIAGONAL:
            if v["below"]:
                problems.append("%s: %d diagonal numbers are not >= 0" % (where, v["below"]))
            # c calls with k by k results: c*k*k numbers and c*k diagonal numbers, so diagonal^2 = numbers * calls
            if not v["diagonal"] or v["diagonal"] ** 2 != v["numbers"] * v["calls"]:
                problems.append("%s: the diagonal test was not made on every result (%d diagonal numbers, %d numbers, "
                                "%d calls)" % (where, v["diagonal"], v["numbers"], v["calls"]))
        if v["refused"] != v["planted"]:
            problems.append("%s: a planted wrong number was not refused (%d of %d)" % (where, v["refused"], v["planted"]))
        if not v["planted"]:
            notes.append("%s: no wrong number could be planted on the real data" % where)
    for file, low, high, _, _ in RULES[stage]:
        if not any("%s:%d" % (file, n) in lines for n in range(low, high + 1)):
            text = "no product was seen at %s:%d of stage %s" % (file, low, stage)
            (problems if complete else notes).append(text)
    return problems, notes


def main(data, work, program, only, units, hook_file=None):
    import tempfile
    data, work = os.path.abspath(data), os.path.abspath(work)
    program, package = program_paths(program)
    if not sys.dont_write_bytecode:
        say("start with python3 -B: nothing may be written")
        return 2
    if sys.pycache_prefix is not None:
        say("PYTHONPYCACHEPREFIX is set: compiled files from elsewhere could run in place of PROGRAM; unset it")
        return 2
    if not os.path.isfile(os.path.join(package, "driver", "stages.py")):
        say("PROGRAM is not the folder nsorbit or the folder that holds it: " + program)
        return 2
    compiled = [os.path.join(d, n) for d, subdirs, names in os.walk(package) for n in subdirs + names
                if n == "__pycache__" or n.endswith((".pyc", ".pyo"))]
    if compiled:
        say("PROGRAM holds compiled Python files, the run's workers would refuse it: " + compiled[0])
        return 2
    started = time.time()
    job = tempfile.mkdtemp(prefix="nsbn-cublas-checked-", dir=os.environ.get("TMPDIR") or "/tmp")
    set_environment(program, job)
    build_of_run = os.path.join(work, "build")
    if os.path.isdir(build_of_run):
        copy_of_build(build_of_run, os.path.join(job, "build"))

    try:
        import torch
    except Exception as e:
        say("no PyTorch: %s: %s" % (type(e).__name__, e))
        return 2
    if not torch.cuda.is_available():
        say("no card")
        return 2
    torch.backends.cuda.matmul.allow_tf32 = False
    say("P4 by checking: every product of cuBLAS of the three stages against a reference with a proved error")
    say("script %s" % os.path.abspath(__file__))
    card_facts(torch)
    differ = other_versions(torch)
    versions = versions_here(torch, quiet=True)          # of this process; each unit must have the same
    if differ:
        for item in differ:
            say("PROBLEM: " + item)
        say("THE CHECK DOES NOT WORK HERE: the versions are not those of the run; nothing was computed")
        return 2
    memory = memory_state(torch)
    say("memory of the card before the units: error correction %s, uncorrected errors %s" % memory)
    if memory != SOUND_MEMORY:
        say("P4 NOT SETTLED: the memory of the card is not as the run asked it; nothing was computed")
        return 1
    from nsorbit.data import open_data
    from nsorbit.driver.stages import BY_NAME, target
    from nsorbit.driver.store import DONE, file_checksum, package_checksum
    checksum = package_checksum()
    script_sum = own_sum()
    say("script sum %s" % script_sum)
    say("program %s, sum of the package %s" % (package, checksum))
    say("DATA %s\nWORK %s\nfolder of the job %s (left there)" % (data, work, job))
    if hook_file:
        try:
            say("after-check module %s, sum %s" % (hook_file, file_checksum(hook_file)))
        except OSError as e:
            say("after-check module %s cannot be read (%s): every call will be 'not exported'" % (hook_file, e))
    for name in STAGES:
        if BY_NAME[name].fma_products or BY_NAME[name].env != "count":
            say("the list of stages of PROGRAM does not say what the check assumes for " + name)
            return 2

    class Nothing:                                   # the unit lists need only the data
        pass

    ctx = Nothing()
    ctx.data = open_data(data)
    ctx.params = ctx.data.params
    plan, every = {}, {}
    for name in STAGES:
        if only and name != only:
            continue
        every[name] = [u for u in target(BY_NAME[name].units)(ctx) if u != "columns"]      # "columns" uses no card
        plan[name] = every[name] if units is None else every[name][units[0]:units[1]]
        if not plan[name]:
            say("no unit of %s in --units (it has %d)" % (name, len(every[name])))
            return 1

    say("\n== are these the files of the run?")
    wanted = [(name, unit) for name in plan for unit in plan[name]]
    if "cell_models" in plan:                        # it reads the units of bounds_second_model
        inputs = target(BY_NAME["bounds_second_model"].units)(ctx)
        wanted += [("bounds_second_model", u) for u in inputs if ("bounds_second_model", u) not in wanted]
    bad, of_units, of_data = check_files(work, ctx.data.root, wanted, checksum, file_checksum, DONE)
    say("%d files of %d units of WORK and %d files of DATA compared with the sums of the run: %s"
        % (of_units, len(wanted), of_data, "all equal" if not bad else "%d problems" % len(bad)))
    if bad:
        for item in bad[:20]:
            say("PROBLEM: " + item)
        say("P4 NOT SETTLED: these are not the files of the run; nothing was computed")
        return 1
    say("In our run these stages took, by the records in WORK:")
    for name in plan:
        seconds, finished = time_in_run(work, name, DONE)
        say("  %-20s %s" % (name, "%.2f card-hours in %d units" % (seconds / 3600, finished) if finished
                            else "no record"))

    say("\n== self-test on the card, with planted wrong products")
    try:
        torch, build = prepare_card(job)
        from nsorbit.arith import fma_products
        o = TorchOps(torch)
        with np.errstate(all="ignore"):
            wrong = selftest(o, fma_products.batched_product, "PyTorch on the card")
            wrong += recorder_selftest(torch, o, fma_products.batched_product, fma_products.REFUSED)
        from_run, built = where_from(build.library_records(), work)
        say("the program's own kernel: library %s" % ("of the run" if from_run and not built
                                                     else "built anew in the folder of the job"))
    except Exception as e:
        import traceback
        traceback.print_exc()
        wrong = ["%s: %s" % (type(e).__name__, e)]
    if outside_program(package):
        for item in outside_program(package):
            say("PROBLEM: a module of the program was loaded from outside PROGRAM: " + item)
        say("THE CHECK DOES NOT WORK HERE: nothing was computed")
        return 2
    if wrong:
        say("THE CHECK DOES NOT WORK HERE: the self-test on the card failed; no product of the run was tested.\n"
            "If only lines of \"the right product\" failed, look at them: cuBLAS itself may be the cause.")
        return 2
    torch.cuda.empty_cache()

    problems, notes, done = [], [], {}
    exported = {"handed": 0, "not_exported": 0, "errors": 0, "units_without": 0}
    total = {key: 0 for key in SUMS}
    for name in STAGES:
        if name not in plan:
            continue
        say("\n== stage %s: %d of %d units" % (name, len(plan[name]), len(every[name])))
        lines, done[name] = {}, []
        for index, unit in enumerate(plan[name]):
            code, result = start_unit(data, work, program, name, unit, job, hook_file)
            if hook_file:
                kept = (result or {}).get("hook")
                if kept:
                    exported["handed"] += kept["handed"]
                    exported["not_exported"] += kept["not_exported"]
                    exported["errors"] += int(bool(kept["error"]))
                if not kept or code != 0:
                    exported["units_without"] += 1
            if result is None or code != 0:
                problems.append("%s/%s: the unit did not finish (exit code %s); see its messages above"
                                % (name, unit, code))
                say("PROBLEM: " + problems[-1])
                continue
            for where, v in result["lines"].items():
                merge_lines(lines.setdefault(where, empty_line()), v)
                for text in v["why"] + v["failures"]:
                    say("  %s: %s" % (where, text))
            here = unit_problems(name, unit, result)
            if result.get("script_sum") != script_sum:
                here.append("%s/%s: the unit ran another script, sum %s" % (name, unit, result.get("script_sum")))
            if result.get("versions") != versions:
                here.append("%s/%s: the versions in the process of this unit are not those of the first: %s"
                            % (name, unit, result.get("versions")))
            problems += here
            for text in here:
                say("PROBLEM: " + text)
            notes += ["a count of the monitor differs from the run's: " + x for x in result["notes"]]
            if not result["different"] and not result["missing"]:
                done[name].append(unit)
            calls = sum(v["calls"] for v in result["lines"].values())
            asked = [v for where, v in result["lines"].items() if rule_of(name, where) != "report"]
            say("  unit %s (%d of %d): %d products tested, numbers failed %d, calls not settled %d; files compared %d, "
                "different %d; %.0f s, of them %.0f s in the check; libraries of the run %d, built anew %d; "
                "largest memory %.1f GB; %.0f s used in all"
                % (unit, index + 1, len(plan[name]), calls, sum(v["failed"] for v in asked),
                   sum(v["unsettled_calls"] for v in asked), result["compared"],
                   len(result["different"]), result["seconds"], result["check_seconds"], result["from_run"],
                   result["built"], result["memory"], time.time() - started))
        report_stage(name, lines)
        say("  lines of the table with a product: %d of %d"
            % (sum(any("%s:%d" % (f, n) in lines for n in range(a, b + 1)) for f, a, b, _, _ in RULES[name]),
               len(RULES[name])))
        more, seen = problems_of_stage(name, lines, plan[name] == every[name])
        problems += more
        notes += seen
        for where, v in lines.items():
            if rule_of(name, where) != "report":
                for key in SUMS:
                    total[key] += v[key]

    after = memory_state(torch)
    say("memory of the card after the units: error correction %s, uncorrected errors %s" % after)
    if after != SOUND_MEMORY:
        problems.append("the memory of the card after the units is not as the run asked it: %s, %s" % after)

    say("")
    for item in notes:
        say("note: " + item)
    for item in problems:
        say("PROBLEM: " + item)
    covered = "; ".join("%s %d of %d units (%s%s)" % (name, len(plan[name]), len(every[name]), plan[name][0],
                                                      "" if len(plan[name]) == 1 else " to " + plan[name][-1])
                        for name in plan)
    whole = len(plan) == len(STAGES) and all(plan[n] == every[n] for n in plan)
    ok = not problems and total["calls"] > 0 and all(done[n] == plan[n] for n in plan)
    if hook_file:
        say("after-check: %d calls handed over, %d not exported, %d units with an error of the module, %d units that "
            "did not report or did not finish. This has no part in the result of the check."
            % (exported["handed"], exported["not_exported"], exported["errors"], exported["units_without"]))
    say("%d s in all" % (time.time() - started))
    if ok:
        say("P4 CHECKED AND PASSED for %s: %d products of cuBLAS, %d numbers, all within (J+0.05)u*S plus the "
            "allowance (not finite and accepted: %d); all arrays and summaries of these units equal to the run's (the "
            "count range_ops of the monitor apart, see the notes); no range event. The proposals at "
            "models/cell_models.py:362 are not counted.%s%s"
            % (covered, total["calls"], total["numbers"], total["accepted"],
               " The units of cell_models are passed only under the condition that all units of bounds_second_model "
               "pass." if "cell_models" in plan and ("bounds_second_model" not in plan or
                                                     plan["bounds_second_model"] != every["bounds_second_model"])
               else "",
               "" if whole else " THIS IS NOT THE WHOLE OF P4: nothing is said on other units and stages."))
        return 0
    say("P4 NOT SETTLED for %s: %d problem(s) above; %d products, %d numbers, of them failed %d, calls not settled %d"
        % (covered, len(problems), total["calls"], total["numbers"], total["failed"], total["unsettled_calls"]))
    return 1


def usage():
    """Exit 2 also with python -OO, where the text at the top is gone (sys.exit(None) would say "passed")."""
    print(__doc__ or "usage: cublas_checked.py DATA WORK PROGRAM [--stage NAME [--units FIRST:END]]", file=sys.stderr)
    sys.exit(2)


if __name__ == "__main__":
    args = sys.argv[1:]
    hook_file = None
    if "--after-check" in args:
        at = args.index("--after-check")
        if args.count("--after-check") != 1 or at + 1 >= len(args) or args[at + 1].startswith("--"):
            sys.exit("--after-check MODULE_FILE, once")
        hook_file, args = os.path.abspath(args[at + 1]), args[:at] + args[at + 2:]
    if args == ["--selftest"]:
        with np.errstate(all="ignore"):
            sys.exit(1 if selftest(NumpyOps(), chain, "NumPy %s on the processor, no card and no PyTorch; the "
                                   "program's kernel is replaced by a plain chain" % np.__version__) else 0)
    if len(args) == 7 and args[3] == "--child":
        sys.exit(run_unit(args[0], args[1], args[2], args[4], args[5], args[6], hook_file))
    only = units = None
    if len(args) == 7 and args[5] == "--units" and args[6].count(":") == 1 \
            and all(x.isdigit() for x in args[6].split(":")):
        args, units = args[:5], tuple(map(int, args[6].split(":")))
        if units[0] >= units[1]:
            sys.exit("--units FIRST:END, with FIRST below END")
    if len(args) == 5 and args[3] == "--stage" and args[4] in STAGES:
        args, only = args[:3], args[4]
    if len(args) != 3:
        usage()
    if units is not None and only is None:
        usage()
    try:
        code = main(args[0], args[1], args[2], only, units, hook_file)
    except Exception:
        import traceback
        traceback.print_exc()
        say("P4 NOT SETTLED: the script stopped with an error")
        code = 1
    sys.exit(code)
