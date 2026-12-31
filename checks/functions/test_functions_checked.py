"""Test of functions_checked.py on the processor: no card, no PyTorch, no program run.

    python3 -B test_functions_checked.py [PROGRAM_KERNELS]

Needs NumPy, mpmath, Python 3.13 (math.fma) and clang++ or g++.  It compiles the text of the kernel for the processor
(-ffp-contract=off), with NumPy arrays in place of arrays on the card, and drives the recorder with a stand-in for
PyTorch's operations.  PROGRAM_KERNELS (the folder nsorbit/arith/kernels) adds a syntax and type check of the card's
text with the program's exact_arith.cuh, with stubs for CUDA.  What this does not test is listed at the end.
"""
import contextlib
import math
import os
import shutil
import subprocess
import sys
import tempfile

import mpmath as mp
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import functions_checked as F

bad = []


def check(ok, what):
    if not ok:
        bad.append(what)
        print("FAILED", what)


COMPILER = shutil.which("clang++") or shutil.which("g++")
TMP = tempfile.mkdtemp(prefix="fc-test-")


def compile_text(text, name, extra=(), shared=True):
    source, target = os.path.join(TMP, name + ".cpp"), os.path.join(TMP, name + ".so")
    with open(source, "w") as f:
        f.write(text)
    command = [COMPILER, "-std=c++17", "-O2", "-ffp-contract=off", "-Wall", "-Wno-unused-function",
               "-Wno-unused-variable", *extra]
    command += ["-shared", "-fPIC", "-o", target, source] if shared else ["-fsyntax-only", source]
    run = subprocess.run(command, capture_output=True, text=True)
    if run.returncode:
        print(run.stderr[:3000])
    check(run.returncode == 0, "the kernel text %s does not compile" % name)
    return target, run.stderr


# ---- 1. constants and formulas against design_test.py ---------------------------------------------------------------
def design():
    with open(os.path.join(HERE, "design_test.py")) as f:
        text = f.read()
    assert text.rstrip().endswith("sys.exit(main())")
    space = {"__name__": "design_test_functions"}
    prec = mp.mp.prec
    exec(compile(text.rstrip()[:-len("sys.exit(main())")], "design_test.py", "exec"), space)
    return space, prec


def same_bits(a, b):
    return a == b or (a != a and b != b)


def test_against_design():
    D, _ = design()
    check(F.LN2 == D["LN2"] and F.PIO2 == D["PIO2"] and F.INV_LN2 == D["INV_LN2"] and F.INV_PIO2 == D["INV_PIO2"],
          "constants of ln 2 and pi/2 differ from design_test.py")
    check(F.C_EXP == D["C_EXP"] and F.C_SIN == D["C_SIN"] and F.C_COS == D["C_COS"], "coefficients differ")
    rng = np.random.default_rng(7)
    total = 0
    for kind in ("exp", "cosh", "sin", "cos", "tan", "asin", "acos", "log", "log1p", "atan2", "hypot", "pow", "cmul",
                 "cdiv", "csqrt", "csin", "ccos", "cexp"):
        a, b = F.cases(kind, rng, 400)
        with np.errstate(all="ignore"):
            y = np.asarray(F.library_value(kind, a, b))
        blist = [0.0] * len(a) if b is None else b.tolist()
        differ = 0
        for x, w, z in zip(a.tolist(), blist, y.tolist()):
            c = lambda u: (u.real, u.imag)
            try:
                mine = F.twin(kind, x, w, z)
                if kind in ("atan2", "hypot"):
                    theirs = D["t_" + kind](x, w, z)
                elif kind == "pow":
                    theirs = D["t_pow"](x, w, z)
                elif kind in ("cmul", "cdiv"):
                    theirs = D["t_" + kind](c(x), c(w), c(z))
                elif kind in ("csqrt", "cexp"):
                    theirs = D["t_" + kind](c(x), c(z))
                elif kind in ("csin", "ccos"):
                    theirs = D["t_csin"](c(x), c(z), kind == "ccos")
                else:
                    theirs = D["t_" + kind](x, z)
            except (ValueError, ZeroDivisionError, OverflowError, TypeError):
                continue
            total += 1
            differ += not same_bits(mine, theirs)
        check(differ == 0, "%s: the formulas of the script differ from design_test.py at %d arguments" % (kind, differ))
    print("1. formulas of the script and of design_test.py: same bits at %d arguments, constants equal" % total)


# ---- 2. the kernel on the processor ----------------------------------------------------------------------------------
def host_checker(package=None, free=True):
    return F.Checker(F.NumpyArrays(), F.HostRunner(LIBRARY), package, free)


def test_kernel():
    print("2. the kernel text on the processor against the formulas, right values, moved values:")
    wrong = F.selftest_kernel(host_checker(), np.random.default_rng(20261229), 1200)
    for text in wrong:
        check(False, "kernel: " + text)


def codes_of(kind, triples, k=None, **over):
    """The kernel's codes at [(a, b, value)]."""
    checker = host_checker()
    k = F.DEFAULT[kind] if k is None else k
    lim = dict(lim=F.limit(k), lim_real=F.limit(k), lim_b0=F.limit(k), alt=False,
               loss={"modulus": 3.0, "cmul": 1.0, "cdiv": 0.5, "crecip": 0.5}.get(kind, 0.0))
    lim.update(over)
    cx_a = any(isinstance(t[0], complex) for t in triples)
    cx_b = any(isinstance(t[1], complex) for t in triples)
    parts = []
    for j, cx in ((0, cx_a), (1, cx_b)):
        parts.append((checker.b.put([t[j] for t in triples], cx), 0j, cx))
    values, codes = checker.again(kind, lim, parts[0], parts[1], triples)
    return codes, values


def rounded(z):
    if isinstance(z, mp.mpc):
        return complex(float(z.real), float(z.imag))
    return float(z)


def test_edges():
    mp.mp.prec = 2200
    big, tiny, inf, nan = 1.7976931348623157e308, 5e-324, math.inf, math.nan
    near = F.near
    one = {"exp": (mp.exp, [0.0, 1.0, 709.78, -708.0, tiny, -tiny]),
           "cosh": (mp.cosh, [0.0, 1.0, -1.0, 710.0, -710.0]),
           "sin": (mp.sin, [0.0, math.pi, math.pi / 2, 1048576.0, -1048576.0, tiny, 355.0]),
           "cos": (mp.cos, [0.0, math.pi, math.pi / 2, 1048576.0, tiny]),
           "tan": (mp.tan, [0.0, math.pi / 4, math.pi / 2, math.pi]),
           "asin": (mp.asin, [0.0, 1.0, -1.0, near(1.0, -1), 0.5, 1e-200]),
           "acos": (mp.acos, [1.0, -1.0, near(1.0, -1), near(-1.0, 1), 0.0]),
           "log": (mp.log, [1.0, near(1.0, 1), near(1.0, -1), tiny, 2.0 ** -1022, big]),
           "log1p": (mp.log1p, [0.0, tiny, -tiny, 1e-300, -near(1.0, -1), 1e-10, big]),
           "log2": (lambda x: mp.log(x, 2), [1.0, 2.0, near(2.0, -1), tiny, big])}
    total = 0
    for kind, (f, args) in one.items():
        codes, _ = codes_of(kind, [(x, 0.0, rounded(f(mp.mpf(x)))) for x in args])
        for x, c in zip(args, codes):
            check(c in (0, 2), "%s(%r), correctly rounded: code %d" % (kind, x, c))
        total += len(args)
    two = {"atan2": (mp.atan2, [(1.0, 1.0), (-3.0, -4.0), (1e300, 1e300), (1.0, -1.0), (1.0, 0.0)]),
           "hypot": (mp.hypot, [(3e300, 4e300), (1.0, 1e-300), (big, 0.0), (tiny, 0.0)]),
           "pow": (mp.power, [(2.0, 1023.0), (-8.0, 3.0), (-8.0, 4.0), (near(1.0, 1), 1e15), (0.5, 0.5), (7.0, 0.0)])}
    for kind, (f, args) in two.items():
        codes, _ = codes_of(kind, [(a, b, rounded(f(mp.mpf(a), mp.mpf(b)))) for a, b in args])
        for x, c in zip(args, codes):
            check(c in (0, 2), "%s%r, correctly rounded: code %d" % (kind, x, c))
        total += len(args)
    cplx = {"modulus": (abs, [0j, complex(3e300, 4e300), complex(tiny, tiny), complex(1, 1e-300)]),
            "angle": (mp.arg, [complex(1, 0), complex(-1, 0), complex(0, 1), complex(0, -1), complex(1e-200, -1e200)]),
            "csin": (mp.sin, [0j, complex(1, 0), complex(0, 50), complex(math.pi, 1e-300), complex(1, -700)]),
            "ccos": (mp.cos, [0j, complex(1, 0), complex(0, 50), complex(math.pi / 2, 1e-300)]),
            "cexp": (mp.exp, [0j, complex(0, math.pi), complex(1, 1), complex(-700, 3), complex(700, -3)]),
            "csqrt": (mp.sqrt, [0j, complex(4, 0), complex(-4, 0), complex(1e-100, 1e100), complex(1, -1e-300),
                                complex(-3, 4), complex(-3, -4)]),
            "crecip": (lambda z: 1 / z, [complex(1, 0), complex(0, 2), complex(1e150, 1e150), complex(1e-150, 1)])}
    for kind, (f, args) in cplx.items():
        values = []
        for x in args:
            y = f(mp.mpc(x))
            values.append(rounded(y if kind not in ("modulus", "angle") else mp.mpf(y)))
        codes, _ = codes_of(kind, [(x, 0.0, y) for x, y in zip(args, values)])
        for x, y, c in zip(args, values, codes):
            check(c in (0, 2), "%s(%r), correctly rounded %r: code %d" % (kind, x, y, c))
        total += len(args)
    for kind, f, args in (("cmul", lambda a, b: a * b, [(complex(1, 1), complex(1, -1)), (0j, complex(3, 4)),
                                                        (complex(1e154, 0), complex(1e154, 0))]),
                          ("cdiv", lambda a, b: a / b, [(complex(1, 1), complex(1, -1)), (0j, complex(3, 4)),
                                                        (complex(1, 0), complex(3, 0))])):
        codes, _ = codes_of(kind, [(a, b, rounded(f(mp.mpc(a), mp.mpc(b)))) for a, b in args])
        for x, c in zip(args, codes):
            check(c in (0, 2), "%s%r, correctly rounded: code %d" % (kind, x, c))
        total += len(args)

    # not finite arguments: accepted with the named value only; wrong or unsettled ones: code 3 or 4
    expect = [
        ("exp", (inf, 0.0, inf), 1), ("exp", (-inf, 0.0, 0.0), 1), ("exp", (nan, 0.0, nan), 1),
        ("exp", (inf, 0.0, 1.0), 3), ("exp", (710.0, 0.0, inf), 1), ("exp", (1.0, 0.0, inf), 3),
        ("exp", (709.78, 0.0, inf), 3), ("exp", (-800.0, 0.0, 0.0), 4), ("exp", (-720.0, 0.0, 0.0), 3),
        ("cosh", (711.0, 0.0, inf), 1), ("cosh", (inf, 0.0, inf), 1), ("cosh", (700.0, 0.0, inf), 3),
        ("sin", (inf, 0.0, nan), 1), ("sin", (inf, 0.0, 0.5), 3), ("sin", (2e6, 0.0, 0.5), 4), ("sin", (1.0, 0.0, nan), 3),
        ("sin", (0.0, 0.0, 1e-300), 3), ("cos", (0.0, 0.0, near(1.0, -40)), 3),
        ("acos", (2.0, 0.0, nan), 1), ("acos", (2.0, 0.0, 0.0), 3), ("acos", (1.0, 0.0, 1e-8), 3),
        ("acos", (0.5, 0.0, -math.acos(0.5)), 3), ("asin", (0.5, 0.0, -math.asin(0.5)), 3),
        ("asin", (0.5, 0.0, math.pi - math.asin(0.5)), 3), ("asin", (0.0, 0.0, 1e-20), 3),
        ("log", (0.0, 0.0, -inf), 1), ("log", (0.0, 0.0, -1e300), 3), ("log", (-1.0, 0.0, nan), 1),
        ("log", (inf, 0.0, inf), 1), ("log", (2.0, 0.0, 0.0), 3), ("log", (1.0, 0.0, 1e-20), 3),
        ("log", (2.0, 0.0, 800.0), 3), ("log", (2.0, 0.0, -0.6931471805599453), 3),
        ("log1p", (-1.0, 0.0, -inf), 1), ("log1p", (-2.0, 0.0, nan), 1), ("log1p", (0.5, 0.0, 0.0), 3),
        ("log2", (8.0, 0.0, 4.5), 3), ("log2", (8.0, 0.0, 1.5), 3), ("log2", (0.0, 0.0, -inf), 1),
        ("log2", (inf, 0.0, inf), 1),
        ("atan2", (0.0, -1.0, math.pi), 0), ("atan2", (0.0, -1.0, 0.0), 3), ("atan2", (0.0, 1.0, 0.0), 0),
        ("atan2", (0.0, 1.0, 1e-20), 3), ("atan2", (1.0, -1.0, -3 * math.pi / 4), 3),
        ("atan2", (inf, 1.0, math.pi / 2), 4), ("atan2", (1e-300, 1e300, 0.0), 4),
        ("hypot", (inf, nan, inf), 1), ("hypot", (3.0, 4.0, -5.0), 3), ("hypot", (3.0, 4.0, inf), 3),
        ("hypot", (0.0, 0.0, 1e-300), 3), ("hypot", (3.0, 4.0, near(5.0, 20)), 3),
        ("hypot", (tiny, tiny, tiny), 3),           # below 2^-1022 no page gives hypot a loss
        ("pow", (0.0, 2.0, 0.0), 0), ("pow", (-2.0, 0.5, nan), 4), ("pow", (-8.0, 3.0, 512.0), 3),
        ("pow", (2.0, 2000.0, inf), 1), ("pow", (2.0, -2000.0, 0.0), 4), ("pow", (nan, 2.0, 1.0), 3),
        ("pow", (-inf, 2.0, inf), 4),
    ]
    for kind, t, want in expect:
        codes, _ = codes_of(kind, [t])
        check(codes[0] == want, "%s%r: code %d, expected %d" % (kind, t, codes[0], want))
    expect_c = [
        ("csqrt", complex(-4, 0), -2j, 3), ("csqrt", complex(-4, -0.0), -2j, 0), ("csqrt", complex(4, 0), -2 + 0j, 3),
        ("csqrt", complex(-3, 4), -1 - 2j, 3), ("cexp", complex(inf, 0), complex(inf, nan), 1),
        ("csin", complex(1, 0), complex(math.sin(1), 1e-30), 3), ("csin", complex(3e6, 0), 0j, 4),
        ("crecip", 0j, complex(inf, inf), 1), ("crecip", 0j, 0j, 3), ("modulus", complex(inf, 1), nan, 3),
        ("modulus", complex(3, 4), 5.000000000000007, 3),
    ]
    for kind, x, y, want in expect_c:
        codes, _ = codes_of(kind, [(x, 0.0, y)])
        check(codes[0] == want, "%s(%r) = %r: code %d, expected %d" % (kind, x, y, codes[0], want))
    # the loss clause: only where the page gives a loss
    t = (complex(tiny, tiny), 0.0, tiny)
    check(codes_of("modulus", [t])[0][0] == 2, "a subnormal modulus does not pass by the loss")
    check(codes_of("modulus", [t], loss=0.0)[0][0] == 3, "a subnormal modulus passes without a loss")
    check(codes_of("modulus", [(complex(tiny, 0), 0.0, 0.0)], loss=0.0)[0][0] == 3, "0 passes as a modulus")
    # covers.py:211: 9u cosh b + 20u |value|
    x = complex(1.0, 3.0)
    right = rounded(mp.sin(mp.mpc(x)))
    for steps, want in ((20, 0), (40, 3)):
        moved = complex(right.real + steps * 2.0 ** -53 * math.cosh(3), right.imag)
        check(codes_of("csin", [(x, 0.0, moved)], k=16, alt=True)[0][0] == want, "covers criterion at %d u cosh" % steps)
    print("3. edges: %d right values pass; %d wrong, special or unsettled ones have the expected code"
          % (total, len(expect) + len(expect_c) + 3 + 2))
    mp.mp.prec = 400


# ---- 3b. wrong values that an earlier text of the kernel let pass, and the whole range of exponents ---------------------
def test_ends():
    eta, inf, big, pi = F.ETA, math.inf, 1.7976931348623157e308, math.pi
    low, c = 2.0 ** -1022, complex
    top = big * (1 - 2.0 ** -46)
    expect = [
        ("atan2", (0.0, -1.0, -pi), {}, 3), ("atan2", (-0.0, -1.0, pi), {}, 3), ("atan2", (-0.0, -1.0, -pi), {}, 0),
        ("angle", (c(-1, -0.0), 0.0, pi), {}, 3), ("angle", (c(-2.0 ** 600, 2.0 ** -600), 0.0, -pi), {}, 3),
        ("angle", (c(-2.0 ** 600, 2.0 ** -600), 0.0, pi), {}, 0),
        # infinite, but the true number is below the largest double
        ("modulus", (c(top, 0), 0.0, inf), {}, 3), ("hypot", (big, 0.0, inf), {}, 3), ("hypot", (big, big, inf), {}, 1),
        ("cexp", (c(709.5, 0.3), 0.0, c(inf, 1)), {}, 3), ("cexp", (c(712, 0.3), 0.0, c(inf, inf)), {}, 1),
        ("csin", (c(1, 709.5), 0.0, c(inf, 1)), {}, 3), ("csin", (c(1, 712), 0.0, c(inf, inf)), {}, 1),
        ("cdiv", (c(2.0 ** 1022, 0), c(1, 0), c(inf, 0)), {}, 3), ("cdiv", (c(big, 0), c(0.25, 0), c(inf, 0)), {}, 1),
        ("cdiv", (c(big, big), c(0.25, 0.25), c(inf, 0)), {}, 1), ("cmul", (c(top, 0), c(1, 1), c(inf, inf)), {}, 3),
        # losses near 0: 3 units for a modulus, 1 unit in each part of a product, 1/2 for a quotient by a real number
        ("modulus", (c(5 * eta, 5 * eta), 0.0, 4 * eta), {}, 3), ("modulus", (c(5 * eta, 5 * eta), 0.0, 10 * eta), {}, 2),
        ("modulus", (c(6 * eta, 6 * eta), 0.0, 5 * eta), {}, 3), ("modulus", (c(6 * eta, 6 * eta), 0.0, 6 * eta), {}, 2),
        ("modulus", (c(low, 0), 0.0, low + 3 * eta), {}, 3),
        ("cmul", (c(2.0 ** -540, 0), c(2.0 ** -540, 0), c(eta, 0)), {}, 2),
        ("cmul", (c(2.0 ** -540, 0), c(2.0 ** -540, 0), c(2 * eta, 0)), {}, 3),
        ("cmul", (c(1.5 * 2.0 ** -537, 0), c(2.0 ** -537, 0), c(2 * eta, eta)), {}, 2),
        ("cmul", (c(1.5 * 2.0 ** -537, 0), c(2.0 ** -537, 0), c(3 * eta, 0)), {}, 3),
        ("cmul", (c(eta, eta), c(eta, eta), 0j), {}, 2), ("cmul", (c(eta, eta), c(eta, eta), c(1, 0)), {}, 3),
        ("cdiv", (c(3 * eta, 0), c(2, 0), c(eta, 0)), {}, 2), ("cdiv", (c(3 * eta, 0), c(2, 0), c(3 * eta, 0)), {}, 3),
        ("cdiv", (c(3 * eta, eta), c(2, 1), c(eta, 0)), {}, 3), ("cdiv", (c(5 * eta, 0), c(4, 0), 0j), {}, 3),
        # real numbers stay real, with their own limit
        ("crecip", (c(3, 0), 0.0, c(1 / 3, 1e-17)), {}, 3), ("cdiv", (c(1, 0), c(3, 0), c(1 / 3, 1e-17)), {}, 3),
        ("cdiv", (c(1, 0), c(3, 0), c(F.near(1 / 3, 7), 0)), {"lim_b0": F.limit(8)}, 3),
        ("cdiv", (c(1, 1), 3.0, c(F.near(1 / 3, 5), 1 / 3)), {"lim_real": F.limit(2.1)}, 3),
    ]
    for kind, t, over, want in expect:
        codes, _ = codes_of(kind, [t], **over)
        check(codes[0] == want, "%s%r %r: code %d, expected %d" % (kind, t, over, codes[0], want))
    # moved by 5u: a scaling in two steps lost the last bits here (exponents 500 and 1023)
    a, b = c(1.7 * 2.0 ** 500, 1.1 * 2.0 ** 500), c(1.2 * 2.0 ** 1023, 1.3 * 2.0 ** 1023)
    y = rounded(mp.mpc(a) / mp.mpc(b))
    for m in (0, 5):
        code = codes_of("cdiv", [(a, b, y + m * F.U * abs(y))], k=3)[0][0]
        check(code == (0 if m == 0 else 3), "quotient at the end of the range, moved by %d u: code %d" % (m, code))
    # v against the true error over all exponents; results at least 2^-1000 and at most 2^1000
    rng = np.random.default_rng(5)
    total, worst = 0, 0.0
    second = F.Second()
    f = {"cmul": lambda x, w: x * w, "cdiv": lambda x, w: x / w, "crecip": lambda x, w: 1 / x, "csqrt": lambda x, w: mp.sqrt(x),
         "modulus": lambda x, w: abs(x), "atan2": lambda x, w: mp.atan2(x, w), "cexp": lambda x, w: mp.exp(x),
         "csin": lambda x, w: mp.sin(x), "exp": lambda x, w: mp.exp(x), "cosh": lambda x, w: mp.cosh(x),
         "log": lambda x, w: mp.log(x), "log1p": lambda x, w: mp.log1p(x), "tan": lambda x, w: mp.tan(x),
         "sin": lambda x, w: mp.sin(x), "cos": lambda x, w: mp.cos(x), "asin": lambda x, w: mp.asin(x)}
    N = 1500
    for kind in f:
        part = lambda lo, hi: F.spread(rng, lo, hi, N)
        near_by = lambda lo, hi: (part(-3, 3) + 1j * part(-60, 3)) * 2.0 ** rng.integers(lo, hi, N)
        if kind in ("cmul", "cdiv", "crecip", "csqrt", "modulus"):
            x, w = near_by(-1070, 1019), near_by(-1070, 1019)
            if kind == "csqrt":
                x = np.where(x.real < 0, -x, x)
        elif kind == "atan2":
            x, w = part(-1000, 1000), part(-1000, 1000)
        elif kind in ("cexp", "csin"):
            wide, turn = rng.uniform(-690, 690, N), part(-40, 20)
            x, w = (wide + 1j * turn if kind == "cexp" else turn + 1j * wide), np.zeros(N)
        elif kind in ("exp", "cosh"):
            x, w = rng.uniform(-690, 690, N), np.zeros(N)
        elif kind == "log":
            x, w = np.abs(part(-1073, 1023)), np.zeros(N)
        elif kind == "log1p":
            x, w = np.where(rng.random(N) < 0.5, np.abs(part(-70, 1023)), -(1 - rng.uniform(1, 2, N) * 2.0 ** rng.integers(-53, -1, N))), np.zeros(N)
        elif kind in ("sin", "cos", "tan"):
            m = rng.integers(1, 667000, N)
            x, w = np.array([F.near(float(int(j) * mp.pi / 2), int(s)) for j, s in zip(m, rng.integers(-3, 4, N))]), np.zeros(N)
        else:
            x, w = part(-890, 0), np.zeros(N)
        triples, true = [], []
        for p, q in zip(x.tolist(), w.tolist()):
            g = lambda t: mp.mpc(t) if isinstance(t, complex) else mp.mpf(t)
            t = f[kind](g(p), g(q))
            if not 2.0 ** -1000 <= abs(t) <= 2.0 ** 1000 or (kind == "atan2" and abs(t) < 2.0 ** -880):
                continue
            y, m = rounded(t), int(rng.integers(0, 12))
            y = y + m * F.U * float(abs(t)) if isinstance(y, complex) else y * (1 + m * 2 * F.U)
            triples.append((p, q, y))
        codes, values = codes_of(kind, triples, k=6)
        with second:
            for (p, q, y), code, v in zip(triples, codes, values):
                t = second.error(kind, p, q, y)
                gap = abs(v - t) / F.U
                worst = max(worst, gap)
                check(gap < 1e-3, "%s%r: v = %.6g u, true error %.6g u" % (kind, (p, q, y), v / F.U, t / F.U))
                check((code == 0) == (t <= F.limit(6)) or abs(t / F.limit(6) - 1) < 1e-6 , "%s%r: code %d at %.6g u" % (kind, (p, q, y), code, t / F.U))
        total += len(triples)
    print("3b. %d wrong or special values at the ends of the range have the expected code; v against the true error over "
          "all exponents, %d values of %d functions: largest gap %.2g u" % (len(expect) + 2, total, len(f), worst))


# ---- 4. the recorder with a stand-in for PyTorch's operations ---------------------------------------------------------
STACK = []


class Op:
    def __init__(self, name, impl, parts=None):
        self.overloadpacket = type("packet", (), {"__name__": name})()
        self.impl, self.parts = impl, parts

    def __call__(self, *args, **kwargs):
        if not STACK:
            return self.impl(*args, **kwargs)
        mode = STACK.pop()
        try:
            return mode.checker.dispatch(mode, self, args, kwargs)
        finally:
            STACK.append(mode)

    def decompose(self, *args, **kwargs):
        return self.parts(*args, **kwargs) if self.parts else NotImplemented


class Mode:
    def __init__(self, checker):
        self.checker = checker

    def __enter__(self):
        STACK.append(self)

    def __exit__(self, *exc):
        STACK.pop()


def inplace(f):
    def run(x, *rest):
        x[...] = f(x, *rest)
        return x
    return run


def into(f):
    def run(*args, out):
        out[...] = f(*args)
        return out
    return run


def array(x):
    return np.asarray(x)


def power(a, p):                       # as PyTorch forms the plain powers
    if isinstance(p, (int, float)) and p == 2:
        return a * a
    if isinstance(p, (int, float)) and p == 3:
        return a * a * a
    return np.power(a, p)


def divide(a, b):                      # PyTorch divides an array by a number as a product with its reciprocal
    if isinstance(b, (int, float)) and not np.iscomplexobj(a):
        return a * (1.0 / b)
    return np.divide(a, b)


ops = {name: Op(name, lambda *a, f=f: array(f(*a))) for name, f in (
    ("abs", np.abs), ("angle", np.angle), ("exp", np.exp), ("cosh", np.cosh), ("sin", np.sin), ("cos", np.cos),
    ("tan", np.tan), ("asin", np.arcsin), ("acos", np.arccos), ("log", np.log), ("log1p", np.log1p),
    ("log2", np.log2), ("atan2", np.arctan2), ("hypot", np.hypot), ("pow", power), ("sqrt", np.sqrt),
    ("mul", np.multiply), ("div", divide), ("add", np.add), ("sub", np.subtract), ("neg", np.negative),
    ("reciprocal", np.reciprocal), ("erf", np.tanh), ("sum", np.sum))}
ops["bmm"] = Op("bmm", lambda a, b: a @ b)
ops["einsum"] = Op("einsum", None, lambda a, b: ops["bmm"](a, b))
ops["exp_"] = Op("exp_", inplace(np.exp))
ops["mul_"] = Op("mul_", inplace(np.multiply))
ops["exp.out"] = Op("exp", into(np.exp))

PROGRAM = os.path.join(TMP, "program", "nsorbit") + os.sep


def program_file(rel, lines):
    """A file of the stand-in program with the given text at the given line numbers; returns its functions."""
    path = PROGRAM + rel
    os.makedirs(os.path.dirname(path), exist_ok=True)
    text = [""] * (max(lines) + 1)
    for n, line in lines.items():
        text[n - 1] = line
    with open(path, "w") as f:
        f.write("\n".join(text) + "\n")
    space = {"ops": ops}
    exec(compile("\n".join(text) + "\n", path, "exec"), space)
    return space


def only(checker, kind):
    return [e for e in checker.book.values() if e["kind"] == kind]


def passed(checker, what, kinds=()):
    problems = F.problems_of(checker.book) + sorted(checker.problems)
    check(not problems, "%s: %s" % (what, problems[:3]))
    for kind in kinds:
        check(only(checker, kind), "%s: no %s seen" % (what, kind))


def test_recorder():
    rng = np.random.default_rng(3)
    r, s = rng.uniform(0.05, 0.95, 64), rng.uniform(0.05, 0.95, 64)
    z, w = r + 1j * s, s + 1 - 1j * r
    # places and rows
    covers = program_file("holds/covers.py", {
        172: "def disc(centre): return ops['abs'](centre)",
        180: "def stranger(x): return ops['exp'](x)",
        211: "def cos_sin(c): return ops['cos'](c), ops['sin'](c)"})
    checker = host_checker(PROGRAM)
    with Mode(checker):
        covers["disc"](z)
        covers["cos_sin"](z * 3)
    passed(checker, "covers.py rows", ("modulus", "ccos", "csin"))
    by = {(e["line"], e["kind"]): e for e in checker.book.values()}
    check(by.get((172, "modulus"), {}).get("status") == "B" and by[172, "modulus"]["need"] == "5.1 u",
          "line 172 is not found in the table")
    check(by.get((211, "csin"), {}).get("need", "").startswith("9 cosh"), "line 211 has not its own criterion")
    check(all(e["planted"] == e["refused"] == 1 for e in checker.book.values()), "no planted value at some place")
    with Mode(checker):
        covers["stranger"](r)
    check(any("not in the table" in t for t in checker.problems), "a line that is not in the table passes")
    check(F.problems_of(checker.book) == [], "the unlisted line fails for another reason")
    # the monitor between the program and the recorder: a call handed on keeps the program's line
    monitor = program_file(F.MONITOR, {
        380: "def forward(func, args):",
        390: "    out = func(*args)",
        440: "    ops['abs'](out)",
        441: "    return out",
        450: "def dispatch(func, args):",
        451: "    return forward(func, args)"})
    enclosures = program_file("holds/enclosures.py", {
        523: "def amp(monitor, x): return monitor['dispatch'](ops['exp'], (x,))",
        737: "def phase(monitor, x, y): return monitor['dispatch'](ops['mul'], (x, y))"})
    checker = host_checker(PROGRAM)
    with Mode(checker):
        enclosures["amp"](monitor, r)
        enclosures["phase"](monitor, z, w)
    places = sorted((e["file"], e["line"], e["kind"]) for e in checker.book.values())
    check(places == [(F.MONITOR, 440, "modulus"), ("holds/enclosures.py", 523, "exp"),
                     ("holds/enclosures.py", 737, "cmul")], "places with the monitor between: %s" % places)
    # shapes: spread axes, numbers, gaps, a transposed array
    checker = host_checker()
    checker.label = "test"
    grid = rng.uniform(0.1, 0.9, (6, 7, 5))
    a5, b5 = grid[:, :1, :], grid[:1, :, :1]
    zz = grid + 1j * grid[::-1]
    with Mode(checker):
        ops["hypot"](a5, b5)
        ops["mul"](zz, 1j)
        ops["mul"](2.5, zz)
        ops["mul"](zz[:, ::2], zz[:, ::2].real)
        ops["div"](zz, a5)
        ops["abs"](zz.T)
        ops["pow"](1.7, grid)
        ops["pow"](grid, grid[0, 0])
        ops["exp"](np.array(0.25))
        ops["sin"](np.zeros((0, 3)))
    for e in checker.book.values():
        check(e["n"][3] == e["n"][4] == 0 and sum(e["n"][:3]) == e["entries"], "shapes: %s %s" % (e["kind"], e["n"]))
    check(not checker.problems, "shapes: %s" % list(checker.problems))
    check(only(checker, "cmul")[0]["entries"] == 210 + 210 + 6 * 4 * 5, "entries of the products")
    # in place, out=, composite, unknown operation
    checker = host_checker()
    checker.label = "test"
    x = r.copy()
    y = z.copy()
    out = np.zeros(64)
    with Mode(checker):
        ops["exp_"](x)
        ops["mul_"](y, y)
        ops["exp.out"](r, out=out)
        ops["einsum"](np.ones((2, 3, 3)), np.ones((2, 3, 3)))
    passed(checker, "in place, out, einsum", ("exp", "cmul"))
    check(np.array_equal(x, np.exp(r)) and np.array_equal(y, z * z) and np.array_equal(out, np.exp(r)),
          "a result was changed")
    with Mode(checker):
        ops["erf"](r)
        ops["sum"](z)
    check(sorted(checker.problems) == ["unknown operation erf at test:0"], "unknown operation: %s" % checker.problems)
    # powers: the plain forms bit for bit, the function otherwise
    checker = host_checker()
    checker.label = "test"
    neg = -rng.uniform(0.5, 2, 64)
    with Mode(checker):
        for p in (2, 3, 0.5, 1, -1):
            ops["pow"](r, p)
        ops["pow"](neg, 2)
    check(not checker.book and not checker.problems, "plain powers were taken as the function pow")
    free = {k[2]: checker.run.read(v[2])[3] for k, v in checker.free.items()}
    check(free and not any(free.values()), "plain powers are not equal bit for bit: %s" % free)
    with Mode(checker):
        ops["pow"](neg, -3.0)
        ops["pow"](r, 1 / 3)
    passed(checker, "powers", ("pow",))
    # the free book sees an unequal result
    checker = host_checker()
    checker.label = "test"
    with Mode(checker):
        ops["add"](r, s), ops["sub"](r, s), ops["mul"](r, s), ops["div"](r, s), ops["div"](r, 7.0), ops["neg"](r)
        ops["sqrt"](r), ops["reciprocal"](r), ops["add"](z, w), ops["sub"](z, 1.0)
        wrong_add = Op("add", lambda a, b: np.nextafter(a + b, 2.0))
        wrong_add(r, s)
    unequal = sorted((k[2], checker.run.read(v[2])[3]) for k, v in checker.free.items())
    check(dict(unequal)["add"] == 64 and sum(n for _, n in unequal) == 64, "free book: %s" % unequal)
    check(not checker.book and not checker.problems, "free operations in the book of functions")
    # one wrong entry is found, and an error inside the check does not reach the program
    checker = host_checker()
    checker.label = "test"
    off = Op("exp", lambda a: np.exp(a) * (1 + (np.arange(a.size) == 17) * 2.0 ** -48))
    with Mode(checker):
        off(r)
    e = only(checker, "exp")[0]
    check(e["n"][3] == 1 and e["n"][0] == 63 and repr(float(r[17])) in e["bad"], "one wrong entry: %s %s" % (e["n"], e["bad"]))
    checker = host_checker()
    checker.label, checker.tamper = "test", True
    with Mode(checker):
        got = ops["log2"](r)
    check(only(checker, "log2")[0]["n"][3] == 1 and np.array_equal(got, np.log2(r)), "self-test move of log2")
    checker = host_checker()
    checker.label = "test"
    strange = Op("atan2", lambda a, b: np.arctan2(a[:3], b[:3]))
    with Mode(checker):
        got = strange(r, s)
    check(got.shape == (3,) and any(t.startswith("not settled") for t in checker.problems),
          "an error inside the check is not reported")
    # float32 and whole numbers
    checker = host_checker()
    checker.label = "test"
    with Mode(checker):
        ops["pow"](r, np.arange(64) % 5 + 0.0)
        ops["pow"](r, np.arange(64) % 5)
        ops["exp"](r.astype(np.float32))
    check(only(checker, "pow") and all(e["n"][3] == 0 for e in checker.book.values()), "whole exponents")
    check(any("not in doubles" in t for t in checker.problems), "a single precision result passes")
    # merge and judge
    book = {}
    F.merge_books(book, {"k": dict(file="f", line=1, kind="exp", status="B", calls=1, entries=2, planted=1, refused=1,
                                   n=[2, 0, 0, 0, 0, 0], vmax=F.U, at="x", vbad=-1.0, bad=None, func="", need="")})
    F.merge_books(book, {"k": dict(file="f", line=1, kind="exp", status="B", calls=1, entries=2, planted=1, refused=0,
                                   n=[1, 0, 0, 1, 0, 0], vmax=2 * F.U, at="y", vbad=1.0, bad="z", func="", need="")})
    check(book["k"]["calls"] == 2 and book["k"]["at"] == "y" and book["k"]["bad"] == "z"
          and len(F.problems_of(book)) == 3, "merge: %s" % F.problems_of(book))
    print("4. recorder with a stand-in: places and rows, the monitor between, shapes, in place, out=, composite, "
          "unknown operation, powers, plain operations, a wrong entry, an error inside the check, merge")
    # the second reference
    checker = host_checker()
    checker.label = "test"
    with Mode(checker):
        for name, args in (("exp", (r,)), ("cosh", (r,)), ("sin", (r * 100,)), ("cos", (r,)), ("tan", (r,)),
                           ("asin", (r,)), ("acos", (r,)), ("log", (r,)), ("log1p", (r * 1e-30,)), ("atan2", (r, -s)),
                           ("hypot", (r, s)), ("pow", (r, s)), ("abs", (z,)), ("angle", (z,)), ("sqrt", (-z,)),
                           ("sin", (w * 3,)), ("cos", (w,)), ("exp", (1j * r * 1000,)), ("mul", (z, w)),
                           ("div", (z, w)), ("reciprocal", (z,))):
            ops[name](*[a[:8] for a in args])
    result = F.second_reference(checker)
    check(not result["bad"] and result["checked"] >= 150, "second reference: %s" % result)
    print("5. second reference %s: %d entries, largest gap to v %.2g u" % (result["engine"], result["checked"],
                                                                          result["worst_u"]))


def test_names():
    """& | ^ ~ under every name PyTorch may give them, on true/false and whole numbers: no problem.  Floating: a problem."""
    import operator
    before = len(bad)
    names = {"__and__": operator.and_, "__or__": operator.or_, "__xor__": operator.xor}
    names.update({"bitwise_and": operator.and_, "bitwise_or": operator.or_, "bitwise_xor": operator.xor})
    in_place = {"__iand__": operator.and_, "__ior__": operator.or_, "__ixor__": operator.xor}
    in_place.update({"bitwise_and_": operator.and_, "bitwise_or_": operator.or_, "bitwise_xor_": operator.xor})
    every = [(name, f, 2) for name, f in names.items()] + [(name, inplace(f), 2) for name, f in in_place.items()]
    every += [("bitwise_not", operator.invert, 1), ("bitwise_not_", inplace(operator.invert), 1)]
    p, q = np.array([True, True, False, False]), np.array([True, False, True, False])
    x = np.array([0.5, 1.0, 2.0, 0.0])
    for name, f, n in every:
        for a, b in ((p, q), (p.astype(np.int64) + 5, q.astype(np.int64) + 2), (p.astype(np.int32), 1)):
            checker = host_checker()
            checker.quiet = True
            with Mode(checker):
                got = Op(name, f)(*(a.copy(), b)[:n])
            check(not checker.problems and not checker.book, "%s on %s: %s" % (name, a.dtype, list(checker.problems)))
            want = (names.get(name) or in_place.get(name) or operator.invert)(*(a, b)[:n])
            check(np.array_equal(got, want), "%s: the result was changed" % name)
        # PyTorch refuses these; the stand-in lets them through: the recorder must report them
        for args in ((x, x), (x.astype(np.float32), x), (x + 1j, x)) + (((p, x), (p, 1.0)) if n == 2 else ()):
            checker = host_checker()
            checker.quiet = True
            with Mode(checker):
                Op(name, lambda *a: p)(*args[:n])
            check(len(checker.problems) == 1 and "not whole" in list(checker.problems)[0],
                  "%s of floating numbers is not reported: %s" % (name, list(checker.problems)))
    # names that stay unknown, and names cut or not cut at the end
    for name, known in (("erf", 0), ("erf_", 0), ("__pow__", 0), ("__lshift__", 0), ("__matmul__", 0), ("_foreach_mul_", 0),
                        ("__and_", 0), ("index_put_", 1), ("_index_put_impl_", 1), ("copy_", 1), ("_to_copy", 1)):
        checker = host_checker()
        checker.quiet = True
        with Mode(checker):
            Op(name, lambda *a: p)(x, x)
        want = [] if known else ["unknown operation %s at ?:0" % name]
        check(list(checker.problems) == want, "%s: %s" % (name, list(checker.problems)))
    if len(bad) == before:
        print("4b. & | ^ ~ under %d names: exact on true/false and whole numbers, reported on floating numbers; "
              "unknown names stay unknown" % len(every))


def test_verdicts():
    """Needs of rows that the pages set (the last reading), and the verdict on a unit that calls no function."""
    before = len(bad)
    for rel, line, kind, k in (("bounds/cell_polynomials.py", 332, "modulus", 5.1),
                               ("bounds/cell_polynomials.py", 338, "modulus", 5.1),
                               ("models/cell_models.py", 427, "modulus", 20),
                               ("orbit/box.py", 514, "modulus", 5.1)):
        got = F.settings(rel, line, kind)
        check(got["status"] == "B" and got["lim"] == F.limit(k), "need of %s:%d %s: %s" % (rel, line, kind, got))

    def unit(book, free, checked):
        return {"problems": [], "book": book, "free": free, "arb": {"bad": [], "checked": checked}, "different": [],
                "missing": [], "compared": 3, "one_stream": True, "events": [0, 0], "ops": [1, 1]}

    entry = dict(file="orbit/box.py", line=512, kind="modulus", status="B", entries=2, n=[2, 0, 0, 0, 0, 0],
                 planted=1, refused=1)
    plain = {"orbit/box.py:1 mul": [1, 8, 0]}
    check(F.unit_problems("defect", "D.0", unit({}, plain, 0)) == [], "a unit with plain operations only")
    found = F.unit_problems("defect", "D.0", unit({}, {}, 0))
    check(len(found) == 1 and "saw nothing" in found[0], "a unit in which nothing was seen: %s" % found)
    found = F.unit_problems("defect", "C.0", unit({"k": entry}, plain, 0))
    check(len(found) == 1 and "second reference" in found[0], "entries and no second reference: %s" % found)
    check(F.unit_problems("defect", "C.0", unit({"k": entry}, plain, 2)) == [], "a sound unit")
    if len(bad) == before:
        print("7. the needs set by the last reading; a unit without a library call passes only if its plain "
              "operations were seen")


def test_card_text(kernels):
    stubs = """
#include <math.h>
#include <string.h>
#define __device__
#define __global__
#define __forceinline__ inline
double __dadd_rn(double a, double b); double __dsub_rn(double a, double b); double __dmul_rn(double a, double b);
double __ddiv_rn(double a, double b); double __fma_rn(double a, double b, double c); double __dsqrt_rn(double a);
double __dadd_ru(double a, double b); double __dmul_ru(double a, double b); double __fma_ru(double, double, double);
double __longlong_as_double(long long n); long long __double_as_longlong(double d); double __hiloint2double(int hi, int lo);
double __shfl_xor_sync(unsigned, double, int); void __syncthreads();
struct Dim3 { unsigned x, y, z; }; static Dim3 threadIdx, blockDim;
"""
    before = len(bad)
    for with_program in (False, True):
        text = F.kernel_source(True, with_program)
        cut = text.index("#ifdef FC_CARD\n__global__")          # the launch itself is CUDA syntax
        _, messages = compile_text(stubs + text[:cut] + "\nvoid use(const FcP &p) { fc_run_one(p, 0, 1); }\n",
                                   "card%d" % with_program, ["-I", kernels], shared=False)
        check("warning" not in messages, "warnings in the card's text: %s" % messages[:500])
    if len(bad) == before:
        print("6. the card's text passes the compiler's syntax and type check (stubs for CUDA), with and without the "
          "program's exact_arith.cuh")


LIBRARY, messages = compile_text(F.kernel_source(False, False), "host")
check("warning" not in messages, "warnings: %s" % messages[:800])
test_against_design()
test_kernel()
test_edges()
test_ends()
test_recorder()
test_names()
test_verdicts()
if len(sys.argv) > 1:
    test_card_text(sys.argv[1])
print()
print("NOT TESTED HERE: a card, nvcc, PyTorch's dispatcher (which operations reach the recorder and in what form), "
      "CardRunner, TorchArrays, the run of a unit, python-flint.")
print("FAILED: %d" % len(bad) if bad else "ALL TESTS PASSED")
sys.exit(1 if bad else 0)
