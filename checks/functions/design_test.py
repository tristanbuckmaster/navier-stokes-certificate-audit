"""Test of the formulas in DESIGN.md on the processor (not a test of a script for the card, and no proof).

python3 -I design_test.py        needs mpmath and Python 3.13 (math.fma); about half a minute

Python floats are IEEE doubles, so every step below is one rounded operation, as the kernel would do it.
E, SC, the pair operations and the tests of each function are written exactly as DESIGN.md states them.
"""
import math
import random
import sys
from fractions import Fraction as Fr

import mpmath as mp

mp.mp.prec = 400
fma = math.fma
U = 2.0 ** -53
rnd = random.Random(20261229)


# --- pairs -------------------------------------------------------------------------------------------------------
def sum_exact(a, b):
    s = a + b
    bv = s - a
    av = s - bv
    return s, (a - av) + (b - bv)


def prod_exact(a, b):
    p = a * b
    return p, fma(a, b, -p)


def add(a, b):
    s, e = sum_exact(a[0], b[0])
    return sum_exact(s, e + (a[1] + b[1]))


def mul(a, b):
    p, e = prod_exact(a[0], b[0])
    return sum_exact(p, e + fma(a[1], b[0], a[0] * b[1]))


def neg(a):
    return -a[0], -a[1]


def root(a):
    if a[0] == 0:
        return 0.0, 0.0
    s = math.sqrt(a[0])
    p, e = prod_exact(s, s)
    return sum_exact(s, (((a[0] - p) - e) + a[1]) / (2 * s))


def pair(v):                       # an exact number as a pair
    h = float(v)
    return h, float(Fr(v) - Fr(h))


def val(a):
    return mp.mpf(a[0]) + mp.mpf(a[1])


# --- constants, all formed from exact numbers ----------------------------------------------------------------------
def cut(v, bit):                   # nearest multiple of 2^-bit
    return Fr(int(mp.nint(mp.mpf(v) * mp.mpf(2) ** bit)), 2 ** bit)


def words(v, bits):
    v, out, rest = mp.mpf(v), [], mp.mpf(v)
    for b in bits:
        w = cut(rest, b)
        out.append(float(w))
        assert Fr(out[-1]) == w
        rest -= mp.mpf(w.numerator) / w.denominator
    out.append(float(rest))
    return out, abs(rest - mp.mpf(out[-1]))


LN2, LN2_TAIL = words(mp.log(2), (42, 84))
PIO2, PIO2_TAIL = words(mp.pi / 2, (32, 65, 98))
INV_LN2, INV_PIO2 = float(1 / mp.log(2)), float(2 / mp.pi)
C_EXP = [pair(Fr(1, math.factorial(i + 1))) for i in range(20)]
C_SIN = [pair(Fr((-1) ** j, math.factorial(2 * j + 1))) for j in range(13)]
C_COS = [pair(Fr((-1) ** j, math.factorial(2 * j))) for j in range(14)]


def horner(c, z):
    q = c[-1]
    for a in reversed(c[:-1]):
        q = add(a, mul(z, q))
    return q


def E(x):
    """x a pair, |x| <= 746.  k and a pair M with e^x = 2^k (1 + M)."""
    k = float(round(x[0] * INV_LN2))
    r = sum_exact(x[0], -(k * LN2[0]))
    r = add(r, (-(k * LN2[1]), 0.0))
    r = add(r, sum_exact(x[1], -(k * LN2[2])))
    return int(k), mul(r, horner(C_EXP, r))


def SC(x):
    """x a double, |x| <= 2^20.  Pairs for sin x and cos x, or None if (T) fails."""
    if abs(x) < 2.0 ** -32:
        q = x * x
        return sum_exact(x, -(q * x) / 6), sum_exact(1.0, -q / 2)
    n = float(round(x * INV_PIO2))
    if n == 0:
        r = (x, 0.0)
    else:
        s1 = x - n * PIO2[0]
        s2, e2 = sum_exact(s1, -(n * PIO2[1]))
        s3, e3 = sum_exact(s2, -(n * PIO2[2]))
        r = sum_exact(s3, (e2 + e3) - n * PIO2[3])
        if abs(r[0]) < 2.0 ** -61:
            return None
    z = mul(r, r)
    s, c = mul(r, horner(C_SIN, z)), horner(C_COS, z)
    return [(s, c), (c, neg(s)), (neg(s), neg(c)), (neg(c), s)][int(n) % 4]


def size_of(a, b):                 # modulus for a denominator: four roundings, no library function; numbers are scaled
    return math.sqrt(a * a + b * b)


def scale(a, k):
    return math.ldexp(a[0], k), math.ldexp(a[1], k)


# --- the tests: each returns v; the claim is  true relative error <= v (1 + 2^-40) + 2^-64 --------------------------
def forward(y, R):
    return abs((y - R[0]) - R[1]) / abs(R[0]) if R[0] / 2 <= y <= 2 * R[0] or 2 * R[0] <= y <= R[0] / 2 else math.inf


def t_exp(x, y):
    k, M = E((x, 0.0))
    return forward(math.ldexp(y, -k), add((1.0, 0.0), M))


def delta_log(x, y):
    k, M = E((y, 0.0))
    xs = math.ldexp(x, -k)
    if not 0.5 <= xs <= 2:
        return math.inf
    N = add(M, (1.0 - xs, 0.0))
    return N[0] / xs


def t_log(x, y):
    if y == 0 or x == 1:
        return 0.0 if y == 0 and x == 1 else math.inf
    return abs(delta_log(x, y)) / abs(y)


def t_log1p(x, y):
    if abs(x) < 2.0 ** -64:
        return abs(y - x) / abs(x) if x else (0.0 if y == 0 else math.inf)
    k, M = E((y, 0.0))
    X = sum_exact(1.0, x)
    if k == 0:
        N, D = add(M, (-x, 0.0)), X[0]
    else:
        X = scale(X, -k)
        N, D = add(add((1.0, 0.0), M), neg(X)), X[0]
    d = N[0] / D
    return abs(d) / abs(y) if abs(d) < 0.25 else math.inf


def ref_log(x):
    if x == 1:
        return 0.0, 0.0
    y0 = math.log(x)
    d = delta_log(x, y0)
    if abs(d) > 2.0 ** -45 * abs(y0):
        return None
    return sum_exact(y0, -(d - d * d / 2))


def t_pow(x, p, y):
    k, M = E(mul(ref_log(x), (p, 0.0)))
    return forward(math.ldexp(y, -k), add((1.0, 0.0), M))


def ref_cosh(x):                   # k and a pair for 2^(-k) cosh x
    a = abs(x)
    k, M1 = E((a, 0.0))
    _, M2 = E((-a, 0.0))
    one = (1.0, 0.0)
    P = add(one, M1)
    if k <= 100:
        P = add(P, scale(add(one, M2), -2 * k))
    return k, scale(P, -1)


def t_cosh(x, y):
    k, R = ref_cosh(x)
    return forward(math.ldexp(y, -k), R)


def t_sin(x, y):
    return forward(y, SC(x)[0]) if x else (0.0 if y == 0 else math.inf)


def t_cos(x, y):
    return forward(y, SC(x)[1])


def t_tan(x, y):
    S, C = SC(x)
    return abs(add(mul((y, 0.0), C), neg(S))[0]) / abs(S[0])


def t_angle(X, Y, size, y):
    """y against the angle of the point (X, Y), pairs, size = its modulus as a double"""
    S, C = SC(y)
    D = add(mul(S, X), neg(mul(C, Y)))[0] / size
    if not (abs(y) <= 3.15 and add(mul(C, X), mul(S, Y))[0] > 0 and abs(D) <= 2.0 ** -30):
        return math.inf
    return abs(D) / abs(y)


def t_atan2(b, a, y):
    if b == 0 and a > 0:
        return 0.0 if y == 0 else math.inf
    e = math.frexp(max(abs(a), abs(b)))[1] - 1
    a, b = math.ldexp(a, -e), math.ldexp(b, -e)
    if y * b < 0:
        return math.inf
    return t_angle((a, 0.0), (b, 0.0), size_of(a, b), y)


def cofactor(x):                   # sqrt(1 - x^2) as a pair
    return root(mul(sum_exact(1.0, -x), sum_exact(1.0, x)))


def t_acos(x, y):
    if x == 1 or y <= 0:
        return 0.0 if x == 1 and y == 0 else math.inf
    return t_angle((x, 0.0), cofactor(x), 1.0, y)


def t_asin(x, y):
    if x == 0:
        return 0.0 if y == 0 else math.inf
    return t_angle(cofactor(x), (x, 0.0), 1.0, y)


def t_hypot(a, b, h):
    if a == 0 and b == 0:
        return 0.0 if h == 0 else math.inf
    e = math.frexp(max(abs(a), abs(b)))[1] - 1
    a, b, h = (math.ldexp(v, -e) for v in (a, b, h))
    A = add(prod_exact(a, a), prod_exact(b, b))
    G = add(prod_exact(h, h), neg(A))
    return abs(G[0]) / (2 * A[0]) if 0.5 <= h <= 4 else math.inf


def top(*z):
    return math.frexp(max(map(abs, z)))[1] - 1


def times(z, w):                   # the four real products of two complex doubles, as pairs (real part, imaginary part)
    return (add(prod_exact(z[0], w[0]), neg(prod_exact(z[1], w[1]))),
            add(prod_exact(z[0], w[1]), prod_exact(z[1], w[0])))


def left(z, w):                    # modulus of z - w, z a pair for each part, w a complex double
    return size_of(add(z[0], (-w[0], 0.0))[0], add(z[1], (-w[1], 0.0))[0])


def shrink(z, e):
    return math.ldexp(z[0], -e), math.ldexp(z[1], -e)


def t_cmul(z, w, y):               # |y - z w| / (|z| |w|)
    e, f = top(*z), top(*w)
    z, w, y = shrink(z, e), shrink(w, f), shrink(shrink(y, e), f)
    return left(times(z, w), y) / (size_of(*z) * size_of(*w))


def t_cdiv(z, w, y):               # |y - z/w| / |z/w|
    e, f = top(*z), top(*w)
    z, w, y = shrink(z, e), shrink(w, f), shrink(shrink(y, e), -f)
    return left(times(y, w), z) / size_of(*z)


def t_csqrt(z, y):                 # |y - sqrt z| / |sqrt z|, for Re z > 0
    m = top(*z) // 2
    z, y = shrink(shrink(z, m), m), shrink(y, m)
    return left(times(y, y), z) / (2 * size_of(*z)) if y[0] > 0 else math.inf


def hyper(b):                      # k and pairs for 2^(-k) cosh b, 2^(-k) sinh b
    k, P = ref_cosh(b)
    _, M = E((-abs(b), 0.0))
    H = neg(scale(add((1.0, 0.0), M), -2 * k)) if k <= 100 else (0.0, 0.0)
    H = add(P, H)                  # cosh b - e^(-|b|) = sinh |b|
    return k, P, (H if b >= 0 else neg(H))


def t_csin(z, y, cosine=False):    # |y - sin z| / cosh(Im z)
    S, C = SC(z[0])
    k, P, H = hyper(z[1])
    R = (mul(C, P), neg(mul(S, H))) if cosine else (mul(S, P), mul(C, H))
    return left(R, shrink(y, k)) / P[0]


def t_cexp(z, y):                  # |y - e^z| / |e^z|
    k, M = E((z[0], 0.0))
    P = add((1.0, 0.0), M)
    S, C = SC(z[1])
    return left((mul(P, C), mul(P, S)), shrink(y, k)) / P[0]


# --- checks against 400 bits -----------------------------------------------------------------------------------------
def near(v, steps):
    for _ in range(abs(steps)):
        v = math.nextafter(v, math.copysign(math.inf, steps))
    return v


bad = []


def claim(name, args, f, test, count, floor=0.0):
    """y = RN(f) moved by 0 to 6 doubles: v must be true within the claim, from both sides"""
    worst, seen = 0.0, 0
    for x in args[:count]:
        x = x if isinstance(x, tuple) else (x,)
        F = f(*map(mp.mpf, x))
        for step in (0, 1, -1, rnd.choice((2, -2, 3, -3)), rnd.choice((5, -6))):
            y = near(float(F), step)
            true = abs(mp.mpf(y) - F) / abs(F) if F else mp.mpf(0 if y == 0 else 1)
            v = test(*x, y)
            seen += 1
            if F == 0 or true > 2.0 ** -40:
                if F == 0 and (v == 0) != (y == 0):
                    bad.append((name, x, y, v))
                continue
            if v == math.inf:                            # a value this near may never be refused
                bad.append((name, x, y, v))
                continue
            gap = float(abs(mp.mpf(v) - true))
            worst = max(worst, gap / U)
            if not (true <= mp.mpf(v) * (1 + mp.mpf(2) ** -40) + mp.mpf(2) ** -64 and gap <= 2.0 ** -40 * v + 2.0 ** -64):
                bad.append((name, x, y, float(true / U), v / U))
    print("%-8s %6d values, largest |v - true error| = %.2g u" % (name, seen, worst))


def claim_complex(name, args, f, size, test):
    worst, seen = 0.0, 0
    for x in args:
        X = [mp.mpc(*z) for z in x]
        F, W = f(*X), size(*X)
        for step in range(5):
            y = near(float(F.real), rnd.randint(-step, step)), near(float(F.imag), rnd.randint(-step, step))
            true, v = abs(mp.mpc(*y) - F) / W, test(*x, y)
            seen += 1
            gap = float(abs(mp.mpf(v) - true)) if v < math.inf else math.inf
            worst = max(worst, gap / U)
            if gap > 2.0 ** -40 * v + 2.0 ** -64:
                bad.append((name, x, y, float(true / U), v / U))
    print("%-8s %6d values, largest |v - true error| = %.2g u" % (name, seen, worst))


def spread(lo, hi, n, signs=True):
    return [rnd.choice((1, -1) if signs else (1,)) * rnd.uniform(1, 2) * 2.0 ** rnd.uniform(lo, hi - 1) for _ in range(n)]


def main():
    print("tails: ln 2 below 2^%.1f, pi/2 below 2^%.1f" % (mp.log(LN2_TAIL, 2), mp.log(PIO2_TAIL, 2)))
    worst = max(abs(val(c) * math.factorial(i + 1) - 1) for i, c in enumerate(C_EXP))
    worst = max([worst] + [abs(abs(val(c)) * math.factorial(2 * j + 1) - 1) for j, c in enumerate(C_SIN)]
                + [abs(abs(val(c)) * math.factorial(2 * j) - 1) for j, c in enumerate(C_COS)])
    print("coefficients: relative error at most 2^%.1f (2^-106 is claimed)" % float(mp.log(worst, 2)))
    if worst > mp.mpf(2) ** -106:
        bad.append("coefficients")

    # products n P_i exact for every whole n that can occur: enough to bound the bits
    for w, nmax, names in ((LN2[:2], 1076, "ln2"), (PIO2[:3], 2 ** 20, "pi/2")):
        for p in w:
            odd = abs(Fr(p).numerator)
            while odd % 2 == 0:
                odd //= 2
            if odd * nmax >= 2 ** 53:
                print("bits of", names, odd.bit_length(), "times", nmax)
                bad.append(names)

    # how near can a double with |x| <= 2^20 be to n pi/2, n != 0: continued fractions
    least = mp.inf
    for e in range(-53, -32):                            # x = m 2^e, 2^52 <= m < 2^53
        alpha = mp.mpf(2) ** e / (mp.pi / 2)
        a, q0, q1, t = alpha, 0, 1, alpha - mp.floor(alpha)
        best = min(t, 1 - t)
        while True:
            t = 1 / t
            d = int(mp.floor(t))
            t -= d
            q0, q1 = q1, d * q1 + q0
            if q1 >= 2 ** 53:
                break
            best = min(best, abs(q1 * alpha - mp.nint(q1 * alpha)))
        least = min(least, best * mp.pi / 2)
    print("distance of a double 0.5 <= |x| < 2^20 from n pi/2: at least 2^%.1f ((T) asks 2^-61)" % float(mp.log(least, 2)))

    n = 700
    ws = [0.0, 0.0, 0.0]
    for x in [rnd.uniform(-745, 745) for _ in range(n)] + spread(-300, 0, n):
        k, M = E((x, 0.0))
        true = mp.exp(mp.mpf(x)) / mp.mpf(2) ** k - 1
        ws[0] = max(ws[0], abs(val(M) - true))
        if k == 0:
            ws[1] = max(ws[1], abs(val(M) / true - 1))
    special = [near(m * math.pi / 2, s) for m in range(1, 200) for s in (-1, 0, 1)]
    special += [near(m * math.pi / 4, s) for m in range(1, 60, 2) for s in (-1, 0, 1)]
    for x in special + [rnd.uniform(-2 ** 20, 2 ** 20) for _ in range(n)] + spread(-300, 4, n):
        S, C = SC(x)
        for a, t in ((S, mp.sin(mp.mpf(x))), (C, mp.cos(mp.mpf(x)))):
            gap = abs(val(a) - t)
            ws[2] = max(ws[2], gap / (abs(t) * mp.mpf(2) ** -100 + mp.mpf(2) ** -130))
    print("E: |1+M - e^x/2^k| at most 2^%.1f (2^-96 is claimed); k = 0, relative to e^x - 1: 2^%.1f (2^-95)"
          % tuple(float(mp.log(w, 2)) for w in ws[:2]))
    print("SC: error over (2^-100 |value| + 2^-130): at most %.3g (1 is claimed)" % float(ws[2]))
    if ws[0] > mp.mpf(2) ** -96 or ws[1] > mp.mpf(2) ** -95 or ws[2] > 1:
        bad.append("E or SC")

    claim("exp", [rnd.uniform(-700, 709) for _ in range(n)] + spread(-60, 2, n), mp.exp, t_exp, 2 * n)
    claim("log", spread(-1000, 1000, n, False) + [1 + v for v in spread(-52, -1, n)] + [0.0 + near(1.0, s) for s in range(-5, 6)],
          mp.log, t_log, 3 * n)
    claim("log1p", spread(-900, 0, n, False) + spread(-70, -1, n) + spread(0, 900, n, False),
          lambda x: mp.log1p(x), t_log1p, 3 * n)
    claim("cosh", spread(-30, 9, n), mp.cosh, t_cosh, n)
    claim("sin", special + spread(-900, 20, n) + spread(-3, 5, n), mp.sin, t_sin, 9 ** 9)
    claim("cos", special + spread(-900, 20, n) + spread(-3, 5, n), mp.cos, t_cos, 9 ** 9)
    claim("tan", special[:200] + spread(-300, 4, n), mp.tan, t_tan, 9 ** 9)
    ends = [near(1.0, -s) for s in range(1, 30)] + [-near(1.0, -s) for s in range(1, 30)] + [-1.0, 1.0, 0.5, -0.5]
    claim("acos", ends + [rnd.uniform(-1, 1) for _ in range(n)] + spread(-300, 0, 200), mp.acos, t_acos, 9 ** 9)
    claim("asin", ends + [rnd.uniform(-1, 1) for _ in range(n)] + spread(-300, 0, 200), mp.asin, t_asin, 9 ** 9)
    pts = [(rnd.choice((1, -1)) * a, b) for a, b in zip(spread(-200, 200, n), spread(-200, 200, n))]
    pts += list(zip(spread(-3, 3, n), spread(-3, 3, n)))
    claim("atan2", pts, mp.atan2, t_atan2, 9 ** 9)
    claim("hypot", pts + list(zip(spread(-1000, 1000, n), spread(-1000, 1000, n)))
          + [(a, a * rnd.uniform(-2, 2)) for a in spread(-1000, 1000, n)], mp.hypot, t_hypot, 9 ** 9)
    pw = [(x, rnd.choice((1 / 3, 0.25, 0.5, -0.5, 2.0, -3.0, 7.0, -19.0, 48.0, 100.0, rnd.uniform(-20, 20))))
          for x in spread(-9, 9, n, False)]
    pw = [(x, p) for x, p in pw if abs(p * math.log(x)) < 700]
    claim("pow", pw, mp.power, t_pow, 9 ** 9)

    def plane(lo, hi):
        return list(zip(spread(lo, hi, n), spread(lo, hi, n)))
    z, w = plane(-200, 200), plane(-3, 3)
    right = [(abs(a), b) for a, b in plane(-200, 200) + plane(-3, 3)]
    claim_complex("c mul", list(zip(z, w)) + list(zip(w, plane(-3, 3))), lambda a, b: a * b, lambda a, b: abs(a * b), t_cmul)
    claim_complex("c div", list(zip(z, w)) + list(zip(w, plane(-3, 3))), lambda a, b: a / b, lambda a, b: abs(a / b), t_cdiv)
    claim_complex("c root", [(a,) for a in right], mp.sqrt, lambda a: abs(mp.sqrt(a)), t_csqrt)
    strip = [(a, b) for a, b in zip(spread(-20, 4, n), spread(-60, 9, n))] + w + [(a, 0.0) for a, _ in w[:200]]
    claim_complex("c sin", [(a,) for a in strip], mp.sin, lambda a: mp.cosh(a.imag), t_csin)
    claim_complex("c cos", [(a,) for a in strip], mp.cos, lambda a: mp.cosh(a.imag), lambda a, y: t_csin(a, y, True))
    turn = [(b, a) for a, b in strip] + [(0.0, a) for a in spread(-60, 13, n)]
    claim_complex("c exp", [(a,) for a in turn], mp.exp, lambda a: mp.exp(a.real), t_cexp)

    print("FAILED: %s" % bad[:6] if bad else "ALL AS CLAIMED")
    return 1 if bad else 0


sys.exit(main())
