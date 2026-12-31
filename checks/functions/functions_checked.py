"""The library functions on the card, checked at the arguments of our run.  Design: DESIGN.md in this folder.

    python3 -B functions_checked.py --selftest [--program PROGRAM]
    python3 -B functions_checked.py DATA WORK PROGRAM --stage NAME [--units FIRST:END] [--products yes|no] [--free yes|no]

The first form needs one card, PyTorch and nvcc: the kernel is compared with the formulas, the recorder is tried, and
the card's functions are checked at random and edge arguments.  The second form computes units of one stage of the
program again and tests every call of a library function and every complex product, quotient and root.
cublas_checked.py of ../p4 must lie beside this file or in ../p4 (its store, file test, context and recorder are used).

Exit code: 0 passed.  1 not settled.  2 the check does not work on this machine.

A recorder sees each call.  A kernel of this file gives for each entry a number v >= 0 or refuses it.  Claim (V): if
v <= 2^-45 the true relative error of the card's value is at most v (1 + 2^-30) + 2^-64 (DESIGN.md, sections 1, 2).
An entry passes a need of k u if v <= min(k u (1 - 2^-10), 2^-45).  The wrapper changes no result: it reads only, and
an operation in place gets copies of its arguments first.
"""
import cmath
import json
import linecache
import math
import os
import sys
import time
from fractions import Fraction

import numpy as np

U = 2.0 ** -53
ETA = 2.0 ** -1074
NEAR = 2.0 ** -45
SLACK = 1.0 - 2.0 ** -10
MARK = "@@FUNCTIONS "
CUBLAS_SUM = "eed0135c927e2ec43de735b1ecce4a4ba61fb671117c7d7d70bf41e22bba39b7"
HERE = os.path.dirname(os.path.abspath(__file__))

STAGES = ("bounds_second_model", "holds", "cell_models", "defect_projected", "norms", "defect", "ranges", "adjoint",
          "second_model")
COUNT_STAGES = ("bounds_second_model", "holds", "cell_models")        # env "count"; the others: env "plain"
FMA_STAGES = ("defect_projected", "norms", "defect", "adjoint", "second_model")       # they need fma_products.install()


def say(*words):
    print(*words, flush=True)


# =====================================================================================================================
# 1. The constants of the two series, from whole numbers

def _atan_like(x, bits, sign):
    """sum sign^k x^(2k+1)/(2k+1) as a whole number times 2^-bits; x = 1/m."""
    one = 1 << bits
    term, total, k = one // x, 0, 0
    while term:
        total += (sign ** k) * (term // (2 * k + 1))
        term //= x * x
        k += 1
    return total


def _words(value, bits):
    out, rest = [], value
    for b in bits:
        w = Fraction(round(rest * 2 ** b), 2 ** b)
        out.append(float(w))
        assert Fraction(out[-1]) == w
        rest -= w
    out.append(float(rest))
    return out


def _pair(v):
    h = float(v)
    return [h, float(v - Fraction(h))]


def constants():
    """LN2[3], 1/ln 2, PIO2[4], 2/pi, then the coefficients of e^x, sin, cos as pairs (103 doubles)."""
    n = 600
    ln2 = Fraction(2 * _atan_like(3, n, 1), 1 << n)                        # ln 2 = 2 atanh(1/3)
    pi = Fraction(16 * _atan_like(5, n, -1) - 4 * _atan_like(239, n, -1), 1 << n)
    k = _words(ln2, (42, 84)) + [float(1 / ln2)] + _words(pi / 2, (32, 65, 98)) + [float(2 / pi)]
    for i in range(20):
        k += _pair(Fraction(1, math.factorial(i + 1)))
    for j in range(13):
        k += _pair(Fraction((-1) ** j, math.factorial(2 * j + 1)))
    for j in range(14):
        k += _pair(Fraction((-1) ** j, math.factorial(2 * j)))
    assert len(k) == 103
    return k


K = constants()
LN2, INV_LN2, PIO2, INV_PIO2 = K[0:3], K[3], K[4:8], K[8]
C_EXP = [(K[9 + 2 * i], K[10 + 2 * i]) for i in range(20)]
C_SIN = [(K[49 + 2 * i], K[50 + 2 * i]) for i in range(13)]
C_COS = [(K[75 + 2 * i], K[76 + 2 * i]) for i in range(14)]


# =====================================================================================================================
# 2. The kernel.  One text for the card (nvcc) and for the processor (only for a test, any C++ compiler with
#    -ffp-contract=off).  With the program at hand the two exact steps are the program's own (exact_arith.cuh).

KERNEL = r"""
#include <math.h>
#include <string.h>
#ifdef FC_PROGRAM
#include "exact_arith.cuh"
#endif
#ifdef FC_CARD
#define FC __device__ inline
FC double fc_add(double a, double b) { return __dadd_rn(a, b); }
FC double fc_sub(double a, double b) { return __dsub_rn(a, b); }
FC double fc_mul(double a, double b) { return __dmul_rn(a, b); }
FC double fc_dvd(double a, double b) { return __ddiv_rn(a, b); }
FC double fc_fma(double a, double b, double c) { return __fma_rn(a, b, c); }
FC double fc_sqrt(double a) { return __dsqrt_rn(a); }
FC double fc_bits(long long n) { return __longlong_as_double(n); }
FC long long fc_word(double d) { return __double_as_longlong(d); }
#else
#define FC static inline
FC double fc_add(double a, double b) { return a + b; }
FC double fc_sub(double a, double b) { return a - b; }
FC double fc_mul(double a, double b) { return a * b; }
FC double fc_dvd(double a, double b) { return a / b; }
FC double fc_fma(double a, double b, double c) { return fma(a, b, c); }
FC double fc_sqrt(double a) { return sqrt(a); }
FC double fc_bits(long long n) { double d; memcpy(&d, &n, 8); return d; }
FC long long fc_word(double d) { long long n; memcpy(&n, &d, 8); return n; }
#endif

typedef long long i64;
struct Pr { double h, l; };
struct Res { double v; int code; int tiny; };
struct C2 { double re, im; };
struct FcP { i64 I[73]; double R[111]; };

FC double fc_inf() { return fc_bits(0x7ff0000000000000LL); }
FC bool fc_fin(double x) { return fabs(x) <= 1.7976931348623157e308; }
FC bool fc_nan(double x) { return x != x; }
FC bool fc_pinf(double x) { return x > 1.7976931348623157e308; }
FC double fc_pow2(int n) { return fc_bits((long long)(n + 1023) << 52); }

FC Pr P_(double h, double l) { Pr p; p.h = h; p.l = l; return p; }
FC Pr fc_sum(double a, double b) {
#ifdef FC_PROGRAM
    double s, e; sum_exact(a, b, s, e); return P_(s, e);
#else
    double s = fc_add(a, b), bv = fc_sub(s, a), av = fc_sub(s, bv);
    return P_(s, fc_add(fc_sub(a, av), fc_sub(b, bv)));
#endif
}
FC Pr fc_prod(double a, double b) {
#ifdef FC_PROGRAM
    double p, e; prod_exact(a, b, p, e); return P_(p, e);
#else
    double p = fc_mul(a, b); return P_(p, fc_fma(a, b, -p));
#endif
}
FC Pr padd(Pr a, Pr b) { Pr s = fc_sum(a.h, b.h); return fc_sum(s.h, fc_add(s.l, fc_add(a.l, b.l))); }
FC Pr pmul(Pr a, Pr b) {
    Pr p = fc_prod(a.h, b.h);
    return fc_sum(p.h, fc_add(p.l, fc_fma(a.l, b.h, fc_mul(a.h, b.l))));
}
FC Pr pneg(Pr a) { return P_(-a.h, -a.l); }
FC Pr proot(Pr a) {
    if (a.h == 0) return P_(0.0, 0.0);
    double s = fc_sqrt(a.h); Pr p = fc_prod(s, s);
    return fc_sum(s, fc_dvd(fc_add(fc_sub(fc_sub(a.h, p.h), p.l), a.l), fc_mul(2.0, s)));
}
FC Pr horner(const double *c, int n, Pr z) {
    Pr q = P_(c[2 * n - 2], c[2 * n - 1]);
    for (int i = n - 2; i >= 0; --i) q = padd(P_(c[2 * i], c[2 * i + 1]), pmul(z, q));
    return q;
}

/* e^x = 2^k (1 + M), |x.h| <= 746 */
FC void fc_E(const double *K, Pr x, int *k, Pr *M) {
    double kd = rint(fc_mul(x.h, K[3]));
    Pr r = fc_sum(x.h, -fc_mul(kd, K[0]));
    r = padd(r, P_(-fc_mul(kd, K[1]), 0.0));
    r = padd(r, fc_sum(x.l, -fc_mul(kd, K[2])));
    *k = (int)kd;
    *M = pmul(r, horner(K + 9, 20, r));
}

/* sin x and cos x as pairs, |x| <= 2^20; false if the test (T) stops */
FC bool fc_SC(const double *K, double x, Pr *S, Pr *C) {
    if (fabs(x) < fc_pow2(-32)) {
        double q = fc_mul(x, x);
        *S = fc_sum(x, fc_dvd(-fc_mul(q, x), 6.0));
        *C = fc_sum(1.0, fc_dvd(-q, 2.0));
        return true;
    }
    double n = rint(fc_mul(x, K[8]));
    Pr r = P_(x, 0.0);
    if (n != 0) {
        double s1 = fc_sub(x, fc_mul(n, K[4]));
        Pr a = fc_sum(s1, -fc_mul(n, K[5]));
        Pr b = fc_sum(a.h, -fc_mul(n, K[6]));
        r = fc_sum(b.h, fc_sub(fc_add(a.l, b.l), fc_mul(n, K[7])));
        if (fabs(r.h) < fc_pow2(-61)) return false;
    }
    Pr z = pmul(r, r), s = pmul(r, horner(K + 49, 13, z)), c = horner(K + 75, 14, z);
    int q = (int)((((i64)n % 4) + 4) % 4);
    if (q == 0) { *S = s; *C = c; }
    else if (q == 1) { *S = c; *C = pneg(s); }
    else if (q == 2) { *S = pneg(s); *C = pneg(c); }
    else { *S = pneg(c); *C = s; }
    return true;
}

FC int fc_ex(double v) {                       /* 2^e <= |v| < 2^(e+1), from the bits; v finite; -1 for v = 0 */
    int low = 0;
    if (v == 0) return -1;
    if (fabs(v) < fc_pow2(-1022)) { v = fc_mul(v, fc_pow2(54)); low = 54; }
    return (int)((fc_word(v) >> 52) & 0x7ff) - 1023 - low;
}
FC double fc_ldexp(double y, int n) {          /* exact scaling, one rounding only if the result is subnormal */
    if (n > 1023) {
        y = fc_mul(y, fc_pow2(1023)); n -= 1023;
        if (n > 1023) { y = fc_mul(y, fc_pow2(1023)); n -= 1023; if (n > 1023) n = 1023; }
    } else if (n < -1022) {
        y = fc_mul(y, fc_pow2(-969)); n += 969;
        if (n < -1022) { y = fc_mul(y, fc_pow2(-969)); n += 969; if (n < -1022) n = -1022; }
    }
    return fc_mul(y, fc_pow2(n));
}
FC Pr pscale(Pr a, int k) { return P_(fc_ldexp(a.h, k), fc_ldexp(a.l, k)); }
FC double size_of(double a, double b) { return fc_sqrt(fc_add(fc_mul(a, a), fc_mul(b, b))); }
FC double fc_max(double a, double b) { return a > b ? a : b; }

FC double fc_forward(double y, Pr R) {
    double h2 = fc_dvd(R.h, 2.0), d = fc_mul(2.0, R.h);
    if ((h2 <= y && y <= d) || (d <= y && y <= h2))
        return fc_dvd(fabs(fc_sub(fc_sub(y, R.h), R.l)), fabs(R.h));
    return fc_inf();
}
FC double delta_log(const double *K, double x, double y) {
    int k; Pr M; fc_E(K, P_(y, 0.0), &k, &M);
    double xs = fc_ldexp(x, -k);
    if (!(0.5 <= xs && xs <= 2)) return fc_inf();
    Pr N = padd(M, P_(fc_sub(1.0, xs), 0.0));
    return fc_dvd(N.h, xs);
}
FC int ref_cosh(const double *K, double x, Pr *R) {
    double a = fabs(x); int k, k2; Pr M1, M2;
    fc_E(K, P_(a, 0.0), &k, &M1);
    fc_E(K, P_(-a, 0.0), &k2, &M2);
    Pr one = P_(1.0, 0.0), P = padd(one, M1);
    if (k <= 100) P = padd(P, pscale(padd(one, M2), -2 * k));
    *R = pscale(P, -1);
    return k;
}
FC double fc_angle(const double *K, Pr X, Pr Y, double size, double y) {
    Pr S, C;
    if (!(fabs(y) <= 3.15)) return fc_inf();
    if (!fc_SC(K, y, &S, &C)) return fc_inf();
    double D = fc_dvd(padd(pmul(S, X), pneg(pmul(C, Y))).h, size);
    if (!(padd(pmul(C, X), pmul(S, Y)).h > 0 && fabs(D) <= fc_pow2(-30))) return fc_inf();
    return fc_dvd(fabs(D), fabs(y));
}
FC Pr cofactor(double x) { return proot(pmul(fc_sum(1.0, -x), fc_sum(1.0, x))); }
FC void times(double z0, double z1, double w0, double w1, Pr *a, Pr *b) {
    *a = padd(fc_prod(z0, w0), pneg(fc_prod(z1, w1)));
    *b = padd(fc_prod(z0, w1), fc_prod(z1, w0));
}
FC double fc_left(Pr a, Pr b, double w0, double w1) {
    return size_of(padd(a, P_(-w0, 0.0)).h, padd(b, P_(-w1, 0.0)).h);
}

/* ---- the codes: 0 pass, 1 accepted as not finite, 2 pass by the loss of the page, 3 fail, 4 not settled ---- */
FC Res R_(double v, int code) { Res r; r.v = v; r.code = code; r.tiny = 0; return r; }
FC Res judge(double v, double lim) { if (fc_nan(v)) v = fc_inf(); return R_(v, v <= lim ? 0 : 3); }
FC Res accept(bool ok) { return ok ? R_(-1.0, 1) : R_(fc_inf(), 3); }
FC Res exact(bool ok) { return ok ? R_(0.0, 0) : R_(fc_inf(), 3); }
FC Res unsettled() { return R_(fc_inf(), 4); }
FC bool above(double h, int k) {      /* is h 2^k at least 2^1024? h is the true number up to a few u */
    return k >= 1022 && fc_ldexp(h, k - 1023) >= 2.0;
}
/* A loss of the page is a number of units 2^-1074.  Here it is seen after a scaling by 2^-e: exact, or +infinity. */
FC double fc_loss(double units, int e) { return fc_ldexp(units, -1074 - e); }
/* Is each part of (a, b) - (w0, w1) at most the loss, besides a rest of modulus at most room? */
FC bool fc_within(Pr a, Pr b, double w0, double w1, double loss, double room) {
    Pr p = padd(a, P_(-w0, 0.0)), q = padd(b, P_(-w1, 0.0));
    if (!(loss > 0) || !fc_fin(p.h) || !fc_fin(q.h)) return false;
    if (!fc_fin(loss)) return true;
    double d0 = padd(p.h < 0 ? pneg(p) : p, P_(-loss, 0.0)).h, d1 = padd(q.h < 0 ? pneg(q) : q, P_(-loss, 0.0)).h;
    return size_of(d0 > 0 ? d0 : 0.0, d1 > 0 ? d1 : 0.0) <= room;
}
/* y against 2^k R */
FC Res over(double y, int k, Pr R, double lim) {
    if (!fc_fin(y)) return accept(fabs(y) > 1.7976931348623157e308 && (y > 0) == (R.h > 0) && above(fabs(R.h), k));
    Res r = judge(fc_forward(fc_ldexp(y, -k), R), lim);
    if (r.code == 3 && fabs(fc_ldexp(R.h, k)) < fc_pow2(-1022)) r.tiny = 1;
    return r;
}

FC C2 fc_load(const double *p, int cx, i64 off, int conj, int neg, double cre, double cim) {
    C2 z;
    if (p == 0) { z.re = cre; z.im = cim; }
    else if (cx) { z.re = p[2 * off]; z.im = p[2 * off + 1]; }
    else { z.re = p[off]; z.im = 0.0; }
    if (conj) z.im = -z.im;
    if (neg) { z.re = -z.re; z.im = -z.im; }
    return z;
}

FC Res modulus(double p, double q, double y, double lim, double loss) {
    if (fabs(p) > 1.7976931348623157e308 || fabs(q) > 1.7976931348623157e308) return accept(fc_pinf(y));
    if (fc_nan(p) || fc_nan(q)) return accept(fc_nan(y));
    if (p == 0 && q == 0) return exact(y == 0);
    int e = fc_ex(fc_max(fabs(p), fabs(q)));
    double a = fc_ldexp(p, -e), b = fc_ldexp(q, -e);
    Pr A = padd(fc_prod(a, a), fc_prod(b, b));
    if (!fc_fin(y)) return accept(fc_pinf(y) && above(fc_sqrt(A.h), e));
    double h = fc_ldexp(y, -e);
    Pr G = padd(fc_prod(h, h), pneg(A));
    double v = (0.5 <= h && h <= 4) ? fc_dvd(fabs(G.h), fc_mul(2.0, A.h)) : fc_inf();
    Res r = judge(v, lim);
    if (r.code == 3) {
        double rho = fc_sqrt(A.h), off = fc_dvd(fabs(G.h), fc_add(h, rho));       /* |h - rho| */
        bool small = rho < fc_ldexp(1.0, -1022 - e);                              /* below 2^-1022 before the scaling */
        /* compared after the scaling: near 0 the product loss (1 - 2^-10) would be rounded back to loss */
        if (small && loss > 0 && y >= 0 && off <= fc_mul(fc_loss(loss, e), fc_sub(1.0, fc_pow2(-10)))) r.code = 2;
        else if (small) r.tiny = 1;
    }
    return r;
}

FC Res atan_at(const double *K, double X, double Y, double y, double lim) {
    if (fc_nan(X) || fc_nan(Y)) return accept(fc_nan(y));
    if (!fc_fin(X) || !fc_fin(Y)) return unsettled();
    if (!fc_fin(y)) return R_(fc_inf(), 3);
    if (Y == 0 && X == 0) return (!signbit(X) && y == 0) ? R_(0.0, 0) : unsettled();
    if (Y == 0 && X > 0) return exact(y == 0);
    if (fabs(y) < fc_pow2(-900)) return X < 0 ? R_(fc_inf(), 3) : unsettled();
    int e = fc_ex(fc_max(fabs(X), fabs(Y)));
    double a = fc_ldexp(X, -e), b = fc_ldexp(Y, -e);
    if ((signbit(y) != 0) != (signbit(b) != 0)) return R_(fc_inf(), 3);       /* also for Y = +-0, X < 0: +-pi */
    return judge(fc_angle(K, P_(a, 0.0), P_(b, 0.0), size_of(a, b), y), lim);
}

enum { O_EXP, O_COSH, O_SIN, O_COS, O_TAN, O_ASIN, O_ACOS, O_ATAN2, O_ANGLE, O_LOG, O_LOG1P, O_LOG2, O_HYPOT,
       O_MODULUS, O_POW, O_CEXP, O_CSIN, O_CCOS, O_CSQRT, O_CMUL, O_CDIV, O_CRECIP,
       F_ADD = 30, F_SUB, F_MUL, F_DIV, F_SQRT, F_RECIP, F_NEG, F_RSUB, F_DIVC, F_SQUARE, F_CUBE, F_COPY };

FC bool same(double y, double e) { return y == e || (y != y && e != e); }

FC Res fc_eval(const FcP &p, i64 i) {
    const i64 *I = p.I;
    const double *Rr = p.R, *K = p.R + 8;
    i64 rest = i, oy = 0, oa = 0, ob = 0;
    for (int d = (int)I[2] - 1; d >= 0; --d) {
        i64 size = I[3 + d], q = rest % size;
        rest /= size;
        oy += q * I[15 + d]; oa += q * I[27 + d]; ob += q * I[39 + d];
    }
    int ycx = (int)I[54], acx = (int)I[55], bcx = (int)I[56], op = (int)I[1];
    C2 Y = fc_load((const double *)I[51], ycx, oy, (int)I[57], (int)I[58], 0.0, 0.0);
    C2 a = fc_load((const double *)I[52], acx, oa, (int)I[59], (int)I[60], Rr[0], Rr[1]);
    C2 b = fc_load((const double *)I[53], bcx, ob, (int)I[61], (int)I[62], Rr[2], Rr[3]);
    double lim = Rr[4], loss = Rr[7], y = Y.re, x = a.re;
    int k; Pr M, S, C;

    if (op >= F_ADD) {
        bool ok = false;
        if (op == F_ADD) ok = same(y, fc_add(a.re, b.re)) && (!ycx || same(Y.im, fc_add(a.im, b.im)));
        else if (op == F_SUB) ok = same(y, fc_sub(a.re, b.re)) && (!ycx || same(Y.im, fc_sub(a.im, b.im)));
        else if (op == F_RSUB) ok = same(y, fc_sub(b.re, a.re)) && (!ycx || same(Y.im, fc_sub(b.im, a.im)));
        else if (op == F_MUL) ok = same(y, fc_mul(a.re, b.re));
        else if (op == F_DIV) ok = same(y, fc_dvd(a.re, b.re));
        else if (op == F_DIVC) ok = same(y, fc_mul(a.re, fc_dvd(1.0, b.re)));
        else if (op == F_SQRT) ok = same(y, fc_sqrt(a.re));
        else if (op == F_RECIP) ok = same(y, fc_dvd(1.0, a.re));
        else if (op == F_NEG) ok = same(y, -a.re) && (!ycx || same(Y.im, -a.im));
        else if (op == F_SQUARE) ok = same(y, fc_mul(a.re, a.re));
        else if (op == F_CUBE) ok = same(y, fc_mul(fc_mul(a.re, a.re), a.re));
        else if (op == F_COPY) ok = same(y, a.re);
        return exact(ok);
    }

    switch (op) {
    case O_EXP:
        if (fc_nan(x)) return accept(fc_nan(y));
        if (!fc_fin(x)) return accept(x > 0 ? fc_pinf(y) : y == 0);
        if (x > 746) return accept(fc_pinf(y));
        if (x < -746) return unsettled();
        fc_E(K, P_(x, 0.0), &k, &M);
        return over(y, k, padd(P_(1.0, 0.0), M), lim);
    case O_COSH: {
        if (fc_nan(x)) return accept(fc_nan(y));
        if (!(fabs(x) <= 746)) return accept(fc_pinf(y));
        Pr Rc; k = ref_cosh(K, x, &Rc);
        return over(y, k, Rc, lim);
    }
    case O_SIN: case O_COS: case O_TAN:
        if (!fc_fin(x)) return accept(fc_nan(y));
        if (fabs(x) > 1048576.0) return unsettled();
        if (x == 0 && op != O_COS) return exact(y == 0);
        if (!fc_fin(y)) return R_(fc_inf(), 3);
        if (!fc_SC(K, x, &S, &C)) return unsettled();
        if (op == O_SIN) return judge(fc_forward(y, S), lim);
        if (op == O_COS) return judge(fc_forward(y, C), lim);
        return judge(fc_dvd(fabs(padd(pmul(P_(y, 0.0), C), pneg(S)).h), fabs(S.h)), lim);
    case O_ASIN: case O_ACOS:
        if (fc_nan(x) || fabs(x) > 1) return accept(fc_nan(y));
        if (!fc_fin(y)) return R_(fc_inf(), 3);
        if (op == O_ACOS) {
            if (x == 1 || y <= 0) return exact(x == 1 && y == 0);
            if (y < fc_pow2(-900)) return unsettled();
            return judge(fc_angle(K, P_(x, 0.0), cofactor(x), 1.0, y), lim);
        }
        if (x == 0 || y == 0) return exact(x == 0 && y == 0);
        if (fabs(y) < fc_pow2(-900)) return unsettled();
        return judge(fc_angle(K, cofactor(x), P_(x, 0.0), 1.0, y), lim);
    case O_ATAN2: return atan_at(K, b.re, a.re, y, lim);                                   /* a = Y, b = X */
    case O_ANGLE: return atan_at(K, a.re, a.im, y, lim);
    case O_LOG: {
        if (fc_nan(x) || x < 0) return accept(fc_nan(y));
        if (x == 0) return accept(!fc_fin(y) && y < 0);
        if (!fc_fin(x)) return accept(fc_pinf(y));
        if (!fc_fin(y)) return R_(fc_inf(), 3);
        if (y == 0 || x == 1) return exact(y == 0 && x == 1);
        if (!(fabs(y) <= 746)) return R_(fc_inf(), 3);
        return judge(fc_dvd(fabs(delta_log(K, x, y)), fabs(y)), lim);
    }
    case O_LOG1P: {
        if (fc_nan(x) || x < -1) return accept(fc_nan(y));
        if (x == -1) return accept(!fc_fin(y) && y < 0);
        if (!fc_fin(x)) return accept(fc_pinf(y));
        if (!fc_fin(y)) return R_(fc_inf(), 3);
        if (fabs(x) < fc_pow2(-64)) {
            if (x == 0) return exact(y == 0);
            return judge(fc_dvd(fabs(fc_sub(y, x)), fabs(x)), lim);
        }
        if (y == 0 || !(fabs(y) <= 746)) return R_(fc_inf(), 3);
        fc_E(K, P_(y, 0.0), &k, &M);
        Pr X = fc_sum(1.0, x), N;
        if (k == 0) N = padd(M, P_(-x, 0.0));
        else { X = pscale(X, -k); N = padd(padd(P_(1.0, 0.0), M), pneg(X)); }
        double d = fc_dvd(N.h, X.h);
        return judge(fabs(d) < 0.25 ? fc_dvd(fabs(d), fabs(y)) : fc_inf(), lim);
    }
    case O_LOG2: {
        if (fc_nan(x) || x < 0) return accept(fc_nan(y));
        if (x == 0) return accept(!fc_fin(y) && y < 0);
        if (!fc_fin(x)) return accept(fc_pinf(y));
        int e = fc_ex(x) + 1;
        /* a value may leave [e - 1, e] by 2^-20: the need of the page is an absolute error of 1 */
        return exact((double)(e - 1) - fc_pow2(-20) <= y && y <= (double)e + fc_pow2(-20));
    }
    case O_HYPOT: return modulus(a.re, b.re, y, lim, loss);
    case O_MODULUS: return modulus(a.re, a.im, y, lim, loss);
    case O_POW: {
        double pw = b.re;
        if (pw == 0 || x == 1) return exact(y == 1);
        if (fc_nan(x) || fc_nan(pw)) return accept(fc_nan(y));
        if (!fc_fin(x) || !fc_fin(pw)) return unsettled();
        if (x == 0) return pw > 0 ? exact(y == 0) : accept(!fc_fin(y) && !fc_nan(y));
        double sign = 1.0, ax = x;
        if (x < 0) {
            if (!(pw == rint(pw) && fabs(pw) < fc_pow2(53))) return unsettled();
            ax = -x; sign = fc_sub(pw, fc_mul(2.0, rint(fc_mul(pw, 0.5)))) != 0 ? -1.0 : 1.0;
        }
        Pr L = P_(0.0, 0.0);
        if (ax != 1) {
            const double *guess = (const double *)I[71];
            double y0 = guess ? guess[i] : log(ax);
            double d = delta_log(K, ax, y0);
            if (!(fabs(d) <= fc_mul(fc_pow2(-45), fabs(y0)))) return unsettled();
            L = fc_sum(y0, -fc_sub(d, fc_dvd(fc_mul(d, d), 2.0)));
        }
        Pr z = pmul(L, P_(pw, 0.0));
        double s = fc_mul(y, sign);
        if (!(fabs(z.h) <= 745)) return (z.h > 745 && fc_pinf(s)) ? accept(true) : unsettled();
        fc_E(K, z, &k, &M);
        return over(s, k, padd(P_(1.0, 0.0), M), lim);
    }
    case O_CEXP: {
        double re = a.re, im = a.im;
        bool bad = !fc_fin(Y.re) || !fc_fin(Y.im);
        if (!fc_fin(re) || !fc_fin(im)) return bad ? accept(true) : unsettled();
        if (fabs(im) > 1048576.0 || re < -746) return unsettled();
        if (re > 746) return accept(bad);
        fc_E(K, P_(re, 0.0), &k, &M);
        Pr Pm = padd(P_(1.0, 0.0), M);
        if (!fc_SC(K, im, &S, &C)) return unsettled();
        Pr R0 = pmul(Pm, C), R1 = pmul(Pm, S);
        if (bad) return accept(above(fabs(R0.h), k) || above(fabs(R1.h), k));
        return judge(fc_dvd(fc_left(R0, R1, fc_ldexp(Y.re, -k), fc_ldexp(Y.im, -k)), Pm.h), lim);
    }
    case O_CSIN: case O_CCOS: {
        double re = a.re, im = a.im;
        bool bad = !fc_fin(Y.re) || !fc_fin(Y.im);
        if (!fc_fin(re) || !fc_fin(im)) return bad ? accept(true) : unsettled();
        /* covers.py:211 only.  param_map takes this sine and cosine only for the pieces marked polar, whose |im| is at
           most 5.5; for the other pieces they are computed and thrown away.  If one were taken all the same: a centre
           that is not finite gets a radius that is not finite (covers.py:175), a disc that claims nothing.  cosh 700
           is far below 2^1024, so an infinite value at |im| <= 700 stays a failure, and so does every wrong finite
           value. */
        if (I[63] && bad && fabs(im) > 700) { Res r = accept(true); r.tiny = 1; return r; }   /* counted apart */
        if (fabs(re) > 1048576.0 || fabs(im) > 746) return unsettled();
        if (!fc_SC(K, re, &S, &C)) return unsettled();
        Pr Pc; k = ref_cosh(K, im, &Pc);
        int k2; Pr M2; fc_E(K, P_(-fabs(im), 0.0), &k2, &M2);
        Pr H = k <= 100 ? pneg(pscale(padd(P_(1.0, 0.0), M2), -2 * k)) : P_(0.0, 0.0);
        H = padd(Pc, H);
        if (!(im >= 0)) H = pneg(H);
        Pr R0, R1;
        if (op == O_CCOS) { R0 = pmul(C, Pc); R1 = pneg(pmul(S, H)); }
        else { R0 = pmul(S, Pc); R1 = pmul(C, H); }
        if (bad) return accept(above(fabs(R0.h), k) || above(fabs(R1.h), k));
        if (im == 0 && Y.im != 0) return R_(fc_inf(), 3);
        double l = fc_left(R0, R1, fc_ldexp(Y.re, -k), fc_ldexp(Y.im, -k));
        double v = fc_dvd(l, Pc.h);
        if (im == 0) lim = Rr[6];
        if (I[63]) {                                        /* covers.py:211: 9u cosh b + 20u |value| */
            double val = size_of(R0.h, R1.h);
            double room = fc_add(fc_mul(fc_mul(9.0, fc_pow2(-53)), Pc.h), fc_mul(fc_mul(20.0, fc_pow2(-53)), val));
            Res r = judge(v, lim);
            r.code = (v <= fc_pow2(-45) && fc_dvd(l, room) <= fc_sub(1.0, fc_pow2(-10))) ? 0 : 3;
            return r;
        }
        return judge(v, lim);
    }
    case O_CSQRT: {
        bool bad = !fc_fin(Y.re) || !fc_fin(Y.im);
        if (!fc_fin(a.re) || !fc_fin(a.im)) return bad ? accept(true) : unsettled();
        if (a.re == 0 && a.im == 0) return exact(Y.re == 0 && Y.im == 0);
        if (bad) return R_(fc_inf(), 3);
        int e = fc_ex(fc_max(fabs(a.re), fabs(a.im)));
        int m = e >= 0 ? e / 2 : -((-e + 1) / 2);
        double z0 = fc_ldexp(fc_ldexp(a.re, -m), -m), z1 = fc_ldexp(fc_ldexp(a.im, -m), -m);
        double y0 = fc_ldexp(Y.re, -m), y1 = fc_ldexp(Y.im, -m);
        bool root;                                                       /* is y on the side of the principal root? */
        if (a.re > 0) root = y0 > 0;
        else if (a.im != 0) root = y0 >= 0 && y1 != 0 && (y1 > 0) == (a.im > 0);
        else root = y0 >= 0 && (signbit(y1) != 0) == (signbit(a.im) != 0);
        if (!root) return R_(fc_inf(), 3);
        Pr p, q; times(y0, y1, y0, y1, &p, &q);
        return judge(fc_dvd(fc_left(p, q, z0, z1), fc_mul(2.0, size_of(z0, z1))), lim);
    }
    case O_CMUL: {
        bool bad = !fc_fin(Y.re) || !fc_fin(Y.im);
        if (!fc_fin(a.re) || !fc_fin(a.im) || !fc_fin(b.re) || !fc_fin(b.im)) return accept(bad);
        if (!acx || !bcx) lim = Rr[5];
        if ((a.re == 0 && a.im == 0) || (b.re == 0 && b.im == 0)) return exact(Y.re == 0 && Y.im == 0);
        int e = fc_ex(fc_max(fabs(a.re), fabs(a.im))), f = fc_ex(fc_max(fabs(b.re), fabs(b.im)));
        double z0 = fc_ldexp(a.re, -e), z1 = fc_ldexp(a.im, -e), w0 = fc_ldexp(b.re, -f), w1 = fc_ldexp(b.im, -f);
        Pr p, q; times(z0, z1, w0, w1, &p, &q);
        if (bad) return accept((!fc_fin(Y.re) && above(fabs(p.h), e + f)) || (!fc_fin(Y.im) && above(fabs(q.h), e + f)));
        double y0 = fc_ldexp(Y.re, -(e + f)), y1 = fc_ldexp(Y.im, -(e + f));      /* one step: two could lose bits */
        double l = fc_left(p, q, y0, y1), s = fc_mul(size_of(z0, z1), size_of(w0, w1));
        Res r = judge(fc_dvd(l, s), lim);
        if (r.code == 3) {
            if (fc_within(p, q, y0, y1, fc_loss(loss, e + f), fc_mul(lim, s))) r.code = 2;
            else if (fc_ldexp(s, e + f) < fc_pow2(-1022)) r.tiny = 1;
        }
        return r;
    }
    case O_CDIV: case O_CRECIP: {
        C2 z = a, w = b;
        if (op == O_CRECIP) { z.re = 1.0; z.im = 0.0; w = a; }
        bool bad = !fc_fin(Y.re) || !fc_fin(Y.im);
        bool zfin = fc_fin(z.re) && fc_fin(z.im), wfin = fc_fin(w.re) && fc_fin(w.im);
        if (!zfin || !wfin)
            return accept(bad || (zfin && Y.re == 0 && Y.im == 0 && (fabs(w.re) > 1.7976931348623157e308
                                                                     || fabs(w.im) > 1.7976931348623157e308)));
        if (w.re == 0 && w.im == 0) return accept(bad);
        if (z.re == 0 && z.im == 0) return exact(Y.re == 0 && Y.im == 0);
        int e = fc_ex(fc_max(fabs(z.re), fabs(z.im))), f = fc_ex(fc_max(fabs(w.re), fabs(w.im)));
        double z0 = fc_ldexp(z.re, -e), z1 = fc_ldexp(z.im, -e), w0 = fc_ldexp(w.re, -f), w1 = fc_ldexp(w.im, -f);
        Pr p, q;
        if (bad) {                                                         /* z/w = z conj(w) / |w|^2 */
            times(z0, z1, w0, -w1, &p, &q);
            double den = fc_add(fc_mul(w0, w0), fc_mul(w1, w1));
            return accept(above(fc_dvd(fabs(p.h), den), e - f) || above(fc_dvd(fabs(q.h), den), e - f));
        }
        bool flat = z.im == 0 && w.im == 0;                                /* then the page wants the imaginary part 0 */
        if (flat && Y.im != 0) return R_(fc_inf(), 3);
        if (flat) lim = Rr[6];
        else if (op == O_CDIV && !bcx) lim = Rr[5];
        double y0 = fc_ldexp(Y.re, f - e), y1 = fc_ldexp(Y.im, f - e);
        times(y0, y1, w0, w1, &p, &q);
        double sz = size_of(z0, z1), v = fc_dvd(fc_left(p, q, z0, z1), sz);
        Res r = judge(v, lim);
        if (r.code == 3) {
            double whole = fc_ldexp(fc_dvd(sz, size_of(w0, w1)), e - f);                      /* |z/w| */
            if (w.im == 0 && fc_within(p, q, z0, z1, fc_mul(fc_loss(loss, e - f), fabs(w0)), fc_mul(lim, sz))) r.code = 2;
            else if (whole < fc_pow2(-1022)) r.tiny = 1;
        }
        return r;
    }
    }
    return unsettled();
}

/* each thread keeps its own counts and largest v: no atomic operation */
FC void fc_run_one(const FcP &p, i64 t, i64 T) {
    i64 n = p.I[0];
    i64 c[6] = {0, 0, 0, 0, 0, 0};
    double vm = -1.0, vb = -1.0;
    i64 am = -1, ab = -1;
    double *vout = (double *)p.I[69];
    signed char *cout = (signed char *)p.I[70];
    for (i64 i = t; i < n; i += T) {
        Res r = fc_eval(p, i);
        c[r.code] += 1;
        c[5] += r.tiny;
        if (vout) vout[i] = r.v;
        if (cout) cout[i] = (signed char)r.code;
        if (r.code == 0 && r.v > vm) { vm = r.v; am = i; }
        if (r.code >= 3) {
            double w = fc_nan(r.v) ? fc_inf() : r.v;
            if (w > vb) { vb = w; ab = i; }
        }
    }
    for (int j = 0; j < 6; ++j) ((i64 *)p.I[64])[j * T + t] = c[j];
    ((double *)p.I[65])[t] = vm;
    ((i64 *)p.I[66])[t] = am;
    ((double *)p.I[67])[t] = vb;
    ((i64 *)p.I[68])[t] = ab;
}

#ifdef FC_CARD
__global__ void fc_kernel(FcP p) {
    fc_run_one(p, (i64)blockIdx.x * blockDim.x + threadIdx.x, (i64)gridDim.x * blockDim.x);
}
extern "C" int fc_run(cudaStream_t stream, const i64 *ints, const double *reals, int blocks) {
    FcP p;
    memcpy(p.I, ints, sizeof(p.I));
    memcpy(p.R, reals, sizeof(p.R));
    fc_kernel<<<blocks, 256, 0, stream>>>(p);
    return (int)cudaGetLastError();
}
#else
extern "C" void fc_run(const i64 *ints, const double *reals) {
    FcP p;
    memcpy(p.I, ints, sizeof(p.I));
    memcpy(p.R, reals, sizeof(p.R));
    fc_run_one(p, 0, 1);
}
#endif
"""

OPS = ("exp", "cosh", "sin", "cos", "tan", "asin", "acos", "atan2", "angle", "log", "log1p", "log2", "hypot",
       "modulus", "pow", "cexp", "csin", "ccos", "csqrt", "cmul", "cdiv", "crecip")
CODE = {name: i for i, name in enumerate(OPS)}
CODE.update({name: 30 + i for i, name in enumerate(
    ("add", "sub", "mul", "div", "sqrt", "recip", "neg", "rsub", "divc", "square", "cube", "copy"))})


def kernel_source(card, with_program):
    head = ("#define FC_CARD 1\n" if card else "") + ("#define FC_PROGRAM 1\n" if with_program else "")
    return head + KERNEL


def build_card_library(torch, with_program, folder):
    """The entry point of the kernel on the card: with the program its own builder, else nvcc with the same options."""
    import ctypes
    source = kernel_source(True, with_program)
    if with_program:
        from nsorbit.arith import build
        lib = build.compile_source(source)
    else:
        import subprocess
        major, minor = torch.cuda.get_device_capability()
        arch = "sm_90a" if (major, minor) == (9, 0) else "sm_%d%d" % (major, minor)
        cu, so = os.path.join(folder, "functions_checked.cu"), os.path.join(folder, "functions_checked.so")
        with open(cu, "w") as f:
            f.write(source)
        subprocess.run(["nvcc", "-O3", "-arch=" + arch, "-fmad=false", "-shared", "-Xcompiler", "-fPIC", "-o", so, cu],
                       check=True)
        lib = ctypes.CDLL(so)
    entry = lib.fc_run
    entry.argtypes = [ctypes.c_void_p, ctypes.POINTER(ctypes.c_longlong), ctypes.POINTER(ctypes.c_double), ctypes.c_int]
    entry.restype = ctypes.c_int
    return entry


# =====================================================================================================================
# 3. The formulas once more in Python, as in design_test.py (for the self-test: same bits of v)

def sum_exact(a, b):
    s = a + b
    bv = s - a
    av = s - bv
    return s, (a - av) + (b - bv)


def prod_exact(a, b):
    p = a * b
    return p, math.fma(a, b, -p)


def t_add(a, b):
    s, e = sum_exact(a[0], b[0])
    return sum_exact(s, e + (a[1] + b[1]))


def t_mul(a, b):
    p, e = prod_exact(a[0], b[0])
    return sum_exact(p, e + math.fma(a[1], b[0], a[0] * b[1]))


def t_neg(a):
    return -a[0], -a[1]


def t_root(a):
    if a[0] == 0:
        return 0.0, 0.0
    s = math.sqrt(a[0])
    p, e = prod_exact(s, s)
    return sum_exact(s, (((a[0] - p) - e) + a[1]) / (2 * s))


def t_horner(c, z):
    q = c[-1]
    for a in reversed(c[:-1]):
        q = t_add(a, t_mul(z, q))
    return q


def E(x):
    k = float(round(x[0] * INV_LN2))
    r = sum_exact(x[0], -(k * LN2[0]))
    r = t_add(r, (-(k * LN2[1]), 0.0))
    r = t_add(r, sum_exact(x[1], -(k * LN2[2])))
    return int(k), t_mul(r, t_horner(C_EXP, r))


def SC(x):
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
    z = t_mul(r, r)
    s, c = t_mul(r, t_horner(C_SIN, z)), t_horner(C_COS, z)
    return [(s, c), (c, t_neg(s)), (t_neg(s), t_neg(c)), (t_neg(c), s)][int(n) % 4]


def size_of(a, b):
    return math.sqrt(a * a + b * b)


def scale(a, k):
    return math.ldexp(a[0], k), math.ldexp(a[1], k)


def t_forward(y, R):
    ok = R[0] / 2 <= y <= 2 * R[0] or 2 * R[0] <= y <= R[0] / 2
    return abs((y - R[0]) - R[1]) / abs(R[0]) if ok else math.inf


def t_exp(x, y):
    k, M = E((x, 0.0))
    return t_forward(math.ldexp(y, -k), t_add((1.0, 0.0), M))


def t_delta_log(x, y):
    k, M = E((y, 0.0))
    xs = math.ldexp(x, -k)
    if not 0.5 <= xs <= 2:
        return math.inf
    N = t_add(M, (1.0 - xs, 0.0))
    return N[0] / xs


def t_log(x, y):
    if y == 0 or x == 1:
        return 0.0 if y == 0 and x == 1 else math.inf
    return abs(t_delta_log(x, y)) / abs(y)


def t_log1p(x, y):
    if abs(x) < 2.0 ** -64:
        return abs(y - x) / abs(x) if x else (0.0 if y == 0 else math.inf)
    k, M = E((y, 0.0))
    X = sum_exact(1.0, x)
    if k == 0:
        N, D = t_add(M, (-x, 0.0)), X[0]
    else:
        X = scale(X, -k)
        N, D = t_add(t_add((1.0, 0.0), M), t_neg(X)), X[0]
    d = N[0] / D
    return abs(d) / abs(y) if abs(d) < 0.25 else math.inf


def t_ref_log(x, guess=None):
    if x == 1:
        return 0.0, 0.0
    y0 = math.log(x) if guess is None else guess
    d = t_delta_log(x, y0)
    if abs(d) > 2.0 ** -45 * abs(y0):
        return None
    return sum_exact(y0, -(d - d * d / 2))


def t_pow(x, p, y, guess=None):
    k, M = E(t_mul(t_ref_log(x, guess), (p, 0.0)))
    return t_forward(math.ldexp(y, -k), t_add((1.0, 0.0), M))


def t_ref_cosh(x):
    a = abs(x)
    k, M1 = E((a, 0.0))
    _, M2 = E((-a, 0.0))
    one = (1.0, 0.0)
    P = t_add(one, M1)
    if k <= 100:
        P = t_add(P, scale(t_add(one, M2), -2 * k))
    return k, scale(P, -1)


def t_cosh(x, y):
    k, R = t_ref_cosh(x)
    return t_forward(math.ldexp(y, -k), R)


def t_sin(x, y):
    return t_forward(y, SC(x)[0]) if x else (0.0 if y == 0 else math.inf)


def t_cos(x, y):
    return t_forward(y, SC(x)[1])


def t_tan(x, y):
    S, C = SC(x)
    return abs(t_add(t_mul((y, 0.0), C), t_neg(S))[0]) / abs(S[0])


def t_angle(X, Y, size, y):
    S, C = SC(y)
    D = t_add(t_mul(S, X), t_neg(t_mul(C, Y)))[0] / size
    if not (abs(y) <= 3.15 and t_add(t_mul(C, X), t_mul(S, Y))[0] > 0 and abs(D) <= 2.0 ** -30):
        return math.inf
    return abs(D) / abs(y)


def t_atan2(b, a, y):
    if b == 0 and a > 0:
        return 0.0 if y == 0 else math.inf
    e = math.frexp(max(abs(a), abs(b)))[1] - 1
    a, b = math.ldexp(a, -e), math.ldexp(b, -e)
    if math.copysign(1.0, y) != math.copysign(1.0, b):
        return math.inf
    return t_angle((a, 0.0), (b, 0.0), size_of(a, b), y)


def t_cofactor(x):
    return t_root(t_mul(sum_exact(1.0, -x), sum_exact(1.0, x)))


def t_acos(x, y):
    if x == 1 or y <= 0:
        return 0.0 if x == 1 and y == 0 else math.inf
    return t_angle((x, 0.0), t_cofactor(x), 1.0, y)


def t_asin(x, y):
    if x == 0:
        return 0.0 if y == 0 else math.inf
    return t_angle(t_cofactor(x), (x, 0.0), 1.0, y)


def t_hypot(a, b, h):
    if a == 0 and b == 0:
        return 0.0 if h == 0 else math.inf
    e = math.frexp(max(abs(a), abs(b)))[1] - 1
    a, b, h = (math.ldexp(v, -e) for v in (a, b, h))
    A = t_add(prod_exact(a, a), prod_exact(b, b))
    G = t_add(prod_exact(h, h), t_neg(A))
    return abs(G[0]) / (2 * A[0]) if 0.5 <= h <= 4 else math.inf


def t_top(*z):
    return math.frexp(max(map(abs, z)))[1] - 1


def t_times(z, w):
    return (t_add(prod_exact(z[0], w[0]), t_neg(prod_exact(z[1], w[1]))),
            t_add(prod_exact(z[0], w[1]), prod_exact(z[1], w[0])))


def t_left(z, w):
    return size_of(t_add(z[0], (-w[0], 0.0))[0], t_add(z[1], (-w[1], 0.0))[0])


def shrink(z, e):
    return math.ldexp(z[0], -e), math.ldexp(z[1], -e)


def t_cmul(z, w, y):
    e, f = t_top(*z), t_top(*w)
    z, w, y = shrink(z, e), shrink(w, f), shrink(y, e + f)
    return t_left(t_times(z, w), y) / (size_of(*z) * size_of(*w))


def t_cdiv(z, w, y):
    e, f = t_top(*z), t_top(*w)
    z, w, y = shrink(z, e), shrink(w, f), shrink(y, e - f)
    return t_left(t_times(y, w), z) / size_of(*z)


def t_csqrt(z, y):
    m = t_top(*z) // 2
    z, y = shrink(shrink(z, m), m), shrink(y, m)
    return t_left(t_times(y, y), z) / (2 * size_of(*z)) if y[0] > 0 else math.inf


def t_hyper(b):
    k, P = t_ref_cosh(b)
    _, M = E((-abs(b), 0.0))
    H = t_neg(scale(t_add((1.0, 0.0), M), -2 * k)) if k <= 100 else (0.0, 0.0)
    H = t_add(P, H)
    return k, P, (H if b >= 0 else t_neg(H))


def t_csin(z, y, cosine=False):
    S, C = SC(z[0])
    k, P, H = t_hyper(z[1])
    R = (t_mul(C, P), t_neg(t_mul(S, H))) if cosine else (t_mul(S, P), t_mul(C, H))
    return t_left(R, shrink(y, k)) / P[0]


def t_cexp(z, y):
    k, M = E((z[0], 0.0))
    P = t_add((1.0, 0.0), M)
    S, C = SC(z[1])
    return t_left((t_mul(P, C), t_mul(P, S)), shrink(y, k)) / P[0]


def twin(kind, a, b, y, guess=None):
    """v as design_test.py forms it (a, b, y: Python floats or complex numbers)."""
    c = lambda z: (z.real, z.imag)
    if kind in ("exp", "cosh", "sin", "cos", "tan", "asin", "acos", "log", "log1p"):
        return {"exp": t_exp, "cosh": t_cosh, "sin": t_sin, "cos": t_cos, "tan": t_tan, "asin": t_asin,
                "acos": t_acos, "log": t_log, "log1p": t_log1p}[kind](a, y)
    if kind == "atan2":
        return t_atan2(a, b, y)
    if kind == "angle":
        return t_atan2(a.imag, a.real, y)
    if kind == "hypot":
        return t_hypot(a, b, y)
    if kind == "modulus":
        return t_hypot(a.real, a.imag, y)
    if kind == "pow":
        return t_pow(a, b, y, guess)
    if kind == "cexp":
        return t_cexp(c(a), c(y))
    if kind in ("csin", "ccos"):
        return t_csin(c(a), c(y), kind == "ccos")
    if kind == "csqrt":
        return t_csqrt(c(a), c(y))
    if kind == "cmul":
        return t_cmul(c(a), c(b), c(y))
    if kind == "cdiv":
        return t_cdiv(c(a), c(b), c(y))
    if kind == "crecip":
        return t_cdiv((1.0, 0.0), c(a), c(y))
    raise ValueError(kind)


# =====================================================================================================================
# 4. What each place of the program needs (CALLS_TORCH.md; lines of the folder nsorbit)

def _row(lo, hi, needs, **opts):
    return (lo, hi, needs, opts)


def _relative(x):
    return x / U


MONITOR = "arith/range_monitor_torch.py"
TABLE = {
    "bounds/second_model_suprema.py": [
        _row(178, 178, {"pow": 5.1}), _row(211, 211, {"acos": 5.1}), _row(213, 213, {"cos": 5.1}),
        _row(292, 292, {"modulus": 5.1}),            # not in CALLS_TORCH.md, found while writing this table
        _row(294, 294, {"modulus": 900}), _row(314, 314, {"pow": 5.1}), _row(327, 331, {"pow": 5.1}),
        _row(349, 350, {"pow": 5.1}), _row(363, 363, {"cos": 5.1}),
        _row(370, 372, {"log": 3.1, "exp": 3.1, "pow": 5.1}), _row(373, 373, {"sin": 5.1, "log": 3.1, "exp": 3.1}),
        _row(374, 374, {"cmul": 3}), _row(381, 390, "G"), _row(487, 488, {"cos": 5.1, "sin": 5.1}),
        _row(495, 495, {"cexp": 40}), _row(537, 537, {"modulus": 900}), _row(545, 546, {"sin": 5.1, "cos": 5.1}),
        _row(556, 558, "G"), _row(717, 717, {"modulus": 900})],
    "bounds/cell_polynomials.py": [
        _row(192, 192, {"modulus": 80}, loss=16.0), _row(331, 331, {"cdiv": 16}),
        _row(332, 332, {"modulus": 5.1, "cdiv": 16}), _row(338, 338, {"modulus": 5.1})],
    "holds/covers.py": [
        _row(172, 172, {"modulus": 5.1}, loss=0.0), _row(189, 192, {"modulus": 5.1, "cmul": 16}, loss=0.0, real=3),
        _row(195, 195, {"modulus": 5.1}, loss=0.0), _row(198, 198, {"cdiv": 16, "crecip": 16}),
        _row(202, 202, {"modulus": 5.1}, loss=0.0), _row(205, 205, {"csqrt": 16}),
        _row(206, 207, {"modulus": 5.1}, loss=0.0), _row(210, 210, {"cosh": 100}),
        _row(211, 211, {"csin": 16, "ccos": 16}, alt=True), _row(215, 215, {"modulus": 5.1}, loss=0.0),
        _row(219, 219, {"modulus": 5.1}, loss=0.0), _row(251, 251, {"cos": 5.1, "sin": 5.1})],
    "holds/enclosures.py": [
        _row(49, 49, {"modulus": 5.1}), _row(361, 361, {"pow": 5.1}), _row(402, 402, {"cdiv": 16}),
        _row(466, 466, {"modulus": 5.1}), _row(468, 468, {"modulus": 5.1, "asin": 5.1}),
        _row(469, 469, {"angle": 16, "modulus": 5.1}), _row(495, 495, {"pow": 5.1}), _row(508, 508, {"pow": 5.1}),
        _row(523, 523, {"exp": 3.1}), _row(612, 612, {"pow": 5.1}), _row(736, 737, {"log1p": 4, "cexp": 16})],
    "models/cell_models.py": [
        _row(149, 149, {"modulus": 8}), _row(227, 228, {"log": 6}), _row(235, 235, {"exp": 100}),
        _row(237, 237, {"cmul": 4}), _row(238, 238, {"modulus": _relative(0.01)}), _row(284, 284, {"log1p": 4}),
        _row(338, 366, "G"), _row(424, 424, {"modulus": 20}), _row(426, 426, {"angle": 4000}),
        _row(427, 427, {"modulus": 20}), _row(429, 429, {"asin": 4000}), _row(466, 467, {"log": 4}),
        _row(486, 487, {"pow": 5.1}), _row(495, 495, {"exp": 3.1}), _row(502, 502, {"exp": 3.1}),
        _row(511, 511, {"pow": 5.1}), _row(513, 513, {"modulus": 20}), _row(554, 554, "G"),
        _row(556, 556, {"exp": 3.1}), _row(587, 587, {"modulus": 200}), _row(602, 602, {"log": 4}),
        _row(698, 698, {"modulus": 200}), _row(707, 707, {"cexp": _relative(1e-11)}),
        _row(713, 713, {"modulus": 200})],
    "orbit/suprema.py": [
        _row(107, 107, {"modulus": _relative(1e-10)}), _row(249, 249, {"pow": _relative(2e-9)})],
    "orbit/box.py": [_row(512, 512, {"modulus": 5.1}), _row(514, 514, {"modulus": 5.1}),     # 514: a test that a
                     _row(848, 848, {"modulus": 5.1})],                                      # bound rests on
    "defect/projected.py": [
        _row(158, 159, {"modulus": 5.1, "cdiv": 16, "crecip": 16}, b0=8),
        _row(164, 164, {"modulus": 5.1}),            # not in CALLS_TORCH.md
        _row(166, 166, {"log": 4}), _row(171, 171, {"cmul": 3, "modulus": 5.1}), _row(180, 180, {"cosh": 4}),
        _row(181, 182, {"csin": 16, "ccos": 16}, b0=5.1),
        _row(195, 195, {"modulus": 5.1}),            # not in CALLS_TORCH.md
        _row(199, 201, {"modulus": 5.1}), _row(214, 214, {"angle": 16, "cdiv": 3.9}),
        _row(215, 216, {"modulus": 5.1}), _row(218, 222, {"cdiv": 8}), _row(223, 223, {"modulus": 5.1}),
        _row(224, 224, {"log": 4}), _row(244, 244, {"cexp": 16}), _row(270, 270, {"exp": 4}),
        _row(337, 337, {"cdiv": 2.1}), _row(349, 349, {"modulus": 5.1}), _row(381, 381, {"hypot": 8}),
        _row(387, 388, {"tan": 8}), _row(390, 390, {"hypot": 8}), _row(399, 399, {"log1p": 8}),
        _row(444, 444, {"modulus": 30}), _row(523, 523, "G"), _row(602, 602, {"modulus": 30}),
        _row(633, 633, {"modulus": 30}), _row(697, 697, {"sin": 5.1, "cos": 5.1}), _row(723, 723, {"log1p": 4}),
        _row(724, 724, {"cexp": 16}), _row(727, 730, {"cmul": 16}, real=3)],
    "adjoint/norms.py": [
        _row(43, 52, {"cmul": 4}, real=3), _row(54, 54, {"modulus": 5.1}), _row(171, 171, {"modulus": 5.1}),
        _row(179, 179, {"pow": 5.1}), _row(227, 227, {"modulus": 5.1}), _row(254, 254, {"modulus": 5.1})],
    "adjoint/adjoint_defect.py": [
        _row(225, 225, {"modulus": 5.1}), _row(254, 254, {"modulus": 5.1}), _row(393, 394, {"cdiv": 2.1}),
        _row(409, 409, {"modulus": 5.1}), _row(412, 413, {"modulus": 5.1}), _row(434, 435, {"cdiv": 2.1}),
        _row(481, 481, {"modulus": 5.1}), _row(498, 498, {"modulus": 5.1}), _row(520, 520, {"modulus": 5.1}),
        _row(541, 541, {"modulus": 5.1})],
    MONITOR: [_row(385, 385, {"log2": 1}), _row(394, 394, {"modulus": 5.1}), _row(440, 440, {"modulus": 5.1})],
}

STAGE_FILES = {"bounds_second_model": ("bounds/second_model_suprema.py", "bounds/cell_polynomials.py"),
               "holds": ("holds/covers.py", "holds/enclosures.py"),
               "cell_models": ("models/cell_models.py", "holds/covers.py"),
               "defect_projected": ("defect/projected.py",), "norms": ("adjoint/norms.py",),
               "defect": ("orbit/suprema.py", "orbit/box.py"), "ranges": (),
               "adjoint": ("adjoint/adjoint_defect.py",),
               # Its one library function is the modulus at orbit/suprema.py:107 (called from adjoint/second_model.py:213).
               # Line 249 of that file belongs to the stage defect: here it gives the note "no call was seen".
               "second_model": ("orbit/suprema.py",)}
STRICT_STAGES = ("second_model",)      # here a complex product, quotient or reciprocal too must have a line in TABLE

# The errors of NVIDIA's table and of row L1, used where no line says more (self-test, and lines not in the table).
DEFAULT = {"exp": 3.1, "cosh": 3.1, "log": 3.1, "log1p": 3.1, "log2": 1, "sin": 5.1, "cos": 5.1, "tan": 5.1,
           "asin": 5.1, "acos": 5.1, "atan2": 5.1, "angle": 16, "hypot": 5.1, "modulus": 5.1, "pow": 5.1,
           "cexp": 16, "csin": 16, "ccos": 16, "csqrt": 16, "cmul": 3, "cdiv": 16, "crecip": 5}
ARITHMETIC = ("cmul", "cdiv", "crecip")           # no function of the table: they need no line in TABLE


def limit(k):
    return min(k * U * SLACK, NEAR)


def settings(rel, line, kind):
    """status ('B' enters a bound, 'G' a guess, 'T' a test, 'U' line not in the table), need and limits of a place."""
    status, k, opts = None, DEFAULT[kind], {}
    for lo, hi, needs, extra in TABLE.get(rel, ()):
        if lo <= line <= hi:
            if isinstance(needs, str):
                status, opts = needs, {}
                break
            if kind in needs:
                status, k, opts = "B", needs[kind], extra
                break
    # losses in units of 2^-1074 (row L1): the modulus in all; a product 1, a quotient by a real number 1/2, in each part
    loss = {"modulus": 3.0, "cmul": 1.0, "cdiv": 0.5, "crecip": 0.5}.get(kind, 0.0)
    loss = opts.get("loss", loss)
    # real: a factor or the divisor is real; b0: all imaginary parts are 0.  No line in the table: what row L1 says
    unlisted = {"cmul": (1.01, 1.01), "cdiv": (2.1, 2.1), "crecip": (k, 2.1)}.get(kind, (k, k)) if status is None else (k, k)
    if status is None:
        status = "B" if kind in ARITHMETIC else "U"
    real = opts.get("real", unlisted[0])
    b0 = opts.get("b0", unlisted[1])
    alt = bool(opts.get("alt", False)) and kind in ("csin", "ccos")
    need = "9 cosh b + 20 |value|" if alt else "%.4g u" % k
    if kind == "log2":
        need = "absolute 1"
    if kind in ("cmul", "cdiv") and real != k:
        need += " (real factor or divisor %.4g u)" % real
    if kind in ("csin", "ccos", "cdiv", "crecip") and not alt and b0 != k:
        need += " (imaginary parts 0: %.4g u)" % b0
    return {"status": status, "need": need, "lim": limit(k), "lim_real": limit(real), "lim_b0": limit(b0),
            "loss": loss, "alt": alt}


# =====================================================================================================================
# 5. The kernel's callers and the few things asked of an array

def pack(n, op, dims, ptrs, flags_cx, flags, alt, out_ptrs, const_a, const_b, lim, K_=K):
    """The 73 whole numbers and 111 doubles of FcP (T is filled in by the runner)."""
    ints = [0] * 73
    ints[0], ints[1], ints[2] = n, op, len(dims)
    for d, (size, strides) in enumerate(dims):
        ints[3 + d] = size
        for j in range(3):
            ints[15 + 12 * j + d] = strides[j]
    ints[51:54] = ptrs
    ints[54:57] = [int(f) for f in flags_cx]
    for j, (conj, neg) in enumerate(flags):
        ints[57 + 2 * j], ints[58 + 2 * j] = int(conj), int(neg)
    ints[63] = int(alt)
    ints[64:72] = out_ptrs
    reals = [const_a.real, const_a.imag, const_b.real, const_b.imag,
             lim["lim"], lim["lim_real"], lim["lim_b0"], lim["loss"]] + K_
    return ints, reals


class HostRunner:
    """The same kernel text on the processor, for a test without a card."""

    def __init__(self, path):
        import ctypes
        self.ct = ctypes
        self.entry = ctypes.CDLL(path).fc_run
        self.entry.argtypes = [ctypes.POINTER(ctypes.c_longlong), ctypes.POINTER(ctypes.c_double)]
        self.entry.restype = None
        self.cnt = np.zeros(6, np.int64)
        self.vm, self.am = np.zeros(1), np.zeros(1, np.int64)
        self.vb, self.ab = np.zeros(1), np.zeros(1, np.int64)

    def buffers(self):
        return [a.ctypes.data for a in (self.cnt, self.vm, self.am, self.vb, self.ab)]

    def launch(self, n, ints, reals):
        ints[72] = 1
        self.entry((self.ct.c_longlong * 73)(*ints), (self.ct.c_double * 111)(*reals))
        return 1

    def summary(self, T):
        return (self.cnt.tolist(), float(self.vm[0]), int(self.am[0]), float(self.vb[0]), int(self.ab[0]))

    def add_to(self, total, T):
        return self.cnt.copy() if total is None else total + self.cnt

    def read(self, total):
        return [int(v) for v in total]


class CardRunner:
    THREADS = 1 << 18

    def __init__(self, torch, entry):
        import ctypes
        self.ct, self.torch, self.entry = ctypes, torch, entry
        self.memory = None
        self.other_streams = 0

    def buffers(self):
        if self.memory is None:
            t, n = self.torch, self.THREADS
            self.memory = [t.zeros(6 * n, dtype=t.int64, device="cuda"), t.zeros(n, dtype=t.float64, device="cuda"),
                           t.zeros(n, dtype=t.int64, device="cuda"), t.zeros(n, dtype=t.float64, device="cuda"),
                           t.zeros(n, dtype=t.int64, device="cuda")]
        return [x.data_ptr() for x in self.memory]

    def launch(self, n, ints, reals):
        blocks = max(1, min((n + 255) // 256, self.THREADS // 256))
        ints[72] = blocks * 256
        stream = self.torch.cuda.current_stream()
        if stream.cuda_stream != self.torch.cuda.default_stream().cuda_stream:
            self.other_streams += 1
        status = self.entry(stream.cuda_stream, (self.ct.c_longlong * 73)(*ints), (self.ct.c_double * 111)(*reals),
                            blocks)
        if status != 0:
            raise RuntimeError("the check's kernel did not start (CUDA error %d)" % status)
        return blocks * 256

    def summary(self, T):
        t = self.torch
        cnt, vm, am, vb, ab = self.memory
        counts = cnt[:6 * T].view(6, T).sum(1).to(t.float64)        # counts and places are below 2^53: exact
        i, j = vm[:T].argmax(), vb[:T].argmax()
        got = t.cat([counts, t.stack([vm[i], am[i].to(t.float64), vb[j], ab[j].to(t.float64)])]).tolist()
        return ([int(v) for v in got[:6]], got[6], int(got[7]), got[8], int(got[9]))

    def add_to(self, total, T):
        counts = self.memory[0][:6 * T].view(6, T).sum(1)
        return counts if total is None else total + counts

    def read(self, total):
        return [int(v) for v in total.tolist()]


class TorchArrays:
    def __init__(self, torch):
        self.torch = torch

    def is_tensor(self, x):
        return self.torch.is_tensor(x)

    def on_card(self, x):
        return x.is_cuda

    def kind(self, x):
        return "d" if x.dtype == self.torch.float64 else "z" if x.dtype == self.torch.complex128 else None

    def is_complex(self, x):
        return x.is_complex()

    def is_whole(self, x):
        return not (x.is_floating_point() or x.is_complex())

    def shape(self, x):
        return tuple(x.shape)

    def stride(self, x):
        return tuple(x.stride())

    def ptr(self, x):
        return x.data_ptr()

    def flags(self, x):
        return bool(x.is_conj()), bool(x.is_neg())

    def to_double(self, x):
        return x.to(self.torch.complex128 if x.is_complex() else self.torch.float64)

    def item(self, x):
        return x.item()

    def clone(self, x):
        return x.clone()

    def gather(self, x, offsets):
        t = self.torch
        last = sum((s - 1) * st for s, st in zip(x.shape, x.stride()))
        flat = t.as_strided(x, (last + 1,), (1,))
        got = flat.index_select(0, t.tensor(offsets, dtype=t.int64, device=x.device))
        return got.resolve_conj().resolve_neg().cpu().tolist()

    def put(self, values, cplx):
        t = self.torch
        return t.tensor(values, dtype=t.complex128 if cplx else t.float64, device="cuda")

    def zeros(self, n):
        return self.torch.zeros(n, dtype=self.torch.float64, device="cuda")

    def codes(self, n):
        return self.torch.zeros(n, dtype=self.torch.int8, device="cuda")

    def refused(self, v, codes):
        t = self.torch
        at = (codes >= 3).nonzero().reshape(-1)
        order = t.isinf(v[at]).to(t.int8).argsort(stable=True)      # entries with a finite v first
        at = at[order][:MOST_FINITE + MOST_OTHER]
        return at.cpu().tolist(), v[at].cpu().tolist(), codes[at].cpu().tolist()

    def host_list(self, x):
        return x.cpu().tolist()

    def moved(self, x, whole=False):
        """A copy of x with its first entry moved by 2^-30, or by 2 (self-test only)."""
        y = x.detach().clone().resolve_conj().resolve_neg().contiguous()
        flat = self.torch.view_as_real(y).reshape(-1) if y.is_complex() else y.reshape(-1)
        flat[0] = flat[0] + 2 if whole else flat[0] * (1 + 2.0 ** -30) if float(flat[0]) != 0 else 2.0 ** -30
        return y


class NumpyArrays:
    """NumPy arrays stand for arrays on the card (test without a card)."""

    def is_tensor(self, x):
        return isinstance(x, np.ndarray)

    def on_card(self, x):
        return True

    def kind(self, x):
        return "d" if x.dtype == np.float64 else "z" if x.dtype == np.complex128 else None

    def is_complex(self, x):
        return np.iscomplexobj(x)

    def is_whole(self, x):
        return x.dtype.kind in "biu"

    def shape(self, x):
        return x.shape

    def stride(self, x):
        return tuple(s // x.itemsize for s in x.strides)

    def ptr(self, x):
        return x.ctypes.data

    def flags(self, x):
        return False, False

    def to_double(self, x):
        return x.astype(np.complex128 if np.iscomplexobj(x) else np.float64)

    def item(self, x):
        return x.item()

    def clone(self, x):
        return np.array(x)

    def gather(self, x, offsets):
        last = sum((s - 1) * st for s, st in zip(x.shape, self.stride(x)))
        flat = np.lib.stride_tricks.as_strided(x, (last + 1,), (x.itemsize,))
        return flat[offsets].tolist()

    def put(self, values, cplx):
        return np.array(values, dtype=np.complex128 if cplx else np.float64)

    def zeros(self, n):
        return np.zeros(n)

    def codes(self, n):
        return np.zeros(n, np.int8)

    def refused(self, v, codes):
        at = np.nonzero(codes >= 3)[0]
        at = at[np.argsort(np.isinf(v[at]), kind="stable")][:MOST_FINITE + MOST_OTHER]
        return at.tolist(), v[at].tolist(), codes[at].tolist()

    def host_list(self, x):
        return x.tolist()

    def moved(self, x, whole=False):
        y = np.array(x)
        flat = y.reshape(-1)
        flat[0] = flat[0] + 2 if whole else flat[0] * (1 + 2.0 ** -30) if flat[0] != 0 else 2.0 ** -30
        return y


def geometry(shape, parts):
    """parts: (shape, stride) or None for a constant.  Returns [(size, [strides of each part])], outer dim first."""
    strides = []
    for part in parts:
        if part is None:
            strides.append([0] * len(shape))
            continue
        s, st = list(part[0]), list(part[1])
        while len(s) > len(shape):
            if s[0] != 1:
                raise ValueError("an argument has more axes than the result")
            s, st = s[1:], st[1:]
        pad = len(shape) - len(s)
        row = [0] * pad
        for d in range(len(s)):
            if s[d] == shape[pad + d]:
                row.append(st[d])
            elif s[d] == 1:
                row.append(0)
            else:
                raise ValueError("an argument of shape %s does not spread to %s" % (part[0], tuple(shape)))
        strides.append(row)
    dims = []
    for d, size in enumerate(shape):
        if size == 1:
            continue
        here = [row[d] for row in strides]
        if dims and all(dims[-1][1][j] == here[j] * size for j in range(len(here))):
            dims[-1] = (dims[-1][0] * size, here)
        else:
            dims.append((size, here))
    if not dims:
        dims = [(1, [0] * len(parts))]
    if len(dims) > 12:
        raise ValueError("more than 12 axes")
    return dims


def offsets_of(dims, i, j):
    off = 0
    for size, strides in reversed(dims):
        i, q = divmod(i, size)
        off += q * strides[j]
    return off


# =====================================================================================================================
# 6. The recorder

ALIAS = {"true_divide": "div", "divide": "div", "multiply": "mul", "subtract": "sub", "absolute": "abs",
         "negative": "neg", "arctan2": "atan2", "arccos": "acos", "arcsin": "asin"}
COMPOSITE = {"matmul", "einsum", "_einsum", "tensordot", "linalg_matmul", "inner", "matrix_power",
             "linalg_matrix_power", "linear", "chain_matmul", "linalg_multi_dot", "linalg_vecdot"}
PLAIN = {"mm", "bmm", "mv", "dot"}                       # the products of cuBLAS or of the program's own kernel
CHECKED = {"abs", "angle", "sqrt", "exp", "cosh", "sin", "cos", "tan", "asin", "acos", "atan2", "log", "log1p",
           "log2", "hypot", "pow", "mul", "div", "reciprocal", "add", "sub", "rsub", "neg", "square"}
FUNCTION_NAMES = {"angle", "exp", "cosh", "sin", "cos", "tan", "asin", "acos", "atan2", "log", "log1p", "log2",
                  "hypot", "pow"}
# Exact, once rounded, or sums (assumed as before): no library function of NVIDIA's table.
EXACT = set("""
 sum mean cumsum prod nansum amax amin aminmax max min argmax argmin maximum minimum fmax fmin clamp clamp_min
 clamp_max floor ceil round trunc rint frexp sign sgn floor_divide remainder fmod nextafter nan_to_num
 eq ne lt le gt ge equal isfinite isinf isnan isposinf isneginf isin logical_and logical_or logical_not logical_xor
 bitwise_and bitwise_or bitwise_not bitwise_xor any all count_nonzero nonzero where masked_fill masked_select
 masked_scatter index index_put _index_put_impl gather index_select index_add index_copy index_fill scatter
 scatter_add scatter_reduce take take_along_dim put bincount sort argsort topk searchsorted bucketize
 unique_consecutive _unique _unique2 unique_dim flip roll cat stack split split_with_sizes chunk tensor_split
 concat concatenate repeat repeat_interleave tile expand expand_as reshape _reshape_alias view _unsafe_view view_as
 permute transpose t movedim moveaxis squeeze unsqueeze flatten unflatten select slice narrow unbind diagonal
 diag_embed as_strided contiguous clone detach lift_fresh alias _to_copy _copy_from copy _copy_from_and_resize to
 empty empty_like empty_strided new_empty new_empty_strided new_full new_ones new_zeros zeros zeros_like ones
 ones_like full full_like zero fill arange range linspace eye scalar_tensor constant_pad_nd pad _local_scalar_dense
 item is_nonzero resize resize_as set is_same_size _pin_memory pin_memory is_pinned view_as_real view_as_complex
 real imag conj _conj conj_physical _conj_physical resolve_conj resolve_neg _neg_view complex tril triu meshgrid
 broadcast_tensors rand randn randint rand_like randn_like randint_like random uniform normal manual_seed cummax
 cummin diff trace linalg_vector_norm norm outer kron addcmul addcdiv lerp std var diag
""".split())
# & | ^ ~ and their forms in place: exact on true/false and on whole numbers, and only there (examine reports others).
BITWISE = set("bitwise_and bitwise_or bitwise_xor bitwise_not __and__ __or__ __xor__ __iand__ __ior__ __ixor__".split())
EXACT |= BITWISE
# Of these, on complex entries, these would hide a product, a modulus or a root:
NOT_FOR_COMPLEX = {"prod", "cumprod", "addcmul", "addcdiv", "lerp", "outer", "kron", "norm", "linalg_vector_norm",
                   "std", "var", "sgn", "sign"}
FORWARDING = ("func(*args", "op(a, b)", "a @ b")          # lines of the monitor that only hand a call on


class Checker:
    def __init__(self, arrays, runner, package=None, free=True):
        self.b, self.run, self.package, self.free_on = arrays, runner, package, free
        self.book, self.free, self.problems, self.processor = {}, {}, {}, {}
        self.label, self.tamper, self.seconds, self.told, self.samples = None, False, 0.0, 0, {}
        self.quiet = False                           # no "AT ONCE" lines (self-test of the recorder)

    # -- where the call comes from
    def place(self):
        if self.label:
            return self.label, 0, "?"
        frame, forwarded = sys._getframe(1), False
        while frame is not None and self.package:
            name = frame.f_code.co_filename
            if name.startswith(self.package):
                rel = name[len(self.package):].replace(os.sep, "/")
                if rel == MONITOR:
                    # the monitor's own check ops keep its line; a call that it only hands on is the program's
                    forwarded = forwarded or any(mark in linecache.getline(name, frame.f_lineno) for mark in FORWARDING)
                    if forwarded:
                        frame = frame.f_back
                        continue
                return rel, frame.f_lineno, frame.f_code.co_name
            frame = frame.f_back
        return "?", 0, "?"

    def problem(self, text):
        self.problems[text] = self.problems.get(text, 0) + 1
        if self.problems[text] == 1 and len(self.problems) <= 20 and not self.quiet:
            say("  AT ONCE %s" % text)

    # -- the call
    def dispatch(self, mode, func, args, kwargs):
        kwargs = dict(kwargs or {})
        name = func.overloadpacket.__name__
        inplace = name.endswith("_") and not name.endswith("__")       # __and__ stays whole; _index_put_impl_ is cut
        bare = name[:-1] if inplace else name
        bare = ALIAS.get(bare, bare)
        if bare in COMPOSITE and not inplace:
            with mode:                                   # so that the operations inside are seen
                out = func.decompose(*args, **kwargs)
            if out is not NotImplemented:
                return out
            self.problem("an operation made of others could not be taken apart: %s" % name)
        before = args
        if (inplace or kwargs.get("out") is not None) and bare in CHECKED:
            try:
                before = [self.b.clone(x) if self.b.is_tensor(x) and self.b.on_card(x) else x for x in args]
            except Exception as e:
                before = None
                self.problem("no copy of the arguments of %s in place: %s" % (name, type(e).__name__))
        out = func(*args, **kwargs)                      # the program's operation, unchanged
        if before is not None:
            started = time.time()
            try:
                with np.errstate(all="ignore"):
                    self.examine(name, bare, before, kwargs, out)
            except Exception as e:                       # the call is not settled; the program goes on
                self.problem("not settled, error inside the check of %s at %s:%d: %s: %s"
                             % (name, *self.place()[:2], type(e).__name__, (str(e).splitlines() or [""])[0]))
            self.seconds += time.time() - started
        return out

    def is_complex_arg(self, x):
        return self.b.is_complex(x) if self.b.is_tensor(x) else isinstance(x, complex)

    def examine(self, name, bare, args, kwargs, out):
        if bare in PLAIN:
            return
        b = self.b
        if bare not in CHECKED:
            if bare not in EXACT:
                self.problem("unknown operation %s at %s:%d" % (name, *self.place()[:2]))
            elif bare in BITWISE and not all(b.is_whole(x) if b.is_tensor(x) else isinstance(x, int) for x in args):
                self.problem("%s of numbers that are not whole at %s:%d" % (name, *self.place()[:2]))
            elif bare in NOT_FOR_COMPLEX and any(b.is_tensor(x) and b.is_complex(x) for x in args):
                self.problem("%s of complex numbers at %s:%d" % (name, *self.place()[:2]))
            elif bare in ("norm", "linalg_vector_norm"):
                order = kwargs.get("ord", kwargs.get("p", args[1] if len(args) > 1 else 2))
                if order not in (None, 0, 1, 2, math.inf, -math.inf):          # these use pow inside
                    self.problem("%s of order %r at %s:%d" % (name, order, *self.place()[:2]))
            return
        if not b.is_tensor(out):
            self.problem("%s gave no array at %s:%d" % (name, *self.place()[:2]))
            return
        card = b.on_card(out) or any(b.is_tensor(x) and b.on_card(x) for x in args)
        if not card:
            if bare in FUNCTION_NAMES or (bare in ("abs", "sqrt") and self.is_complex_arg(args[0])):
                where = "%s:%d %s" % (*self.place()[:2], bare)
                self.processor[where] = self.processor.get(where, 0) + 1
            return
        double = b.kind(out) in ("d", "z")
        first = args[0]
        second = args[1] if len(args) > 1 else None
        cx = any(self.is_complex_arg(x) for x in (first, second) if x is not None) or b.is_complex(out)
        if bare == "abs":
            if self.is_complex_arg(first):
                self.function("modulus", first, None, out, double)
        elif bare == "angle":
            self.function("angle", first, None, out, double)
        elif bare == "sqrt":
            if cx:
                self.function("csqrt", first, None, out, double)
            elif double:
                self.plain("sqrt", first, None, out)
        elif bare in ("exp", "sin", "cos"):
            self.function("c" + bare if cx else bare, first, None, out, double)
        elif bare in ("cosh", "tan", "asin", "acos", "log", "log1p", "log2"):
            if cx:
                self.problem("%s of complex numbers at %s:%d: no test" % (name, *self.place()[:2]))
            else:
                self.function(bare, first, None, out, double)
        elif bare in ("atan2", "hypot"):
            self.function(bare, first, second, out, double)
        elif bare == "pow":
            self.power(first, second, out, double, cx)
        elif bare == "square":
            if cx:
                self.function("cmul", first, first, out, double)
            elif double:
                self.plain("square", first, None, out)
        elif bare == "mul":
            if b.is_complex(out):
                self.function("cmul", first, second, out, double)
            elif double:
                self.plain("mul", first, second, out)
        elif bare == "div":
            if kwargs.get("rounding_mode") is not None:
                return
            if b.is_complex(out):
                self.function("cdiv", first, second, out, double)
            elif double:
                constant = not (b.is_tensor(second) and (len(b.shape(second)) > 0 or b.on_card(second)))
                self.plain("divc" if constant else "div", first, second, out)
        elif bare == "reciprocal":
            if b.is_complex(out):
                self.function("crecip", first, None, out, double)
            elif double:
                self.plain("recip", first, None, out)
        elif bare in ("add", "sub", "rsub"):
            alpha = kwargs.get("alpha", args[2] if len(args) > 2 else 1)
            if double and alpha == 1:
                self.plain(bare, first, second, out)
        elif bare == "neg":
            if double:
                self.plain("neg", first, None, out)

    def power(self, x, p, out, double, cx):
        constant = not self.b.is_tensor(p) or (not self.b.on_card(p) and len(self.b.shape(p)) == 0)
        value = (self.b.item(p) if self.b.is_tensor(p) else p) if constant else None
        if cx:
            if constant and value == 2:
                self.function("cmul", x, x, out, double)
            elif constant and value == 0.5:
                self.function("csqrt", x, None, out, double)
            elif constant and value == -1:
                self.function("crecip", x, None, out, double)
            elif not (constant and value == 1):
                self.problem("a complex power other than 0.5, 1, 2, -1 at %s:%d: no test" % self.place()[:2])
            return
        if not double:
            return                                       # powers of whole numbers
        once = {2: "square", 3: "cube", 0.5: "sqrt", 1: "copy", -1: "recip"}
        if constant and value in once:                   # not the function pow: demand the bits of the plain form
            if self.plain(once[value], x, None, out, now=True) == 0:
                return
        self.function("pow", x, p, out, double)

    # -- arguments
    def operand(self, x):
        """(array or None, constant, is complex)"""
        b = self.b
        if b.is_tensor(x):
            if b.on_card(x):
                if b.kind(x) is None:
                    x = b.to_double(x)
                return x, 0j, b.is_complex(x)
            if len(b.shape(x)) == 0:
                v = b.item(x)
                return None, complex(v), b.is_complex(x)
            raise TypeError("an array of the processor in an operation of the card")
        if isinstance(x, complex):
            return None, x, True
        if isinstance(x, (bool, int, float, np.integer, np.floating)):
            return None, complex(float(x)), False
        if x is None:
            return None, 0j, False
        raise TypeError("an argument of type %s" % type(x).__name__)

    def layout(self, out, a, c):
        b = self.b
        shape = b.shape(out)
        n = 1
        for s in shape:
            n *= s
        parts = [(b.shape(t), b.stride(t)) if t is not None else None for t in (out, a[0], c[0])]
        dims = geometry(shape, parts)
        ptrs = [b.ptr(t) if t is not None else 0 for t in (out, a[0], c[0])]
        cxs = [b.is_complex(out), a[2], c[2]]
        flags = [b.flags(t) if t is not None else (False, False) for t in (out, a[0], c[0])]
        return n, dims, ptrs, cxs, flags

    def launch(self, op, lay, a, c, lim, vout=0, cout=0, guess=0):
        n, dims, ptrs, cxs, flags = lay
        out_ptrs = self.run.buffers() + [vout, cout, guess]
        ints, reals = pack(n, CODE[op], dims, ptrs, cxs, flags, lim.get("alt", False), out_ptrs, a[1], c[1], lim)
        return self.run.launch(n, ints, reals)

    # -- the free book: the plain operations bit for bit (reported apart, never part of the verdict)
    def plain(self, op, x, y, out, now=False):
        if not self.free_on and not now:
            return 0
        a, c = self.operand(x), self.operand(y)
        lay = self.layout(out, a, c)
        if lay[0] == 0:
            return 0
        lim = {"lim": 0.0, "lim_real": 0.0, "lim_b0": 0.0, "loss": 0.0}
        T = self.launch(op, lay, a, c, lim)
        rel, line, _ = self.place()
        e = self.free.setdefault((rel, line, op), [0, 0, None])
        e[0] += 1
        e[1] += lay[0]
        e[2] = self.run.add_to(e[2], T)
        return self.run.summary(T)[0][3] if now else 0

    # -- one call of a function or of a complex operation
    def function(self, kind, x, y, out, double):
        rel, line, fname = self.place()
        if not double:
            self.problem("%s at %s:%d: the result is not in doubles" % (kind, rel, line))
            return
        a, c = self.operand(x), self.operand(y)
        lim = settings(rel, line, kind)
        if self.label:                               # a self-test, no line of the program
            lim["status"] = "S"
        lay = self.layout(out, a, c)
        n = lay[0]
        if n == 0:
            return
        seen = out
        if self.tamper:                                  # self-test: test a moved copy, never the program's array
            seen = self.b.moved(out, kind == "log2")
            lay = self.layout(seen, a, c)
        key = "%s|%d|%s|%s" % (rel, line, fname, kind)
        e = self.book.get(key)
        if e is None:
            e = self.book[key] = dict(file=rel, line=line, func=fname, kind=kind, status=lim["status"],
                                      need=lim["need"], calls=0, entries=0, n=[0] * 6, vmax=-1.0, at=None, at_v=None,
                                      vbad=-1.0, bad=None, planted=0, refused=0, alt=bool(lim["alt"]), list=[])
            if lim["status"] == "U":
                self.problem("the line %s:%d (%s) is not in the table" % (rel, line, kind))
        e["calls"] += 1
        e["entries"] += n
        T = self.launch(kind, lay, a, c, lim)
        counts, vmax, argmax, vbad, argbad = self.run.summary(T)
        e["n"] = [p + q for p, q in zip(e["n"], counts)]
        if counts[3] + counts[4] and e["bad"] is None:
            values = self.values(lay, a, c, seen, [argbad])
            e["vbad"], e["bad"] = vbad, show(values[0])
            if self.told < 10 and e["status"] in "BUS" and not self.quiet:
                self.told += 1
                say("  AT ONCE %s:%d %s: %d fail, %d not settled; e.g. v = %.3g u at %s"
                    % (rel, line, kind, counts[3], counts[4], vbad / U, e["bad"]))
        if counts[3] + counts[4] and e["status"] in "BUS" and not self.tamper:
            e["list"] = shorten(e["list"] + self.refused_entries(kind, lay, a, c, lim, seen))
        top = None
        if argmax >= 0 and vmax > e["vmax"]:
            top = self.values(lay, a, c, seen, [argmax])[0]
            e["vmax"], e["at"], e["at_v"] = vmax, show(top), top
        if self.tamper:
            return
        if not e["planted"] and argmax >= 0 and e["status"] in "BUS":
            self.plant(e, kind, lim, lay, a, c, out, argmax)
        samples = self.samples.setdefault(key, [])
        if len(samples) < 200 and e["status"] in "BUS":
            how_many = min(20, n, 200 - len(samples))
            picks = [k * n // how_many for k in range(how_many)]
            values = self.values(lay, a, c, out, picks)
            v, codes = self.again(kind, lim, a, c, values)
            samples += [(value, w) for value, w, code in zip(values, v, codes) if code in (0, 2)]

    def refused_entries(self, kind, lay, a, c, lim, seen):
        """[[finite, text]] for the refused entries of one call: the kernel once more, now with v and code of each entry."""
        b, n = self.b, lay[0]
        v_out, c_out = b.zeros(n), b.codes(n)
        T = self.launch(kind, lay, a, c, lim, b.ptr(v_out), b.ptr(c_out))
        self.run.summary(T)
        places, v, codes = b.refused(v_out, c_out)
        got = []
        with Second() as second:
            for (x, y, z), w, code in zip(self.values(lay, a, c, seen, places), v, codes):
                got.append([bool(cmath.isfinite(z)), "%s v = %.4g u at %s; reference %s"
                            % ("FAIL" if code == 3 else "NOT SETTLED", w / U, show((x, y, z)), true_value(second, kind, x))])
        return got

    def values(self, lay, a, c, out, picks):
        """[(argument a, argument b, the card's value)] at the flat places picks."""
        n, dims = lay[0], lay[1]
        columns = []
        for j, (t, const, cx) in ((1, a), (2, c), (0, (out, 0j, self.b.is_complex(out)))):
            if t is None:
                columns.append([const if cx else const.real] * len(picks))
            else:
                columns.append(self.b.gather(t, [offsets_of(dims, i, j) for i in picks]))
        return list(zip(*columns))

    def again(self, kind, lim, a, c, values, guesses=None):
        """v and code of the kernel at given numbers (the flags of complex or real stay as in the call)."""
        b = self.b
        out_cx = any(isinstance(v[2], complex) for v in values)
        new = []
        for j, part in ((0, a), (1, c)):
            if part[0] is None:
                new.append(part)
            else:
                new.append((b.put([v[j] for v in values], part[2]), 0j, part[2]))
        out = b.put([v[2] for v in values], out_cx)
        v_out, c_out = b.zeros(len(values)), b.codes(len(values))
        guess = b.put(guesses, False) if guesses else None
        T = self.launch(kind, self.layout(out, new[0], new[1]), new[0], new[1], lim, b.ptr(v_out), b.ptr(c_out),
                        0 if guess is None else b.ptr(guess))
        self.run.summary(T)
        return b.host_list(v_out), b.host_list(c_out)

    def plant(self, e, kind, lim, lay, a, c, out, argmax):
        """Move one value in a copy by twice the need (at least 16u): the kernel must refuse it."""
        x, y, z = self.values(lay, a, c, out, [argmax])[0]
        if kind == "log2":
            wrong = z + 2.0
        else:
            if not cmath.isfinite(z) or abs(z) < 2.0 ** -500:
                return
            rel = max(2 * (lim["lim_real"] if kind == "cmul" and not (a[2] and c[2]) else
                           lim["lim_b0"] if kind in ("csin", "ccos") and complex(x).imag == 0 else
                           lim["lim"]) / SLACK, 16 * U)
            if not isinstance(z, complex):
                wrong = z * (1 + rel)
            else:
                try:
                    if kind == "cmul":
                        size = abs(x) * abs(y)
                    elif kind in ("csin", "ccos"):
                        size = math.cosh(complex(x).imag)
                        if lim["alt"]:
                            size, rel = 1.0, max(2 * U * (9 * size + 20 * abs(z)), 16 * U * size)
                    elif kind == "cexp":
                        size = math.exp(complex(x).real)
                    else:
                        size = abs(z)
                except OverflowError:
                    return
                if not 2.0 ** -500 <= size <= 2.0 ** 500:
                    return
                wrong = z + rel * size
        _, codes = self.again(kind, lim, a, c, [(x, y, wrong)])
        e["planted"] = 1
        e["refused"] = int(codes[0] not in (0, 2))


MOST_FINITE, MOST_OTHER = 2000, 200


def shorten(entries):
    """Finite ones first; at most 2000 finite and 200 others are kept (the counts stay complete)."""
    return [e for e in entries if e[0]][:MOST_FINITE] + [e for e in entries if not e[0]][:MOST_OTHER]


def true_value(second, kind, x):
    if kind not in ("csin", "ccos") or not cmath.isfinite(x):
        return "not printed for this function"
    d = second.f("sin" if kind == "csin" else "cos", second.cplx(x))
    parts = [p.str(20, radius=False) if second.flint else second.mp.nstr(p, 20) for p in (d.real, d.imag)]
    return "(%s, %s)" % tuple(parts)


def show(values):
    x, y, z = values
    return "a=%r%s value=%r" % (x, "" if y in (0j, 0.0) else " b=%r" % y, z)


def function_recorder(checker):
    """The PyTorch mode around one Checker."""
    from torch.utils._python_dispatch import TorchDispatchMode

    class Recorder(TorchDispatchMode):
        def __torch_dispatch__(self, func, types, args=(), kwargs=None):
            return checker.dispatch(self, func, args, kwargs)

    return Recorder()


# =====================================================================================================================
# 7. The second reference: Arb (mpmath only where python-flint is missing, for a test)

class Second:
    def __init__(self):
        try:
            import flint
            self.flint, self.name = flint, "python-flint (Arb, 1300 bits)"
        except ImportError:
            import mpmath
            self.flint, self.mp, self.name = None, mpmath, "mpmath (1300 bits)"

    def __enter__(self):
        if self.flint:
            self.saved, self.flint.ctx.prec = self.flint.ctx.prec, 1300
        else:
            self.saved, self.mp.mp.prec = self.mp.mp.prec, 1300
        return self

    def __exit__(self, *exc):
        if self.flint:
            self.flint.ctx.prec = self.saved
        else:
            self.mp.mp.prec = self.saved

    def real(self, x):
        return self.flint.arb(x) if self.flint else self.mp.mpf(x)

    def cplx(self, z):
        z = complex(z)
        return self.flint.acb(self.flint.arb(z.real), self.flint.arb(z.imag)) if self.flint else self.mp.mpc(z)

    def f(self, name, x):
        if self.flint:
            return getattr(x, name)()
        return getattr(self.mp, name)(x)

    def number(self, x):
        return float(x.mid()) if self.flint else float(x)

    def angle(self, X, Y, x_sign, y_sign):
        pi = self.flint.arb.pi() if self.flint else +self.mp.pi
        if X == 0:
            return pi / 2 * y_sign if Y != 0 else (0 * pi if x_sign > 0 else pi * y_sign)
        base = self.f("atan", self.real(Y) / self.real(X))
        return base if X > 0 else base + pi * y_sign

    def error(self, kind, x, y, z):
        """The true error that v stands for, or None where this is not defined."""
        sign = lambda t: math.copysign(1.0, t)
        if kind in ("exp", "cosh", "sin", "cos", "tan", "asin", "acos"):
            true = self.f(kind, self.real(x))
        elif kind == "log":
            true = self.f("log", self.real(x))
        elif kind == "log1p":
            true = self.f("log", 1 + self.real(x))
        elif kind == "atan2":                              # x = Y, y = X
            true = self.angle(y, x, sign(y), sign(x))
        elif kind == "angle":
            x = complex(x)
            true = self.angle(x.real, x.imag, sign(x.real), sign(x.imag))
        elif kind in ("hypot", "modulus"):
            p, q = (x, y) if kind == "hypot" else (complex(x).real, complex(x).imag)
            true = self.f("sqrt", self.real(p) ** 2 + self.real(q) ** 2)
        elif kind == "pow":
            if x == 0 or y == 0:
                return None
            true = self.f("exp", self.real(y) * self.f("log", self.real(abs(x))))
            if x < 0 and math.fmod(y, 2) != 0:
                true = -true
        elif kind == "cmul":
            d = self.cplx(x) * self.cplx(y)
            w = self.f("sqrt", abs(self.cplx(x)) ** 2 * abs(self.cplx(y)) ** 2)
            return None if complex(x) == 0 or complex(y) == 0 else self.number(abs(self.cplx(z) - d) / w)
        elif kind in ("cdiv", "crecip"):
            top, bottom = (x, y) if kind == "cdiv" else (1.0, x)
            if complex(top) == 0 or complex(bottom) == 0:
                return None
            d = self.cplx(top) / self.cplx(bottom)
            return self.number(abs(self.cplx(z) - d) / abs(d))
        elif kind == "csqrt":
            if complex(x) == 0:
                return None
            d = self.f("sqrt", self.cplx(x))
            if complex(x).imag == 0 and complex(x).real < 0 and math.copysign(1, complex(x).imag) < 0:
                d = -d
            return self.number(abs(self.cplx(z) - d) / abs(d))
        elif kind in ("csin", "ccos"):
            d = self.f("sin" if kind == "csin" else "cos", self.cplx(x))
            return self.number(abs(self.cplx(z) - d) / self.f("cosh", self.real(complex(x).imag)))
        elif kind == "cexp":
            d = self.f("exp", self.cplx(x))
            return self.number(abs(self.cplx(z) - d) / self.f("exp", self.real(complex(x).real)))
        else:
            return None
        if not math.isfinite(z):
            return None
        bottom = self.real(z) if kind in ("log", "log1p", "atan2", "angle", "asin", "acos") else true
        if self.number(bottom) == 0 and self.number(abs(bottom)) == 0:
            return None
        return self.number(abs(self.real(z) - true) / abs(bottom))


def second_reference(checker):
    """Arb at the entry with the largest v and the sampled entries of each place: it must agree with v to u/1000."""
    checked, worst, bad = 0, 0.0, []
    second = Second()
    with second:
        for key, e in checker.book.items():
            todo = list(checker.samples.get(key, []))
            if e["at_v"] is not None and e["status"] in "BUS":
                todo.append((e["at_v"], e["vmax"]))
            for (x, y, z), v in todo:
                if not (0 <= v <= NEAR) or not cmath.isfinite(z):
                    continue
                if not (cmath.isfinite(x) and cmath.isfinite(y)):
                    continue
                t = second.error(e["kind"], x, y, z)
                if t is None:
                    continue
                checked += 1
                gap = abs(v - t)
                worst = max(worst, gap / U)
                if not gap <= U / 1000 + v * 2.0 ** -30:
                    bad.append("%s:%d %s: v = %.6g u, %s gives %.6g u at %s"
                               % (e["file"], e["line"], e["kind"], v / U, second.name, t / U, show((x, y, z))))
    return {"engine": second.name, "checked": checked, "worst_u": worst, "bad": bad[:20]}


# =====================================================================================================================
# 8. Books of units: merge, print, judge

def merge_books(into, more):
    for key, e in more.items():
        f = into.get(key)
        if f is None:
            into[key] = dict(e)
            continue
        for name in ("calls", "entries", "planted", "refused"):
            f[name] += e[name]
        f["n"] = [p + q for p, q in zip(f["n"], e["n"])]
        if e["vmax"] > f["vmax"]:
            f["vmax"], f["at"] = e["vmax"], e["at"]
        if f["bad"] is None:
            f["vbad"], f["bad"] = e["vbad"], e["bad"]
        f["list"] = shorten(f.get("list", []) + e.get("list", []))


def report(book, head):
    say("== %s: by line of the program and function" % head)
    for key in sorted(book, key=lambda k: (book[k]["file"], book[k]["line"], book[k]["kind"])):
        e = book[key]
        n = e["n"]
        say("  %s:%d %s (%s) [%s]  calls %d, arguments %d, largest error %s u, need %s"
            % (e["file"], e["line"], e["kind"], e["func"], e["status"], e["calls"], e["entries"],
               "%.4g" % (e["vmax"] / U) if e["vmax"] >= 0 else "none passed with a number,", e["need"]))
        if e["at"]:
            say("      largest at %s" % e["at"])
        say("      passed %d, not finite and accepted %d, by the loss of the page %d, failed %d (below 2^-1022: %d), "
            "not settled %d; planted %d, refused %d"
            % (n[0], n[1], n[2], n[3], 0 if e.get("alt") else n[5], n[4], e["planted"], e["refused"]))
        if e.get("alt"):
            say("      DISCS WITHOUT A CLAIM: %d values not finite with an imaginary part above 700 in size, accepted "
                "without a comparison (counted in 'not finite and accepted')" % n[5])
        listed = e.get("list", [])
        for _, text in listed:
            say("      REFUSED %s" % text)
        if len(listed) < n[3] + n[4] and e["status"] in "BUS":
            say("      REFUSED: %d of %d entries are listed" % (len(listed), n[3] + n[4]))
        if e["bad"]:
            say("      %s v = %s u at %s" % ("FAILS or NOT SETTLED:" if e["status"] in "BUS" else "(printed only)",
                                            "%.4g" % (e["vbad"] / U), e["bad"]))


def problems_of(book):
    """Why the counts are no pass (places marked G or T are printed only)."""
    found = []
    for key in sorted(book):
        e, n = book[key], book[key]["n"]
        where = "%s:%d %s" % (e["file"], e["line"], e["kind"])
        if e["status"] not in "BUS":
            continue
        if n[3]:
            found.append("%s: %d entries fail" % (where, n[3]))
        if n[4]:
            found.append("%s: %d entries not settled" % (where, n[4]))
        if n[0] + n[1] + n[2] != e["entries"]:
            found.append("%s: passed + accepted = %d, seen %d" % (where, n[0] + n[1] + n[2], e["entries"]))
        if e["refused"] != e["planted"]:
            found.append("%s: a planted wrong value was not refused (%d of %d)" % (where, e["refused"], e["planted"]))
    return found


def report_free(free):
    total = [0, 0, 0]
    say("== the plain operations bit for bit (apart: no part of the verdict)")
    for where in sorted(free):
        calls, entries, unequal = free[where]
        total[0] += calls
        total[1] += entries
        total[2] += unequal
        if unequal:
            say("  %s: %d calls, %d entries, UNEQUAL %d" % (where, calls, entries, unequal))
    say("  %d places, %d calls, %d entries, unequal %d" % (len(free), total[0], total[1], total[2]))


# =====================================================================================================================
# 9. Self-test: the kernel against the formulas, refusals, the card's functions, the recorder

def spread(rng, lo, hi, n, signs=True):
    s = rng.choice((1.0, -1.0), n) if signs else np.ones(n)
    return s * rng.uniform(1, 2, n) * 2.0 ** rng.uniform(lo, hi - 1, n)


def near(v, steps):
    for _ in range(abs(steps)):
        v = math.nextafter(v, math.copysign(math.inf, steps))
    return v


def cases(kind, rng, n):
    """Arguments (a, b or None) of one function, as design_test.py spreads them."""
    third = lambda *parts: np.concatenate(parts)
    plane = lambda lo, hi, m: spread(rng, lo, hi, m) + 1j * spread(rng, lo, hi, m)
    ends = np.array([near(1.0, -s) for s in range(1, 30)] + [-near(1.0, -s) for s in range(1, 30)] + [-1.0, 0.5, -0.5])
    special = np.array([near(m * math.pi / 2, s) for m in range(1, 200) for s in (-1, 0, 1)])
    m = max(1, n // 2)
    if kind == "exp":
        return third(rng.uniform(-700, 709, m), spread(rng, -60, 2, m)), None
    if kind == "log":
        return third(spread(rng, -1000, 1000, m, False), 1 + spread(rng, -52, -1, m)), None
    if kind == "log1p":
        return third(spread(rng, -900, 0, m, False), spread(rng, -70, -1, m), spread(rng, 0, 900, m, False)), None
    if kind == "cosh":
        return spread(rng, -30, 9, n), None
    if kind in ("sin", "cos"):
        return third(special[:200], spread(rng, -900, 20, m), spread(rng, -3, 5, m)), None
    if kind == "tan":
        return third(special[:200], spread(rng, -300, 4, n)), None
    if kind in ("asin", "acos"):
        return third(ends, rng.uniform(-1, 1, m), spread(rng, -300, 0, m)), None
    if kind in ("atan2", "hypot"):
        return (third(spread(rng, -200, 200, m), spread(rng, -3, 3, m)),
                third(spread(rng, -200, 200, m), spread(rng, -3, 3, m)))
    if kind in ("angle", "modulus"):
        return third(plane(-200, 200, m), plane(-3, 3, m)), None
    if kind == "pow":
        x = spread(rng, -9, 9, n, False)
        p = rng.choice((1 / 3, 0.25, 0.5, -0.5, 2.0, -3.0, 7.0, -19.0, 48.0, 100.0, 1.7320508075688772), n)
        keep = np.abs(p * np.log(x)) < 700
        return x[keep], p[keep]
    if kind in ("cmul", "cdiv"):
        return third(plane(-200, 200, m), plane(-3, 3, m)), third(plane(-3, 3, m), plane(-3, 3, m))
    if kind == "crecip":
        return third(plane(-200, 200, m), plane(-3, 3, m)), None
    if kind == "csqrt":
        z = third(plane(-200, 200, m), plane(-3, 3, m))
        return np.abs(z.real) + 1j * z.imag, None
    if kind in ("csin", "ccos"):
        return third(spread(rng, -20, 4, m) + 1j * spread(rng, -60, 9, m), plane(-3, 3, m)), None
    if kind == "cexp":
        return third(spread(rng, -60, 9, m) + 1j * spread(rng, -20, 4, m), 1j * spread(rng, -60, 13, m)), None
    raise ValueError(kind)


def library_value(kind, a, b):
    """A value from the processor's library (NumPy), near the right one."""
    f = {"exp": np.exp, "cosh": np.cosh, "sin": np.sin, "cos": np.cos, "tan": np.tan, "asin": np.arcsin,
         "acos": np.arccos, "log": np.log, "log1p": np.log1p, "angle": np.angle, "modulus": np.abs, "csin": np.sin,
         "ccos": np.cos, "cexp": np.exp, "csqrt": np.sqrt}
    if kind in f:
        return f[kind](a)
    if kind == "crecip":
        return 1 / a
    return {"atan2": np.arctan2, "hypot": np.hypot, "pow": np.power, "cmul": np.multiply, "cdiv": np.divide}[kind](a, b)


def room_of(kind, a, b, y):
    """The size against which v measures the error of y."""
    if kind == "cmul":
        return np.abs(a) * np.abs(b)
    if kind in ("csin", "ccos"):
        return np.cosh(a.imag)
    if kind == "cexp":
        return np.exp(a.real)
    return np.abs(y)


SELFTEST_KINDS = [k for k in OPS if k != "log2"]


def selftest_kernel(checker, rng, n=1000, kinds=SELFTEST_KINDS):
    """Same bits of v as the formulas in Python; right values pass; moved values are refused."""
    wrong = []
    for kind in kinds:
        a, b = cases(kind, rng, n)
        with np.errstate(all="ignore"):
            y = np.asarray(library_value(kind, a, b))
        acx, bcx = np.iscomplexobj(a), b is not None and np.iscomplexobj(b)
        steps = rng.integers(-6, 7, y.shape)
        if np.iscomplexobj(y):
            moved = y + steps * U * room_of(kind, a, b, y)
        else:
            moved = y + steps * np.spacing(y)
        pa = (checker.b.put(a.tolist(), acx), 0j, acx)
        pb = (None, 0j, False) if b is None else (checker.b.put(b.tolist(), bcx), 0j, bcx)
        lim = dict(lim=limit(8), lim_real=limit(8), lim_b0=limit(8), loss=0.0, alt=False)
        blist = [0.0] * len(a) if b is None else b.tolist()
        guesses = None
        if kind == "pow":
            guesses = [math.log(x) for x in a.tolist()]

        def run(values):
            return checker.again(kind, lim, pa, pb, list(zip(a.tolist(), blist, values.tolist())), guesses)

        v, _ = run(moved)
        other, strange = 0, None
        for i, (x, z, w, got) in enumerate(zip(a.tolist(), blist, moved.tolist(), v)):
            try:
                want = twin(kind, x, z, w, None if guesses is None else guesses[i])
            except (ValueError, ZeroDivisionError, OverflowError, TypeError):
                continue
            if not (want == got or (want != want and got != got)):
                other += 1
                strange = (x, z, w, want, got)
        if other:
            wrong.append("%s: v differs from the formulas at %d of %d, e.g. %r" % (kind, other, len(v), strange))
        usable = np.isfinite(y) & (np.abs(y) > 1e-290)
        _, codes = run(y)
        refused_right = [i for i, c in enumerate(codes) if c != 0 and usable[i]]
        if refused_right:
            i = refused_right[0]
            wrong.append("%s: %d right values refused at 8u, e.g. a=%r b=%r value=%r" % (kind, len(refused_right),
                                                                                         a[i], blist[i], y[i]))
        for name, rel in (("2^-45", NEAR), ("16u", 16 * U)):
            far = y + rel * room_of(kind, a, b, y) if np.iscomplexobj(y) else y * (1 + rel)
            _, codes = run(far)
            kept = sum(1 for i, c in enumerate(codes) if c in (0, 2) and usable[i])
            if kept:
                wrong.append("%s: %d values moved by %s were not refused" % (kind, kept, name))
        say("  %-8s %5d values, %d moved values with other bits than the formulas" % (kind, len(v), other))
    return wrong + selftest_infinite(checker)


def selftest_infinite(checker):
    """The two rules of the second version, with planted values: what must pass, what must be refused."""
    wrong, inf, done = [], math.inf, 0
    put = lambda values, cx: (checker.b.put(values, cx), 0j, cx)
    lim = dict(lim=limit(16), lim_real=limit(16), lim_b0=limit(16), loss=0.0)
    second = Second()
    for kind, name in (("ccos", "cos"), ("csin", "sin")):
        tests = []                                               # argument, value, wanted code at 211, at another line
        with second:
            for x in (0.7 + 709.5j, -2.3 - 710.2j, 1000.25 + 709.9j, 0.7 + 650j):
                d = second.f(name, second.cplx(x))
                y = complex(second.number(d.real), second.number(d.imag))
                tests += [(x, y, 0, 0), (x, complex(y.real * (1 + 2.0 ** -40), y.imag), 3, 3),
                          (x, complex(y.real, -y.imag), 3, 3), (x, 0j, 3, 3)]
                hidden = 1 if abs(x.imag) > 700 else 3
                tests += [(x, complex(inf, y.imag), hidden, 3), (x, complex(math.nan, y.imag), hidden, 3),
                          (x, complex(-inf, inf), hidden, 3)]
        tests += [(0.7 + 800j, complex(inf, -inf), 1, 4), (0.7 + 800j, 1 + 1j, 4, 4)]
        for alt in (True, False):
            _, codes = checker.again(kind, dict(lim, alt=alt), put([t[0] for t in tests], True), (None, 0j, False),
                                     [(t[0], 0.0, t[1]) for t in tests])
            for t, code in zip(tests, codes):
                done += 1
                if code != t[2 if alt else 3]:
                    wrong.append("%s, line 211 %s: a=%r value=%r gives code %d, wanted %d"
                                 % (kind, alt, t[0], t[1], code, t[2 if alt else 3]))
    tests = [(2.0 ** -51, -51.00000000000001, 0), (2.0 ** -51, -51.0, 0), (3.0, 1.584962500721156, 0),
             (2.0 ** -51, -51.00001, 3), (2.0 ** -51, -49.0, 3), (2.0 ** -51, -53.0, 3)]
    _, codes = checker.again("log2", dict(lim, alt=False), put([t[0] for t in tests], False), (None, 0j, False),
                             [(t[0], 0.0, t[1]) for t in tests])
    for t, code in zip(tests, codes):
        done += 1
        if code != t[2]:
            wrong.append("log2: a=%r value=%r gives code %d, wanted %d" % (t[0], t[1], code, t[2]))
    say("  values not finite, wrong finite values near an imaginary part of 710, and log2: %d planted cases" % done)
    return wrong


def card_functions(torch, checker, rng, n=1 << 22):
    """The functions of the card at random and edge arguments, against the errors of NVIDIA's table and row L1."""
    put = lambda x: torch.as_tensor(np.ascontiguousarray(x), device="cuda")
    one = {"exp": torch.exp, "cosh": torch.cosh, "sin": torch.sin, "cos": torch.cos, "tan": torch.tan,
           "asin": torch.asin, "acos": torch.acos, "log": torch.log, "log1p": torch.log1p, "log2": torch.log2,
           "angle": torch.angle, "modulus": torch.abs, "csin": torch.sin, "ccos": torch.cos, "cexp": torch.exp,
           "csqrt": torch.sqrt, "crecip": torch.reciprocal}
    two = {"atan2": torch.atan2, "hypot": torch.hypot, "pow": torch.pow, "cmul": torch.mul, "cdiv": torch.div}
    big, tiny, inf, nan = 1.7976931348623157e308, 5e-324, math.inf, math.nan
    edges = {
        "exp": [0.0, -0.0, 1.0, 709.78, 710.0, -708.0, inf, -inf, nan, tiny, -tiny],
        "cosh": [0.0, 1.0, -1.0, 710.0, 711.0, inf, -inf, nan],
        "sin": [0.0, -0.0, math.pi, math.pi / 2, 1048576.0, -1048576.0, tiny, inf, nan],
        "cos": [0.0, math.pi, math.pi / 2, 1048576.0, tiny, inf, nan],
        "tan": [0.0, math.pi / 4, math.pi / 2, math.pi, inf, nan],
        "asin": [0.0, 1.0, -1.0, near(1.0, -1), 0.5, 2.0, nan],
        "acos": [1.0, -1.0, near(1.0, -1), near(-1.0, 1), 0.0, 2.0, nan],
        "log": [1.0, near(1.0, 1), near(1.0, -1), tiny, 2.0 ** -1022, big, 0.0, inf, -1.0, nan],
        "log1p": [0.0, -1.0, tiny, -tiny, 1e-300, -near(1.0, -1), big, inf, -2.0, nan],
        "log2": [1.0, 2.0, near(2.0, -1), tiny, big, 0.0, inf],
        "angle": [complex(1, 0), complex(-1, 0), complex(-1, -0.0), complex(0, 1), complex(0, -1), complex(1e-200, -1e200)],
        "modulus": [0j, complex(3e300, 4e300), complex(tiny, tiny), complex(tiny, 0), complex(big, 0), complex(inf, 1),
                    complex(1, 1e-300)],
        "csin": [complex(0, 0), complex(1, 0), complex(0, 50), complex(math.pi, 1e-300), complex(1, -700)],
        "ccos": [complex(0, 0), complex(1, 0), complex(0, 50), complex(math.pi / 2, 1e-300), complex(1, -700)],
        "cexp": [0j, complex(0, math.pi), complex(1, 1), complex(-700, 3), complex(700, -3)],
        "csqrt": [0j, complex(4, 0), complex(-4, 0), complex(-4, -0.0), complex(1e-100, 1e100), complex(1, -1e-300)],
        "crecip": [complex(1, 0), complex(0, 2), complex(1e150, 1e150), complex(1e-150, 1)],
    }
    pairs = {
        "atan2": [(0.0, 1.0), (0.0, -1.0), (-0.0, -1.0), (1.0, 0.0), (-1.0, 0.0), (1e300, 1e300), (-3.0, -4.0), (0.0, 0.0)],
        "hypot": [(0.0, 0.0), (3e300, 4e300), (tiny, 0.0), (1.0, 1e-300), (inf, nan), (big, 0.0)],
        "pow": [(0.0, 2.0), (2.0, 1023.0), (-8.0, 3.0), (-8.0, 4.0), (1.0, nan), (7.0, 0.0), (2.0, 2000.0),
                (near(1.0, 1), 1e15), (0.5, 0.5)],
        "cmul": [(complex(1, 1), complex(1, -1)), (complex(1e154, 0), complex(1e154, 0)), (0j, complex(3, 4)),
                 (complex(near(1.0, 1), 1), complex(1, near(1.0, 1)))],
        "cdiv": [(complex(1, 1), complex(1, -1)), (0j, complex(3, 4)), (complex(1e150, 1e150), complex(1e150, 1e150)),
                 (complex(1, 0), complex(3, 0))],
    }
    for kind in OPS:
        checker.label = "card:" + kind
        if kind == "log2":
            a, b = spread(rng, -1000, 1000, n, False), None
        else:
            a, b = cases(kind, rng, n)
        if kind in two:
            two[kind](put(a), put(b))
        else:
            one[kind](put(a))
        if kind in two:
            first = np.array([p[0] for p in pairs[kind]])
            second = np.array([p[1] for p in pairs[kind]])
            two[kind](put(first), put(second))
        else:
            one[kind](put(np.array(edges[kind])))
    checker.label = None


def selftest_recorder(torch, checker_of, monitor=None):
    """Is each operation seen, in place too, with out=, with a conjugate mark, inside einsum; is a moved value refused?
    monitor: the program's range_monitor_torch, or None without the program."""
    make = checker_of

    def checker_of():
        checker = make()
        checker.quiet = True          # these calls are meant to be refused or flagged: a failure prints "FAILED"
        return checker

    g = torch.Generator(device="cuda").manual_seed(2)
    r = torch.rand(64, dtype=torch.float64, device="cuda", generator=g) * 0.9 + 0.05
    s = torch.rand(64, dtype=torch.float64, device="cuda", generator=g) * 0.9 + 0.05
    z, w = torch.complex(r, s), torch.complex(s + 1, -r)
    n = torch.arange(64, dtype=torch.float64, device="cuda") % 5
    out = torch.zeros_like(r)
    calls = [("abs", "modulus", lambda: z.abs()), ("angle", "angle", lambda: torch.angle(z)),
             ("exp", "exp", lambda: torch.exp(r)), ("cosh", "cosh", lambda: torch.cosh(r)),
             ("sin", "sin", lambda: r.sin()), ("cos", "cos", lambda: torch.cos(r)), ("tan", "tan", lambda: r.tan()),
             ("asin", "asin", lambda: torch.asin(r)), ("acos", "acos", lambda: torch.acos(r)),
             ("atan2", "atan2", lambda: torch.atan2(r, s)), ("log", "log", lambda: r.log()),
             ("log1p", "log1p", lambda: torch.log1p(r)), ("log2", "log2", lambda: r.log2()),
             ("hypot", "hypot", lambda: torch.hypot(r, s)), ("pow by an array", "pow", lambda: r ** s),
             ("number ** array", "pow", lambda: 1.7 ** r), ("array ** 1/3", "pow", lambda: r ** (1 / 3)),
             ("array ** -3 of negative entries", "pow", lambda: (-r) ** -3.0),
             ("complex sqrt", "csqrt", lambda: z.sqrt()), ("complex sin", "csin", lambda: torch.sin(z)),
             ("complex cos", "ccos", lambda: torch.cos(z)), ("complex exp", "cexp", lambda: torch.exp(1j * r)),
             ("complex product", "cmul", lambda: z * w), ("complex by real", "cmul", lambda: z * r),
             ("complex square", "cmul", lambda: z ** 2), ("complex quotient", "cdiv", lambda: z / w),
             ("complex by real array", "cdiv", lambda: z / r), ("1 / complex", None, lambda: 1 / z),
             ("complex by a number", "cdiv", lambda: z / 7), ("conjugate product", "cmul", lambda: z.conj() * w),
             ("conjugate modulus", "modulus", lambda: z.conj().abs()),
             ("modulus of a spread array", "modulus", lambda: z[:, None].expand(64, 3).abs()),
             ("in place exp", "exp", lambda: r.clone().exp_()), ("in place sin", "sin", lambda: r.clone().sin_()),
             ("in place product", "cmul", lambda: z.clone().mul_(w)),
             ("out=", "exp", lambda: torch.exp(r, out=out))]
    wrong = []
    for name, kind, call in calls:
        checker = checker_of()
        checker.label = "self-test"
        with function_recorder(checker):
            call()
        found = [e for e in checker.book.values() if kind is None or e["kind"] == kind]
        bad = problems_of(checker.book) + list(checker.problems) + second_reference(checker)["bad"]
        if not found or bad:
            wrong.append("recorder, %s: %s" % (name, bad[:2] or "the call was not seen"))
        checker = checker_of()
        checker.label, checker.tamper = "self-test", True
        with function_recorder(checker):
            call()
        if not any(e["n"][3] for e in checker.book.values()):
            wrong.append("recorder, %s: a moved value was not refused" % name)
    checker = checker_of()
    with function_recorder(checker):
        torch.einsum("i,i->i", r, s)
        torch.einsum("i,i->", z, w)
        r.sum(), z.sum(), r.amax(), torch.where(r > 0.5, r, s), r[n.long()], torch.cat([r, s]), r.clamp(min=0.1)
    if checker.problems or checker.book:
        wrong.append("recorder, plain operations: %s" % (list(checker.problems) or list(checker.book))[:3])
    for what, p, q in (("true/false", r > 0.5, s > 0.5), ("whole numbers", n.long(), n.long() + 1)):
        checker = checker_of()
        with function_recorder(checker):
            p & q, p | q, p ^ q, ~p
            t = p.clone()
            t &= q
            t |= p
            t ^= q
        if checker.problems or checker.book:
            wrong.append("recorder, & | ^ ~ on %s: %s" % (what, (list(checker.problems) or list(checker.book))[:3]))
    checker = checker_of()
    with function_recorder(checker):
        torch.erf(r)
    if not checker.problems:
        wrong.append("recorder: erf was not flagged as unknown")
    for args in ((r, s), (z, w), (r > 0.5, s), (r > 0.5, 1.0)):      # PyTorch refuses these itself: ask examine directly
        checker = checker_of()
        checker.examine("__and__", "__and__", args, {}, r > 0.5)
        if len(checker.problems) != 1:
            wrong.append("recorder: & of numbers that are not whole was not flagged")
    if monitor is not None:
        checker = checker_of()
        with function_recorder(checker):
            with monitor.state(True, numpy_raise=False):
                z * w
                r.log()
                torch.hypot(r, s)
        # & and | inside the monitor come as __and__, __or__; outside it PyTorch turns them into bitwise_and, bitwise_or
        unknown = [text for text in checker.problems if "unknown operation" in text or "not whole" in text]
        if unknown:
            wrong.append("recorder, inside the monitor: %s" % unknown[:3])
        places = {(e["file"], e["kind"]) for e in checker.book.values()}
        if (MONITOR, "modulus") not in places:
            wrong.append("recorder: the monitor's own modulus was not seen at its line (%s)" % sorted(places))
        for e in checker.book.values():
            if e["file"] == MONITOR and (e["status"] != "B" or e["n"][3] or e["n"][4]):
                wrong.append("recorder, monitor line %d: status %s, counts %s" % (e["line"], e["status"], e["n"]))
    for text in wrong:
        say("FAILED " + text)
    say("self-test of the recorder: %s" % ("all as wanted" if not wrong else "%d not as wanted" % len(wrong)))
    return wrong


def self_test(torch, entry, package=None):
    rng = np.random.default_rng(20261229)
    say("\n== self-test: the kernel against the formulas of design_test.py, refusals")
    runner = CardRunner(torch, entry)
    checker = Checker(TorchArrays(torch), runner)
    wrong = selftest_kernel(checker, rng)
    for text in wrong:
        say("FAILED " + text)
    say("self-test: %s" % ("all as wanted" if not wrong else "%d not as wanted" % len(wrong)))
    monitor = None
    if package:
        from nsorbit.arith import range_monitor_torch as monitor
    wrong += selftest_recorder(torch, lambda: Checker(TorchArrays(torch), runner, package), monitor)
    return wrong


# =====================================================================================================================
# 10. One unit, in a process of its own

def import_cublas_checked():
    import hashlib
    for folder in (HERE, os.path.join(os.path.dirname(HERE), "p4")):
        path = os.path.join(folder, "cublas_checked.py")
        if os.path.isfile(path):
            with open(path, "rb") as f:
                found = hashlib.sha256(f.read()).hexdigest()
            if found != CUBLAS_SUM:
                raise RuntimeError("%s has the sum %s, this script was written for %s" % (path, found, CUBLAS_SUM))
            sys.path.insert(0, folder)
            import cublas_checked
            return cublas_checked
    raise RuntimeError("cublas_checked.py is neither beside this script nor in ../p4")


def set_plain_environment(program, job):
    """driver/run.py for the stages with env "plain": the fixed settings only."""
    sys.path.insert(0, program)
    from nsorbit.driver.environment import COMPILER_PREFIXES, FIXED_ENV, PRECISION_PREFIXES
    for key in [k for k in os.environ if k.startswith(PRECISION_PREFIXES + COMPILER_PREFIXES)]:
        del os.environ[key]
    os.environ.update(FIXED_ENV)
    os.environ.pop("CUBLAS_WORKSPACE_CONFIG", None)
    os.environ["TRITON_CACHE_DIR"] = os.path.join(job, "build", "triton")
    os.environ["CUDA_CACHE_PATH"] = os.path.join(job, "build", "cuda_cache")


def run_unit(data, work, program, stage, unit, job, products, free):
    import contextlib
    C = import_cublas_checked()
    program, package = C.program_paths(program)
    if stage in COUNT_STAGES:
        C.set_environment(program, job)
    else:
        set_plain_environment(program, job)
    torch, build = C.prepare_card(job)
    from flint import ctx as flint_ctx
    from nsorbit.arith import fma_products
    from nsorbit.data import open_data
    from nsorbit.driver.stages import BY_NAME, target
    from nsorbit.driver.store import DONE, encode
    started = time.time()
    if BY_NAME[stage].fma_products:
        fma_products.install()
    flint_ctx.prec = 53
    runner = CardRunner(torch, build_card_library(torch, True, os.path.join(job, "build")))
    store = C.ReadStore(work, encode)
    ctx = C.Context(open_data(data), job, store, stage, unit)    # ctx.work is the job's folder: only the store reads WORK
    checker = Checker(TorchArrays(torch), runner, package + os.sep, free)
    run = target(BY_NAME[stage].run)
    store.place = (stage, unit)
    cbook = None
    outer = contextlib.nullcontext()
    if products:
        cbook = C.Book(C.TorchOps(torch), fma_products.batched_product, stage, package + os.sep)
        outer = C.recorder(torch, cbook, fma_products.REFUSED)
    with outer:                                          # the recorder of cuBLAS outside, ours next,
        with function_recorder(checker):                 # the program's monitor (entered by the stage) inside
            run(ctx, unit)
    store.place = None
    with open(os.path.join(work, stage, unit, DONE)) as f:
        listed = json.load(f)
    for name in store.not_produced(listed):
        store.different.append("%s/%s: %s is in the run and was not formed again" % (stage, unit, name))
    one_stream = (not runner.other_streams
                  and torch.cuda.current_stream().cuda_stream == torch.cuda.default_stream().cuda_stream)
    free_counts = {}
    for (rel, line, op), (calls, entries, total) in checker.free.items():
        free_counts["%s:%d %s" % (rel, line, op)] = [calls, entries, runner.read(total)[3]]
    stage_seconds = time.time() - started
    try:
        arb = second_reference(checker)
    except Exception as e:
        arb = {"engine": "?", "checked": 0, "worst_u": 0.0, "bad": ["the second reference stopped: %s: %s"
                                                                     % (type(e).__name__, e)]}
    for e in checker.book.values():
        e.pop("at_v", None)
    result = {"book": checker.book, "free": free_counts, "problems": sorted(checker.problems),
              "processor": checker.processor, "arb": arb, "one_stream": one_stream, "events": store.events,
              "ops": store.ops, "compared": len(store.compared), "different": store.different,
              "missing": store.missing, "notes": store.notes, "seconds": stage_seconds,
              "check_seconds": checker.seconds, "memory": torch.cuda.max_memory_allocated() / 1e9}
    if cbook is not None:
        default = torch.cuda.default_stream().cuda_stream
        result["products"] = {"lines": cbook.lines, "unknown": sorted(cbook.unknown),
                              "unexpected": sorted(cbook.unexpected),
                              "one_stream": not (cbook.streams - {default}) and one_stream,
                              "events": store.events, "ops": store.ops, "different": store.different,
                              "missing": store.missing}
    say(MARK + json.dumps(result))
    return 0


def not_listed(book):
    """The complex products, quotients and reciprocals at lines that TABLE does not name (functions: status U)."""
    return ["the line %s:%d (%s) is not in the table" % (e["file"], e["line"], e["kind"]) for e in book.values()
            if e["kind"] in ARITHMETIC and not any(lo <= e["line"] <= hi and (isinstance(needs, str) or e["kind"] in needs)
                                                   for lo, hi, needs, _ in TABLE.get(e["file"], ()))]


def unit_problems(stage, unit, result):
    here = list(result["problems"]) + problems_of(result["book"])
    here += not_listed(result["book"]) if stage in STRICT_STAGES else []
    here += ["differs from the run: " + x for x in result["different"]]
    here += ["no file of the run to compare with: " + x for x in result["missing"]]
    here += [] if result["compared"] else ["no file was compared"]
    here += [] if result["one_stream"] else ["more than the default stream was used"]
    here += ["range events of the recomputation: %s" % result["events"]] if any(result["events"]) else []
    if stage in COUNT_STAGES and not (result["events"] and result["ops"] and min(result["ops"]) > 0):
        here.append("the monitor of the program recorded nothing")
    here += result["arb"]["bad"]
    if not result["arb"]["checked"] and any(e["status"] in "BUS" and e["n"][0] for e in result["book"].values()):
        here.append("the second reference checked no entry")
    # A unit may call no library function (some passes of defect do not).  Then its plain operations must have been
    # seen: else the recorder saw nothing.
    if not result["book"] and not any(calls for calls, _, _ in result["free"].values()):
        here.append("no operation of the card was seen: the recorder saw nothing")
    return ["%s/%s: %s" % (stage, unit, text) for text in here]


def start_unit(data, work, program, stage, unit, job, products, free):
    import subprocess
    command = [sys.executable, "-B", os.path.abspath(__file__), "--child", data, work, program, stage, unit, job,
               "yes" if products else "no", "yes" if free else "no"]
    process = subprocess.Popen(command, stdout=subprocess.PIPE, text=True)
    result = None
    for line in process.stdout:
        if line.startswith(MARK):
            result = json.loads(line[len(MARK):])
        else:
            sys.stdout.write(line)
            sys.stdout.flush()
    return process.wait(), result


# =====================================================================================================================
# 11. The job

def main(data, work, program, stage, units, products, free):
    import shutil
    import tempfile
    C = import_cublas_checked()
    data, work = os.path.abspath(data), os.path.abspath(work)
    program, package = C.program_paths(program)
    if not sys.dont_write_bytecode:
        say("start with python3 -B: nothing may be written")
        return 2
    if not os.path.isfile(os.path.join(package, "driver", "stages.py")):
        say("PROGRAM is not the folder nsorbit or the folder that holds it: " + program)
        return 2
    if any(n == "__pycache__" or n.endswith((".pyc", ".pyo"))
           for d, subdirs, names in os.walk(package) for n in subdirs + names):
        say("PROGRAM holds compiled Python files, the run's workers would refuse it")
        return 2
    if products and stage not in C.STAGES:
        say("--products yes is for the stages %s" % (", ".join(C.STAGES)))
        return 2
    started = time.time()
    job = tempfile.mkdtemp(prefix="nsbn-functions-checked-", dir=os.environ.get("TMPDIR") or "/tmp")
    if os.path.isdir(os.path.join(work, "build")):
        shutil.copytree(os.path.join(work, "build"), os.path.join(job, "build"), dirs_exist_ok=True)
    os.makedirs(os.path.join(job, "build"), exist_ok=True)
    if stage in COUNT_STAGES:
        C.set_environment(program, job)
    else:
        set_plain_environment(program, job)
    try:
        import torch
    except Exception as e:
        say("no PyTorch: %s: %s" % (type(e).__name__, e))
        return 2
    if not torch.cuda.is_available():
        say("no card")
        return 2
    torch.backends.cuda.matmul.allow_tf32 = False
    say("The library functions of the card, checked at the arguments of our run: stage %s" % stage)
    say("script %s" % os.path.abspath(__file__))
    C.card_facts(torch)
    differ = C.other_versions(torch)
    if differ:
        for item in differ:
            say("PROBLEM: " + item)
        say("THE CHECK DOES NOT WORK HERE: the versions are not those of the run; nothing was computed")
        return 2
    memory = C.memory_state(torch)
    say("memory of the card before the units: error correction %s, uncorrected errors %s" % memory)
    if memory != C.SOUND_MEMORY:
        say("FUNCTIONS NOT SETTLED: the memory of the card is not as the run asked it; nothing was computed")
        return 1
    from nsorbit.data import open_data
    from nsorbit.driver.stages import BY_NAME, target
    from nsorbit.driver.store import DONE, file_checksum, package_checksum
    checksum = package_checksum()
    say("script sum %s, cublas_checked.py sum %s" % (file_checksum(os.path.abspath(__file__)), CUBLAS_SUM))
    say("program %s, sum of the package %s" % (package, checksum))
    say("DATA %s\nWORK %s\nfolder of the job %s (left there)" % (data, work, job))
    for name in STAGES:
        if BY_NAME[name].fma_products != (name in FMA_STAGES) or (BY_NAME[name].env == "count") != (name in COUNT_STAGES):
            say("the list of stages of PROGRAM does not say what the check assumes for " + name)
            return 2

    class Nothing:
        pass

    ctx = Nothing()
    ctx.data = open_data(data)
    ctx.params = ctx.data.params
    every = [u for u in target(BY_NAME[stage].units)(ctx) if u != "columns"]           # "columns" uses no card
    if stage == "ranges":
        every = [u for u in every if u == "adjoint_sizes"]                             # "round_off" uses no card
    plan = every if units is None else every[units[0]:units[1]]
    if not plan:
        say("no unit of %s in --units (it has %d)" % (stage, len(every)))
        return 1

    say("\n== are these the files of the run?")
    wanted = [(stage, unit) for unit in plan]
    if stage == "cell_models":
        wanted += [("bounds_second_model", u) for u in target(BY_NAME["bounds_second_model"].units)(ctx)]
    bad, of_units, of_data = C.check_files(work, ctx.data.root, wanted, checksum, file_checksum, DONE)
    say("%d files of %d units of WORK and %d files of DATA compared with the sums of the run: %s"
        % (of_units, len(wanted), of_data, "all equal" if not bad else "%d problems" % len(bad)))
    if bad:
        for item in bad[:20]:
            say("PROBLEM: " + item)
        say("FUNCTIONS NOT SETTLED: these are not the files of the run; nothing was computed")
        return 1
    seconds, finished = C.time_in_run(work, stage, DONE)
    say("In our run this stage took, by the records in WORK: %s"
        % ("%.2f card-hours in %d units" % (seconds / 3600, finished) if finished else "no record"))

    try:
        torch, build = C.prepare_card(job)
        from nsorbit.arith import fma_products
        entry = build_card_library(torch, True, os.path.join(job, "build"))
        wrong = self_test(torch, entry, package + os.sep)
        if products:
            o = C.TorchOps(torch)
            with np.errstate(all="ignore"):
                wrong += C.selftest(o, fma_products.batched_product, "PyTorch on the card")
                wrong += C.recorder_selftest(torch, o, fma_products.batched_product, fma_products.REFUSED)
    except Exception as e:
        import traceback
        traceback.print_exc()
        wrong = ["%s: %s" % (type(e).__name__, e)]
    if wrong:
        say("THE CHECK DOES NOT WORK HERE: the self-test on the card failed; no unit was computed")
        return 2
    torch.cuda.empty_cache()

    problems, book, free_total, lines, done = [], {}, {}, {}, []
    product_problems, other = [], {}
    for index, unit in enumerate(plan):
        code, result = start_unit(data, work, program, stage, unit, job, products, free)
        if result is None or code != 0:
            problems.append("%s/%s: the unit did not finish (exit code %s)" % (stage, unit, code))
            say("PROBLEM: " + problems[-1])
            if products:
                product_problems.append(problems[-1])
            continue
        here = unit_problems(stage, unit, result)
        problems += here
        for text in here[:30]:
            say("PROBLEM: " + text)
        merge_books(book, result["book"])
        for where, (calls, entries, unequal) in result["free"].items():
            t = free_total.setdefault(where, [0, 0, 0])
            free_total[where] = [t[0] + calls, t[1] + entries, t[2] + unequal]
        for where, count in result["processor"].items():
            other[where] = other.get(where, 0) + count
        for text in result["notes"]:
            say("note: a count of the monitor differs from the run's: " + text)
        if products:
            p = result["products"]
            product_problems += C.unit_problems(stage, unit, p)
            for where, v in p["lines"].items():
                C.merge_lines(lines.setdefault(where, C.empty_line()), v)
        if not result["book"]:
            say("note: no call of a library function in unit %s" % unit)
        if not here:
            done.append(unit)
        say("  unit %s (%d of %d): %d calls of functions and complex operations, %d problems; files compared %d, "
            "different %d; second reference %s: %d entries, largest gap %.2g u; %.0f s, of them %.0f s in the check; "
            "largest memory %.1f GB; %.0f s used in all"
            % (unit, index + 1, len(plan), sum(e["calls"] for e in result["book"].values()), len(here),
               result["compared"], len(result["different"]), result["arb"]["engine"], result["arb"]["checked"],
               result["arb"]["worst_u"], result["seconds"], result["check_seconds"], result["memory"],
               time.time() - started))

    report(book, "stage %s" % stage)
    for e in book.values():
        if e["status"] in "BUS" and e["n"][0] and not e["planted"]:
            say("note: no wrong value could be planted at %s:%d %s" % (e["file"], e["line"], e["kind"]))
    seen = {(e["file"], e["line"], e["kind"]) for e in book.values()}
    unseen = 0
    for rel in STAGE_FILES[stage] + ((MONITOR,) if stage in COUNT_STAGES else ()):
        for lo, hi, needs, _ in TABLE[rel]:
            if isinstance(needs, str):
                continue
            missing = [k for k in needs if not any(f == rel and lo <= n <= hi and kind == k for f, n, kind in seen)]
            if "crecip" in needs and ("cdiv" not in missing or "crecip" not in missing):      # 1/c comes as either
                missing = [k for k in missing if k not in ("cdiv", "crecip")]
            if missing:
                unseen += 1
                say("note: no call was seen at %s:%d (%s)" % (rel, lo, ", ".join(missing)))
    for where, count in sorted(other.items()):
        say("note: not checked, on the processor: %s (%d calls)" % (where, count))
    say("note: not reached by this script: the calls of NumPy, math and SciPy on the processor and those inside the "
        ".cu kernels (CALLS_KERNELS_AND_PROCESSOR.md); the stages leaves, trees, assembly and the program's self-tests "
        "(CALLS_TORCH.md has only guesses, tests and exact products there)")
    if free:
        report_free(free_total)
    after = C.memory_state(torch)
    say("memory of the card after the units: error correction %s, uncorrected errors %s" % after)
    if after != C.SOUND_MEMORY:
        problems.append("the memory of the card after the units is not as the run asked it")

    if products:
        say("\n== the products of cuBLAS (a book of its own)")
        C.report_stage(stage, lines)
        more, notes = C.problems_of_stage(stage, lines, plan == every)
        product_problems += more
        for text in notes:
            say("note: " + text)
        for text in product_problems:
            say("P4 PROBLEM: " + text)
        say("P4 %s for %s, %d of %d units (%s to %s): %d products%s"
            % ("NOT SETTLED" if product_problems or after != C.SOUND_MEMORY else "CHECKED AND PASSED", stage, len(plan),
               len(every), plan[0], plan[-1], sum(v["calls"] for v in lines.values()),
               "" if not product_problems else ", %d problems" % len(product_problems)))

    say("")
    for item in problems[:200]:
        say("PROBLEM: " + item)
    say("%d s in all" % (time.time() - started))
    total = sum(e["entries"] for e in book.values() if e["status"] in "BUS")
    covered = "stage %s, %d of %d units (%s to %s)" % (stage, len(plan), len(every), plan[0], plan[-1])
    if not problems and done == plan and (total or any(t[0] for t in free_total.values())):
        if products and product_problems:
            say("The functions passed, the products did not (above).")
        say("FUNCTIONS CHECKED AND PASSED for %s: %d calls, %d arguments of places that enter bounds, each within its "
            "need; all arrays and summaries of these units equal to the run's.%s%s"
            % (covered, sum(e["calls"] for e in book.values()), total,
               "" if not unseen else " %d listed lines were not seen (notes above)." % unseen,
               "" if plan == every else " THIS IS NOT THE WHOLE STAGE."))
        return 1 if products and product_problems else 0
    say("FUNCTIONS NOT SETTLED for %s: %d problem(s) above" % (covered, len(problems)))
    return 1


def main_selftest(program):
    import tempfile
    if program and not sys.dont_write_bytecode:
        say("start with python3 -B: nothing may be written")
        return 2
    folder = tempfile.mkdtemp(prefix="nsbn-functions-selftest-", dir=os.environ.get("TMPDIR") or "/tmp")
    package = None
    if program:
        C = import_cublas_checked()
        program, inside = C.program_paths(program)
        package = inside + os.sep
        os.makedirs(os.path.join(folder, "build"), exist_ok=True)
        set_plain_environment(program, folder)
    try:
        import torch
    except Exception as e:
        say("no PyTorch: %s: %s" % (type(e).__name__, e))
        return 2
    if not torch.cuda.is_available():
        say("no card")
        return 2
    if not hasattr(math, "fma"):
        say("this Python has no math.fma (3.13 is needed)")
        return 2
    say("torch %s, CUDA %s, card %s; folder %s" % (torch.__version__, torch.version.cuda,
                                                   torch.cuda.get_device_name(0), folder))
    if program:
        from nsorbit.arith import build
        build.set_build_dir(os.path.join(folder, "build"))
    entry = build_card_library(torch, bool(program), folder)
    wrong = self_test(torch, entry, package)
    if wrong:
        say("THE CHECK DOES NOT WORK HERE: %d items of the self-test failed" % len(wrong))
        return 2
    say("\n== the functions of the card at random and edge arguments, against NVIDIA's table and row L1")
    checker = Checker(TorchArrays(torch), CardRunner(torch, entry), None, free=False)
    with function_recorder(checker):
        card_functions(torch, checker, np.random.default_rng(1))
    report(checker.book, "the card's functions")
    problems = problems_of(checker.book) + sorted(checker.problems)
    arb = second_reference(checker)
    say("second reference %s: %d entries, largest gap %.2g u" % (arb["engine"], arb["checked"], arb["worst_u"]))
    problems += arb["bad"]
    seen = {e["kind"] for e in checker.book.values()}
    problems += ["no call of %s was seen" % kind for kind in OPS if kind not in seen]
    problems += [] if arb["checked"] else ["the second reference checked no entry"]
    for item in problems:
        say("PROBLEM: " + item)
    say("SELF-TEST OF THE CARD'S FUNCTIONS %s: %d arguments" % ("NOT PASSED" if problems else "PASSED",
                                                               sum(e["entries"] for e in checker.book.values())))
    return 1 if problems else 0


def arguments(args):
    if args[:1] == ["--child"]:
        _, data, work, program, stage, unit, job, products, free = args
        return run_unit(data, work, program, stage, unit, job, products == "yes", free == "yes")
    if args[:1] == ["--selftest"]:
        if len(args) == 1:
            return main_selftest(None)
        if len(args) == 3 and args[1] == "--program":
            return main_selftest(args[2])
        sys.exit(__doc__)
    options = {"--stage": None, "--units": None, "--products": "no", "--free": "yes"}
    rest = []
    i = 0
    while i < len(args):
        if args[i] in options and i + 1 < len(args):
            options[args[i]] = args[i + 1]
            i += 2
        else:
            rest.append(args[i])
            i += 1
    units = options["--units"]
    if units is not None:
        parts = units.split(":")
        if len(parts) != 2 or not all(p.isdigit() for p in parts) or int(parts[0]) >= int(parts[1]):
            sys.exit("--units FIRST:END, with FIRST below END")
        units = (int(parts[0]), int(parts[1]))
    if (len(rest) != 3 or options["--stage"] not in STAGES or options["--products"] not in ("yes", "no")
            or options["--free"] not in ("yes", "no") or any(r.startswith("--") for r in rest)):
        sys.exit(__doc__)
    return main(rest[0], rest[1], rest[2], options["--stage"], units, options["--products"] == "yes",
                options["--free"] == "yes")


if __name__ == "__main__":
    try:
        code = arguments(sys.argv[1:])
    except Exception:
        import traceback
        traceback.print_exc()
        say("FUNCTIONS NOT SETTLED: the script stopped with an error")
        code = 1
    sys.exit(code)
