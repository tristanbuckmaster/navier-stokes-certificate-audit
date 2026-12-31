#!/usr/bin/env python3
"""Every table of moduli that the program can build, against the facts that the Lean theorems take for granted.

    python3 -B checks/moduli_plans.py PROGRAM      PROGRAM is the program folder nsorbit

Standard library only; it reads arith/residue_product.py and writes nothing. It takes from that file, by name, the
constants, choose_moduli, the ctypes structure and ModuliPlan (with device_struct and channel_table), runs them as
they stand, and reads the filled structure back. The table on the card is replaced by a list.
For every B = 11 .. 248, real and complex, and every W = 2, 3, 4 it tests the fields of PlanOk (with CrtTables),
EmitTables and the field `apart` of PlanFits (Audit/arith/kernels/residue_product.lean,
Audit/arith/residue_product.lean, Audit/Common/MatrixCallsLong.lean). Exit 0 and a last line "... 0 failures" mean that
all hold. The fields bits_fit and words of PlanFits are about a call, not about a table: the program tests
bits_a + bits_b <= B itself and takes W from the bits.
"""
import ast
import ctypes
import functools
import math
import os
import sys

WANTED = {"MAX_MODULI", "MAX_DIGITS", "DIGIT_BITS", "REDUNDANT_BITS", "ceil_div", "coprime_descending",
          "has_root_of_minus_one", "prefix_product", "REAL_MODULI", "SPLIT_MODULI", "INERT_MODULI", "choose_moduli",
          "ResiduePlan", "square_root_of_minus_one", "ModuliPlan"}


class FakeTorch:
    int64 = None

    @staticmethod
    def tensor(rows, dtype=None, device=None):
        return rows


def require(condition, what):
    if not condition:
        raise AssertionError(what)


def load(program):
    path = os.path.join(program, "arith", "residue_product.py")
    with open(path, encoding="utf-8") as f:
        tree = ast.parse(f.read(), path)
    body, found = [], set()
    for node in tree.body:
        names = [node.name] if isinstance(node, (ast.FunctionDef, ast.ClassDef)) else \
            [t.id for t in node.targets if isinstance(t, ast.Name)] if isinstance(node, ast.Assign) else []
        if set(names) & WANTED:
            body.append(node)
            found |= set(names)
    require(found >= WANTED, "not found in the file: %s" % sorted(WANTED - found))
    space = {"math": math, "ctypes": ctypes, "functools": functools, "torch": FakeTorch, "require": require}
    exec(compile(ast.Module(body=body, type_ignores=[]), path, "exec"), space)
    return space


def check(space, B, cx, W):
    """The names of the facts that fail."""
    plan = space["ModuliPlan"](B, cx)
    s = plan.device_struct(W)
    channel = plan.channel_table("card")
    bad = []

    def fact(name, truth):
        if not truth and name not in bad:
            bad.append(name)

    n, L = s.n_mod, s.n_digits
    mods = [s.modulus[m] for m in range(n)]
    kinds = [s.kind[m] for m in range(n)]
    P = math.prod(mods)
    digit = lambda w, l: (w >> (38 * l)) % 2 ** 38
    # PlanOk, CrtTables
    fact("n_digits 2..7", 2 <= L <= 7)
    fact("count <= 48", n <= 48)
    fact("range 2..256", all(2 <= p <= 256 for p in mods))
    fact("coprime", all(math.gcd(mods[a], mods[b]) == 1 for a in range(n) for b in range(a)))
    fact("kinds", all(k in ((1, 2) if cx else (0,)) for k in kinds))
    fact("size of the channels < 2^15", sum(p * (k + 1) for p, k in zip(mods, kinds)) < 2 ** 15)
    fact("P < 2^(38 L)", P < 2 ** (38 * L))
    fact("size_P", P * 2 ** 20 >= 2 ** (B + 9) * (2 ** 20 + 1))
    fact("prod_digits", all(s.prod_digits[l] == digit(P, l) for l in range(L)))
    fact("quot", all(math.isfinite(q) and q >= 0 for q in (s.quot1, s.quot2, s.quot3)))
    roots = [next((x for x in range(p) if (x * x + 1) % p == 0), None) if k == 1 else 0 for p, k in zip(mods, kinds)]
    if any(r is None for r in roots):
        return bad + ["no root of -1"]
    for m, (p, kind, j) in enumerate(zip(mods, kinds, roots)):
        for c in range(2 if cx else 1):
            unit = (2 if c == 0 else 2 * j) if cx and kind == 1 else 1
            table = s.crt_re if c == 0 else s.crt_im
            values = [table[m][l] for l in range(L)]
            fact("weight digits", all(v.is_integer() and 0 <= v < 2 ** 38 for v in values))
            w = sum(int(v) << (38 * l) for l, v in enumerate(values))
            fact("weight below P", w < P)
            fact("weight divisible by the others", all(w % q == 0 for k, q in enumerate(mods) if k != m))
            fact("weight times its unit is 1", unit * w % p == 1 % p)
    # channels, apart
    used = [1 if not cx else 2 if k == 1 else 3 for k in kinds]
    spans = [(s.chan0[m], s.chan0[m] + used[m]) for m in range(n)]
    fact("apart", all(spans[a][1] <= spans[b][0] or spans[b][1] <= spans[a][0] for a in range(n) for b in range(a)))
    fact("n_chan", s.n_chan == len(channel) and all(end <= s.n_chan for _, end in spans))
    fact("channel moduli", all(channel[s.chan0[m] + c][0] == mods[m] for m in range(n) for c in range(used[m])))
    fact("channel table", all(row[1] == 2 ** 32 // row[0] and row[2] % row[0] == 0
                              and 2 ** 31 - 256 <= row[2] < 2 ** 31 - 256 + row[0] for row in channel))
    # EmitTables
    fact("words", s.n_words == W and W in (2, 3, 4))
    O = 2 ** (32 * W - 1)
    byte_weights = lambda p, j, t: sum((j * (256 ** (4 * t + e) % p) % p) * 256 ** e for e in range(4))
    for m, (p, kind, j) in enumerate(zip(mods, kinds, roots)):
        half = p // 2
        fact("magic", s.magic[m] == (2 ** 32 + p - 1) // p)
        fact("byte_w", all(s.byte_w[m][t] == byte_weights(p, 1, t) for t in range(W)))
        if kind != 1:
            fact("off_re", s.off_re[m] == (-O) % p + half)
        if kind == 1:
            fact("root", j * j % p == p - 1)
            fact("byte_w_j", all(s.byte_w_j[m][t] == byte_weights(p, j, t) for t in range(W)))
            fact("off_plus", s.off_plus[m] == (-(1 + j) * O) % p + half)
            fact("off_minus", s.off_minus[m] == ((j - 1) * O) % p + half + p * ((2 ** 20 + p - 1) // p))
        if kind == 2:
            fact("off_plus of kind 2", s.off_plus[m] == (-2 * O) % p + half)
    return bad


def main(args):
    if len(args) != 1:
        print(__doc__)
        return 2
    space = load(args[0])
    tables = failures = 0
    for B in range(11, 249):
        for cx in (False, True):
            for W in (2, 3, 4):
                tables += 1
                try:
                    bad = check(space, B, cx, W)
                except (AssertionError, ValueError) as e:
                    bad = ["not built: %s" % e]
                if bad:
                    failures += 1
                    print("B %d complex %d W %d: %s" % (B, cx, W, ", ".join(bad)))
    print("B 11 to 248, real and complex, W 2, 3, 4: %d tables, %d failures" % (tables, failures))
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
