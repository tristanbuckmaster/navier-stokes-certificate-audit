"""Sizes of one run's data that the pages and the Lean statements take as hypotheses.

Usage:  python3 -B run_numbers.py DATA [WORK]

DATA is the program's data folder (it holds count/). WORK is the folder of a run; if it
is given, the oversampling that the stage cell_suprema recorded is read and compared.
Only reads. Needs Python 3 and NumPy. Prints one table; the exit status is 1 if a row
is over its bound or cannot be read.
"""
import json
import os
import sys

import numpy as np

HALF_MAX = sys.float_info.max / 2
rows, problems = [], []


def fail(text):
    problems.append(text)


def load_json(*path):
    with open(os.path.join(*path), encoding="utf-8") as handle:
        return json.load(handle)


def whole(x):
    if isinstance(x, str) and x.lstrip("-").startswith("0x"):
        x = float.fromhex(x)
    if int(float(x)) != float(x):
        raise ValueError("not a whole number: %r" % (x,))
    return int(float(x))


def row(quantity, value, bound, where, within):
    rows.append((quantity, value, bound, where, "within" if within else "OVER"))


def at_most(quantity, best, bound, bound_text=None):
    value, where = best
    row(quantity, str(value), bound_text or "<= %d" % bound, where, value <= bound)


def larger(best, value, where):
    return (value, where) if value > best[0] else best


def main(data, work=None):
    count = os.path.join(data, "count")
    given = load_json(count, "cells.json")
    cells = {tuple(e["id"]): e for e in given["cells"]}
    options = [e["options"] for e in load_json(count, "block_options.json")["blocks"]]
    l_star = max(whole(o.get("ls", 78)) for o in options)
    oversampling = max(whole(o.get("os", 10)) for o in options)
    if work:
        recorded = load_json(work, "cell_suprema", "all", "cell_constants.json")["oversampling"]
        if whole(recorded) != oversampling:
            fail("oversampling: run %s, block options %d; the larger is used" % (recorded, oversampling))
        oversampling = max(oversampling, whole(recorded))

    ports_of = {}
    ports = os.path.join(count, "ports")
    port_files = 0
    for folder in sorted(os.listdir(ports)):
        if not os.path.isdir(os.path.join(ports, folder)):
            continue
        for name in os.listdir(os.path.join(ports, folder)):
            if not name.endswith(".npz") or name.startswith("."):
                continue
            with np.load(os.path.join(ports, folder, name), allow_pickle=False) as archive:
                key = tuple(int(p) for p in name[:-4].split("_"))
                ports_of[key] = ports_of.get(key, 0) + len(archive["ids"])
            port_files += 1

    holds_of, hold_files = {}, 0
    for name in os.listdir(os.path.join(count, "holds")):
        if not name.endswith(".npz") or name.startswith("."):
            continue
        with np.load(os.path.join(count, "holds", name), allow_pickle=False) as archive:
            columns = max((archive[m].shape[0] for m in archive.files), default=0)
        holds_of[tuple(int(p) for p in name[:-4].split("_"))] = columns
        hold_files += 1

    size = {f: (0.0, "-") for f in "WOSG"}
    seen = {f: 0 for f in "WOSG"}
    not_finite = 0
    K_best = d_best = n_best = z_best = m_best = (0, "-")
    nm = given.get("m")
    J_best, Q_best, parts = (0, "-"), (0, "-"), 0
    for cell in sorted(cells):
        entry, where = cells[cell], "cell %d_%d_%d" % cell
        J, Q = whole(entry["J"]), whole(entry["Q"])
        J_best, Q_best = larger(J_best, J, where), larger(Q_best, Q, where)
        parts += 2 * J + 1
        with np.load(os.path.join(count, "models", "%d_%d_%d.npz" % cell), allow_pickle=False) as archive:
            harmonics = [(int(r[0]), int(r[1])) for r in archive["harmonics"]]
            degrees = []
            for member in archive.files:
                if member == "harmonics":
                    continue
                f, n, l = member.rsplit("_", 2)
                if f not in size:
                    fail("%s: unknown member %s" % (where, member))
                    continue
                a = archive[member]
                if a.dtype not in (np.float64, np.complex128):
                    fail("%s: %s has type %s" % (where, member, a.dtype))
                seen[f] += 1
                degrees.append(a.shape[-1] - 1)
                for part in (a.real, a.imag):
                    finite = np.isfinite(part)
                    not_finite += int(part.size - finite.sum())
                    if finite.any():
                        size[f] = larger(size[f], float(np.abs(part[finite]).max()),
                                         "%s, label (%s,%s)" % (where, n, l))
        K, d = len(harmonics), max(degrees, default=0)
        K_best, d_best = larger(K_best, K, where), larger(d_best, d, where)
        label = "%s (K=%d, d=%d)" % (where, K, d)
        n_best = larger(n_best, 9 * K * oversampling * (d + 2), label)
        z_best = larger(z_best, 9 * K * (d + 1), label)
        # Unknowns and test fields of one cell form, from above (see the table's note).
        reach_n = max((abs(n) for n, _ in harmonics), default=0)
        reach_l = max((abs(l) for _, l in harmonics), default=0)
        labels = (2 * (J + reach_n) + 1) * (l_star + 2 + 4 * reach_l)
        per_label = 10 * (Q + 1) ** 2 + 36 * (Q + 1) + 16 + 3 * (Q + 4) ** 2
        columns = 2 * holds_of.get(cell, 0) + ports_of.get(cell, 0)
        M = labels * per_label + columns
        m_best = larger(m_best, M, "%s (labels<=%d, Q=%d, columns<=%d)" % (where, labels, Q, columns))

    for f in "WOSG":
        value, where = size[f]
        if not seen[f]:
            fail("no coefficients of %s were read" % f)
        row("largest real or imaginary part (modulus) of a coefficient of %s (%d arrays)" % (f, seen[f]), "%.6g" % value,
            "<= %.6g (half the largest double)" % HALF_MAX, where, value <= HALF_MAX)
    row("coefficient parts that are not finite", str(not_finite), "0", "all cell models", not_finite == 0)
    at_most("largest number of labels K of a cell model", K_best, 2 ** 20 - 1, "< 2^20")
    at_most("largest degree d", d_best, 100)
    at_most("largest 9*K*N, N = %d*(d+2) (SmallProducts)" % oversampling, n_best, 2000000)
    at_most("largest 9*K*(d+1) (SmallProducts)", z_best, 2000000)
    at_most("rows M of a product of a cell form, bound from the data", m_best, 2 ** 31 - 16, "<= 2^31-16")
    if nm is None:
        fail("cells.json gives no m")
    else:
        at_most("n*m in projected_bound, largest J times m=%d" % whole(nm), (J_best[0] * whole(nm), J_best[1]), 10 ** 6)
    at_most("largest J", J_best, 2 ** 31 - 1, "< 2^31")
    at_most("largest degree Q (q = %s)" % given.get("q"), Q_best, 100)
    at_most("sum of 2J+1 over the cells (parts of a front)", (parts, "%d cells" % len(cells)), 2 ** 20, "<= 2^20")

    print("read: %d cell models, %d files of cell columns, %d port files; l_star %d, oversampling %d"
          % (len(cells), hold_files, port_files, l_star, oversampling))
    print()
    print("| quantity | value | bound | where | verdict |")
    print("|---|---|---|---|---|")
    for r in rows:
        print("| " + " | ".join(r) + " |")
    print()
    print("Rows M: not a count of the calls: labels x (unknowns and test fields per label) + hold and port "
          "columns, each port once. A call can hold more port columns; LIMITS.md, row 41, gives the factor.")
    print("Not read here: the orders of the fronts and the number of pairs (cell, label) of projected_bound.")
    for text in problems:
        print("PROBLEM:", text)
    return 1 if problems or any(r[4] != "within" for r in rows) else 0


if __name__ == "__main__":
    if len(sys.argv) not in (2, 3):
        sys.exit(__doc__)
    sys.exit(main(*sys.argv[1:]))
