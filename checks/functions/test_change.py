"""Test of the two rules changed on 31 December 2026 (log2; complex sine and cosine at holds/covers.py:211), on the
processor, and of covers.py Disc/param_map under NumPy (stand-in for torch).

    python3 -B test_change.py [PROGRAM]

PROGRAM is the folder `nsorbit` of the program, which is not in this repository. It is read by ast, never imported.
Without it the last part is left out, and the last line says so.
"v1" is functions_checked.py of this folder with the two rules put back to their old text (OLD_RULES below).
No card, no PyTorch, no python-flint (mpmath instead).
Assumed torch semantics of the stand-in: |inf + i nan| = inf, |nan + i finite| = nan, clamp and amax keep nan,
torch.where takes no nan or inf from the branch not chosen.
"""
import ast, json, math, os, shutil, subprocess, sys, tempfile, types
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import functions_checked as NEW

COVERS = os.path.join(sys.argv[1], "holds", "covers.py") if len(sys.argv) > 1 else None

OLD_RULES = [                                            # (text now, text before the change)
    ("return exact((double)(e - 1) - fc_pow2(-20) <= y && y <= (double)e + fc_pow2(-20));",
     "return exact((double)(e - 1) <= y && y <= (double)e);"),
    ("if (I[63] && bad && fabs(im) > 700) { Res r = accept(true); r.tiny = 1; return r; }", "")]


def before_the_change():
    with open(NEW.__file__, encoding="utf-8") as f:
        text = f.read()
    for now, before in OLD_RULES:
        assert text.count(now) == 1, "the text of a changed rule was not found once: " + now
        text = text.replace(now, before)
    module = types.ModuleType("functions_checked_v1")
    module.__file__ = NEW.__file__
    exec(compile(text, "functions_checked_v1", "exec"), module.__dict__)
    return module


OLD = before_the_change()
inf, nan = math.inf, math.nan
failed = []


def check(ok, what):
    if not ok:
        failed.append(what)
        print("FAILED", what)


TMP = tempfile.mkdtemp(prefix="fc-change-")


def library(F, name):
    src, so = os.path.join(TMP, name + ".cpp"), os.path.join(TMP, name + ".so")
    open(src, "w").write(F.kernel_source(False, False))
    subprocess.run([shutil.which("clang++") or "g++", "-std=c++17", "-O2", "-ffp-contract=off", "-shared", "-fPIC",
                    "-o", so, src], check=True, capture_output=True)
    return so


MODS = {"v1": (OLD, library(OLD, "v1")), "new": (NEW, library(NEW, "new"))}


def run(which, kind, triples, alt=False, k=None):
    """codes, v, (counts)"""
    F, so = MODS[which]
    ch = F.Checker(F.NumpyArrays(), F.HostRunner(so), None, True)
    k = F.DEFAULT[kind] if k is None else k
    lim = dict(lim=F.limit(k), lim_real=F.limit(k), lim_b0=F.limit(k), alt=alt, loss=0.0)
    cx = isinstance(triples[0][0], complex)
    a = (ch.b.put([t[0] for t in triples], cx), 0j, cx)
    c = (ch.b.put([t[1] for t in triples], False), 0j, False)
    v, codes = ch.again(kind, lim, a, c, triples)
    return codes, v, ch.run.cnt.tolist()


# ---- csin / ccos ----------------------------------------------------------------------------------------------------
BAD = [complex(x, y) for x, y in ((inf, inf), (-inf, -inf), (inf, -inf), (nan, nan), (inf, 0.0), (0.0, nan),
                                  (nan, 1.0), (1.0, inf))]
RES = [1.0, -2.5, 1685.75640639295, 9879.3, 1048576.0, 2e6, 0.0]
up = lambda x: math.nextafter(x, inf)


def grid(ims, values):
    return [(complex(r, s * m), 0.0, y) for r in RES for m in ims for s in (1, -1) for y in values]


for kind in ("csin", "ccos"):
    for alt in (True, False):
        t = grid([0.0, 1.0, 37.0, 699.999, 700.0], BAD)        # infinite or nan at |im| <= 700
        old, new = run("v1", kind, t, alt)[0], run("new", kind, t, alt)
        check(all(c in (3, 4) for c in new[0]), "%s alt=%d: a bad value at |im|<=700 passes" % (kind, alt))
        check(old == new[0] and new[2][5] == 0, "%s: codes differ or n5 set at |im|<=700" % kind)
        t = grid([up(700.0), 705.0, 709.9, 711.0, 746.0, up(746.0), 924.8, 1e6, 2e6], BAD)
        old, new = run("v1", kind, t, alt)[0], run("new", kind, t, alt)
        if alt:
            check(all(c == 1 for c in new[0]), "new alt: a bad value above 700 is not accepted")
            check(new[2][5] == len(t) == new[2][1] and new[2][0] == new[2][3] == new[2][4] == 0,
                  "counts above 700: %r" % new[2])
            print(kind, "bad values with |im|>700, alt: v1 codes", {c: old.count(c) for c in set(old)},
                  "| new counts [pass, accepted, loss, fail, open, counted apart]", new[2])
        else:
            check(old == new[0] and new[2][5] == 0, "codes differ without alt")
        wrong = [0j, 1 + 1j, -1e300 + 0j, 1.7976931348623157e308 * (1 + 1j), 5e-324j]
        t = grid([up(700.0), 701.0, 709.0, 720.0, 746.0, up(746.0), 924.8], wrong)   # wrong finite above 700
        old, new = run("v1", kind, t, alt)[0], run("new", kind, t, alt)
        check(all(c in (3, 4) for c in new[0]), "%s alt=%d: wrong finite value passes" % (kind, alt))
        check(old == new[0] and new[2][5] == 0, "codes differ for finite values")
    # accepted arguments that are not finite are not counted apart
    r = run("new", kind, [(complex(inf, 900), 0.0, complex(nan, nan))], True)
    check(r[0] == [1] and r[2][5] == 0, "non-finite argument counted apart")
    fn = np.sin if kind == "csin" else np.cos
    t = []
    for x in (1.0, 1685.75640639295, -2.5):
        for y in (700.5, -705.0, 709.0):
            v = complex(fn(complex(x, y)))
            t += [(complex(x, y), 0.0, v), (complex(x, y), 0.0, v * (1 + 2.0 ** -30))]
    codes = run("new", kind, t, True)[0]
    check(codes[0::2] == [0] * 9 and codes[1::2] == [3] * 9, "%s near values above 700: %r" % (kind, codes))
    check(codes == run("v1", kind, t, True)[0], "near values differ")

# ---- log2 -----------------------------------------------------------------------------------------------------------
xs = [math.ldexp(1.0, k) for k in range(-1074, 1024)]
xs += [math.nextafter(x, s) for x in xs[1:] for s in (0.0, inf)]
for shift, want in ((0.0, 0), (-1e-13, 0), (1e-13, 0), (2.0, 3), (-2.0, 3)):
    codes = run("new", "log2", [(x, 0.0, math.log2(x) + shift) for x in xs], k=1)[0]
    check(all(c == want for c in codes),
          "log2 moved by %g: %d of %d have another code" % (shift, sum(c != want for c in codes), len(codes)))
p = 2.0 ** -20
e = [(2.0 ** -51, 0.0, y) for y in (-51.00000000000001, -51 - p, -51 - 2 * p, -50 + p, -50 + 2 * p)]
got = run("new", "log2", e, k=1)[0]
check(got == [0, 0, 3, 0, 3], "log2 ends %r" % got)
print("log2: %d arguments x 5 shifts; interval ends" % len(xs), got,
      "| v1 at the logged value: code", run("v1", "log2", e[:1], k=1)[0])

# ---- nothing else changed: same v and code over random and special arguments of every other kind --------------------
rng = np.random.default_rng(5)
special = [0.0, -0.0, 1.0, -1.0, 700.5, -705.0, 720.0, 800.0, inf, -inf, nan, 5e-324, 1e308]
count = 0
for kind in NEW.SELFTEST_KINDS:
    a, b = NEW.cases(kind, rng, 1500)
    with np.errstate(all="ignore"):
        y = np.asarray(NEW.library_value(kind, a, b))
    out = {}
    cplx = np.iscomplexobj(a)
    A = a.tolist() + ([complex(p_, q) for p_ in special for q in special] if cplx else special)
    extra = len(A) - len(a)
    B = ([0.0] * len(a) if b is None else b.tolist()) + [(b.tolist()[0] if b is not None else 0.0)] * extra
    Y = y.tolist() + [(complex(inf, nan) if np.iscomplexobj(y) else (inf, nan, 0.0)[i % 3]) for i in range(extra)]
    for w, (F, so) in MODS.items():
        ch = F.Checker(F.NumpyArrays(), F.HostRunner(so), None, True)
        lim = dict(lim=F.limit(8), lim_real=F.limit(8), lim_b0=F.limit(8), loss=0.0, alt=False)
        pa = (ch.b.put(A, cplx), 0j, cplx)
        bcx = b is not None and np.iscomplexobj(b)
        pb = (None, 0j, False) if b is None else (ch.b.put(B, bcx), 0j, bcx)
        guesses = [math.log(abs(x)) if x and abs(x) < inf else 0.0 for x in A] if kind == "pow" else None
        v, c = ch.again(kind, lim, pa, pb, list(zip(A, B, Y)), guesses)
        out[w] = (np.array(v).tobytes(), c, ch.run.cnt.tolist())
    count += len(A)
    check(out["v1"] == out["new"], "%s differs between the versions (alt off)" % kind)
print("other kinds (%d): %d arguments, v, codes and counts equal" % (len(NEW.SELFTEST_KINDS), count))

# ---- the recorder at a stand-in holds/covers.py:211: listing, merge through JSON, report ----------------------------
NEW_LIB = MODS["new"][1]
STACK = []


class Op:
    def __init__(self, name, impl):
        self.overloadpacket = type("packet", (), {"__name__": name})()
        self.impl = impl

    def __call__(self, *args):
        if not STACK:
            return self.impl(*args)
        checker = STACK.pop()
        try:
            return checker.dispatch(None, self, args, {})
        finally:
            STACK.append(checker)


z = np.array([1 + 3j, 2 + 1j, 0.5 + 800j, 3 + 650j, 1 + 900j, 2 + 710j, 5 + 2j, 1 + 800j])
planted = {0: 5 + 5j, 1: complex(inf, inf), 3: complex(nan, 0), 4: 1 + 1j}   # fail, fail, fail, finite at |im|>746
planted[2] = complex(inf, -inf)                                               # no claim
planted[7] = complex(nan, nan)                                                # no claim


def bad_cos(a):
    with np.errstate(all="ignore"):
        out = np.cos(a)
    for i, y in planted.items():
        out[i] = y
    return out


root = os.path.join(TMP, "program", "nsorbit") + os.sep
path = root + "holds/covers.py"
os.makedirs(os.path.dirname(path))
text = "\n" * 210 + "def cos_sin(c): return ops['cos'](c)\n"
open(path, "w").write(text)
space = {"ops": {"cos": Op("cos", bad_cos)}}
exec(compile(text, path, "exec"), space)
books = []
for unit in range(2):
    ch = NEW.Checker(NEW.NumpyArrays(), NEW.HostRunner(NEW_LIB), root, True)
    ch.quiet = True
    STACK.append(ch)
    got = space["cos_sin"](z)
    STACK.pop()
    check(np.array_equal(got, bad_cos(z), equal_nan=True) and not ch.problems, "stand-in: %r" % ch.problems)
    for e in ch.book.values():
        e.pop("at_v", None)
    books.append(json.loads(json.dumps(ch.book)))
    e = next(iter(ch.book.values()))
    check(e["n"][3] == 3 and e["n"][4] == 1 and e["n"][5] == 2 and e["n"][1] == 2 and e["planted"] == e["refused"] == 1,
          "stand-in counts %r" % e["n"])
    print("unit", unit, "counts", e["n"], "printed example of v1 form:", e["bad"])
book = {}
for b_ in books:
    NEW.merge_books(book, b_)
NEW.report(book, "stand-in")
found = NEW.problems_of(book)
print("problems_of:", found)
check(len(found) == 3, "problems")

# ---- covers.py Disc and param_map ------------------------------------------------------------------------------------
def disc_and_param_map():
    class T(np.ndarray):
        def abs(s): return np.abs(s).view(T)
        def sqrt(s): return np.sqrt(s).view(T)
        def angle(s): return np.angle(s).view(T)
        def clamp(s, min=None, max=None):
            r = np.asarray(s)
            if min is not None: r = np.where(r < min, min, r)
            if max is not None: r = np.where(r > max, max, r)
            return r.view(T)


    W = lambda x: np.asarray(x).view(T)


    class Torch:
        where = staticmethod(lambda m, a, b: W(np.where(m, a, b)))
        cosh = staticmethod(lambda a: W(np.cosh(a)))
        cos = staticmethod(lambda a: W(np.cos(a)))
        sin = staticmethod(lambda a: W(np.sin(a)))
        sqrt = staticmethod(lambda a: W(np.sqrt(a)))


    class Mon:
        disc = staticmethod(lambda *a: None)


    tree = ast.parse(open(COVERS).read())
    space = {"torch": Torch, "math": math, "monitor": Mon}
    for node in tree.body:
        if (isinstance(node, (ast.ClassDef, ast.FunctionDef)) and node.name in ("Disc", "param_map")) or (
                isinstance(node, ast.Assign) and node.targets[0].id in ("DISC_INFLATION", "DISC_FLOOR")):
            exec(compile(ast.Module([node], []), COVERS, "exec"), space)
    Disc, param_map = space["Disc"], space["param_map"]
    np.seterr(all="ignore")

    parts = [0.0, 1.0, -3.0, inf, -inf, nan]
    C = W(np.array([complex(p_, q) for p_ in parts for q in parts]))
    dead = ~np.isfinite(C)
    R = [0.0, 1e-3, 1.0, inf, nan]
    others = [Disc(W(np.full(C.shape, z_)), W(np.full(C.shape, r))) for z_ in (0j, 2 + 1j, -1 + 0j) for r in (0.0, 0.5)]
    lost = lambda d: ~np.isfinite(np.asarray(d.radius))
    n_ops = 0
    for r in R:
        d = Disc(C, W(np.full(C.shape, r)))
        check(lost(d)[dead].all(), "init: finite radius at a centre that is not finite")
        results = {"inv": d.inv(), "sqrt": d.sqrt(), "add": d + 1.0, "sub": d - 1.0, "mul0": d * 0.0, "mul2": d * 2.0,
                   "inv inv": d.inv().inv(), "inv sqrt": d.sqrt().inv()}
        for j, o in enumerate(others):
            results.update({"+%d" % j: d + o, "-%d" % j: d - o, "*%d" % j: d * o, "*r%d" % j: o * d})
        for name, q in results.items():
            n_ops += 1
            check(lost(q)[dead].all(), "%s hides a centre that is not finite (radius %r)" % (name, r))
            for f in ("upper", "ellipse"):
                check(not np.isfinite(np.asarray(getattr(q, f)()))[dead].any(), "%s.%s finite" % (name, f))
        for f in ("upper", "ellipse"):
            check(not np.isfinite(np.asarray(getattr(d, f)()))[dead].any(), f + " finite")
    print("Disc: %d operations on %d centres (%d not finite), radii %r" % (n_ops, C.size, int(dead.sum()), R))

    # param_map: does anything of cos_sin reach the result?  Replace it by nan and compare bit for bit.
    rows = []
    for col2, c3, c4 in ((0, 0.0, 3000.0), (1, 500.0, 9000.0), (0, 1.0, 2.0)):
        for lo, hi in (((0, 1.0), (0, 2.0)), ((1, .5), (2, 2e4)), ((2, 1e4), (1, 2.0))):
            rows.append([0, 0, col2, c3, c4, lo[0], lo[1], hi[0], hi[1], 0.0, 1.0])
    n_np = len(rows)
    for kind, c in ((0, 1.0), (3, .5), (4, .5)):
        rows.append([0, 0, 2, 0.1, 1.4, 0, 0.0, kind, c, 0.0, 1.0])
    P = W(np.array(rows, float))
    th = (np.arange(28) + .5) * np.pi / 28
    s = np.concatenate([(a + 1 / a) / 2 * np.cos(th) + 1j * (a - 1 / a) / 2 * np.sin(th) for a in (1.6, 2.2, 14.0)])


    def both():
        one = lambda: Disc(W(np.broadcast_to(s, (len(rows), s.size))), 0.05)
        rho, z_, r, (cos, sin, polar) = param_map(P, one(), one(), 1)
        ri = r.inv()
        x = Disc.select(polar, sin, z_ * ri)
        Q = Disc.select(polar, cos, rho * ri)
        return [np.array(a) for d in (rho, z_, r, x, Q) for a in (d.centre, d.radius)]


    outer_im = np.abs(s.imag)[None] * ((P[:, 4:5] - P[:, 3:4]) / 2)
    print("param_map: largest |im outer| non-polar rows %.0f, polar rows %.2f" % (outer_im[:n_np].max(), outer_im[n_np:].max()))
    honest = both()
    nd = lambda shape: Disc(W(np.full(shape, complex(inf, nan))), 0.0)
    Disc.cos_sin = lambda self: (nd(self.centre.shape), nd(self.centre.shape))
    blind = both()
    for a, b in zip(honest, blind):
        check(a[:n_np].tobytes() == b[:n_np].tobytes(), "cos_sin reaches a piece that is not polar")
    for row in (n_np + 1, n_np + 2):
        check(not np.isfinite(blind[5][row]).any(), "a polar piece of kind 3/4 keeps a finite radius of r")
    full = np.isfinite(np.stack(honest[1::2])[:, :n_np]).all(axis=0)
    big = np.asarray(outer_im[:n_np]) > 750
    print("param_map: non-polar entries with |im outer|>750: %d, of them with every radius (rho,z,r,x,Q) finite: %d"
          % (big.sum(), (big & full).sum()))


if COVERS:
    disc_and_param_map()
    part = ""
else:
    part = " (WITHOUT the part on covers.py: no program folder was given)"
print("ALL TESTS PASSED" + part if not failed else "%d FAILED" % len(failed))
sys.exit(1 if failed else 0)
