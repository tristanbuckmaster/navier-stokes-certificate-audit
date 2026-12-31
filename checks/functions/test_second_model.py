"""Test of the stage second_model in functions_checked.py on the processor: no card, no PyTorch, no python-flint.

    python3 -B test_second_model.py PROGRAM        (PROGRAM: the folder that holds nsorbit; it is only read)

Real here: functions_checked.py (main, run_unit, recorder, kernel text compiled for the processor), the files and the
comparison of cublas_checked.py, and of the program: driver/stages.py, driver/store.py, driver/environment.py, the text
of cell_suprema (orbit/suprema.py) and of units and run (adjoint/second_model_stage.py), at their own line numbers.
Stand-ins: NumPy for PyTorch, made-up fields, and the rest of second_model.py.
"""
import ast
import contextlib
import hashlib
import io
import json
import math
import os
import shutil
import subprocess
import sys
import tempfile
import types
from fractions import Fraction

import numpy as np

if not hasattr(math, "fma"):                      # before Python 3.13
    def fma(a, b, c):
        if not (math.isfinite(a) and math.isfinite(b) and math.isfinite(c)):
            return a * b + c
        r = Fraction(a) * Fraction(b) + Fraction(c)
        return a * b + c if r == 0 else float(r)
    math.fma = fma

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import cublas_checked as C
import functions_checked as F

PROGRAM = os.path.abspath(sys.argv[1])
PACKAGE = os.path.join(PROGRAM, "nsorbit")
sys.path.insert(0, PROGRAM)
TMP = tempfile.mkdtemp(prefix="fc-second-")
NEW = "second_model"
EIGHT = ("bounds_second_model", "holds", "cell_models", "defect_projected", "norms", "defect", "ranges", "adjoint")
bad = []


def check(ok, what):
    if not ok:
        bad.append(what)
        print("FAILED", what)


def text_of(rel):
    with open(os.path.join(PACKAGE, rel)) as f:
        return f.read()


# ---- 1. nothing changed for the eight stages -------------------------------------------------------------------------
def load(path, name):
    import importlib.util
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


# The version without the stage second_model is made from the present one by taking the change back.
CHANGE = [                                          # (text now, text before)
    ('CUBLAS_SUM = "eed0135c927e2ec43de735b1ecce4a4ba61fb671117c7d7d70bf41e22bba39b7"',
     'CUBLAS_SUM = "64a4f7b5090258072216bbaf694d7e2b71f31801805df145e4d31de0ff97a553"'),
    ('"adjoint",\n          "second_model")\n', '"adjoint")\n'),
    ('"defect", "adjoint", "second_model")       # they', '"defect", "adjoint")       # they'),
    ("""("adjoint/adjoint_defect.py",),
               # Its one library function is the modulus at orbit/suprema.py:107 (called from adjoint/second_model.py:213).
               # Line 249 of that file belongs to the stage defect: here it gives the note "no call was seen".
               "second_model": ("orbit/suprema.py",)}
STRICT_STAGES = ("second_model",)      # here a complex product, quotient or reciprocal too must have a line in TABLE
""", """("adjoint/adjoint_defect.py",)}
"""),
    ('''def not_listed(book):
    """The complex products, quotients and reciprocals at lines that TABLE does not name (functions: status U)."""
    return ["the line %s:%d (%s) is not in the table" % (e["file"], e["line"], e["kind"]) for e in book.values()
            if e["kind"] in ARITHMETIC and not any(lo <= e["line"] <= hi and (isinstance(needs, str) or e["kind"] in needs)
                                                   for lo, hi, needs, _ in TABLE.get(e["file"], ()))]


''', ""),
    ('    here += not_listed(result["book"]) if stage in STRICT_STAGES else []\n', "")]


def test_old_stages():
    with open(os.path.join(HERE, "functions_checked.py"), encoding="utf-8") as f:
        text = f.read()
    for now, before in CHANGE:
        check(text.count(now) == 1, "the text of the change was not found once: " + now[:60])
        text = text.replace(now, before)
    raw = text.encode()
    check(hashlib.sha256(raw).hexdigest() == "84d743846af3ebef93bab8935905d998988c8154503c61451c89bd6c0e1fc2d9",
          "the text before the change is not the version with the checksum 84d74384...")
    old_path = os.path.join(TMP, "functions_checked_before.py")
    with open(old_path, "wb") as f:
        f.write(raw)
    shutil.copyfile(os.path.join(HERE, "cublas_checked.py"), os.path.join(TMP, "cublas_checked.py"))
    O = load(old_path, "functions_checked_before")

    def pieces(text):
        out = {}
        for node in ast.parse(text).body:
            name = getattr(node, "name", None) or (ast.unparse(node.targets[0]) if isinstance(node, ast.Assign) else
                                                   "line " + ast.unparse(node)[:60])
            out[name] = ast.dump(node)
        return out
    with open(os.path.join(HERE, "functions_checked.py")) as f:
        new = pieces(f.read())
    old = pieces(raw.decode())
    differ = sorted(k for k in set(old) | set(new) if old.get(k) != new.get(k))
    check(differ == ["CUBLAS_SUM", "FMA_STAGES", "STAGES", "STAGE_FILES", "STRICT_STAGES", "not_listed", "unit_problems"],
          "other parts of the script differ: %s" % differ)
    check(O.STAGES == EIGHT and F.STAGES == EIGHT + (NEW,), "STAGES")
    check(O.COUNT_STAGES == F.COUNT_STAGES and F.FMA_STAGES == O.FMA_STAGES + (NEW,), "COUNT_STAGES, FMA_STAGES")
    check({k: v for k, v in F.STAGE_FILES.items() if k != NEW} == O.STAGE_FILES, "STAGE_FILES")
    n = 0
    for rel in list(O.TABLE) + ["adjoint/second_model.py", "?"]:
        for line in range(0, 900):
            for kind in O.OPS:
                n += 1
                if O.settings(rel, line, kind) != F.settings(rel, line, kind):
                    check(False, "settings differ at %s:%d %s" % (rel, line, kind))
    # verdicts on units, also with an unlisted complex product: the same for the eight, a problem only for the new one
    entry = dict(file="orbit/box.py", line=77, kind="cmul", status="B", entries=2, n=[2, 0, 0, 0, 0, 0], planted=1,
                 refused=1)
    failed = dict(entry, file="orbit/suprema.py", line=107, kind="modulus", n=[1, 0, 0, 1, 0, 0])
    base = dict(problems=[], free={"a:1 mul": [1, 8, 0]}, arb={"bad": [], "checked": 2}, different=[], missing=[],
                compared=1, one_stream=True, events=[0], ops=[1])
    for book in ({}, {"k": entry}, {"k": failed}, {"k": entry, "l": failed}):
        for change in ({}, {"different": ["x"]}, {"missing": ["x"]}, {"compared": 0}, {"problems": ["p"]},
                       {"one_stream": False}, {"arb": {"bad": ["b"], "checked": 0}}, {"free": {}}):
            result = dict(base, book=book, **{})
            result.update(change)
            for stage in EIGHT:
                check(O.unit_problems(stage, "u", result) == F.unit_problems(stage, "u", result), "verdict " + stage)
            more = [t for t in F.unit_problems(NEW, "all", result) if "box.py:77 (cmul) is not in the table" in t]
            check(len(more) == (entry in book.values()), "an unlisted complex product: %s" % more)
    print("1. the eight stages: every top-level piece of the script but %s is the same; %d places and kinds have the "
          "same need; 256 verdicts on made-up units equal" % (", ".join(differ), n))


# ---- 2. the stage in the program, the listed line, its need ----------------------------------------------------------
def test_facts():
    from nsorbit.driver.stages import BY_NAME
    s = BY_NAME[NEW]
    check((s.cards, s.env, s.fma_products, s.monitor, s.deterministic, s.reads)
          == (1, "plain", True, (), False, ("format",)), "the stage in driver/stages.py: %s" % (s,))
    lines = text_of("orbit/suprema.py").split("\n")
    check(lines[106].strip() == "bound = x[0].abs() + x[1].abs() + x[2]", "line 107: " + lines[106])
    calls = [i + 1 for i, line in enumerate(text_of("adjoint/second_model.py").split("\n")) if "cell_suprema(" in line]
    check(calls == [213], "cell_suprema is called at %s" % calls)
    # The need of line 107.  All roundings that can make the result smaller, in units of the power of the modulus:
    # two sums (2), square, weight and at most nine sums of squares under the root (11/2), the root (1), the product
    # with the multiplicities over K keys (K + 1), the factor of the node (1), riesz (1 + 1e-9) formed (1), its product
    # and the sum with 1e-140 (2).  1 + 1e-9 is a double (its own rounding is in the number used here).
    reserve = Fraction(1 + 1e-9)
    need = Fraction(1, 10 ** 10)
    for keys in (2000, 40401):
        count = 2 + 6 + 1 + keys + 1 + 1 + 1 + 2
        lost = (1 - need) * (1 - Fraction(1, 2 ** 53)) ** count
        check(reserve * lost >= 1, "a modulus error of 1e-10 is not paid with %d keys" % keys)
        room = 1 - 1 / (reserve * (1 - Fraction(1, 2 ** 53)) ** count)
        check(room > Fraction(98, 10 ** 11), "the room with %d keys is %.4g" % (keys, float(room)))
        print("   need of line 107 with %d keys: up to %.6g relative would be paid, listed 1e-10, applied 2^-45 = %.3g"
              % (keys, float(room), F.settings("orbit/suprema.py", 107, "modulus")["lim"]))
    got = F.settings("orbit/suprema.py", 107, "modulus")
    check(got["status"] == "B" and got["lim"] == 2.0 ** -45 and got["loss"] == 3.0, "settings of line 107: %s" % got)
    print("2. driver/stages.py: one card, env plain, fma products, no monitor; line 107 and its need")


# ---- 3. the whole flow with stand-ins ---------------------------------------------------------------------------------
STACK = []


class Op:
    def __init__(self, name, impl):
        self.overloadpacket = type("packet", (), {"__name__": name})()
        self.impl = impl

    def __call__(self, *args):
        if not STACK:
            return self.impl(*args)
        mode = STACK.pop()
        try:
            return mode.checker.dispatch(mode, self, args, {})
        finally:
            STACK.append(mode)


class Mode:
    def __init__(self, checker):
        self.checker = checker

    def __enter__(self):
        STACK.append(self)

    def __exit__(self, *exc):
        STACK.pop()


class T(np.ndarray):
    """A NumPy array with the methods of PyTorch that cell_suprema uses."""
    def abs(self):
        return OPS["abs"](self)

    def sqrt(self):
        return OPS["sqrt"](self)

    def __pow__(self, p):
        return OPS["pow"](self, p)

    def view(self, *shape):
        return self.reshape(shape) if isinstance(shape[0], int) else np.ndarray.view(self, *shape)

    def amax(self, axes):
        return np.max(np.asarray(self), axis=axes).view(T)


def as_t(x):
    return np.ndarray.view(np.asarray(x), T)


FAULT = {"abs": None}


def modulus(z):
    out = np.abs(np.asarray(z))
    if FAULT["abs"] is not None and np.iscomplexobj(z):
        out.reshape(-1)[7] *= 1 + FAULT["abs"]
    return as_t(out)


OPS = {"abs": Op("abs", modulus), "sqrt": Op("sqrt", lambda a: as_t(np.sqrt(np.asarray(a)))),
       "pow": Op("pow", lambda a, p: as_t(np.asarray(a) * np.asarray(a))),
       "exp": Op("exp", lambda a: as_t(np.exp(np.asarray(a)))),
       "mul": Op("mul", lambda a, b: as_t(np.asarray(a) * np.asarray(b)))}


class Angle(float):
    def __rmul__(self, n):
        return Angle(n * float(self))

    def cos(self):
        return math.cos(self)


def piece(rel, names, space):
    """Functions and constants of a file of the program, with its own path and line numbers."""
    path = os.path.join(PACKAGE, rel)
    for node in ast.parse(text_of(rel)).body:
        name = getattr(node, "name", None) or (node.targets[0].id if isinstance(node, ast.Assign) else None)
        if name in names:
            exec(compile(ast.Module([node], []), path, "exec"), space)
    return space


def require(ok, what):
    if not ok:
        raise RuntimeError(what)


FIELD_RNG = np.random.default_rng(778)
KEYS = np.array([[0, 0], [1, 0], [1, 1], [2, -1], [0, 3]])
VALUES = {}
for slot in (0, 1, 2):
    h = (FIELD_RNG.normal(size=(12, 1, 5)) + 1j * FIELD_RNG.normal(size=(12, 1, 5))) * 10.0 ** FIELD_RNG.integers(-9, 1, 5)
    low = h * 2.0 ** -55 * FIELD_RNG.uniform(-1, 1, h.shape)
    VALUES[slot, ()] = [(0, [as_t(h), as_t(low), as_t(np.abs(h) * 2.0 ** -90)])]
sup = piece("orbit/suprema.py", ("Q_WEIGHTED", "cell_suprema"), dict(
    np=np, require=require, on_card=as_t, up_double=lambda v: float(v) * (1 + 2.0 ** -50),
    covering_radius=lambda n: Angle(0.05), working_precision=lambda p: contextlib.nullcontext(),
    slot_values=lambda grid, fam: VALUES,
    tables=types.SimpleNamespace(PRECISION=200, exact_arb=float, gauss_nodes=lambda a, b, n: ([a + (b - a) * (i + .5) / n
                                                                                             for i in range(n)],)),
    torch=types.SimpleNamespace(float64=np.float64, zeros=lambda s, dtype, device: as_t(np.zeros(s)),
                                maximum=lambda a, b: as_t(np.maximum(a, b)))))


def largest():
    grid = types.SimpleNamespace(dry=False, i=0, j=0, N=(4, 3), nt=4, slab=(0, 4), cache={}, par={"L0": 25., "rc": 50.},
                                 t_cells=[(.25, .5)], x_cells=[(.0, .5)], keys=KEYS)
    acc = {}
    sup["cell_suprema"](grid, dict(fam=dict(vel_keys=np.arange(5), n_fields=1), d_power=1, r_power=0, degree=(3, 3)),
                        acc, 0)
    return float(np.asarray(acc[False, (), 0]).max())


extra = {"call": None}                              # an operation planted at a line of adjoint/second_model.py


def planted(kind, line):
    space = {"ops": OPS}
    exec(compile("\n" * (line - 1) + "def more(*a): return ops['%s'](*a)" % kind,
                 os.path.join(PACKAGE, "adjoint", "second_model.py"), "exec"), space)
    return space["more"]


decimal = piece("adjoint/second_model.py", ("_upper_decimal",), {})["_upper_decimal"]


def distance(base_state, second, w0):
    if extra["call"]:
        extra["call"]()
    d_0 = min(largest(), 1e3)
    number = lambda v: types.SimpleNamespace(upper=lambda: v)
    names = ("d_grad", "d_laplacian", "d_0", "d_0_agmon", "grad_mean", "laplacian_mean", "eps", "eps_half")
    return {name: decimal(number(d_0 * (1 + k))) for k, name in enumerate(names[:2] + ("",) + names[3:]) if name} \
        | {"d_0": decimal(number(d_0))}


stage = types.ModuleType("nsorbit.adjoint.second_model_stage")
stage.__dict__.update(Fraction=Fraction, prepare_process=lambda: None, field_on_card=lambda x: x,
                      without_pressure=lambda x: x, second_model_distance=distance)
piece("adjoint/second_model_stage.py", ("units", "run"), stage.__dict__)

DATA = os.path.join(TMP, "data")
os.makedirs(DATA)
with open(os.path.join(DATA, "numbers.json"), "w") as f:
    f.write("{}")
installed = []
stream = types.SimpleNamespace(cuda_stream=0)
torch = types.ModuleType("torch")
torch.cuda = types.SimpleNamespace(is_available=lambda: True, current_stream=lambda: stream, default_stream=lambda: stream,
                                   max_memory_allocated=lambda: 0, empty_cache=lambda: None)
torch.backends = types.SimpleNamespace(cuda=types.SimpleNamespace(matmul=types.SimpleNamespace(allow_tf32=False)))
flint = types.ModuleType("flint")
flint.ctx = types.SimpleNamespace(prec=0)
products = types.ModuleType("nsorbit.arith.fma_products")
products.install = lambda: installed.append(1)
data = types.ModuleType("nsorbit.data")
data.open_data = lambda root: types.SimpleNamespace(root=root, params={"w0": "3/2"}, half_domain=lambda name, decay: name)
sys.modules.update({"torch": torch, "flint": flint, "nsorbit.arith.fma_products": products, "nsorbit.data": data,
                    "nsorbit.adjoint.second_model_stage": stage})
C.card_facts = lambda t: None
C.other_versions = lambda t: []
C.memory_state = lambda t: C.SOUND_MEMORY
C.prepare_card = lambda job: (torch, None)
F.build_card_library = lambda *a: None
F.self_test = lambda *a: []
F.TorchArrays = lambda t: F.NumpyArrays()
F.function_recorder = Mode


def second_init(self):                              # mpmath: the module flint here is a stand-in
    import mpmath
    self.flint, self.mp, self.name = None, mpmath, "mpmath (1300 bits)"


F.Second.__init__ = second_init


def start_unit(*args):
    out = io.StringIO()
    try:
        with contextlib.redirect_stdout(out):
            code = F.run_unit(*args)
    except Exception as e:                          # in the job this is a process of its own that ends with a traceback
        print("the process of the unit ends: %s: %s" % (type(e).__name__, e))
        return 1, None
    result = None
    for line in out.getvalue().splitlines():
        if line.startswith(F.MARK):
            result = json.loads(line[len(F.MARK):])
        else:
            print(line)
    return code, result


F.start_unit = start_unit


def made_work(name, change=None, relist=True):
    """A WORK folder written by the program's own store; change: edits the stored summary."""
    from nsorbit.driver.store import DONE, Store, file_checksum, package_checksum
    work = os.path.join(TMP, name)
    os.makedirs(work)
    store = Store(work, NEW, "all")
    FAULT["abs"], extra["call"] = None, None
    stage.run(types.SimpleNamespace(data=data.open_data(DATA), params={"w0": "3/2"}, store=store), "all")
    store.put("read", summary={"read": {"numbers.json": file_checksum(os.path.join(DATA, "numbers.json"))},
                               "package": package_checksum()})
    store.close_unit(NEW, "all")
    folder = os.path.join(work, NEW, "all")
    if change:
        with open(os.path.join(folder, "distance.json")) as f:
            stored = json.load(f)
        change(stored)
        with open(os.path.join(folder, "distance.json"), "w") as f:
            json.dump(stored, f, indent=1, sort_keys=True)
        if relist:
            with open(os.path.join(folder, DONE)) as f:
                listed = json.load(f)
            listed["distance.json"] = file_checksum(os.path.join(folder, "distance.json"))
            with open(os.path.join(folder, DONE), "w") as f:
                json.dump(listed, f)
    return work


def flow(work, fault=None, call=None):
    FAULT["abs"], extra["call"] = fault, call
    out = io.StringIO()
    with contextlib.redirect_stdout(out):
        code = F.arguments([DATA, work, PROGRAM, "--stage", NEW])
    FAULT["abs"], extra["call"] = None, None
    return code, out.getvalue()


def test_flow():
    good = made_work("good")
    with open(os.path.join(good, NEW, "all", "distance.json")) as f:
        stored = json.load(f)
    check(len(stored) == 8 and all(Fraction(v) > 0 for v in stored.values()), "the made-up stored result")
    code, out = flow(good)
    print("\n".join("   | " + line for line in out.splitlines() if line and "folder" not in line))
    last = "FUNCTIONS CHECKED AND PASSED for stage second_model, 1 of 1 units (all to all): 6 calls, 360 arguments"
    check(code == 0 and last in out and "PROBLEM" not in out, "an honest run does not pass")
    check("orbit/suprema.py:107 modulus (cell_suprema) [B]  calls 6, arguments 360" in out
          and "planted 1, refused 1" in out, "line 107 in the report")
    check("files compared 1, different 0" in out and "THIS IS NOT THE WHOLE STAGE" not in out, "the comparison")
    check(len(installed) == 1, "the program's own products are installed once: %d" % len(installed))
    check([line for line in out.splitlines() if "no call was seen" in line]
          == ["note: no call was seen at orbit/suprema.py:249 (pow)"], "the notes on lines not seen")

    def refused(what, work, *wanted, **fault):
        code, out = flow(work, **fault)
        ok = code == 1 and "FUNCTIONS NOT SETTLED" in out and "CHECKED AND PASSED" not in out
        check(ok and all(w in out for w in wanted), "%s: exit %s\n%s" % (what, code, out))
        if ok:
            print("   refused: %-62s %s" % (what, [x for x in out.splitlines() if x.startswith("PROBLEM")][0][:130]))

    # a wrong modulus.  2^-44 is twice the limit that is applied, far below the 1e-10 that line 107 allows
    refused("one modulus wrong by 2^-44", good, "orbit/suprema.py:107 modulus: 6 entries fail", fault=2.0 ** -44)
    refused("one modulus wrong by 1e-9", good, "orbit/suprema.py:107 modulus: 6 entries fail", fault=1e-9)
    refused("one modulus not a number", good, "the unit did not finish", fault=math.nan)
    r, z = as_t(np.linspace(.1, .9, 9)), as_t(np.linspace(.1, .9, 9) * (1 + 2j))
    line = "the line adjoint/second_model.py:190 (%s) is not in the table"
    refused("an unlisted function (exp)", good, line % "exp", call=lambda f=planted("exp", 190): f(r))
    refused("an unlisted modulus", good, line % "modulus", call=lambda f=planted("abs", 190): f(z))
    refused("an unlisted complex product", good, line % "cmul", call=lambda f=planted("mul", 190): f(z, z))
    code, _ = flow(good, call=lambda f=planted("abs", 190): f(r))
    check(code == 0, "the absolute value of real numbers is no library function")

    def next_double(d):
        v = float(Fraction(d["d_0"]))
        d["d_0"] = str(Fraction("%.17e" % math.nextafter(v, math.inf)))
    for what, change, wanted in (
            ("stored d_0 moved to the next double", next_double, "differs from the run: second_model/all/distance.json: d_0"),
            ("a stored number missing", lambda d: d.pop("eps"), "differs from the run: second_model/all/distance.json: eps"),
            ("a stored number more", lambda d: d.update(more="1"), "differs from the run: second_model/all/distance.json: more")):
        refused(what, made_work(what.replace(" ", "_"), change), wanted)
    refused("stored file not the one of the list DONE", made_work("unlisted", next_double, relist=False),
            "differs from the file of the run")
    gone = made_work("gone")
    os.remove(os.path.join(gone, NEW, "all", "distance.json"))
    refused("stored file missing", gone, "not there: ")
    print("3. the whole flow with stand-ins: an honest run passes, every planted fault is refused")


test_old_stages()
test_facts()
source, LIBRARY = os.path.join(TMP, "host.cpp"), os.path.join(TMP, "host.so")
with open(source, "w") as f:
    f.write(F.kernel_source(False, False))
subprocess.run([shutil.which("clang++") or "g++", "-std=c++17", "-O2", "-ffp-contract=off", "-shared", "-fPIC", "-o",
                LIBRARY, source], check=True, capture_output=True)


class Host(F.HostRunner):
    other_streams = 0

    def __init__(self, *ignored):
        super().__init__(LIBRARY)


F.CardRunner = Host
test_flow()
print("\nNOT TESTED HERE: a card, nvcc, PyTorch, python-flint, the first sweep and lines 157-235 of second_model.py.")
print("FAILED: %d" % len(bad) if bad else "ALL TESTS PASSED")
sys.exit(1 if bad else 0)
