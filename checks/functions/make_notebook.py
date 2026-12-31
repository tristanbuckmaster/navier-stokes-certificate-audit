"""Makes function_check_madeup.ipynb: the unit flow of functions_checked.py on any NVIDIA card, with a made-up program
and made-up data.

    python3 make_notebook.py [folder of functions_checked.py] [folder of cublas_checked.py]

The two scripts are taken byte for byte (their sums are fixed below and checked again in the notebook).  All other
text of the notebook is in this file.  Nothing of the program that the scripts were written for is read or copied.
"""
import hashlib
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
SUMS = {"functions_checked.py": "6b1d0ecd33a8df38088d87f9a85b076fed917c05cead092fa9cad6bad11e3cfe",
        "cublas_checked.py": "eed0135c927e2ec43de735b1ecce4a4ba61fb671117c7d7d70bf41e22bba39b7"}
FOLDERS = {"functions_checked.py": sys.argv[1] if len(sys.argv) > 1 else HERE,
           "cublas_checked.py": sys.argv[2] if len(sys.argv) > 2 else HERE}

INTRO = """\
# The unit flow of `functions_checked.py` on an NVIDIA card, with made-up data

The script recomputes units of a program and tests every value of the card's library functions on the way. This
notebook tries **the code of that check**, not any result: the program and all numbers here are made up.

**To run:** Runtime > Change runtime type > a GPU, then Runtime > Run all. No input, no Drive, no account. It installs
`python-flint` and nothing else. The last cell prints a table and a verdict.

* `functions_checked.py` and `cublas_checked.py` are written to disk unchanged; their sums are checked.
* The made-up program has the interface that the script asks for, and its calls stand at line numbers that are in the
  script's table.
* The script demands Python 3.13 and the exact versions of another machine. A short wrapper, shown in full below,
  gets round that. It is used for the first process only; the process of each unit runs without it.
"""

SETUP = r'''
import glob, hashlib, json, os, shutil, subprocess, sys, time

TOP = os.path.abspath("fc_test")
shutil.rmtree(TOP, ignore_errors=True)
for name in ("scripts", "program", "data", "tmp"):
    os.makedirs(os.path.join(TOP, name))
try:
    import flint
except ImportError:
    subprocess.run([sys.executable, "-m", "pip", "install", "-q", "python-flint"])
if shutil.which("nvcc") is None:
    for folder in sorted(glob.glob("/usr/local/cuda*/bin")):
        if os.path.isfile(os.path.join(folder, "nvcc")):
            os.environ["PATH"] += os.pathsep + folder
            break
if shutil.which("nvidia-smi") is None:
    print("PROBLEM: no NVIDIA card in this runtime. Choose Runtime > Change runtime type > a GPU, then Run all again.")
elif shutil.which("nvcc") is None:
    print("PROBLEM: no nvcc (the CUDA compiler) in this runtime: the check cannot be built here; items below will say NOT OK.")

NOTEBOOK_STARTED = time.time()
ROWS = []                      # the table: item, wanted, seen, OK or NOT OK


def row(item, wanted, seen, ok):
    ROWS.append((item, wanted, seen, "OK" if ok else "NOT OK"))
    print("\n>>> %s | wanted: %s | seen: %s | %s" % ROWS[-1])


def path(*parts):
    return os.path.join(TOP, *parts)


def run(name, *command, env=None, timeout=400):
    """One process with Python -B; output and errors are printed and kept. Returns (exit code, output, errors)."""
    tmp = path("tmp", name)
    os.makedirs(tmp)
    started = time.time()
    try:
        p = subprocess.run([sys.executable, "-B", *command], capture_output=True, text=True, timeout=timeout,
                           stdin=subprocess.DEVNULL, env={**os.environ, "TMPDIR": tmp, **(env or {})})
        code, out, err = p.returncode, p.stdout, p.stderr
    except subprocess.TimeoutExpired as e:
        text = lambda x: x.decode(errors="replace") if isinstance(x, bytes) else x or ""
        code, out, err = "none (stopped after %d s)" % timeout, text(e.stdout), text(e.stderr)
    for ending, text in (("out", out), ("err", err)):
        with open(path("tmp", name + "." + ending), "w") as f:
            f.write(text)
    print(out)
    if err.strip():
        print("--- errors:\n" + err[-6000:])
    print("@@EXIT %s   (%.0f s)" % (code, time.time() - started))
    return code, out, err


def last_line(out, start):
    found = [x for x in out.splitlines() if x.startswith(start)]
    return found[-1] if found else "no line " + start


for command in (["nvidia-smi"], ["nvcc", "--version"], [sys.executable, "--version"]):
    try:
        print(subprocess.run(command, capture_output=True, text=True).stdout)
    except OSError as e:
        print("NOT THERE:", e)
'''

SUM_CHECK = r'''
WANTED_SUMS = %s
for name, wanted in WANTED_SUMS.items():
    with open(path("scripts", name), "rb") as f:
        seen = hashlib.sha256(f.read()).hexdigest()
    row("sum of " + name, wanted[:16] + "...", seen[:16] + "...", seen == wanted)
CHECK, WRAPPED = path("scripts", "functions_checked.py"), path("scripts", "run_here.py")
''' % json.dumps(SUMS, indent=4)

WRAPPER = r'''
"""Starts functions_checked.py, unchanged, on a machine that is not the one it was written for.

It does three things and prints a line WRAPPER for each:
1. Python before 3.13 has no math.fma. It is taken from the C library (one rounding, the same errors raised).
   Only the self-test uses it, for the formulas that the kernel is compared with.
2. Versions that differ from the wanted ones are printed and let through. In a real job they stop it with exit 2.
3. If the card has no error correction, its state is printed and let through. In a real job this stops it with exit 1.
The process of each unit is started by the script itself, without this wrapper.
"""
import ctypes
import ctypes.util
import math
import os
import runpy
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
if not hasattr(math, "fma"):
    c_fma = ctypes.CDLL(ctypes.util.find_library("m")).fma
    c_fma.argtypes, c_fma.restype = [ctypes.c_double] * 3, ctypes.c_double

    def fma(a, b, c):
        r = c_fma(a, b, c)
        if r - r != 0:                                   # not finite
            if r != r and not (a != a or b != b or c != c):
                raise ValueError("invalid operation in fma")
            if r == r and math.isfinite(a) and math.isfinite(b) and math.isfinite(c):
                raise OverflowError("overflow in fma")
        return r

    e = 2.0 ** -53
    assert fma(1 + 2 * e, 1 + 2 * e, -(1 + 4 * e)) == 4 * e * e       # a product rounded first would give 0
    math.fma = fma
    print("WRAPPER: math.fma comes from the C library", flush=True)

sys.path.insert(0, HERE)
import cublas_checked as C

asked_versions, asked_memory = C.other_versions, C.memory_state


def other_versions(torch):
    for text in asked_versions(torch):
        print("WRAPPER: let through here, refused in a real job: " + text, flush=True)
    return []


def memory_state(torch):
    state = asked_memory(torch)
    if state != C.SOUND_MEMORY and state[1] in ("0", "[N/A]", "[Not Supported]"):
        print("WRAPPER: let through here, refused in a real job: error correction %s, errors %s" % state, flush=True)
        return C.SOUND_MEMORY
    return state


C.other_versions, C.memory_state = other_versions, memory_state
script = os.path.join(HERE, "functions_checked.py")
sys.argv = [script] + sys.argv[1:]
runpy.run_path(script, run_name="__main__")
'''

PROGRAM = r'''
# The made-up program. A dictionary {line: text} puts a call at a line number that the script's table knows.
FILES = {}
FILES["driver/environment.py"] = """
FIXED_ENV = {"OMP_NUM_THREADS": "1", "PYTHONDONTWRITEBYTECODE": "1"}
COUNT_ENV = {"PYTHONDONTWRITEBYTECODE": "1"}
PRECISION_PREFIXES = ("MADEUP_PRECISION_",)
COMPILER_PREFIXES = ("MADEUP_COMPILER_",)
"""
FILES["driver/store.py"] = """
import hashlib, os
DONE = "DONE"


def encode(x):
    return x


def file_checksum(path):
    with open(path, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


def package_checksum():
    top = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    names = sorted(os.path.relpath(os.path.join(d, n), top) for d, _, ns in os.walk(top) for n in ns)
    text = "".join(n + file_checksum(os.path.join(top, n)) for n in names)
    return hashlib.sha256(text.encode()).hexdigest()
"""
FILES["driver/stages.py"] = """
import collections, importlib
Stage = collections.namedtuple("Stage", "name units run fma_products env")


def target(spec):
    where, what = spec.split(":")
    return vars(importlib.import_module(where))[what]


def stage(name, fma, env):
    return Stage(name, "nsorbit.units:units_" + name, "nsorbit.units:run_" + name, fma, env)


BY_NAME = {s.name: s for s in (
    stage("bounds_second_model", False, "count"), stage("holds", False, "count"), stage("cell_models", False, "count"),
    stage("defect_projected", True, "plain"), stage("norms", True, "plain"), stage("defect", True, "plain"),
    stage("ranges", False, "plain"), stage("adjoint", True, "plain"))}
"""
FILES["data/__init__.py"] = """
import json, os


class Data:
    def __init__(self, root):
        self.root = root
        with open(os.path.join(root, "params.json")) as f:
            self.params = json.load(f)


def open_data(root):
    return Data(root)
"""
FILES["arith/build.py"] = """
import ctypes, hashlib, os, subprocess
import torch
KERNELS = os.path.join(os.path.dirname(os.path.abspath(__file__)), "kernels")
folder = None


def set_build_dir(path):
    global folder
    folder = path
    os.makedirs(path, exist_ok=True)


def compile_source(source):
    major, minor = torch.cuda.get_device_capability()
    arch = "sm_90a" if (major, minor) == (9, 0) else "sm_%d%d" % (major, minor)
    flags = ["-O3", "-arch=" + arch, "-fmad=false", "-shared", "-Xcompiler", "-fPIC"]
    with open(os.path.join(KERNELS, "exact_arith.cuh")) as f:
        key = hashlib.sha256((" ".join(flags) + source + f.read()).encode()).hexdigest()[:24]
    so, cu = os.path.join(folder, key + ".so"), os.path.join(folder, key + ".cu")
    if not os.path.isfile(so):
        with open(cu, "w") as f:
            f.write(source)
        subprocess.run(["nvcc", *flags, "-I", KERNELS, "-o", so, cu], check=True)
    return ctypes.CDLL(so)
"""
FILES["arith/kernels/exact_arith.cuh"] = """
#pragma once
/* a + b = s + e and a b = p + e, exactly */
__device__ __forceinline__ void sum_exact(double a, double b, double &s, double &e) {
    s = __dadd_rn(a, b);
    double t = __dsub_rn(s, a);
    e = __dadd_rn(__dsub_rn(a, __dsub_rn(s, t)), __dsub_rn(b, t));
}
__device__ __forceinline__ void prod_exact(double a, double b, double &p, double &e) {
    p = __dmul_rn(a, b);
    e = __fma_rn(a, b, -p);
}
"""
FILES["arith/fma_products.py"] = """
import os
import torch
from torch.utils._python_dispatch import TorchDispatchMode
REFUSED = ()


def batched_product(a, b):
    raise NotImplementedError("not part of the made-up program")


class WrongCard(TorchDispatchMode):
    # plays a card whose hypot errs at one entry; it lies outside the recorder, so the recorder sees the wrong value
    def __torch_dispatch__(self, func, types, args=(), kwargs=None):
        out = func(*args, **(kwargs or {}))
        if func.overloadpacket.__name__ == "hypot":
            out = out.clone()
            out[17] = out[17] * (1 + 2.0 ** -40)
        return out


def install():
    # called at the start of a unit of the "plain" stages, before the recorder is entered
    if os.environ.get("MADEUP_FAULT") == "wrong_hypot":
        WrongCard().__enter__()
"""
FILES["arith/range_monitor_torch.py"] = {
    1: "import contextlib",
    2: "import torch",
    3: "from torch.utils._python_dispatch import TorchDispatchMode",
    4: "COUNT = {'ops': 0, 'events': None}",
    360: "def report():",
    361: "    events = COUNT['events']",
    362: "    return {'range_ops': COUNT['ops'], 'range_events': 0 if events is None else int(events.item())}",
    370: "class Monitor(TorchDispatchMode):",
    371: "    def __torch_dispatch__(self, func, types, args=(), kwargs=None):",
    372: "        out = func(*args, **(kwargs or {}))",
    373: "        if torch.is_tensor(out) and out.is_cuda and out.dtype in (torch.float64, torch.complex128) and out.numel():",
    374: "            self.watch(out)",
    375: "        return out",
    377: "    def watch(self, out):",
    378: "        COUNT['ops'] += 1",
    379: "        if out.is_complex():",
    380: "            size = self.modulus(out)",
    381: "            far = torch.logical_or(size > 2.0 ** 900, torch.logical_and(size < 2.0 ** -900, size > 0))",
    382: "        else:",
    383: "            size = out.abs()",
    385: "            far = torch.logical_and(torch.log2(size).abs() > 900, size > 0)",
    386: "        n = far.sum()",
    387: "        COUNT['events'] = n if COUNT['events'] is None else COUNT['events'] + n",
    393: "    def modulus(self, out):",
    394: "        return out.abs()",
    400: "@contextlib.contextmanager",
    401: "def state(on, numpy_raise=True):",
    402: "    with (Monitor() if on else contextlib.nullcontext()):",
    403: "        yield"}
FILES["bounds/second_model_suprema.py"] = {
    1: "import torch",
    211: "def f_acos(x): return torch.acos(x)",
    213: "def f_cos(x): return torch.cos(x)",
    373: "def f_sin(x): return torch.sin(x)"}
FILES["holds/covers.py"] = {
    1: "import torch",
    198: "def f_quotients(a, b): return a / b + torch.reciprocal(b)",
    205: "def f_root(z): return torch.sqrt(z)",
    210: "def f_cosh(x): return torch.cosh(x)",
    211: "def f_sin_cos(z): return torch.sin(z) + torch.cos(z)"}
FILES["models/cell_models.py"] = {
    1: "import torch",
    149: "def f_modulus(z): return z.abs()",
    227: "def f_log(x): return torch.log(x)",
    235: "def f_exp(x): return torch.exp(x)",
    237: "def f_product(z, w): return z * w",
    284: "def f_log1p(x): return torch.log1p(x)",
    426: "def f_angle(z): return torch.angle(z)",
    429: "def f_asin(x): return torch.asin(x)",
    486: "def f_pow(x): return x ** 0.3",
    707: "def f_turn(x): return torch.exp(1j * x)"}
FILES["defect/projected.py"] = {
    1: "import torch",
    158: "def f_one_over(z): return torch.reciprocal(z)",
    166: "def f_log(x): return torch.log(x)",
    171: "def f_product(z, w): return z * w",
    180: "def f_cosh(x): return torch.cosh(x)",
    181: "def f_sin(z): return torch.sin(z)",
    182: "def f_cos(z): return torch.cos(z)",
    214: "def f_angle(z): return torch.angle(z)",
    218: "def f_quotient(z, w): return z / w",
    244: "def f_turn(x): return torch.exp(1j * x)",
    270: "def f_exp(x): return torch.exp(x)",
    381: "def f_hypot(x, y): return torch.hypot(x, y)",
    387: "def f_tan(x): return torch.tan(x)",
    399: "def f_log1p(x): return torch.log1p(x)",
    444: "def f_modulus(z): return z.abs()",
    697: "def f_circle(x): return torch.sin(x) + torch.cos(x)"}
FILES["adjoint/norms.py"] = {
    1: "import torch",
    43: "def multiply_(z, w): z.mul_(w)                  # in place, complex by complex",
    44: "def square_(z): z.mul_(z)                       # in place, both factors are the result's own memory",
    45: "def by_real_(z, x): z.mul_(x)                   # in place, complex by real",
    54: "def modulus_into(z, x): torch.abs(z, out=x)     # out=",
    179: "def cube_root_(x): x.pow_(1 / 3)                # in place",
    200: "def plain_(x, y): x.add_(y).sqrt_().div_(3.0)   # in place, only for the book of plain operations"}
FILES["units.py"] = """
import os
import numpy as np
import torch
from nsorbit.adjoint import norms
from nsorbit.arith import range_monitor_torch as monitor
from nsorbit.bounds import second_model_suprema as second
from nsorbit.defect import projected
from nsorbit.holds import covers
from nsorbit.models import cell_models as cells


def inputs(ctx):
    with np.load(os.path.join(ctx.data.root, "grid.npz")) as f:
        return [torch.as_tensor(f[k], device="cuda") for k in ("x", "y")]


def host(t):
    return t.cpu().numpy()


def none(ctx):
    return []


units_holds = units_defect = units_ranges = units_adjoint = none
run_holds = run_defect = run_ranges = run_adjoint = None


def units_bounds_second_model(ctx):
    return ["second-0"]


def run_bounds_second_model(ctx, unit):
    x, y = inputs(ctx)
    with monitor.state(True):
        table = second.f_acos(x) + second.f_cos(y)
    ctx.store.put("table", {"table": host(table)}, monitor.report())


def units_cell_models(ctx):
    return ["cells-0", "cells-1"]


def run_cell_models(ctx, unit):
    x, y = inputs(ctx)
    before, _ = ctx.store.get("bounds_second_model", "second-0", "table")
    table = torch.as_tensor(before["table"], device="cuda")
    total, ctotal = torch.zeros_like(x), torch.zeros_like(torch.complex(x, y))
    with monitor.state(True):
        for k in range(ctx.params["rounds"]):
            u = x * (1 - (k + int(unit[-1])) / 64)
            z, w = torch.complex(u, y), torch.complex(y + 1, u)
            for f in (cells.f_log, cells.f_exp, cells.f_log1p, cells.f_asin, cells.f_pow, covers.f_cosh,
                      second.f_acos, second.f_cos, second.f_sin):
                total = total + f(u)
            total = total + cells.f_modulus(z) + cells.f_angle(z)
            for f in (covers.f_root, covers.f_sin_cos):
                ctotal = ctotal + f(z)
            ctotal = ctotal + cells.f_product(z, w) + covers.f_quotients(z, w) + cells.f_turn(u)
        total = total + table
    summary = {"sum": float(total.sum().item()), **monitor.report()}
    ctx.store.put("cells", {"total": host(total), "ctotal": host(ctotal)}, summary)


def units_defect_projected(ctx):
    return ["projected-0"]


def run_defect_projected(ctx, unit):
    x, y = inputs(ctx)
    z, w = torch.complex(x, y), torch.complex(y + 1, x)
    p = projected
    total = p.f_hypot(x, y)
    for f in (p.f_log, p.f_cosh, p.f_exp, p.f_tan, p.f_log1p, p.f_circle):
        total = total + f(x)
    total = total + p.f_angle(z) + p.f_modulus(z)
    ctotal = p.f_one_over(z) + p.f_product(z, w) + p.f_sin(z) + p.f_cos(z) + p.f_quotient(z, w) + p.f_turn(y)
    ctx.store.put("projected", {"total": host(total), "ctotal": host(ctotal)}, {"sum": float(total.sum().item())})


def units_norms(ctx):
    return ["norms-0", "raises", "memory"]


def run_norms(ctx, unit):
    x, y = inputs(ctx)
    if unit == "raises":
        norms.cube_root_(x)
        raise ValueError("a made-up fault of the program")
    if unit == "memory":
        held, piece = [], torch.cuda.get_device_properties(0).total_memory // 16
        for _ in range(64):                                      # the card is full after at most 17 of them
            held.append(torch.empty(piece, dtype=torch.uint8, device="cuda"))
        raise RuntimeError("the card was never full")
    z, w, size = torch.complex(x, y), torch.complex(y + 1, x), torch.zeros_like(x)
    norms.multiply_(z, w)
    norms.square_(z)
    norms.by_real_(z, y)
    norms.modulus_into(z, size)
    norms.cube_root_(size)
    norms.plain_(size, x)
    ctx.store.put("norms", {"z": host(z), "size": host(size)}, {"sum": float(size.sum().item())})
"""
for name in ("", "driver/", "arith/", "bounds/", "holds/", "models/", "defect/", "adjoint/"):
    FILES[name + "__init__.py"] = ""

for name, text in FILES.items():
    if isinstance(text, dict):
        lines = [""] * max(text)
        for number, line in text.items():
            lines[number - 1] = line
        text = "\n".join(lines) + "\n"
    target = path("program", "nsorbit", *name.split("/"))
    os.makedirs(os.path.dirname(target), exist_ok=True)
    with open(target, "w") as f:
        f.write(text)
print(len(FILES), "files of the made-up program written")
'''

MAKER = r'''
"""The "run": computes the units of the made-up program WITHOUT the check and stores what they give.
    make_store.py DATA WORK PROGRAM          all units, with the lists of sums that the check compares
    make_store.py DATA WORK PROGRAM --time   only the time of cell_models/cells-0 in a fresh process
"""
import json
import os
import sys
import time

import numpy as np

data, work, program = sys.argv[1:4]
sys.path.insert(0, program)
import torch
from nsorbit.arith import build, fma_products
from nsorbit.data import open_data
from nsorbit.driver.stages import BY_NAME, target
from nsorbit.driver.store import DONE, file_checksum, package_checksum


class Store:
    writes = True

    def get(self, stage, unit, name):
        with np.load(os.path.join(work, stage, unit, name + ".npz")) as f:
            return dict(f.items()), None

    def put(self, name, arrays, summary):
        if self.writes:
            np.savez(os.path.join(self.folder, name + ".npz"), **arrays)
            with open(os.path.join(self.folder, name + ".json"), "w") as f:
                json.dump(summary, f)


class Context:
    data = open_data(data)
    params = data.params
    store = Store()


ctx = Context()
if sys.argv[4:] == ["--time"]:
    Store.writes = False
    started = time.time()
    target(BY_NAME["cell_models"].run)(ctx, "cells-0")
    print("SECONDS %.3f" % (time.time() - started))
    sys.exit(0)

build.set_build_dir(os.path.join(work, "build"))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from functions_checked import kernel_source
started = time.time()
build.compile_source(kernel_source(True, True))
print("the kernel of the check compiled by nvcc: %.1f s" % (time.time() - started), flush=True)
fma_products.install()                                          # with MADEUP_FAULT set: the wrong hypot, here too
from nsorbit.arith import range_monitor_torch as monitor
read = {name: file_checksum(os.path.join(data, name)) for name in sorted(os.listdir(data))}
for stage in ("bounds_second_model", "cell_models", "defect_projected", "norms"):
    for unit in target(BY_NAME[stage].units)(ctx):
        folder = Store.folder = os.path.join(work, stage, unit)
        os.makedirs(folder)
        monitor.COUNT.update(ops=0, events=None)
        if unit in ("raises", "memory"):                        # they never finish: any stored array will do
            ctx.store.put("norms", {"z": np.zeros(1)}, {})
        else:
            target(BY_NAME[stage].run)(ctx, unit)
        with open(os.path.join(folder, "read.json"), "w") as f:
            json.dump({"read": read, "package": package_checksum()}, f)
        sums = {name: file_checksum(os.path.join(folder, name)) for name in sorted(os.listdir(folder))}
        with open(os.path.join(folder, DONE), "w") as f:
            json.dump(sums, f)
        print("stored %s/%s" % (stage, unit), flush=True)
'''

STORE = r'''
import numpy as np
N = int(os.environ.get("MADEUP_N", 1 << 20))                    # entries of an array
rng = np.random.default_rng(1)
np.savez(path("data", "grid.npz"), x=rng.uniform(0.05, 0.95, N), y=rng.uniform(0.05, 0.95, N))
with open(path("data", "params.json"), "w") as f:
    json.dump({"rounds": 10}, f)

DATA, WORK, PROGRAM = path("data"), path("work"), path("program")
code, out, err = run("store", path("scripts", "make_store.py"), DATA, WORK, PROGRAM)
row("nvcc compiles the kernel; the made-up units run without the check", "exit 0, 7 units stored",
    "exit %s, %d units stored; %s" % (code, out.count("stored "), last_line(out, "the kernel")),
    code == 0 and out.count("stored ") == 7)

# the same with a wrong value of hypot, computed and stored
code, out, err = run("store_wrong", path("scripts", "make_store.py"), DATA, path("work_wrong"), PROGRAM,
                     env={"MADEUP_FAULT": "wrong_hypot"})

# a copy in which one stored number is moved to the next double; its list of sums is made to fit
try:
    shutil.copytree(WORK, path("work_changed"))
    unit = path("work_changed", "norms", "norms-0")
    with np.load(os.path.join(unit, "norms.npz")) as f:
        arrays = dict(f.items())
    arrays["size"][5] = np.nextafter(arrays["size"][5], 9.0)
    np.savez(os.path.join(unit, "norms.npz"), **arrays)
    with open(os.path.join(unit, "DONE")) as f:
        sums = json.load(f)
    with open(os.path.join(unit, "norms.npz"), "rb") as f:
        sums["norms.npz"] = hashlib.sha256(f.read()).hexdigest()
    with open(os.path.join(unit, "DONE"), "w") as f:
        json.dump(sums, f)
except Exception as e:                                          # the rows below then say NOT OK
    print("the changed copy could not be made:", type(e).__name__, e)
'''

HOLD = r'''
# How the job script judges a finished job: its own patterns, taken out of it. Arguments: exit code, output, errors.
RC=$1; OUT=$2; ERR=$3; why=
[ "$RC" = 2 ] && why="exit 2"
grep -qE 'the script stopped with an error|error inside the check' "$OUT" "$ERR" && why="$why; error of the script"
awk '/^Traceback/{t=1;f="";next} t&&/^ +File "/{f=$0;next} t&&/^[^ ]/{if(f~/(functions|cublas)_checked\.py/)bad=1;t=0} END{exit bad?0:1}' "$ERR" "$OUT" && why="$why; traceback in the script"
[ "$RC" != 2 ] && grep -q OutOfMemoryError "$OUT" "$ERR" && why=
[ -n "$why" ] && echo "HOLD" || echo "no hold"
awk '/^  unit cells-0 /&&match($0,/[0-9]+ s, of them [0-9]+ s in the check/){split(substr($0,RSTART,RLENGTH),v," "); t=v[1]; c=v[5]; n=1; x=(t>c)?t/(t-c):99; printf "GATE unit %d s, in the check %d s, ratio %.2f (allowed: ratio 2.5, unit 250 s)\n",t,c,x}' "$OUT"
'''

JOBS = r'''
def hold(name, code):
    p = subprocess.run(["bash", path("scripts", "hold_rule.sh"), str(code), path("tmp", name + ".out"),
                        path("tmp", name + ".err")], capture_output=True, text=True)
    print(p.stdout + p.stderr)
    return (p.stdout.splitlines() or ["nothing"])[0]


def job(item, name, wanted_code, wanted_texts, wanted_hold, work, stage, units, env=None, wrapped=True):
    """One job of the check, as the job script starts it. All wanted texts must stand in its output."""
    code, out, err = run(name, WRAPPED if wrapped else CHECK, DATA, work, PROGRAM, "--stage", stage, "--units", units,
                         env=env)
    missing = [t for t in wanted_texts if t not in out + err]
    held = hold(name, code)
    row(item, "exit %d, %s, %d texts" % (wanted_code, wanted_hold, len(wanted_texts)),
        "exit %s, %s, %s" % (code, held, "all texts" if not missing else "MISSING: %s" % missing),
        code == wanted_code and held == wanted_hold and not missing)
    return code, out, err


def kinds_seen(out):
    """Functions with calls in the report of a job, and lines on which a planted value was not refused."""
    seen, kept, lines = set(), 0, out.splitlines()
    for i, line in enumerate(lines):
        w = line.split()
        if "  calls " in line and " arguments " in line and len(w) > 2:
            seen.add(w[1])
            tail = [x for x in lines[i + 1:i + 4] if "; planted " in x]
            kept += not (tail and tail[0].split("; planted ")[1].split(", refused ")[0]
                         == tail[0].split(", refused ")[1].strip() == "1")
    return seen, kept


SOUND = ["self-test: all as wanted", "self-test of the recorder: all as wanted", "all equal", ", 0 problems; files compared 2, different 0",
         "FUNCTIONS CHECKED AND PASSED for stage "]
SEEN = {}
'''

RUNS = [
    ("### 1. Self-test: kernel against formulas, recorder on real PyTorch, the card's functions at random arguments\n"
     "This also shows on PyTorch's own functions that a moved value is refused.", r'''
code, out, err = run("selftest", WRAPPED, "--selftest", "--program", PROGRAM)
texts = ["self-test: all as wanted", "self-test of the recorder: all as wanted", "SELF-TEST OF THE CARD'S FUNCTIONS PASSED"]
missing = [t for t in texts if t not in out]
row("self-test", "exit 0, 3 verdict lines", "exit %s, %s" % (code, "3 verdict lines" if not missing else "MISSING: %s" % missing),
    code == 0 and not missing)
SELFTEST_KINDS, kept = kinds_seen(out)
row("self-test: functions tried, each planted wrong value refused", "22 functions, 0 not refused",
    "%d functions, %d not refused" % (len(SELFTEST_KINDS), kept), len(SELFTEST_KINDS) == 22 and kept == 0)
'''),
    ("### 2. Without the wrapper the script refuses this machine\nIt must stop before computing, with exit 2, because the versions are not those it was written for.", r'''
job("foreign versions are refused (no wrapper)", "versions", 2, ["THE CHECK DOES NOT WORK HERE: the versions are not those of the run"],
    "HOLD", WORK, "cell_models", "0:1", wrapped=False)
'''),
    ("### 3. A \"count\" stage: the program's range monitor lies between the program and the recorder", r'''
code, out, err = job("unit of a count stage passes, arrays equal", "count", 0, SOUND, "no hold", WORK, "cell_models", "0:1")
SEEN["count"], kept = kinds_seen(out)
WHERE = last_line(out, "card ") + "; " + last_line(out, "versions: ")
row("count stage: planted wrong values", "at least 19 functions, 0 not refused", "%d functions, %d not refused" % (len(SEEN["count"]), kept),
    len(SEEN["count"]) >= 19 and kept == 0)
'''),
    ("### 4. A \"plain\" stage: no monitor, the program's own setting-up step first", r'''
code, out, err = job("unit of a plain stage passes, arrays equal", "plain", 0, SOUND, "no hold", WORK, "defect_projected", "0:1")
SEEN["plain"], kept = kinds_seen(out)
row("plain stage: planted wrong values", "at least 16 functions, 0 not refused", "%d functions, %d not refused" % (len(SEEN["plain"]), kept),
    len(SEEN["plain"]) >= 16 and kept == 0)
'''),
    ("### 5. A stage with operations in place and with `out=`", r'''
code, out, err = job("unit with operations in place passes, arrays equal", "inplace", 0, SOUND, "no hold", WORK, "norms", "0:1")
SEEN["inplace"], kept = kinds_seen(out)
row("in place: product, power, modulus seen; planted wrong values", "cmul, modulus, pow; 0 not refused",
    "%s; %d not refused" % (", ".join(sorted(SEEN["inplace"])), kept), SEEN["inplace"] == {"cmul", "modulus", "pow"} and kept == 0)
every = set().union(*SEEN.values())
row("functions called in the three units together (atan2 has no line in the script's table: self-test only)", "all 22 but atan2",
    "%d, without %s" % (len(every), ", ".join(sorted(SELFTEST_KINDS - every)) or "none"), SELFTEST_KINDS - every == {"atan2"} and len(every) == 21)
'''),
    ("### 6. One stored number was moved to the next double: the difference must be reported", r'''
job("changed stored array is reported", "changed", 1, ["differs from the run: norms/norms-0/norms.npz: size", "FUNCTIONS NOT SETTLED for stage norms"],
    "no hold", path("work_changed"), "norms", "0:1")
'''),
    ("### 7. The card gives one wrong value of `hypot` (off by 2^-40)\nThe stored arrays hold the same wrong value, so they are equal. Only the test of the function can find it.", r'''
job("wrong function value is refused though the arrays are equal", "wrong", 1,
    ["defect/projected.py:381 hypot: 1 entries fail", "files compared 2, different 0", "FUNCTIONS NOT SETTLED for stage defect_projected"],
    "no hold", path("work_wrong"), "defect_projected", "0:1", env={"MADEUP_FAULT": "wrong_hypot"})
'''),
    ("### 8. The program stops with an exception\nThe job script then holds the jobs that have not started.", r'''
job("exception in the program", "raises", 1, ["a made-up fault of the program", "norms/raises: the unit did not finish (exit code 1)", "FUNCTIONS NOT SETTLED for stage norms"],
    "HOLD", WORK, "norms", "1:2")
'''),
    ("### 9. The card's memory runs out\nThe job script must not hold the other jobs for this.", r'''
job("card memory runs out", "memory", 1, ["OutOfMemoryError", "norms/memory: the unit did not finish (exit code 1)", "FUNCTIONS NOT SETTLED for stage norms"],
    "no hold", WORK, "norms", "2:3")
'''),
    ("### 10. The price of the check\n`functions_checked.py` prints whole seconds. Here its process for one unit is started directly, and its exact times are read. "
     "The first ratio compares two fresh processes, with and without the check. The second is formed as the job script does it, "
     "from the clock inside the check. That clock also counts the waiting for the program's own work on the card, which PyTorch "
     "starts without waiting, so the second can come out too large. "
     "The ratios belong to this small made-up unit and this card. They say nothing about the time of a real unit.", r'''
try:
    shutil.copytree(path("work", "build"), path("tmp", "price_job", "build"))
except Exception as e:
    print("no compiled kernel to copy:", e)
code, out, err = run("price", CHECK, "--child", DATA, WORK, PROGRAM, "cell_models", "cells-0", path("tmp", "price_job"), "no", "yes")
code2, out2, err2 = run("price_without", path("scripts", "make_store.py"), DATA, WORK, PROGRAM, "--time")
try:
    result = json.loads(last_line(out, "@@FUNCTIONS ")[len("@@FUNCTIONS "):])
    total, inside, alone = result["seconds"], result["check_seconds"], float(last_line(out2, "SECONDS ").split()[1])
    unequal = sum(v[2] for v in result["free"].values())
    print("plain operations of this unit bit for bit (no part of the verdict): %d unequal" % unequal)
    row("overhead ratio (a number to read, no limit)", "printed",
        "unit %.2f s with the check, %.2f s without: ratio %.2f; by the clock inside the script %.2f s in the check: ratio %.2f"
        % (total, alone, total / alone, inside, total / max(total - inside, 1e-9)), code == code2 == 0)
except Exception as e:
    row("overhead ratio (a number to read, no limit)", "printed", "not measured: %s: %s" % (type(e).__name__, e), False)
'''),
    ("### The table", r'''
widths = [max(len(str(r[j])) for r in ROWS + [("item", "wanted", "seen", "")]) for j in range(3)]
for r in [("item", "wanted", "seen", "")] + ROWS:
    print(" | ".join(str(r[j]).ljust(widths[j]) for j in range(3)) + " | " + r[3])
print("\n%s\n%.0f s in all" % (WHERE, time.time() - NOTEBOOK_STARTED))
print("""
Not tested here: the real program, its data and the size of its units; the versions of Python, PyTorch and CUDA that the
real jobs use (they were let through by the wrapper, see the lines WRAPPER); --products yes; the check of the program's
own checksum; the program's own compiled kernels; the job script itself, but for the tests copied into hold_rule.sh.""")
WANTED_ROWS = 18
bad = [r[0] for r in ROWS if r[3] != "OK"]
if bad or len(ROWS) != WANTED_ROWS:
    print("\nNOT A PASS: %d of %d items not as wanted, %d items expected: %s" % (len(bad), len(ROWS), WANTED_ROWS, "; ".join(bad)))
else:
    print("\nALL %d ITEMS AS WANTED on the card named above: the unit flow of the script works with a made-up program. This settles nothing about real data." % len(ROWS))
'''),
]


def main():
    cells = []

    def add(kind, text):
        text = text.strip("\n")
        cell = {"cell_type": kind, "id": "c%02d" % len(cells), "metadata": {}, "source": text.splitlines(True)}
        if kind == "code":
            cell.update(execution_count=None, outputs=[])
        cells.append(cell)

    def write_cell(name, text):
        # %%writefile puts back the one newline at the end that a cell cannot hold
        assert text.endswith("\n") and not text.endswith("\n\n") and not text.startswith("\n") and text.isascii()
        add("code", "%%writefile fc_test/scripts/" + name + "\n" + text)

    add("markdown", INTRO)
    add("markdown", "## Setting up")
    add("code", SETUP)
    add("markdown", "### The two scripts, unchanged")
    for name in SUMS:
        with open(os.path.join(FOLDERS[name], name), "rb") as f:
            raw = f.read()
        found = hashlib.sha256(raw).hexdigest()
        if found != SUMS[name]:
            sys.exit("%s has the sum %s, wanted %s" % (name, found, SUMS[name]))
        write_cell(name, raw.decode("ascii"))
    add("code", SUM_CHECK)
    add("markdown", "### The wrapper")
    write_cell("run_here.py", WRAPPER.strip("\n") + "\n")
    add("markdown", "### The made-up program")
    add("code", PROGRAM)
    add("markdown", "### Made-up data, and the made-up \"run\" whose stored arrays the check compares with")
    write_cell("make_store.py", MAKER.strip("\n") + "\n")
    add("code", STORE)
    add("markdown", "### How a job is started and judged")
    write_cell("hold_rule.sh", HOLD.strip("\n") + "\n")
    add("code", JOBS)
    add("markdown", "## The tests")
    for head, code in RUNS:
        add("markdown", head)
        add("code", code)
    book = {"cells": cells, "metadata": {"accelerator": "GPU", "colab": {"provenance": [], "gpuType": "T4"},
                                         "kernelspec": {"display_name": "Python 3", "name": "python3"},
                                         "language_info": {"name": "python"}}, "nbformat": 4, "nbformat_minor": 5}
    target = os.path.join(HERE, "function_check_madeup.ipynb")
    with open(target, "w") as f:
        json.dump(book, f, indent=1)
        f.write("\n")
    print("%s: %d cells, %d bytes" % (os.path.basename(target), len(cells), os.path.getsize(target)))


main()
