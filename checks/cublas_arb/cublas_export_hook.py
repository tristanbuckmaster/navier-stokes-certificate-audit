"""The writer of the Arb check as the module of cublas_checked.py --after-check (../HOOK.md). One computation on the
card serves both checks: the factors and the result that the card check tested are written for cublas_arb.jl, in the
format of FORMAT.md.

    python3 -B cublas_checked.py DATA WORK PROGRAM --stage NAME --units I:I+1 --after-check F/arb/cublas_export_hook.py

cublas_export.py must lie beside this file and cublas_checked.py in the folder above. The settings are in the file
arb_settings.json beside this file (NOT in the environment: the container of the cluster drops variables). All seven
are needed, and are printed; if one is missing or there is one more, the module does not load and every call is
"not exported":
    {"out": "/dev/shm/.../out", "limit_gb": 450, "bundle_gb": 2, "wait_minutes": 600, "max_minutes": 1800,
     "writers": 3, "writers_for": "bounds_second_model/rows-52-72"}
out             the folder of the export (absolute)
limit_gb        the most that data.bin files take in OUT/queue and OUT/failed together, all writers together
bundle_gb       a bundle is closed when it has so much
wait_minutes    at the limit, wait while no space is freed at most so long, then stop exporting
max_minutes     counted from the first product of the unit; after it no call is written
writers         threads that write (rule Z, SHA-256, data.bin) for the one unit writers_for; every other unit has one
                writer, in the card process itself
writers_for     stage/unit

One process of cublas_checked.py is one unit, so one piece. Only a piece that holds every call of its unit settles it.
Nothing here can change the check: after_check gets copies, and an error means "not exported". This file tests no
number. Every line it prints begins with "hook: ".
"""
import hashlib
import json
import os
import sys
import time


# The hook's loader of cublas_checked.py gives a module no __file__; the path is in its spec.
THIS_FILE = os.path.abspath(globals().get("__file__") or __spec__.origin)
SETTINGS_FILE = os.path.join(os.path.dirname(THIS_FILE), "arb_settings.json")
NEEDED = ("out", "limit_gb", "bundle_gb", "wait_minutes", "max_minutes", "writers", "writers_for")


def _say(text):
    print("hook: " + text, flush=True)


def _settings():
    with open(SETTINGS_FILE) as f:
        found = json.load(f)
    missing = [n for n in NEEDED if n not in found]
    more = sorted(set(found) - set(NEEDED))
    if missing or more:
        raise RuntimeError("%s: missing %s, unknown %s" % (SETTINGS_FILE, missing or "none", more or "none"))
    for name in NEEDED[1:-1]:
        value = found[name]
        if isinstance(value, bool) or not isinstance(value, (int, float)) or not 0 < value < float("inf"):
            raise RuntimeError("%s: %s must be a number above 0" % (SETTINGS_FILE, name))
    if not isinstance(found["out"], str) or not os.path.isabs(found["out"]):
        raise RuntimeError("%s: out must be an absolute path" % SETTINGS_FILE)
    if found["writers"] not in range(1, 17) or not isinstance(found["writers_for"], str) \
            or found["writers_for"].count("/") != 1:
        raise RuntimeError("%s: writers must be 1 to 16, writers_for stage/unit" % SETTINGS_FILE)
    _say("settings of %s: %s" % (SETTINGS_FILE, " ".join("%s=%s" % (n, found[n]) for n in NEEDED)))
    return found


def _borrow():
    """cublas_checked and cublas_export. Their import sets thread variables and a path; the process gets its own back."""
    environment, path = dict(os.environ), list(sys.path)
    here = os.path.dirname(THIS_FILE)
    sys.path[:0] = [here, os.path.dirname(here)]
    try:
        import cublas_checked
        import cublas_export
    finally:
        os.environ.clear()
        os.environ.update(environment)
        sys.path[:] = path
    return cublas_checked, cublas_export


SETTINGS = _settings()                   # at the load: a wrong file stops the module, not one call at a time
cc, ex = _borrow()
import numpy as np

_unit = None                                                 # what belongs to the unit of this process


def _job_file():
    """The script that runs the check (its sum goes into the record)."""
    main = sys.modules.get("__main__")
    path = getattr(main, "__file__", None)
    return path if path and os.path.basename(path) == "cublas_checked.py" else cc.__file__


def _inside(a, b):
    return a == b or a.startswith(b + os.sep)


def _start(stage, unit):
    out = os.path.realpath(SETTINGS["out"])
    if "--child" in sys.argv:                                # cublas_checked.py DATA WORK PROGRAM --child ...
        for other in map(os.path.realpath, sys.argv[1:4]):
            if _inside(out, other) or _inside(other, out):
                raise RuntimeError("out must lie outside DATA, WORK and PROGRAM")
    piece = ex.piece_name(stage, unit)
    count = int(SETTINGS["writers"]) if SETTINGS["writers_for"] == "%s/%s" % (stage, unit) else 1
    writer = ex.Writers(count, out, stage, unit, piece, int(SETTINGS["limit_gb"] * 1e9),
                        int(SETTINGS["bundle_gb"] * 1e9), 60 * SETTINGS["wait_minutes"],
                        time.time() + 60 * SETTINGS["max_minutes"], tell=_say)
    _say("piece %s to %s, %d writer%s" % (piece, out, count, "s" if count > 1 else ""))
    return {"out": out, "stage": stage, "unit": unit, "piece": piece, "writer": writer, "exported": {}, "numbers": {}}


def after_check(info, op, A, B, C, verdict):
    """None: written (or about to be, in the open bundle). A string: not exported, the reason."""
    global _unit
    if _unit is None:
        _unit = _start(info["stage"], info["unit"])
    where, n = info["line"], info["call"]
    # the card check's own count of the numbers of C, also of a call that is not exported
    _unit["numbers"][where] = _unit["numbers"].get(where, 0) + int(verdict["numbers"])
    arrays = cc.lifted(op, A, B, C)
    kinds = {x.dtype for x in arrays}
    if len(kinds) != 1 or not kinds <= {np.dtype("float64"), np.dtype("complex128")}:
        return "types %s %s %s" % (A.dtype, B.dtype, C.dtype)
    cplx = arrays[0].dtype == np.dtype("complex128")
    if info["type"] != ("complex" if cplx else "real") or info["J"] is None:
        return "the card check has type %s and J=%s for this call" % (info["type"], info["J"])
    why = _unit["writer"].add(where, n, op, cplx, info["J"], arrays)
    if why is None:
        _unit["exported"].setdefault(where, set()).add(n)
    return why


def closing(report):
    """Writes the piece record. A unit that did not finish gets none, so nothing of it counts."""
    if _unit is None:
        _say("nothing of %s/%s was taken: no piece record" % (report["stage"], report["unit"]))
        return
    writer = _unit["writer"]
    writer.close(give_up=not report.get("finished"))
    if not report.get("finished"):
        _say("the unit did not finish: no piece record")
        return
    exported, left = _unit["exported"], {}
    for where, n in writer.lost:                             # accepted, then lost with an unwritten bundle
        exported.get(where, set()).discard(n)
        left.setdefault(where, {}).setdefault(writer.stopped or "bundle dropped", set()).add(n)
    for where, n, why in writer.refused:                     # accepted, then not written by its thread
        exported.get(where, set()).discard(n)
        left.setdefault(where, {}).setdefault(why, set()).add(n)
    for where, n, why in report["not_exported"]:
        left.setdefault(where, {}).setdefault(why, set()).add(n)
    calls = {where: v["calls"] for where, v in report["lines"].items()}    # the count of the check itself
    try:
        import torch
        memory = cc.memory_state(torch)                      # after the products of this unit
    except Exception as e:
        memory = ("not asked", type(e).__name__)
    events = report["range_events"]
    clean = bool(report["unit_ok"] and report["equal_to_run"])
    compare = ("from=card_job unit_ok=%d equal_to_run=%d different=%d missing=%d compared=%d range_events=%s"
               % (report["unit_ok"], report["equal_to_run"], len(report["different"]), len(report["missing"]),
                  report["compared"], sum(events) if events else "none_recorded"))
    head = [("stage", _unit["stage"]), ("unit", _unit["unit"]), ("script", _sum(THIS_FILE) + "+" + _sum(ex.__file__)),
            ("checked", _sum(_job_file())), ("package", _package_of_run())]
    problems = list(report["problems"])
    if memory != cc.SOUND_MEMORY:
        problems.append("the memory of the card after the unit: %s, %s" % memory)
    clean = ex.write_record(_unit["out"], _unit["piece"], head, writer.closed, calls, _unit["numbers"], exported, left,
                            compare, memory, problems, clean)
    missed = sum(calls[w] - len(exported.get(w, ())) for w in calls)
    _say("%s/%s: %d calls, %d not exported, %d bundles, %.2f GB, %.0f s waited for room; piece clean: %s"
         % (_unit["stage"], _unit["unit"], sum(calls.values()), missed, len(writer.closed), writer.written / 1e9,
            writer.waited, "yes" if clean else "NO"))


def _sum(path):
    with open(path, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


def _package_of_run():
    """The sum of the package that the run recorded for this unit (WORK/stage/unit/read.json). cublas_checked.py
    computes nothing unless PROGRAM has the same sum."""
    try:
        with open(os.path.join(sys.argv[2], _unit["stage"], _unit["unit"], "read.json")) as f:
            return str(json.load(f)["package"])
    except (OSError, ValueError, KeyError, IndexError):
        return "not_read"
