"""The writer of the exported products, format nsbn-cublas-3 (FORMAT.md), and the piece record. A library: it is used
by cublas_export_hook.py, the module of cublas_checked.py --after-check. It computes nothing on a card and tests no
number of C. The old second computation "by itself" (python3 cublas_export.py ...) is not part of format 3.

Rule Z (FORMAT.md section 4) is here: places_kept.
The limit of the queue: the bytes of data.bin in OUT/queue and OUT/failed never exceed `limit`. A writer RESERVES room
for a bundle under a lock (the file is given its size before anything is written), so the writers of several cards
cannot pass the limit together. head.txt (small) is not counted.
"""
import contextlib
import fcntl
import hashlib
import itertools
import os
import queue
import shutil
import socket
import sys
import threading
import time

HERE = os.path.dirname(os.path.abspath(__file__))
for _folder in (HERE, os.path.dirname(HERE)):
    if _folder not in sys.path:
        sys.path.append(_folder)
import cublas_checked as cc                                 # sets one thread before NumPy is loaded
import numpy as np

FORMAT = "nsbn-cublas-3"
SLICE = 2 ** 22                      # numbers that rule Z looks at in one step
say = cc.say


def ranges(numbers):
    """{1,2,3,7} -> '1-3,7'"""
    out, numbers = [], sorted(numbers)
    for n in numbers:
        if out and out[-1][1] == n - 1:
            out[-1][1] = n
        else:
            out.append([n, n])
    return ",".join("%d" % a if a == b else "%d-%d" % (a, b) for a, b in out)


def unranges(text):
    out = set()
    for part in filter(None, text.split(",")):
        ends = part.split("-")
        out.update(range(int(ends[0]), int(ends[-1]) + 1))
    return out


# ---------------------------------------------------------------------------------------------------------------------
# Rule Z

def all_finite(x):
    """Every number of x (real or complex) is finite."""
    flat = x.reshape(-1)
    return all(bool(np.isfinite(flat[i:i + SLICE]).all()) for i in range(0, flat.size, SLICE))


def nonzero(x):
    """Entry by entry: some bit apart from the sign is set (real, or either part of a complex number). Asked of the
    bits, not by "!= 0": under flush to zero, which a library may switch on, "!= 0" is false for a denormal number."""
    bits = np.ascontiguousarray(x).view(np.uint64).reshape(x.shape + (-1,)) & np.uint64(0x7FFFFFFFFFFFFFFF)
    return (bits != 0).any(axis=-1)


def places_kept(A, B):
    """A (pairs, M, K), B (pairs, K, N). None: all places are kept. Else the places kept, ascending, at least one.
    A place k is left out only if EVERY number of A and of B (all pairs, all places) is finite, and A is 0 at k for all
    pairs and rows, or B is 0 at k for all pairs and columns. A complex number is 0 if both parts are; -0.0 is 0."""
    pairs, M, K = A.shape
    N = B.shape[2]
    if not (all_finite(A) and all_finite(B)):
        return None
    of_a, of_b = np.zeros(K, dtype=bool), np.zeros(K, dtype=bool)
    rows, inner = max(1, SLICE // K), max(1, SLICE // N)
    for p in range(pairs):
        for i in range(0, M, rows):
            of_a |= nonzero(A[p, i:i + rows, :]).any(axis=0)
        for k in range(0, K, inner):
            of_b[k:k + inner] |= nonzero(B[p, k:k + inner, :]).any(axis=1)
    keep = np.flatnonzero(of_a & of_b)
    if keep.size == 0:
        keep = np.zeros(1, dtype=np.intp)
    return None if keep.size == K else keep


# ---------------------------------------------------------------------------------------------------------------------
# Room in the queue

def data_bytes(out):
    """Bytes of the files data.bin in OUT/queue and OUT/failed, a reservation counted as its whole size. The queue is
    read first: a bundle that the checker moves to failed meanwhile is then seen there (at worst twice)."""
    total = 0
    for name in ("queue", "failed"):
        folder = os.path.join(out, name)
        try:
            bundles = os.listdir(folder)
        except OSError:
            continue
        for bundle in bundles:
            try:
                total += os.path.getsize(os.path.join(folder, bundle, "data.bin"))
            except OSError:                                  # the checker may delete while we look
                pass
    return total


class Writer:
    """Writes calls into bundles. Once it has stopped, nothing more is written.
    limit, bundle: bytes. wait: seconds without any space freed after which it stops. deadline: a time.time()."""

    def __init__(self, out, stage, unit, piece, limit, bundle, wait, deadline, tell=say, numbers=None):
        self.out, self.stage, self.unit, self.piece = out, stage, unit, piece
        self.limit, self.bundle_bytes, self.wait, self.deadline = limit, bundle, wait, deadline
        self.tell = tell
        self.queue = os.path.join(out, "queue")
        os.makedirs(self.queue, exist_ok=True)
        os.makedirs(os.path.join(out, "failed"), exist_ok=True)
        self.folder, self.file, self.stopped = None, None, None
        self.numbers = numbers or itertools.count(1)         # of the bundles; one count for all writers of a piece
        self.closed, self.lost = [], []                      # (bundle, sum of head.txt); (line, call)
        self.written, self.waited = 0, 0.0
        self._new()

    def _new(self):
        self.calls, self.data, self.of_sum, self.size, self.members, self.reserved = [], [], {}, 0, [], 0

    @contextlib.contextmanager
    def _lock(self):
        """The lock of OUT, for every writer of every process (each opens the file itself)."""
        with open(os.path.join(self.out, "room.lock"), "a") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            yield

    def _reserve(self, want):
        """Gives data.bin of the open bundle (made here if none is open) the size `want`, if the limit allows it.
        Under the lock of OUT, so that two writers cannot take the same room."""
        with self._lock():
            used = data_bytes(self.out)
            if used - self.reserved + want > self.limit:
                return used
            if self.folder is None:
                self.name = "%s_b%05d" % (self.piece, next(self.numbers))
                self.folder = os.path.join(self.queue, self.name + ".tmp")
                os.mkdir(self.folder)
                self.file = open(os.path.join(self.folder, "data.bin"), "wb")
            self.file.truncate(want)
            self.reserved = want
        return None

    def _room(self, need):
        """None when `need` more bytes may be written into the open bundle (opened here); else why never again."""
        if need > self.limit:
            return "one call of %d bytes is above the limit of the queue" % need
        if time.time() > self.deadline:
            self.stopped = "time (max_minutes)"
            return self.stopped
        if self.folder is not None:
            if self.size + need <= self.reserved or self._reserve(self.size + need) is None:
                return None
            self.close()                                     # or the checker could never free this space
            if self.stopped:
                return self.stopped
        since, least, started = time.time(), None, time.time()
        while True:
            used = self._reserve(min(max(self.bundle_bytes, need), self.limit))
            if used is not None:                             # not the size of a bundle: at least this call
                used = self._reserve(need)
            if used is None:
                break
            if least is None or used < least:                # space was freed: the wait starts again
                since, least = time.time(), used
            if time.time() - since > self.wait:
                self.stopped = "disk limit (no room freed for wait_minutes)"
                return self.stopped
            if time.time() > self.deadline:
                self.stopped = "time (max_minutes), while waiting for room"
                return self.stopped
            time.sleep(min(2.0, max(self.wait / 20, 0.05)))
        self.waited += time.time() - started
        return None

    def add(self, where, n, op, cplx, J, arrays):
        """arrays: A (pairs, M, K), B (pairs, K, N), C (pairs, M, N) as NumPy arrays. J: the count of the card check.
        Returns None, or why the call is not exported."""
        if self.stopped:
            return self.stopped
        kind = "<c16" if cplx else "<f8"
        A, B, C = [np.ascontiguousarray(x).astype(kind, copy=False) for x in arrays]
        if not (A.ndim == B.ndim == C.ndim == 3):
            return "the arrays have not three axes"
        pairs, M, K = A.shape
        N = B.shape[2]
        if B.shape != (pairs, K, N) or C.shape != (pairs, M, N) or min(pairs, M, K, N) < 1:
            return "shapes %s %s %s" % (A.shape, B.shape, C.shape)
        if J != (2 if cplx else 1) * K:
            return "J=%s of the card check does not fit K=%d" % (J, K)
        keep = places_kept(A, B)
        kept, places = K, "all"
        if keep is not None:
            A, B = np.ascontiguousarray(A[:, :, keep]), np.ascontiguousarray(B[:, keep, :])
            kept, places = keep.size, ranges(keep.tolist())
        arrays = (A, B, C)
        try:
            why = self._room(sum(x.nbytes for x in arrays))
            if why:
                return why
            ids = []
            for x in arrays:
                view = x.reshape(-1).view(np.uint8)
                digest = hashlib.sha256(view).hexdigest()
                if digest not in self.of_sum:                # the same bytes are written once a bundle
                    ident = "d%d" % (len(self.data) + 1)
                    self.file.write(view)
                    self.data.append("data id=%s offset=%d bytes=%d sha256=%s" % (ident, self.size, x.nbytes, digest))
                    self.of_sum[digest] = ident
                    self.size += x.nbytes
                    self.written += x.nbytes
                ids.append(self.of_sum[digest])
        except BaseException as e:                           # half a call may be written: the bundle is given up
            self._drop()
            if not isinstance(e, Exception):
                raise
            if isinstance(e, OSError):
                self.stopped = "write error: %s" % e
                return self.stopped
            return "%s: %s" % (type(e).__name__, (str(e).splitlines() or [""])[0])
        self.calls.append("call line=%s n=%d op=%s type=%s pairs=%d M=%d K=%d N=%d J=%d kept=%d places=%s "
                          "A=%s B=%s C=%s" % ((where, n, op, "complex" if cplx else "real", pairs, M, K, N, J, kept,
                                               places) + tuple(ids)))
        self.members.append((where, n))
        if self.size >= self.bundle_bytes:
            self.close()
        return self.stopped

    def _drop(self):
        """Removes the unfinished bundle that this object made; its calls are not exported."""
        self.lost += self.members
        if self.file is not None:
            try:
                self.file.close()
            except OSError:
                pass
        if self.folder:
            shutil.rmtree(self.folder, ignore_errors=True)
        self.folder = self.file = None
        self._new()

    def close(self):
        """Completes the open bundle: data.bin to its true size, head.txt, rename."""
        if self.folder is None:
            return
        if not self.calls:                                   # room was reserved and no call written
            self._drop()
            return
        try:
            self.file.truncate(self.size)
            self.file.close()
            head = ["format " + FORMAT, "stage " + self.stage, "unit " + self.unit, "piece " + self.piece,
                    "bundle " + self.name, "file name=data.bin bytes=%d" % self.size] \
                + self.calls + self.data + ["end calls=%d arrays=%d" % (len(self.calls), len(self.data))]
            text = ("\n".join(head) + "\n").encode("ascii")
            with open(os.path.join(self.folder, "head.txt"), "wb") as f:
                f.write(text)
            with self._lock():           # or data_bytes of another writer finds neither the old name nor the new one
                os.rename(self.folder, os.path.join(self.queue, self.name))
        except (OSError, UnicodeError) as e:
            self.stopped = "write error: %s" % e
            self._drop()
            return
        self.closed.append((self.name, hashlib.sha256(text).hexdigest()))
        self.folder = self.file = None
        self._new()


class Writers:
    """The writers of one unit. count = 1: one Writer, called directly, as before. More: each in a thread of its own; a
    call goes to the first that is free, so the order of the calls in the bundles is not fixed (neither the checker nor
    the summary asks it). A call holds its arrays until it is written: at most 2 * count + 1 calls are in memory.

    It cannot lock itself up. A writer that waits for room has closed its bundle before (Writer._room), so the checkers
    can free it. The card process waits here only while every writer is at work or waits for room: a writer with an open
    bundle and nothing to do takes the next call. A wait for room ends by `wait` or by the deadline."""

    def __init__(self, count, *args, **more):
        numbers = itertools.count(1)
        self.all = [Writer(*args, numbers=numbers, **more) for _ in range(count)]
        self.refused = []                                    # (line, call, why), found after add() had said None
        self.line, self.threads = queue.Queue(maxsize=count), []
        if count > 1:
            self.threads = [threading.Thread(target=self._work, args=(w,), daemon=True) for w in self.all]
            for t in self.threads:
                t.start()

    def _work(self, w):
        with np.errstate(all="ignore"):
            while True:
                call = self.line.get()
                try:
                    if call is None:
                        w.close()
                        return
                    why = w.add(*call)
                except BaseException as e:                   # a thread that died would let the card process wait for ever
                    why = "%s: %s" % (type(e).__name__, (str(e).splitlines() or [""])[0])
                    if call is None:
                        w.stopped = w.stopped or why
                        w._drop()
                        return
                if why is not None:
                    self.refused.append((call[0], call[1], why))
                call = None                                  # its arrays are free before the next wait

    def add(self, *call):
        """As Writer.add. With threads None means: taken; what became of it stands in `refused` and `lost` after close."""
        if not self.threads:
            return self.all[0].add(*call)
        why = self.stopped
        if why is None:
            self.line.put(call)
        return why

    def close(self, give_up=False):
        """Ends the threads and completes the open bundles. give_up: nothing more is waited for."""
        if give_up:
            for w in self.all:
                w.deadline = 0
        if not self.threads:
            self.all[0].close()
            return
        for _ in self.threads:
            self.line.put(None)
        for t in self.threads:
            t.join()

    stopped = property(lambda self: next((w.stopped for w in self.all if w.stopped), None))
    closed = property(lambda self: sorted(b for w in self.all for b in w.closed))
    lost = property(lambda self: [c for w in self.all for c in w.lost])
    written = property(lambda self: sum(w.written for w in self.all))
    waited = property(lambda self: sum(w.waited for w in self.all))


# ---------------------------------------------------------------------------------------------------------------------
# The piece record

def write_record(out, piece, head, bundles, calls, numbers, exported, left, compare, memory, problems, clean):
    """OUT/pieces/<piece>.txt, the one place where it is written. calls, numbers: line -> counts of the card check;
    exported: line -> call numbers; left: line -> reason -> call numbers. A memory of the card that is not sound is
    never clean."""
    clean = bool(clean) and tuple(memory) == cc.SOUND_MEMORY
    lines = ["format " + FORMAT] + ["%s %s" % pair for pair in head] + ["piece " + piece]
    lines += ["bundle name=%s head_sha256=%s" % pair for pair in bundles]
    for where in sorted(calls):
        lines.append("line line=%s calls=%d numbers=%d exported=%s"
                     % (where, calls[where], numbers.get(where, 0), ranges(exported.get(where, ()))))
        for why, some in sorted(left.get(where, {}).items()):
            lines.append("notexported line=%s calls=%s reason=%s" % (where, ranges(some), "_".join(why.split())))
    lines.append("compare " + compare)
    lines.append("memory mode=%s errors=%s" % tuple("_".join(str(x).split()) for x in memory))
    lines += ["problem " + " ".join(text.split()) for text in problems]
    lines += ["clean %d" % clean, "finished 1"]
    folder = os.path.join(out, "pieces")
    os.makedirs(folder, exist_ok=True)
    path = os.path.join(folder, piece + ".txt")
    with open(path + ".tmp", "w") as f:
        f.write("\n".join(lines) + "\n")
        f.flush()
        os.fsync(f.fileno())
    os.rename(path + ".tmp", path)
    return clean


def piece_name(stage, unit):
    return "%s_%s_%d_%s_%d" % (stage, unit, int(time.time()), socket.gethostname().split(".")[0], os.getpid())
