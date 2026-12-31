# arith/build.py

This file has the kernels (programs on the card) translated by NVIDIA's compiler `nvcc` and loads the libraries that come out.
It computes no number. It has a page because every contract on a kernel of the program itself speaks about the *text* of the kernel, and what runs is a *library*. This page says why the two belong together.
WORK is the folder of the run. The build folder is WORK/build. A *digest* is a SHA-256.
Written and read a second time on 29 December 2026; the proof is by hand, not in Lean.

## `compile_source` (lines 75-115)

It includes `nvcc_flags` (18-23), `_dir_text` (44-50), `build_dir` (37-41) and the small helpers for files.

**Assumes.**
- (A1) `nvcc` and the compiler for the processor that it calls translate the text as written. For the kernels: each rounded operation as one operation, in the written order, no product merged with a sum if the option `-fmad=false` holds. *Specification: `Audit/Common/Assumptions.md`, section 2.* This is needed for **every** installation of `nvcc` that has made a library in this build folder, not only for the present one. Its headers, for example `cuda_runtime.h`, and its settings file `nvcc.profile` belong to the installation; no line looks at them.
- (A2) No option comes in through the variables that NVIDIA's document on `nvcc` names. By this document (section "NVCC Environment Variables") the variables NVCC_PREPEND_FLAGS and NVCC_APPEND_FLAGS add options before and after those of the command, and NVCC_CCBIN chooses the compiler for the processor. So `-fmad=true` could come in there. *Test: `driver/worker.py:135-138`.* A worker stops with an error if any variable has a name that begins with NVCC_ (`driver/environment.py:21`). It is nearly the first thing that a worker does (`driver/worker.py:336`), before any kernel is translated. The driver does not remove such variables, so they reach the worker and are seen. The callers below run only in workers and in processes that a worker starts; these get the variables of the worker. *Searched: no line of the program sets a variable with such a name.* Variables with other names are not looked at; see (A7).
- (A3) The build folder holds only what this function has put there in this WORK. *Test: `driver/data_hash.py:114-116` demands an empty build folder at the start of the unit of `data_hash`. Every unit of every later stage demands this unit and its record (`driver/worker.py:371-373`, `driver/data_hash.py:157, 161-165`). A merge demands the record that this unit writes at its end (`driver/worker.py:365-366, 270, 381`), and the unit can reach its end only after the test. The README (line 299) says that no build folder is copied from one machine to another.* That nobody writes into the folder afterwards is not tested. *Specification: `Audit/Common/Assumptions.md`, section 8, N9 (c).*
- (A4) The kernel files do not change between the digest (:82) and the end of the translation (:105). *At the start of a worker, `driver/worker.py:365-366` compares the digest of the whole program, kernel files included, with the one of `data_hash`. A change after that start is not tested. Specification: `Audit/Common/Assumptions.md`, section 8, N9 (b).* Without it, a kernel file that is changed between :82 and :105 and changed back gives a library for another text than its digest says. N9 excludes this by a choice of the audit.
- (A5) Two different texts do not have the same digest, not even the same first 24 hexadecimal digits: line 84 compares only these. *Choice of the audit, as in `Audit/driver/store.md`.* For 10⁶ texts the chance of an accident is about 10¹²/2⁹⁷, below 10⁻¹⁷.
- (A6) Two calls that run at the same time have different process numbers, because the names of the unfinished files contain only this number (:100). *Different processes of one machine have different numbers. One WORK belongs to one machine (the README of the program gives each machine its own). Inside one process no two threads are here at once, by reading: the threads of `elimination/block.py:319` and `cells/block_leaves.py:737` copy, unfold and write, those of `elimination/stored_forms.py:874` move bytes between file and memory, and none of them starts a kernel of the program; `elimination/stored_forms.py:254-259` has a lock.*
- (A7) No option and no other text comes in through the variables INCLUDES, CUDAFE_FLAGS and PTXAS_FLAGS. The settings file `nvcc.profile` adds text to them, and by a trial with the compiler of the certified run a value set before **is kept and used**, for all three. The test at `driver/worker.py:135-138` does not see these names. An option that merges products and sums would do no harm (P1). *Fact of the certified run: none of the three was found in its files, in its environment as it was built up again, or in the shell from which jobs are handed in; the run did not record its environment; for another run look at it again*, and clear or test the three variables before the start (`Assumptions.md`, section 8, P2; [Sources.md](../Common/Sources.md#p2)).

**Concludes.** Outputs: the returned library; up to four files in the build folder; the tables `_loaded` and `_records`. If `build_dir` takes the folder from the variable ARITH_BUILD_DIR, it also notes it. If the call returns:
1. The library was made by a run of `nvcc` that ended without an error. It was made from exactly the text `source`, together with the kernel files that this program has in `arith/kernels` and in the folders `include_dirs`.
2. The command of that run had exactly the options of `nvcc_flags`, and none was added by the variables of (A2). So `-fmad=false` was in force (for other variables see (A7)), and the machine code is for the kind of card that was the current one.
3. The run took place in this call, or earlier in the same WORK, perhaps in another process.

If `nvcc` fails, :105 raises an error. It is not one of the errors that the program catches in order to go on (`cells/block_leaves.py:36`, `elimination/numeric.py:346`). The self-test catches errors of every kind at some places (for example `checks/selftest_stage.py:1497, 1605`) and notes them as errors; there too no library is returned. Outside of it the worker ends, and the run prints no PASS (`driver/run.py:96-97`).

*Not concluded:*
- Which version of `nvcc` made the library. The digest covers the options, `source` and the kernel files, but neither the version nor the headers of CUDA. If the installation is changed between two starts in one WORK, old libraries are used again, without a sign. By (A1) this does no harm as long as both installations do what is assumed. No version is recorded.
- Anything from the test of the card about the *other* libraries. `card` in `arith/float_checks.py` translates a small text of its own. Its library too can be an old one from the folder.
- That the functions in the library are called with the right arguments. That is on the pages of the callers.

**Computes.** The digest of: options, `source`, and the names and texts of all files ending in `.cu` or `.cuh` of `arith/kernels` and of the folders given, each folder in alphabetical order. The key is its first 24 digits. Then the first case that applies:
- *Known:* the key is in `_loaded`. That library is returned.
- *On disk:* there is a library with this key, the full digest noted beside it is the present one, and the library has the SHA-256 that was noted when it was made. It is loaded. If another file has taken its place between :92 and :96, it is dropped, and the next case applies.
- *New:* `source` is written to a file, `nvcc` runs, the result is loaded. After that the files get their final names, and the two digests are noted last.

**Why.**
*The digest fixes the text.* The parts are joined by line ends without lengths. The options are the first line. After `source` comes always the text K of `arith/kernels`; the call at `elimination/stored_forms.py:258` alone adds the text E of `elimination/kernels`. K and E are fixed (A4). So two calls with the same number of folders and the same joined text have the same `source`. With different numbers the text of the other call would have to begin with the line that includes `factor.cu`, and none of the others does: they begin with a line that includes another file, with a definition, or with an empty line. By (A5), equal key means equal `source`, equal options and equal kernel files.

*The names in the include lines.* The compiler looks for a name in quotation marks first in the folder of the file that has the line, then in the folders of the command, in their order. The first folder is the build folder for `source`. There every file name begins with a key, or belongs to the stores of CUDA and Triton (`driver/run.py:71-72`), so none has the name of a kernel file. The included names are `exact_arith.cuh`, `balls.cuh`, `short_products.cuh`, `front_kernels.cuh`, `residue_product.cu` and `factor.cu`. Each exists in exactly one of the listed folders and is in the digest. The other two, `cuda_runtime.h` and `cstdio`, belong to the installation (A1).

*Case "new".* The file with `source` is closed before `nvcc` starts. An exit code other than 0 raises an error (:105). The library is loaded under the name with the process number, which no other process writes (A6). So 1 and 2 hold.

*Case "on disk".* By (A3) the file came from the case "new" of a call with the same key. By (A5) that call had the same text and options. So 1 and 2 hold for it. If several processes made it at the same time, this is true for each of their files, so it does not matter which one is found. The noted SHA-256 is written after the library has its final name, and the digest of the text after that. So after an interruption, or if two processes get in each other's way, the tests fail and a new library is made. A pass also says that the file on the disk is unchanged since it was made.

*Case "known".* The library was put into `_loaded` by an earlier call of this process with the same key, by one of the two other cases.

*Which translation runs.* By NVIDIA's document the short form of the option for the kind of card puts two things into the library: machine code for this kind, and an intermediate text (PTX). The driver of the card chooses what fits best, so on this kind of card the machine code. Only the variables CUDA_FORCE_PTX_JIT and CUDA_FORCE_JIT make it translate the intermediate text itself; no line of the program refuses them. No proof needs this (P1): all rounded operations that a proof uses are functions with the rounding in their name, which NVIDIA says are never merged, and the one kernel with plain signs, `cells/kernels/sampled_bound`, stays right if products and sums are merged (see there). A trial with the compiler of the certified run agrees: with `-fmad=false` the intermediate text of all 19 texts names the rounding of each operation ([P1](../Common/Sources.md#p1)). In a process that uses several cards the current card decides; by a text search for places that name another card, only `card` in `arith/float_checks.py` starts a kernel on one. `-O3` is, by the same document, the level for the part that runs on the processor.

**Used by.** `arith/balls.py:70` (all kernels made from texts, also `cells/suprema.py:49` and `cells/block_zero.py:146`); `arith/residue_product.py:114` (with it all of `arith/front.py`); `arith/fma_products.py:67`; `elimination/stored_forms.py:258`; `arith/float_checks.py:172`. Every contract on one of the program's kernels needs conclusions 1 and 2.

**Open.** Nothing.

## Other functions

| function | lines | kind | one line |
|---|---|---|---|
| `nvcc_flags` | 18-23 | part of `compile_source` | the options; they are the same in all calls but for the kind of the current card |
| `set_build_dir` | 29-34 | glue | makes the folder and notes it, also for child processes. All calls name WORK/build: `driver/worker.py:339`, `defect/defect.py:496`, `count/leaf_stage.py:43`; `driver/ranks.py:23` hands on the folder of the parent |
| `build_dir` | 37-41 | part of `compile_source` | the noted folder; stops if there is none |
| `_dir_text` | 44-50 | part of `compile_source` | names and texts of the kernel files of one folder, without subfolders (there are none) |
| `_file_sha256`, `_write_atomic`, `_read_stripped` | 53-58, 61-65, 68-72 | parts of `compile_source` | digest of a file; write in one step; read a note |
| `library_records` | 118-121 | never called | it would list the libraries of the process with options and digests. As nobody calls it, the results of a run do not say which libraries were used. The files in WORK/build do, as long as they are kept |
| `kernel_text` | 124-127 | glue | the text of a file in `arith/kernels`; used at `arith/fma_products.py:67` |
