# driver/worker.py

One unit of a stage, or the joining (*merge*) of its units, runs in one process of its own. This file is that process: it sets the environment, tests the machine, calls the function of the stage, and closes the unit or the stage.
It computes no number of the problem and rounds nothing. Other pages take from it: the settings under which numbers are computed, and the rule **a failed test closes nothing**.
The words *unit*, `DONE`, `COMPLETE` are those of `Audit/driver/store.md`. The process is started by `driver/run.py:81-85`, with one of three modes: `--units` (list the names of the units), `--unit` (do one unit), `--merge`.
A line number without a file belongs to this file. No program was run for this page, except the reading of a few texts by Python.
Read a second time on 29 December 2026: every section against the source, the arguments and the searches done again. The second reader corrected small points and did the count for complex products again (`_library_settings`, Why). Not checked: the documents of cuBLAS and the source of PyTorch, which were not opened again; the behaviour of `nvidia-smi`; the proofs on the pages named as suppliers. For the merges the second reader read the function `merge` of most stages with cards and only searched the rest for arrays on the card.

**How the process can end.** Code 0: `main` returned 0. Code 3 (`FAILED_TEST`): a test failed inside the block :368-400, or an earlier start of the unit had a failed test (:364). Code 1: any other error (:470-475), also a failed test before this block, for example while the parameters are read (:344). A process that is killed has another code than 0. The driver goes on only after code 0. After code 3 it prints FAIL and ends (`driver/run.py:93-95, 276-279`; with the option `--stream-leaves` it ends with the text of an error instead). After every other code it stops with an error, also without PASS (`driver/run.py:96-97`).

## `_library_settings` (lines 128-145)

**Assumes.**
- A name that is deleted from the environment is gone for this process and for processes that it starts later. *Specification: Python documents of `os.environ` and `unsetenv`.*
- No library for the card is loaded yet. *Caller: `main` calls this first (:336). Before it only the standard library, NumPy, the empty package file of `driver/` and three small files of `driver/` are loaded (:8-16). PyTorch comes with :338.*
- Nobody sets one of the names later. *By a search of the program: outside of this file the environment is changed only at `cells/block_leaves.py:710`, `arith/build.py:34` and `driver/ranks.py:19`, with other names.*
- *Which mode PyTorch asks for.* In version 2.9.1, each time PyTorch takes its access to cuBLAS (`CublasHandlePool.cpp`), it sets the default mode, or the TF32 mode if that is allowed; `_prepare_cards` forbids it. The products of doubles and of complex doubles (`CUDABlas.cpp`) are the usual functions of cuBLAS for these types. No emulation is asked for. The document of cuBLAS 13.0.1 says that both modes leave doubles at full precision, and that emulation exists only for single precision, on newer cards than ours. The setting of PyTorch that prefers the sister library cuBLASLt is not removed here; its name begins with TORCH_BLAS. By the same source it would ask for 64 bits too. *Specification: P3; source of PyTorch 2.9.1 and document of cuBLAS 13.0.1 ([places](../Common/Sources.md#p3)).*

**Concludes.** It returns nothing. If it returns, then from now on, in this process and in all processes that it starts:
1. *Products of doubles.* No name in the environment begins with NVIDIA_TF32, CUBLAS_FIXEDPOINT, CUBLASLT_EMUL, TORCH_ALLOW_TF32 or CUBLAS_EMUL (`driver/environment.py:18`), with one exception: in stages with the environment "count" the name NVIDIA_TF32_OVERRIDE has the value 0, which switches the short format TF32 off. **So the environment does not ask the libraries for emulated or shortened products.**
2. *Compiler.* No name begins with NVCC_ (*test* :135-138). So nothing from there is added to the flags of `arith/build.py:18-23`.
3. The names of `FIXED_ENV`, and in "count" stages those of `COUNT_ENV`, have the values of `driver/environment.py:4-13` (*test* :132-134): one thread for each numerical library, no writing of compiled Python files. In a "count" stage :139-142 delete one of them and set it again to the same value.
4. In stages marked deterministic CUBLAS_WORKSPACE_CONFIG is ":4096:8".
5. In all stages PYTORCH_CUDA_ALLOC_CONF is "expandable_segments:True" (:145). This concerns only how memory is handed out.

A failed test here is an error of another kind (code 1).

**What it does not say.** It gives no error bound for a product. It only removes one way in which the row "Matrix products" of `Audit/Common/Assumptions.md`, section 5, could be false. That row speaks about the usual products of the library.

**Computes.** Nothing.

**Why.** *1.* The loop :139-140 deletes every name with one of the five beginnings; :142 sets one name again. *The list covers what NVIDIA documents.* The document of cuBLAS (opened on 29 December 2026 through a reading tool that reports in its own words, and not to its end) names these switches: CUBLAS_EMULATE_SINGLE_PRECISION, CUBLAS_EMULATE_DOUBLE_PRECISION, CUBLAS_EMULATION_STRATEGY, CUBLAS_EMULATION_SPECIAL_VALUES_SUPPORT_MASK, CUBLAS_FIXEDPOINT_EMULATION_MANTISSA_BIT_COUNT and NVIDIA_TF32_OVERRIDE. Each begins with one of the five words. The value 0 of the last one switches TF32 off, by the same document. *2 to 4.* Read off from the lines. ∎

The driver removes the five kinds of names already when it starts the process (`driver/run.py:67`). So they are absent from the first moment too.

*Complex products.* In the default mode they may be formed in another way than by the usual four real products. The document of cuBLAS says of its "pedantic" types of computation that they switch off optimizations such as the reduction of complex products to three real ones ("3M"). So it does not exclude them otherwise, and the program does not ask for "pedantic". With three products the imaginary part is (a+b)(c+d) − ac − bd. Its error is small against |a+ib|·|c+id|, but not against |ad|+|bc|. So a bound for the modulus of the error survives with a larger constant, a bound for one part alone does not. The bounds for both ways, with a proof by hand, stand in `Assumptions.md`, section 5, (C1) to (C3). *Where it matters:* the library's products with complex factors that count for a bound are `holds/enclosures.py:304-305` (for the values, :321-322) and `:330`, and `bounds/second_model_suprema.py:366, 496` (`models/cell_models.py:362` is a proposal; the other lines under **Used by** have real factors). Products of NumPy: `defect/projected.py:860, 863, 868` and `bounds/bernstein.py:226, 227`; by the sources they use four real products (L19). All of them have room for three real products, in any order of the sums; the counts stand on the pages of these files:
- `holds/enclosures.py`: ≤ 0.81·E in place of 0.54·E, where less than 0.92·E is needed. For any order this uses the zeros in the real matrices.
- `bounds/second_model_suprema.py:496`: ≤ 1914u in place of 3396u, because one sum has at most 201 labels. So the 6400u·S on the page stay.
- `bounds/second_model_suprema.py:366`: ≤ 24800u·Q in place of 5250u·Q; (4.1) stays true.
- `defect/projected.py`: ≤ 1.6·10⁻¹³ in place of 4.5·10⁻¹⁴, where 10⁻¹² is allowed.
- `bounds/bernstein.py`: with three products there would be room too.

The pages `holds/enclosures.md` and `bounds/second_model_suprema.md` no longer carry the counts named for their files: they assume the bound (B) of `Assumptions.md`, section 5, row "Matrix products", which three real products need not keep. So the three lines above for these two files come from their earlier texts.

A rough count for three whole products that are then added also found room at the first three places. All this holds as long as section 5 of `Assumptions.md` holds: no way of Strassen's kind (assumed there, supported by trials), and one of the 12 ways listed there.

**Used by.** All products of matrices on the card that are formed by PyTorch's own library and count for a bound: in the stages `holds`, `bounds_second_model` and `cell_models`, for example `holds/enclosures.py:58, 304-305, 496`, `bounds/cell_polynomials.py:337`, `bounds/second_model_suprema.py:349-366`, `models/cell_models.py:223-231, 362, 488`. The program has **no test** of these settings, and no product with a known answer, in these three stages (searched). Such tests exist at `orbit/box.py:39-56`, for stages with the program's own products, and in part at `cells/block_leaves.py:720-725` (only the switches for 32 bits).
The library's products also occur in other stages: `arith/backends.py:106-109`, `arith/front.py:349-352`, `cells/band_closing.py:357-424`, `cells/cell_form.py:334-335, 909`, `cells/elimination.py:146-153, 461-462, 547-550`, `elimination/factor.py:877-922, 1232-1236`, `assembly/final_system.py:140-141`. By the pages of these files they give only proposals, scales, and comparisons that can only refuse. The second reader found the lines by a search and did not do the arguments of those pages again.

**Open.** Nothing. That cuBLAS forms each entry as a sum of its own rounded products, and not by a method of Strassen's kind, is a standing assumption, supported by trials (`Assumptions.md`, section 5, row "Matrix products"; [P4](../Common/Sources.md#p4)).

## `_source_files_only` (lines 148-159)

Exact. If it returns, this process may not write compiled Python files, no other folder for them is set, and there is no compiled Python file (`.pyc`, `.pyo`, folder `__pycache__`) below the folder of the program (*test* :155). So the modules of the program run from their `.py` files. Compiled files of another kind, such as shared libraries, are not looked for. *Assumption:* nobody puts such a file there later. *Specification: the README asks that the package is left unchanged.* **Used by.** `main` (:337); `arith/range_monitor_numpy.py`, `_Finder.find_spec` (a compiled file would run unwatched). **Open.** Nothing.

## `_prepare_cards` (lines 180-191)

**Assumes.**
- `install` puts the program's own products in the place of PyTorch's. *Contract: page `arith/fma_products.md`, L15.*
- Nobody changes the switches later. *By a search: they are set only here, at `cells/block_leaves.py:718` (switched on again), and in `checks/selftest_stage.py`, which is another stage and so another process.*

**Concludes.** It returns nothing. From then on, **in this process**:
1. If the stage uses cards: the two switches that allow TF32 are off (:187-188). They concern products of numbers with 32 bits, not of doubles.
2. If the stage is marked for the program's own products (`driver/stages.py:70-72, 74, 75`): every matrix product of PyTorch on the card is the one of `arith/fma_products.py`. This holds for the units and for the merge.
3. If the stage is marked deterministic (`cell_suprema`, `leaves`, `global_leaf`, `selftest`): PyTorch uses only deterministic algorithms.

**Not concluded: processes that this process starts.** They get the environment (`_library_settings`), but not 1 to 3.
- The leaves set the switch of 3 themselves and test the first switch of 1, the one for matrix products (`cells/block_leaves.py:718-725`). The second one (:188) is not tested there.
- The processes of `cell_suprema` and `assembly` (page `driver/ranks.md`) work without 1 and 3. No page needs more there: the entry N24 of `Audit/Common/Assumptions.md`, section 8, allows any order of the additions. No stage with 2 forms matrix products in other processes (page `arith/fma_products.md`, assumption on the helper processes).

**Computes.** Nothing.

**Why.** Read off from the lines. For a stage without cards :184-185 return before 1 and 2; none of the five stages of 2 is of this kind. ∎

**Used by.** `main` (:355), before the function of the stage is called. Pages `arith/fma_products.md`, `orbit/box.md`, `defect/defect.md`, `adjoint/adjoint_defect.md`.

**Open.** Nothing.

## `_memory_errors` (lines 194-221)

Exact: it reads and compares texts.

**Assumes.** The program `nvidia-smi` reports for each card its number, its name (UUID), whether error correction of the memory is on, and the number of errors that could not be corrected. *Specification: NVIDIA. The count is the "volatile" one; it begins anew when the driver of the card is loaded again.*

**Concludes.** One output: a list with the pair (state of the error correction, number of uncorrected errors), as texts, for the cards 0, …, c−1 that PyTorch sees in this process, where c is the number of names in `cards`. Without cards the list is empty. If it returns:
1. Each of these cards is among the cards that `nvidia-smi` lists.
2. Card i is the card that CUDA_VISIBLE_DEVICES names in place i (*test* :219-220). **Not under the card-sharing service of NVIDIA:** then only 1 is tested, and a line is printed (:212-215).

It does not judge the pairs. A report that cannot be read stops the call with an error.

**Used by.** `_card_state` (:232), so before and after each unit; `driver/arithmetic.py:22`, once for each card in the stage `arithmetic`, which makes the same demand as :258. **Open.** Nothing.

## `_arithmetic_of_this_machine` (lines 249-262)

*With its parts `_card_state` (224-232), `_card_state_in_child` (235-241) and `_probe_passed` (244-246).*

**Assumes.**
- `host` and `card` of `arith/float_checks.py` return only if each of their tests passed. *Read there, `arith/float_checks.py:73-80, 146-178`: each test is a `require`.*
- The process that is started for the cards sees the same cards. *Specification: it gets the same environment.*

**Concludes.** Two outputs: a table with the numbers of tests, and the list of `_memory_errors`. If it returns, then at this moment:
1. The tests of the arithmetic of the processor passed. What they try stands on the page `arith/float_checks.md`, and in `Audit/Common/Assumptions.md`, sections 1, 2, 5 and 8 (L3, L11).
2. *With `cards` true (each unit):* the tests of the card passed on **every** card of the process, in a kernel and through PyTorch. On each card error correction is on and the number of uncorrected errors is 0 (*test* :258).
3. *With `cards` false (each merge):* no card is tested and no memory is looked at. The list is empty.
4. The settings of NumPy for its reports are the same as before (:255). So a range monitor that was started before has not lost its setting, and these tests are no events.

**What it is worth.** 1 and 2 are tests of a few numbers. They are evidence for the standing assumptions and no proof of them. An error of the memory that the hardware does not report is not seen.

**Computes.** Nothing.

**Why.** *2.* The other process makes the tests for the cards 0, …, c−1 and returns one result for each; an error there is raised again here (*specification: Python, `apply` of a pool*). :260 demands c results, each with "passed" true and at least one test. If that process is killed, the call may wait for ever; then nothing is concluded. ∎

**Used by.** `main` (:370 for a unit, :388 for a merge). `final.py:320` demands that every unit and merge of the stages before `final` has noted the result. Pages `checks/underflow.md`, `bounds/bernstein.md`, `data/format.md`, `arith/range_monitor_torch.md`, `orbit/tables.md`.

**Open.** Nothing.

## `_same_package` (lines 265-274)

Exact. If it returns, the checksum of the whole program, formed at the start of this process (:347-348), is the one that a unit of `data_hash` of this working folder has noted, namely the unit that the plan of the stage names. So the unit or merge ran the same program as that unit. A folder can have several units of `data_hash`, one for each name given at a start; that they agree is not tested here, but by `final` (*contract of `package_checksum`, page `driver/store.md`*). The note is read without a comparison of its own checksum; `final.py:408-413`, called from :451-459 there, compares the program of all units and merges before `final` with its own. A difference is an error of another kind (code 1). **Used by.** `main` (:366), for every stage except `data_hash`; pages `models/exact_checks.md`, `exterior/stage.md`. **Open.** Nothing.

## `_require_cards` (lines 277-288)

Exact. If it returns, the number c of names in CUDA_VISIBLE_DEVICES is: 0 for a stage without cards; 1 for a unit of a stage with one card, and for every merge of a stage with cards; at least 1 for a unit of a stage with all cards. **Used by.** `main` (:352); pages `count/tree_stage.md`, `elimination/block.md`. **Open.** Nothing.

## `_checksums_of_read_files` (lines 294-330)

**Assumes.**
- `OPENED` names the data files that this process opened. *Contract of `_opened`, page `data/read.md`; files opened in child processes are missing (`Audit/Common/Assumptions.md`, section 8, N27).*
- A file with the same size, time of last change and number on the disk has the same content as when its checksum was put into the table. *Specification, as for `Store.digest`, page `driver/store.md`.*

**Concludes.** One output: for each name in `OPENED` the SHA-256 of the file **at the time of this call**, that is at the end of the unit or merge. It is taken from the table in the folder `data_digests` if the three marks agree, otherwise computed now and put into the table.

It does not say that the file was the same when it was read. *For the stages before `final`, `final.py:332-344` demands that every noted checksum is the one of the list that `data_hash` hashed. For `clauses` and `side_conditions` nobody does (`Audit/Common/Assumptions.md`, section 8, N27). So a change that stays is seen; a change that is taken back is excluded by N9 (`Audit/Common/Assumptions.md`, section 8).*

**Computes.** Checksums.

**Why.** Read off from the lines. The marks are taken before the checksum is formed (:309), so a file that changes in between gets an entry that does not fit later marks. ∎

**Used by.** `main` (:381, :396); `final.py:283-344`. **Open.** Nothing.

## `main` (lines 333-410)

It rounds nothing. It is written like a contract, because many pages rely on it.

**Assumes.**
- The contracts of the functions above, of `install` (`arith/range_monitor_numpy.md`), and of `Store.bind_stage`, `Store.require_current`, `Store.close_unit`, `Store.close_stage` (`driver/store.md`).
- Each unit and each merge is a process of its own. *Caller: `driver/run.py:138, 254`.*
- `mode` is one of the three words, and with `--unit` a name follows. *Caller: `driver/run.py:100, 138, 254`.*

**Concludes.** One output, the code 0 or 3; or an error is raised, which becomes the code 1.

*Before the function of the stage (unit or merge):*
1. The conclusions of `_library_settings`, `_source_files_only` and `_prepare_cards` hold.
2. If the stage has a list of modules for the range monitor of NumPy (`weights`, `exterior`, `clauses`), the monitor was installed **before any of these modules was loaded** (:340-342), and before the data were opened.
3. The code of the stage is the one with which the stage was begun (:346), and the program is that of the working folder (`_same_package`; not called for the stage `data_hash` itself, :365).
4. `_arithmetic_of_this_machine` returned, for a unit with its cards, for a merge without them.
5. The working precision of Arb is 53 bits (:375, :392). After the function it is 53 bits again, or the unit or merge fails (*test* :377, :394). So a function that sets no precision itself works with 53 bits, unless something that it calls changes it.

*A unit with code 0:*
6. The function of the stage was called once, with this unit, and returned. After it every card still has error correction on and 0 uncorrected errors (*test* :379 with :258). Then the notes were stored (:381-385) and the unit was closed (:386), as the last step.
7. No note about an earlier start of this unit in this working folder has the word "failed" (:356-364); such a unit is not started again. The stages `final`, `clauses` and `side_conditions` are excepted.

*A merge with code 0:*
8. **All units of the plan were complete, and what each of them had read was still current, before the merge function was called** (:390-391).
9. The merge function was called once and returned. Its notes were written, and the stage was closed with its summary (:393-400), as the last step.

*In every other case* (code 3, code 1, or the process is killed):
10. **A failed test, or an error before the closing, leaves the unit without a list `DONE` and the stage without a list `COMPLETE`.** The only other case: the process is killed, or ends with an error in the last lines (:476-478, output and `_end_descendants`), when the list is already in place. Then 1 to 7, or 1 to 5, 8 and 9, hold all the same, and only the code is wrong; the next start of the driver takes the unit or stage as done (`driver/run.py:248, 273`), which is right. *That no older list is there: the driver removes the folder of a unit before it starts it (`driver/run.py:137`), and starts a merge only for a stage without `COMPLETE` (`:273`).* Without a list `Store.get` and `Store.summary` refuse the results, and the driver does not go on to PASS. For code 3 the message is written to the file `FAILED` and to the notes of the unit or merge (:401-409); at the return :364 only to `FAILED`.

*One place where a merge closes a unit itself:* `bounds/stage.py:103-105` closes the joined unit "all" before the last tests of this merge. If one of these fails, "all" has a list `DONE`, but the stage has no `COMPLETE`. The driver starts no stage that reads it, except for a hand-made start of single units (`driver/run.py:236`), and PASS needs the merge once more. So no result of a run with PASS rests on it.

*With `--units`* only the names of the units are printed. The arithmetic is not tested, no monitor is installed and no card is prepared. No number of the problem comes from there.

**What it does not say.**
- Only two kinds of errors give code 3, and only inside the block :368-400: a failed `require`, and an `ArithmeticFault` of the products of whole numbers (:96-99, :401). All others, also those raised by `driver/store.py` in 3 and 8 and a failed `require` before the block, give code 1; they are not written to `FAILED` or to the notes. For 10 this makes no difference.
- The tests of the arithmetic are not repeated after the unit; only the state of the memory is (:379).
- For a merge no card is tested. The merge functions of all stages with cards were read, and what they call was searched for arrays on the card. No bound was found that is formed there on the card. For `geometries` the merge also makes the general setup of the leaves (`count/geometry_stage.py:89`). A second reader followed it: `cells/leaf_setup.py:376-412` reads files and keeps numbers of Python and NumPy, and the list of keys is made from boxes, degrees and mode limits alone (`count/conformity.py:87-107`). Nothing is on the card.
- A failed merge may be started again (:356 asks for `--unit`). `final.py:417-447` counts such starts.

**Computes.** Nothing.

**Why.** *2.* Before :342 only files of `driver/`, `arith/build.py`, `arith/checks.py`, the package file of `arith/` and the file of the monitor itself are loaded; and `install` itself stops if a module of the list is there already. *5.* :375 and :392 are the last lines before the call. *6, 9.* `close_unit` and `close_stage` stand after all tests in the same block, so a failed test or an error passes over them. *8.* For each name of the plan :391 reads the note "read" of the unit; `Store.checked` refuses a unit without `DONE`. *10.* `DONE` and `COMPLETE` are written only at :386, :400 and at the place named above (searched), each at the end of the call and in one step (page `driver/store.md`). An error before the block :368-400, and the return at :364, leave `main` at once. If the process is killed inside `close_unit`, the folder has its final name but no `DONE`, and counts as not done. The code is 0 only if `main` returned 0 (:470-479); the two lines that do so are :351, for the list of names, and :410, after the block. The driver tests before each merge that all units are done (`driver/run.py:251`), and prints PASS only after the loop over all stages (`driver/run.py:272-282`); see `Audit/Common/Words.md`, section 4. ∎

**Used by.** Every page that names a failed test, a finished unit, the range monitor of NumPy or the precision of Arb by a line of this file; for example `final.md`, `exterior/stage.md`, `exterior/labels.md`, `weights/functions.md`, `plane/admissible_charge.md`, `models/stage.md`, `defect/projected_stage.md`, `defect/reader_check.md`, `count/tree_stage.md`, `driver/store.md`. Conclusion 5: `final.py:853`, `defect/projected_stage.md`.

**Open.** Nothing.

## Other functions

| function | lines | what it is |
|---|---|---|
| `starts_log`, `add_start`, `starts_elsewhere`, `_lines_of`, `starts` | 50-82, 102-125 | glue: the notes about the starts of a unit. A line that cannot be read counts as a failed test if the word "failed" stands in it, otherwise as a stop by the machine |
| `kind_of_stop`, `_faults` | 85-99 | glue: sorts a failed test into three kinds, for the notes. It decides whether the unit may be started again, not whether it is closed |
| `Context.__init__`, `Context.unit_folder` | 165-177 | glue: opens the data and their parameters anew in each process, and the store; the cards are the names in CUDA_VISIBLE_DEVICES |
| `_card_state`, `_card_state_in_child`, `_probe_passed` | 224-246 | parts of `_arithmetic_of_this_machine`; the second one is also used at :379, without the tests of the arithmetic |
| `_descendants`, `_end_descendants` | 413-464 | glue: ends all processes that are left, after `main` has returned |
