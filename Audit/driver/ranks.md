# driver/ranks.py

This file starts one process for each card, calls the same function in each, and collects the results.
It computes nothing. It is used by the stage `cell_suprema` (`cells/suprema_stage.py:107`) and twice by the stage `assembly` (`count/assembly.py:150-151`).
A line number without a file belongs to this file.
Read a second time on 29 December 2026: every section against the source and both callers, the argument done again. Two sentences were corrected: which error is raised if several processes fail, and which settings are not handed on. Not checked: the Python documents of `multiprocessing`, and the pages of the functions that are called. No program was run.

## `run_ranks` (lines 56-102)

*With its parts `_rank_main` (18-44), which runs in each new process, and `_build_dir` (47-53).*

**Assumes.**
- Python hands an object from one process to another without change, doubles bit for bit. *Specification: Python documents of `multiprocessing` and `pickle`.*
- `world` is the number of cards that this process sees. *Callers: `cells/suprema_stage.py:105`; `count/assembly.py:150-151` with the names of the cards, page `driver/worker.md`, `_memory_errors`.*
- The first argument is a function with the contract that its own page states. *Callers: `_on_card` (`cells/suprema_stage.py:44-56`), `_phase` (`count/assembly.py:165-167`).*

**Concludes.** One output. If the call returns:
1. The function was called once in each of `world` new processes, the process r with the arguments r, `world`, the path of the meeting file, and the given ones. The current card of process r is card r (:28; only if `backend` is given, and both callers leave it at its default "nccl").
2. The output is the list of the results in the order r = 0, 1, …, `world`−1. No result is missing.
3. All these processes have ended.

If a process ends with an error or is killed before it has handed over its result, the call returns nothing: it raises an error, or in a bad case waits for ever (below). The kind of the error follows the first failure that the parent finds (:72-90). If this is a failed test of the program (`require`), the error is again a failed test with the same message (:98-99). Every other error, also an `ArithmeticFault`, becomes an error of another kind. So if one process fails a test and another one reports a different error first, the failed test is not named. Then the unit is not closed (page `driver/worker.md`, `main`, conclusion 10).

**What it does not say.**
- An error **after** a process has handed over its result can stay unseen. *Harmless for both callers: the function of the stage has then ended.*
- If a process waits for ever, or if its result cannot be handed over, the call does not return. Nothing is concluded then.
- *Settings.* A new process gets the environment of the parent, and so conclusions 1 and 2 of `_library_settings` (page `driver/worker.md`). It does not get what the parent has set inside of PyTorch, NumPy or Arb: deterministic algorithms, the two switches that forbid the short format TF32, the program's own matrix products, the range monitor of NumPy, the working precision. *Both callers do without them:* neither stage is marked for the own products or for this monitor (`driver/stages.py:42, 57-58`). `cell_suprema` is marked deterministic, but its page and the pages below it name no such switch; the additions in unknown order are covered by N24 (`Audit/Common/Assumptions.md`, section 8). The switches for TF32 concern only numbers with 32 bits; besides, both stages are "count" stages, so NVIDIA_TF32_OVERRIDE = 0 stands in the environment. For the precision of Arb each page names its own lines.

**Computes.** Nothing.

**Why.** The loop :72-90 ends only if `world` different processes have handed over a value, or if a failure was found. Each process hands over at most one value, under its own number r (after it, at most a report of an error, :40-41). The list :102 is formed only without a failure. A process that ended with a code other than 0 and without a result is found at :78-83. The parent waits for the end of all processes at :92-95. ∎

**Used by.** `cells/suprema_stage.py:107`, `count/assembly.py:150-151`; pages `count/assembly.md`, `cells/suprema.md`, `cells/suprema_stage.md`, `assembly/final_map.md`, `assembly/final_system.md`.

**Open.** Nothing.

## Other functions

| function | lines | what it is |
|---|---|---|
| `_rank_main` | 18-44 | part of `run_ranks`: sets the names for the communication, the folder for compiled kernels and the card, calls the function, hands over the result or the error |
| `_build_dir` | 47-53 | part of `run_ranks`: the folder for compiled kernels of the parent |
