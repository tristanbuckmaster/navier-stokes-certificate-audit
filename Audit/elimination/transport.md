# elimination/transport.py

This file makes one large piece of memory of the processor for the stored forms that do not fit on the card.
It computes no number. It has a page because the memory is not made by PyTorch, and because work on several streams of the card reads and writes it.
The *arena* is the object that hands out parts of this memory, called *runs* (`Audit/elimination/stored_forms.md`). A *stream* is a queue of work on the card. The *main stream* is the one on which the caller works.
Written and read a second time on 29 December 2026; by hand, not in Lean.

## `pinned_host_buffer` (lines 28-52)

**Assumes.**
- `nbytes` ≥ 1. *Caller: `elimination/stored_forms.py:154-156`; the arena asks for it only if its budget is not 0, and rounds the budget down to a multiple of 4096. A budget from 1 to 4095 would give 0. The budgets used are many gigabytes (`count/tree_stage.py:109-112, 170`, `assembly/final_system.py:665`).*
- The system hands out fresh memory that nobody else uses and that holds zeros. *Specification: `Audit/Common/Assumptions.md`, section 8, N30.*
- After a status 0 of `cudaHostRegister` the card can copy from and to this memory, and such copies take their place in the order of their stream, also those that do not wait. *Specification: CUDA documents of `cudaHostRegister` and on the order of a stream; `Audit/Common/Assumptions.md`, section 3.*

**Concludes.** Outputs: the returned array of `nbytes` bytes; one more entry in the list `_regions`. If the call returns:
1. The array begins at a multiple of 2 MiB, so also at a multiple of 4, as needed for 32-bit words. All its bytes are 0.
2. It lies wholly inside memory that belongs to it alone. This memory exists until the process ends.
3. The whole of it is registered with CUDA. *Test: :50; another status stops the call.*

**Computes.** The size is `nbytes`, rounded up to a multiple of M = 2 MiB. M bytes more are asked for, and the array begins at the first multiple of M. How the pages are touched and whether they are large ones (:38-48) changes only the speed.

**Why.** Let b be the address of the memory and o the smallest number ≥ 0 with b + o a multiple of M. Then o < M, so o + size ≤ size + M, and the array fits. The only numbers written are zeros. `_regions` keeps the memory alive, and nothing is ever taken out of the list. The registration at :49 names exactly the array of `size` bytes, and `nbytes` ≤ `size`.

If a copy brought wrong words to a stored form, the check number of the form would show it when the form is added (`elimination/numeric.py:247`, `elimination/factor.py:1145`), but for an accident; the argument above does not use this.

**Used by.** `elimination/stored_forms.py:156`, for the arenas at `count/tree_stage.py:192` and `assembly/final_system.py:664`, and in the self-test for those at `checks/selftest_stage.py:2804, 3478`. (The arena at `elimination/block.py:318` has no memory of the processor.)

*What the elimination needs of this memory.* By reading all lines that touch an array with a run:

| lines | what happens | why the right words are there |
|---|---|---|
| `elimination/stored_forms.py:197, 520, 679, 858` | copy from the card, waits | complete when the call returns. *Specification: `Assumptions.md`, section 8, N17 (a). PyTorch's sentence is about every copy without the option "do not wait", whoever made the memory* |
| `elimination/factor.py:409` | copy of rows of the factor from the card, does not wait | read only by a `RowFeed`, whose stream first waits for the main stream (`elimination/factor.py:450`; `Audit/elimination/factor.md`, `FactorStore.store`) |
| `elimination/factor.py:1021` | copy of the complement from the card, does not wait | the main stream waits at `elimination/factor.py:1102`, the processor for the whole card at `:1164` |
| `elimination/stored_forms.py:588`, `elimination/factor.py:477, 484` | copy to the card, does not wait. At `:588` it is a copy function of CUDA (`elimination/kernels/factor.cu:544-550`), at the other two one of PyTorch | the words were complete before (rows above). The kernel that reads the copy runs later on the same stream |
| `elimination/stored_forms.py:898-899` | the processor writes a file from it, or reads a file into it | it first waits for the whole card (`:897`), and the call ends when all threads are done |
| `elimination/stored_forms.py:615, 1002` (the second only in the self-test), `assembly/final_system.py:231` | copy to other memory or to the card, waits | as in the first row; PyTorch's sentence is about both directions |

*A run is given back only when no copy uses it any more.* The places: `elimination/factor.py:1165-1168`, after the wait for the whole card at `:1164`; `elimination/factor.py:640`, after `reset_flags` (`:638`), which also waits for it; `elimination/stored_forms.py:419`, where only copies that wait were made; `elimination/stored_forms.py:939`, after `file_io` (`:943` there is for a form that was written before and kept; no caller keeps one); `elimination/numeric.py:344`, where the copies to the card stand on the main stream before the check number that `:247` there has read; `elimination/block.py:401` and `assembly/final_system.py:480`, after copies that wait; in the self-test `checks/selftest_stage.py:2862, 2874, 3490`, also after copies that wait. So a run that is handed out anew is not read or written by older work.

*No kernel gets an address in this memory.* The kernels that read or write stored words get an array on the card, and a copy goes between it and the run: `elimination/stored_forms.py:515, 588-591, 673, 809-858, 1002`, `elimination/factor.py:403, 475-486, 1087-1090`. (At `elimination/stored_forms.py:645` and `assembly/final_system.py:124` the words come from ordinary memory or from the card, never from a run: the callers hand over leaves and roots that were read from files or copied.) So part (b) of N17, "the card reads and writes it at the same address", is not needed here.

**Open.** Nothing.

## Other functions

| function | lines | kind | one line |
|---|---|---|---|
| `free_huge_blocks` | 14-25 | glue | how many large pages the system has free; it decides only how the memory is touched |
