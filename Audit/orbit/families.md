# orbit/families.py

A field is a sum of *scalars*. A scalar is a product of powers with an expansion Σ c_{il}·B_i(t)·N_l(x), one for each key (a pair of whole numbers). The reader `data/read.py` collects all keys with the same *signature* into one *family*: same name, same bases in t and x, same exponents, same powers, same type.
This file holds these families in the memory of the host and gives, for one cell (μ, ν) of the mesh in t and x, the coefficients whose basis functions live on that cell. It computes no number: it only sorts and copies.
Its users are `orbit/defect_program.py`, `adjoint/adjoint_defect.py`, `adjoint/second_model.py` and the stages `defect`, `defect_projected`, `second_model`, `adjoint`, `norms`; the stage `ranges` reads the values on the host (`defect/ranges.py:349`). All work on the card runs on one stream: no file of `orbit/`, `defect/`, `adjoint/` names another one (searched).
Read a second time on 29 December 2026: every section against the source, the proofs done again, the suppliers at their lines, also those in `data/read.py`. No program was run and no field of the data was opened.

**Entities.** On an axis with C cells the breaks and the cells are counted alternately: 0, 1, 2, …, 2C for break, cell, break, …, break. A function that belongs to the inner break number a lives on the cells a−1 and a; a function that belongs to a cell lives only there. So the functions that live on the cell a are those of the entities 2a, 2a+1, 2a+2.

## `sort_name` (lines 27-36)

Exact. It gives the place of a name in the fixed list of 18 names (:14-20). A name that is not in the list stops the call. The place only fixes the order in which families are added, so that this order is always the same. **Used by.** `orbit/defect_program.py:307`. **Open.** Nothing.

## `space_tuple` (lines 39-49)

Exact. It writes the description of a basis as a tuple that can be compared: the constant space becomes one fixed tuple; a Hermite space keeps all its five entries (word, breaks, two whole numbers, scales). *Assumes* that breaks and scales are doubles and the two numbers whole. *Caller: `data/read.py:112-117` (test :116), `155-173, 624-625`.* So two spaces get the same tuple only if they are equal, and the numbers are not changed. **Used by.** Line 81. **Open.** Nothing.

## `ScalarFamily.from_entry` (lines 79-89)

**Assumes.** The entry is one that `_Family.close` made (`data/read.py:284-340`), perhaps with the field `order_one` added. *Caller: line 125, with the results of `half_domain` (`data/read.py:343-355`) and `potentials` (`data/read.py:587-683`). The properties of the entry belong to the page of `data/read.py`.* With E = e·n + e′, where e is the entity in t, e′ the entity in x, and n the number of entities in x:
- the four arrays K (place of the key), I (index in t), J (index in x), V (value) are sorted by E; `ptr`[E] is the first place with entity ≥ E, for E = 0, …, (number of entities in t)·n. *Caller: `data/read.py:303-311`.*
- `act` marks every cell and key where a stored coefficient lives; `deg` bounds the degrees on each cell; `order_origin` is an order of vanishing at t = 0. *Caller: `data/read.py:314-324`.*

**Concludes.** Output: one object; the entry is not changed.
1. `host` is the list of the four arrays in the order **K, I, J, V**. So `host`[3] holds the values, and no other field of the object holds them or their sign.
2. `sig` = (name, space in t, space in x, exponents, powers, type); `keys`, `n`, `t_order`, `ptr`, `active`, `degrees` are the numbers of the entry, unchanged.
3. `order_one` is the number of the entry, or 0 if it has none. It is read only for the potentials (`adjoint/adjoint_defect.py:188`), where the reader always gives it (`data/read.py:673`).
4. `n_x_entities` is n, the same number as at `data/read.py:300`: 2·(number of breaks in x) − 1. This also holds for the constant space, which is described with the breaks 0, 1.
5. The store of `t_stripe` is empty: nothing is on the card yet.

The arrays of `host` share their memory with the entry if they are contiguous. A caller that writes into them would change the entry too. *None does: the only change is `adjoint/second_model.py:63`, which puts a new array in the list.*

**Computes.** Nothing.

**Why.** Read off from the lines.

**Used by.** Line 125. Conclusion 1 is used by `adjoint/second_model.py:63` and `defect/ranges.py:349`.

**Open.** Nothing.

## `ScalarFamily.t_stripe` (lines 91-104)

**Assumes.**
- 0 ≤ μ < number of cells in t. *Caller: `on_cell`, with the μ of `locate` (`orbit/defect_program.py:328`, `adjoint/adjoint_defect.py:133`). Test: `locate_cell` stops if the cell of the grid is not inside one cell of the space (`orbit/bases.py:75-76`).*
- The arrays in `host` are not changed after the first call. *Caller: the only change is `adjoint/second_model.py:63`, made before any cell of this field is read (`adjoint/second_model_stage.py:17-18`).*
- Copies and later work on the one stream take effect in order. *Specification: `Audit/Common/Assumptions.md`, section 3 and L12.* The copy is started with "do not wait" from ordinary host memory. This memory belongs to the object and stays, so what the page `orbit/cell_grid.md` (`on_card`) says about memory that is freed at once is not needed here.

**Concludes.** Output: μ, the place `first`, and the four arrays on the card, cut to the coefficients with entity 2μ, 2μ+1, 2μ+2 in t (for the constant space in t: all). Changed: one store, which keeps exactly this output. A second call with the same μ returns it. A call with another μ makes it anew. So there is never a copy that belongs to another cell than the μ stored with it. But a copy made before a change of `host` would keep the old numbers; see the second assumption.

**Computes.** Nothing. The copies have the same bits.

**Why.** The entities e·n + e′ with e in {2μ, 2μ+1, 2μ+2} are the numbers from 2μn to (2μ+3)n − 1, a run without gaps, and the arrays are sorted by them. If the copy runs out of memory, the store is not written, because it is set after the list is complete.

**Used by.** Line 110.

**Open.** Nothing.

## `ScalarFamily.on_cell` (lines 106-116)

**Assumes.** Conclusions of `from_entry` and `t_stripe`; (μ, ν) is a cell of this family. *Caller: `orbit/defect_program.py:382`, with the μ, ν from `:328-329, 349` or, for the potentials, from `adjoint/adjoint_defect.py:133-140`; both by `locate`, test `orbit/bases.py:75-76`.*

**Concludes.** Output: four arrays K, I, J, V on the card, of equal length. **They list exactly the stored coefficients of the family whose basis functions live on the cell (μ, ν), each once, with the place of its key, its index in t, its index in x and its value, bit for bit.** Only the store of `t_stripe` changes.

**Computes.** For each of the three entities e in t it cuts out one run of places, from `ptr`[en + 2ν] to `ptr`[en + 2ν + 3], and joins the three runs.

**Why.** A function lives on the cell exactly if its entities are in {2μ, 2μ+1, 2μ+2} and {2ν, 2ν+1, 2ν+2}. For fixed e the wanted numbers en + e′ are three neighbours, so one run of the sorted list. The three runs are disjoint. No entity is left out at the ends: 2μ+2 and 2ν+2 are at most the last entity. In a constant direction every coefficient has the entity 0. In t only e = 0 is read, and `first` is 0; in x the only cell is ν = 0, and the run contains 0. ∎ *(The other branch for n = 1 is never taken, since n ≥ 3.)*

That each coefficient is stored once is *tested* at `data/read.py:309`; that the values are finite at `data/read.py:294`. Coefficients equal to 0 are not stored (`data/read.py:278-281`).

**Used by.** `orbit/defect_program.py:382`, in `evaluate_batch`, and so all values of fields on the card.

**Open.** Nothing.

## `field_on_card` (lines 119-128)

**Assumes.** The list of families has no two entries with the same signature. *Caller: `half_domain` and `potentials` keep the families in a dictionary with the signature as key (`data/read.py:389, 605`) and close each once (`data/read.py:425, 671`). `space_tuple` keeps different spaces different. `without_pressure` (`adjoint/adjoint_stage.py:31-34`) only leaves families out.* This function does not test it: with two equal signatures the first family would be lost without a message.

**Concludes.** Output: a new dictionary; the argument is not changed. It has the constants `par` and the cut-off `chi` of the argument; the families under their signatures, all of them, each made by `from_entry`; the word `form`; and `n`, the number of coefficients of these families, counted here. The pressure is there exactly if the argument has it. The word `form` is that of the argument, or 'rot'. *`half_domain` always gives 'rot' (`data/read.py:354`); the first part of the result of `potentials` has no such entry (`data/read.py:681`).*

In spite of the name nothing is copied to the card here; this happens at the first use of a cell.

**Computes.** Nothing.

**Used by.** `defect/defect.py:348`; `defect/projected_stage.py:50`; `adjoint/second_model_stage.py:16-17`; `adjoint/adjoint_stage.py:56-62, 88-89`; `adjoint/norms_stage.py:32, 35, 41, 50`.

**Open.** Nothing.

## Other functions

| function | lines | what it is |
|---|---|---|
| `ScalarFamily.__init__` | 64-76 | part of `ScalarFamily.from_entry`: stores the fields; the store on the card is empty |
