# weights/class_certificates.py

A *label* is a pair ι = (n, l) of whole numbers. Some weights of the certificate act only on labels in T = {φ ≥ L+1}, where φ is l or l−n and L ≥ 0 is a stored whole number (a *level*). With ι they treat −ι, so −T enters too. There are infinitely many labels. This file puts them into finitely many classes and finds, for each class, whether it lies in T and which shifts β can carry a label across the border of T.
The results go to `weights/tail.py` (bounds for each class) and to `checks/clauses.py`.
All numbers are whole numbers and fractions of Python, of any size. Nothing is rounded. The range monitor is on, but its product and quotient give such numbers back unchanged (`arith/range_monitor_numpy.py:79-106`).
**Conditions.** A *condition* is a triple (a, b, c) of whole numbers; ι satisfies it if a·n + b·l ≥ c. A list C of conditions stands for the set [C] of all ι that satisfy every one of them.
A failed test ends the unit of work (`driver/worker.py:401-409`); nobody catches it and goes on.

## `certified` (lines 13-31)

An exact function, written like a contract: every statement of this file about infinitely many labels comes from it.

**Assumes.** The conditions in C, the pair (f₁, f₂) and the numbers f₀, B are whole numbers. *Caller: lines 36 and 41 with f₀ = 0 and the lists that `tail_classes` makes (lines 45-46, 50-51, 72, 74, 77); line 86; `weights/tail.py:379`, with f₀ = 0, B from `:375` and lists from `:376, 378`. They are formed from the levels (`weights/tail.py:102`), the harmonics (`weights/tail.py:86, 90`, `checks/clauses.py:444`) and constants, all whole numbers of Python.* This matters: with a double as f₀ the last comparison would be rounded.

**Concludes.** One output, true or false.
- True: f₁n + f₂l + f₀ ≥ B for all real (n, l) in [C].
- False: nothing is claimed. It does not mean that the inequality is wrong.

If [C] is empty, "true" says nothing. A condition with a = b = 0 can lead to a division by zero, and then there is no result; no caller has such a condition (the pairs (a, b) are ±(0, 1) and ±(−1, 1)).

**Computes.** It looks for a proof of the inequality, in this order:
1. If f₁ = f₂ = 0: true or false as f₀ ≥ B or not.
2. One condition (a, b, c) of C and a fraction λ ≥ 0 with λ(a, b) = (f₁, f₂) and f₀ − B + λc ≥ 0.
3. Two conditions (a, b, c), (a′, b′, c′) of C with ab′ − ba′ ≠ 0 and the fractions x, y with x(a, b) + y(a′, b′) = (f₁, f₂) (Cramer's rule), if x, y ≥ 0 and f₀ − B + xc + yc′ ≥ 0.

It gives true as soon as one is found, else false.

**Why.** Case 1 is clear. In case 3 multiply a·n + b·l ≥ c by x ≥ 0, a′n + b′l ≥ c′ by y ≥ 0, and add: f₁n + f₂l ≥ xc + yc′ ≥ B − f₀. Case 2 is the same with one condition. ∎

**Used by.** `inside` (line 36), `apart` (line 41), `tail_classes` (line 86), `tail_tests` (`weights/tail.py:379`). The last call is the only one that needs case 3. It is reached only with v = L+1 (`:372`) and v′ ≤ L (for v′ = L+1 the bound is 0 and nothing is asked). There C says l ≥ L+1 and ±(l−n) = v′, and the target is n ≥ L+1−v′; if that gave false, −n ≥ L+1−v′ would be tried. True for one of the two gives |n| ≥ L+1−v′ on the class. The first is always true: n = l ∓ v′ ≥ L+1 ∓ v′.

**Open.** Nothing.

## `inside` (lines 34-36)

Exact. For two lists C, D it is true only if every (n, l) in [C], also a real one, lies in [D]: it calls `certified` for each condition (a, b, c) of D, with the target a·n + b·l ≥ c. False claims nothing. An empty D gives true, which is right. *Assumption:* whole numbers. *Caller: lines 78, 90 and 93, with the lists of `tail_classes`; there D is always the one condition of T or of −T.* The callers use only the answer "true". Open: nothing.

## `apart` (lines 39-41)

Exact. For two lists C, D it is true only if no (n, l) in [C] lies in [D]: for one condition (a, b, c) of D, `certified` has shown −(a·n + b·l) ≥ 1−c on [C], so a·n + b·l ≤ c−1 < c there. False claims nothing. An empty D gives false, which is right. *Assumption:* whole numbers. *Caller: lines 79 and 90, with the lists of `tail_classes`; D is the one condition of T or of −T.* The callers use only the answer "true". The step from c to c−1 loses nothing, because a·n + b·l is a whole number for a label. Open: nothing.

## `tail_classes` (lines 54-97)

An exact function, written like a contract, because the bounds in `weights/tail.py` for all labels rest on it.

**Assumes.**
- `levels` is a list of whole numbers ≥ 0, not empty; its last entry M is the largest. *Test: `weights/functions.py:73-75`, run at `weights/tail.py:101` before the call `weights/tail.py:164`; `weights/tail.py:102` makes the entries whole numbers of Python. The call `checks/clauses.py:447` uses the same list from a finished `tail_enclosures`.* The same test allows only **one** level; then M = L.
- φ(n, l) = l or φ(n, l) = l−n, given by its coefficients (0, 1) or (−1, 1). *Caller: constants at `weights/tail.py:163` and `checks/clauses.py:446`.*
- H, the third argument, is a finite set of pairs of whole numbers, and −β is in H for each β in H. *Caller: `weights/tail.py:90`, `checks/clauses.py:444`; both add the negatives.* The second part is needed only because the callers also read the value for −φ(β).

**Classes.** For v = 0, …, M the class v is {φ = v}; the class M+1 is {φ ≥ M+1}. The label ι *belongs to* v if ι or −ι is in the class v. So each label belongs to exactly one v, namely min(|φ(ι)|, M+1).

**Concludes.** Two outputs; nothing else is changed. The second is the function φ itself. The first is a list with one entry for each v = 0, …, M+1, in this order. Each entry has one record for each level L, with four items: `member`, `N`, `forward` (a whole number F(k) for each value k = φ(β), β in H) and `backward` (the same, G(k)). For every label ι that belongs to v, every β in H and k = φ(β):
1. `member` = 1: ι or −ι is in T. `member` = 0: neither is.
2. If `member` = 1, then N = 2v and 2|φ(ι)| ≥ N ≥ 2(L+1). If `member` = 0, then N = 0, and the callers do not read it.
3. F(k) is 0, 1 or 2 and is at least the number of signs ± with ±ι ∉ T and ±ι+β ∈ T.
4. G(k) is 0 or 1. If `member` = 1 and κ = ι or κ = −ι is the label in T, then G(k) = 1 whenever κ−β ∉ T. If `member` = 0, then G = 0, and the callers do not read it (`weights/tail.py:194-195`).
5. With one level L the values are known. Here [·] is 1 if the statement holds, else 0.

| v | `member` | N | F(k) | G(k) |
|---|---|---|---|---|
| 0, …, L | 0 | 0 | [k ≥ L+1−v] + [k ≥ L+1+v] | 0 |
| L+1 | 1 | 2(L+1) | [k ≥ 2L+2] | [k ≥ 1] |

So F(k) + F(−k) ≤ 2 and F(0) = G(0) = 0. `tail_enclosures` uses this too.

3 and 4 are one-sided: on the class φ ≥ L+1 a shift is counted if it crosses the border for some label of the class. That is what the callers need, because they put F and G only into upper bounds.

**Computes.** The class is written as the condition φ ≥ v, for v ≤ M together with −φ ≥ −v. T is the condition φ ≥ L+1.
- `member`: exactly one of these must hold, else the test at lines 80-81 stops: the class is `inside` T (1), or it is `apart` from T and from −T (0). If it is `inside` −T, the test stops as well.
- N = 2v if `member` = 1. The test at lines 86-87 demands that `certified` shows 2φ ≥ N on the class and that N ≥ 2(L+1).
- F(k): take one β with φ(β) = k. Count 1 for the class C, unless C is `inside` T or C+β is `apart` from T. Add the same count for −C.
- G(k) = 0 if `member` = 0 or C−β is `inside` T, else 1.

One β for each k is enough: every condition here is about φ or −φ, so the shifted lists depend only on k. With one level neither test can fail (see below).

**Why.** 1 to 4: contracts of `inside`, `apart`, `certified`; −C and C±β are exactly the sets that `reflected` and `translated` describe. A count 0 for C means: no κ in [C] has κ ∉ T and κ+β ∈ T. Use this for C and −C; one contains ι, the other −ι.
5: all conditions are ±φ ≥ c, so in `certified` only a condition with the same sign can serve, and two conditions have determinant 0. Hence φ ≥ c is `inside` T exactly if c ≥ L+1, and −φ ≥ c is `apart` from T exactly if c ≥ −L; for −T exchange φ and −φ. For v ≤ L the class has −φ ≥ −v ≥ −L and φ ≥ v ≥ −L, so it is `apart` from T and from −T; for v = L+1 it is `inside` T, not `inside` −T and not `apart` from T. So exactly one of the three holds. The test of N passes with λ = 2, since 2(L+1) ≥ N = 2(L+1). For F and G: if v ≤ L, C+β has −φ ≥ −v−k and −C+β has −φ ≥ v−k; if v = L+1, only −C+β matters, with −φ ≥ L+1−k; and C−β has φ ≥ L+1−k. ∎

**Used by.**
- `tail_enclosures` (`weights/tail.py:164`): φ at `:165`; F(k) + F(−k), or F(0) for β = 0, at `:179`; `member` at `:194`; G at `:196`; N at `:198`.
- `table_gaps` (`checks/clauses.py:447`): the number of classes at `:448` and `member` at `:449`.

**Open.** Nothing.

## Other functions

| function | lines | what it is |
|---|---|---|
| `reflected` | 44-46 | part of `tail_classes`: from C the list with −a, −b, c in each condition. ι satisfies it exactly if −ι satisfies C |
| `translated` | 49-51 | part of `tail_classes`: from C and β the list with a, b, c + a·β₁ + b·β₂. ι+β satisfies it exactly if ι satisfies C |
| `tail_classes.leaves` | 89-90 | part of `tail_classes`: the count 0 or 1 for one list and one β, described at F(k). It is made and used for the same level |

There is no proposal and no function that is never called.
