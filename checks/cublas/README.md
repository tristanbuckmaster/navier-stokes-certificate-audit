# Every matrix product of the three stages, checked on the card

The stages `bounds_second_model`, `cell_models` and `holds` take bounds from matrix products of cuBLAS. Nothing is known on how cuBLAS forms a number. `cublas_checked.py` computes these stages of a finished run again, tests every number that cuBLAS gives against a second sum with a proved error, and compares all that the stages store with the files of the run, bit by bit. The theorem below is proved by hand, not in Lean.

## How to call it

    python3 -B cublas_checked.py --selftest                          (no card, made-up sizes)
    python3 -B cublas_checked.py DATA WORK PROGRAM [--stage NAME [--units FIRST:END]]

DATA holds `orbit/` and `count/`, WORK is the output folder of the run, PROGRAM is the folder `nsorbit`. It reads the three and writes nothing there. It needs one card and the library versions of the run. Exit 0: passed; 1: not settled; 2: the check does not work on this machine. The script that ran has the SHA-256 23cb9d5efd9adc38ce7d97f5eca5a43cabd25cdd890b74a177e3ecfa9f63267a. The file here differs from it only in the words of comments and docstrings; no line of code differs. Its SHA-256 is cb0b0f98741f575edb365b9c772e25d18b2791195cfc8cba24fcc36382ba16da. Its comments name notes and helper scripts that are not part of this repository; the proof is the one below.

## What a passed number satisfies

For one real number C of a result (a real or imaginary part) let x_k·y_k, k = 1 .. J, be its real products, Σ their exact sum and S = Σ|x_k·y_k|. J is the inner length for real factors and twice it for complex ones; u = 2⁻⁵³, η = 2⁻¹⁰⁷⁴.

**Theorem.** If the script counts C as passed or accepted, then:
1. if C is finite, all factors are finite, |C − Σ| ≤ (J + 1/20)·u·S + A, and C = 0 if S = 0; here A = J·η/2 on the lines where the table `RULES` allows a loss, else 0;
2. if C = −∞, some x_k·y_k < 0;
3. if C is not finite, some factor is not finite or S ≥ (1 − 2⁻²⁸)·2¹⁰²²;
4. on the line `holds/enclosures.py:741`, a diagonal number of C is not below 0.

1 to 3 are the structure `Common.CheckPassed` of `Audit/Common/CheckedProduct.lean`, and `CheckPassed.checked` gives the form `Checked` that the theorems assume.

**Assumed.** IEEE double arithmetic on the card; Dekker's exact product and Knuth's exact sum (`Audit/Common/Assumptions.md`, N25); the program's own product `fma_products.batched_product` keeps its contract (in Lean `batched_product.contract`, `Audit/arith/fma_products.lean`): for inner length K, |z − Σ| ≤ Ku/(1−Ku)·S + 2Kη.

**Proof.** The factors are multiplied by 2^a and 2^b, and e = a + b. A call is tested only if afterwards every entry that is not 0 has size at least 2⁻⁹⁰⁰ and every product of two of them at least 2⁻⁹⁶⁰; so the scaling is exact and no product is near the underflow. Write Σ', S' for the scaled sum and sum of moduli (2^e·Σ, 2^e·S), and C' for the computed 2^e·C. A call with J > 2²⁴ is not settled.

*Complex factors.* For A = P + iQ and B = R + iT the real part is the real product [P, −Q]·[R; T] and the imaginary part [P, Q]·[T; R], each of inner size J = 2K. Copies and changes of sign are exact. From here on all is real.

*Scaling.* a is taken so that the largest finite modulus of 2^a·A lies in [2⁴⁰⁰, 2⁴⁰¹), limited to [−1000, 1000], and b in the same way for B. Every finite double is below 2¹⁰²⁴, so a, b ≥ −623, and the scaled factors are below 2⁴⁰¹ also where the upper limit acts. The test on the smallest entries uses the exponents of the factors *before* scaling, so that an entry that would become 0 is not missed. C' = 2^e·C is formed in two steps; it is exact, or wrong by less than η, or it is not finite, and then C does not pass as finite.

*The second sum h + e'*, if h and e' are finite, has |Σ' − h − e'| ≤ ρ·u·S'.
- J ≤ 32, ρ = 0.01: each product is split exactly into p_k + q_k (Dekker), and h takes the p_k with exact sums h + d_k (Knuth). So Σ' = h + Σ(d_k + q_k), and e' is the rounded sum of the d_k + q_k. Here Σ|q_k| ≤ u·S' and Σ|d_k| ≤ 1.01·J·u·S', so the rounding of e' is below 1.01·J(J+1)·u²·S' < 0.01·u·S'.
- J > 32, ρ = L + 0.02 with L = 8·⌈J/64⌉: at most 8 pieces of length L ≤ 2²¹, each formed by the program's product, then added with exact sums. The pieces err by at most Lu/(1−Lu)·S' + 16Lη in all, the sum of the few rounding parts by less than 500·u²·S'. Both excesses over L·u·S' are below 0.001·u·S' if S' > 0; if S' = 0 all is exactly 0.

*The size.* The script computes S̃ with the same product from the moduli, with inner size J. By the contract |S̃ − S'| ≤ J·u/(1−J·u)·S' + 2Jη. If S' > 0, then S' ≥ 2⁻⁹⁶⁰ and J ≤ 2²⁴, so S̃ ≤ (1 + 2⁻²⁸)·S'. If S' = 0, then S̃ ≤ 2Jη, which is below 2⁻⁹⁶¹; the test below asks that S̃ be 0 or at least 2⁻⁹⁶¹, so a passed number then has S̃ = 0.

*The test.* κ = (J + 0.05 − ρ)·u·(1 − 2⁻¹⁹) > 0; t = RN(C' − h); left = RN(|RN(t − e')| + 2⁻⁵²|t|); right = κ·S̃ + 0.99·A', A' = 2^e·A. A finite C passes only if S̃ and C' are finite, left ≤ right, C = 0 or S̃ > 0, and S̃ = 0 or S̃ ≥ 2⁻⁹⁶¹. Then right is finite, so left is, and with it t, h and e'; so the pieces of the second sum were finite too (one that is not would stay in h), and the bound for h + e' holds. If S' = 0 then C = 0 = Σ. Let S' > 0, so S' ≥ 2⁻⁹⁶⁰. From the two roundings of t and t − e', |C' − h − e'| ≤ (1 + 5u)·left + η. With left ≤ right and the roundings of right, |C' − Σ'| ≤ (J + 0.05 − ρ)·u·S'·(1 − 2⁻²⁰) + 0.99·(1 + 9u)·A' + 2η + ρ·u·S'. The room left, 2⁻²⁰·(J + 0.05 − ρ)·u·S' ≥ 2⁻¹⁰⁴⁰, pays for 2η and for the rounding of C' and of A' near 0. So |C' − Σ'| ≤ (J + 1/20)·u·S' + A', and division by 2^e gives 1. A factor that is not finite makes S̃ not finite (0·∞ is not a number), so a finite C that passed has finite factors.

*Not finite.* A number C that is not finite is accepted only if S̃ is not finite or S̃ ≥ 2^(1022+e). (The script limits the exponent of this threshold to [−1070, 1020]. The lower limit never acts, since e ≥ −1246. Finite scaled factors give a finite S̃ far below 2^1020, because the kernel is a chain of at most 2²⁴ fused additions of products below 2⁸⁰², which cannot overflow; so S̃ is not finite only if a factor is not finite, and where the upper limit acts no number with finite factors is accepted. That the chain cannot overflow is read off the steps of the kernel; it is not a clause of its contract in Lean.) With S̃ ≤ (1 + 2⁻²⁸)·S' this is 3. A C = −∞ is accepted only if the same product, run on the indicators of the signs, counts at least one product below 0; these counts are small integers. The kernel gives exactly 0 where every term has a factor 0 (in Lean `batched_product_zero`, `Audit/Common/ZerosStay.lean`), so a positive count means such a product: 2.

*Diagonal.* For line 741 the script also refuses a diagonal number of C that is not ≥ 0, on the numbers of cuBLAS themselves: 4. ∎

A call with J = 0 (an empty product) is not seen; its result is the empty sum 0 (specification of PyTorch).

## Result for the certified run

The recomputation used the stored results of the certified run, on a card of the same model and with the library versions of the run (Python 3.13.5, NumPy 2.5.5, PyTorch 2.9.1+cu130, CUDA 13.0, python-flint 0.9.0, FLINT 3.6.0, Triton 3.5.1).

| stage | card units passed | program lines with a product |
|---|---|---|
| `bounds_second_model` | 11 of 11 | 6 of 6 |
| `holds` | 6 of 6 | 9 of 9 |
| `cell_models` | 91 of 91 | 10 of 10 |

- In all 108 units: numbers failed 0, calls not settled 0, stored arrays and summaries equal to the run's bit for bit (the monitor's count of operations apart, which is no result).
- The three units with a product at line 741 (X_0, X_1, X_2) ran with the diagonal test. Units without such a product ran with the script before that test was added (SHA-256 835666212e4c906e70488e217a642637a68cbd4fd8b11dcb2027d01ab11885de).
- The units were tied to the run: the sum of each unit's list of files equals the one that the run's merge read (109 units, the one without a card included, 0 problems). For X_0, X_1, X_2 the number of calls at line 741 equals the count of additions that the program stored (5081, 4827, 4940).
- Not tested: `models/cell_models.py:362` (only a proposal; the page asks nothing of it), the merges, the unit `holds/columns` (no card), all other stages.

So the bounds of these stages use nothing on the method of cuBLAS for the certified run. The statement is on the numbers of this recomputation; it reaches the run through the equal bits of the stored files. That the script saw every product rests on the recorder of PyTorch's operators and on these comparisons.

## For another run

Run the script, or assume that each real number of a product is a sum of its own rounded products in some order (four real products for complex factors, no method of Strassen's kind). That implies the assumption of the theorems, in Lean: `Common.Checked.of_matmul`, `Common.CheckedSigned.of_matmul` (which also gives the sign fact of line 741) and `Common.CheckedC.of_matmul`, for J ≤ 2²⁴. The allowed loss there is J·η/2·(1+u)^J; on a line without allowed loss the form `Checked false` needs in addition that no product is nonzero and tiny.

A full comparison of the products with ball arithmetic on processors is described in [checks/cublas_arb](../cublas_arb/README.md). It passed for all 108 units.
