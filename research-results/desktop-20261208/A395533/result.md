# A395533 and the first runs of lengths 13 and 14

Two exhaustive programs find a length-14 run before the first length-13 run. The C++ scan finds the following first starting positions.

| Exact run length | First start |
| --- | ---: |
| 13 | 11,890,646,440 |
| 14 | 5,591,723,860 |

For any positive integer `n`, the alternating row sum through position `t` equals the number of divisors of `n` in the interval `(t/2,t]`, provided `t ≤ n`. For an even step `2j`, the ordinary divisor count adds `2j` and loses `j`. For an odd step it only adds the new divisor. At the diagonal this gives a simple test. The diagram has an odd number of parts exactly when `n = ab` with `1 ≤ a ≤ b ≤ 2a`. The proof in Sigma.lean uses the actual upstream definitions of row length, runs, parts and first occurrence.

The Lean kernel verifies both displayed starts as **exact runs**, including both neighbours. It also verifies that ruling out any 13 consecutive balanced integers starting before 5,591,723,860 suffices to refute the formalized conjecture. Sieve.lean proves that a single Boolean computation, `blocks 5591723860 1048576 5333 1`, implies precisely that refutation when it returns true. The Lean-compiled program returned true for all 5,333 blocks in 279.45 seconds, using 32,328 KiB peak RSS.

For an independent check, independent.cpp enumerates balanced products with overlapping block boundaries and searches 64 starting positions per word for exactly 13 or exactly 14 hits. It first encounters length 14 at 5,591,723,860 and length 13 at 11,890,646,440. All positions below both reported starts were covered. The two implementations use different run detection and data representations.

The large final Boolean evaluation was performed by the native executable. Its algorithm and its implication for the conjecture were proved in Lean. A closed root disproof accepted by the Left to Solve kernel would additionally have to certify the value of that computation within the checker's resource limits.

To replay, use Lean 4.33.1 and the site's Mathlib environment. Run `bash verify.sh native` for the formal lemmas and the compiled finite search. Setting `LEAN_CHECKER` to the distribution's LeanChecker.lean enables a separate kernel replay of the three compiled modules. The C++ check builds with `g++ -std=c++20 -O3 -fopenmp independent.cpp -o check` and runs with `./check 11945377792`.

[OEIS entry](https://oeis.org/A395533) · [Left to Solve statement](https://lefttosolve.com/p/oeis-a395533)
