# Partial results, 6 December 2026

## A241927

[Progressions](A241927/Progressions.lean) characterizes the residue classes
a mod m containing sums p + q^e with arbitrarily large primes p < q.
For each prime l dividing m with l - 1 dividing e, a must differ from
1 modulo l. This necessary condition is also sufficient. The proof uses
cyclicity modulo primes, the Chinese remainder theorem and Dirichlet's theorem.
For every positive v and fixed k there are arbitrarily large examples of
the form 3^v (6t + 2) = p + q^(2^k).

[Forced](A241927/Forced.lean) shows more. For any given bound B and
every admissible class for exponent 2^k, there are arbitrarily large even
examples admitting such a sum where **every** Fermi-Dirac representation
has both summands above B. The sieve assigns two auxiliary prime divisors
to each forbidden difference. Taking k = 0 covers every even residue.
Existence for every individual even integer remains open.

## A121571

[H4Exact](A121571/H4Exact.lean) reduces the upstream R1.H3.R1.H4 count
to eight bit masks. For residue 145+j the three cardinalities of the
large-prime subsets are 64+j, 48+j and j. The last row is shifted by two.
[Pilot145](A121571/Pilot145.lean) proves exactly 112470413 failures among
240q+145 for 0 <= q < 112470414. The sole success in that range is 625.
The full eight-mask count is still unverified by Lean. Direct evaluation
of 2^1417710524 exceeds the default Lean numeral size limit.

## Replay

Use Linux with Lean 4.33.1 and the repository's pinned mathlib on LEAN_PATH.
From the directory containing this README run the following commands.

~~~sh
mkdir -p A121571/upstream
cp ../../statements/oeis-a121571.lean A121571/upstream/
cp ../../reductions/oeis-a121571.{R1,R1.H3.R1}.lean A121571/upstream/
bash A121571/replay.sh
bash A241927/replay.sh
~~~

Each script rebuilds the official modules and local dependencies in a
temporary directory. Each verification.txt records source digests, resource
measurements and axiom audits. The official statements stand as proof
targets. The audited lemmas do not depend on their placeholders.
The repository's Apache 2.0 license applies.
