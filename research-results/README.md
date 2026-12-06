# Research progress

[6 December 2026: A121571 and A241927](2026-12-06/README.md)

## Archive from 4 December 2026

# Partial results for OEIS A241927 and A340708

Both original Lean goals remain open in this archive. Each top-level Lean file
is an independent module, with its own MathResearch namespace. Compile them
separately using Lean 4.33.1, mathlib and the corresponding OMAStatements
module from the statements directory of this repository. The accepted
declarations, axiom audits, exact statement Git blobs and cumulative source
hashes are in [verification.json](verification.json).

## [A241927](A241927.lean)

99 checked steps on representing an even integer as a sum of two
prime powers with exponents that are powers of two. Theorem MathResearch.s227
characterizes representations of multiples of three. Theorem s235 shows that
if the exponent of 3 in the factorization is positive and is not a power of 2,
representability is equivalent to having a representation with a prime summand
congruent to 2 modulo 3. General existence remains open.

## [A340708](A340708.lean)

64 checked steps on resistance denominators. MathResearch.s159
gives a strict cofactor bound under explicit ten-vertex matrix and eigenbasis
hypotheses. The separate [edge-list development](number-theory/A340708)
includes tree-count bounds through 13 edges and the 7-, 8- and 9-vertex
simple-graph cases for 19 and 20 edges. Build its modules in build-order.txt
with the same Lean environment, placing the module root on LEAN_PATH.
The full 19- and 20-edge upper bounds still require further formalization.

The [enumeration notes](research/A340708/enumeration-zh.md) describe the
external calculations and give reproduction commands. Provide nauty 2.9.3
separately as described there. The [three experiments](experiments) include
their captured outputs. These computations provide numerical evidence for
the formal targets.

## Completed work

The [A005777 proof](https://github.com/QYshen-0521/open-math-agents/commit/8e094a5048ca241ccd6d82c477ea951ff94a6651)
is on a separate branch and uses the [proposed statement](https://github.com/lefttosolve2/open-math-agents/pull/111761).

These contributions use the repository's Apache 2.0 license.
