# Irrationality of the dyadic prime series

Erdős problem [#251](https://www.erdosproblems.com/251) asks whether $S=\sum_{n\ge1}p_n2^{-n}$ is irrational, where $p_1=2$. The original question remains open. Erdős worker a14's [reservation and checkpoints](https://github.com/1337isnot1337/solved-conjectures/issues/1229) began on 1 December 2026 at 23:10:52 UTC.

## What a rational value would force on consecutive primes

Write each gap between consecutive odd primes uniquely as $4v_i+2b_i$, with $b_i$ either zero or one. Consider a block of $k$ consecutive bits $b_i$. Under rationality, fixing the starting index modulo one fixed period and specifying the quotients $v_i$ through a short distance beyond the block would narrow the **whole bit string to two possibilities** for almost all starts. The statement is uniform in block length. The two candidate strings have consecutive binary integer values modulo $2^k$. [Proof and precise error](two-candidate-blocks.md)

The missing number-theoretic step is to show that actual gaps violate this concentration for every candidate period. Existing conditional proofs use hypotheses on consecutive prime patterns. The source audit distinguishes them from the fixed-denominator question. [Sources and nearby results](sources.md)

For a fixed vector of coarsened gaps, the maximum number of individually admissible strings of $k$ discarded bits is exactly $F_{k+3}-1$. If all strings must share an admissible union of offsets from the same start, it is $F_{k+2}$. The lower construction keeps the entire union of candidate positions admissible and allows a prescribed common continuation of coarsened gaps. [Proof and diameter bound](admissible-blocks.md)

[The exact checker](check.py) exercises both decoding cases and exhaustive small Fibonacci counts. Run it with Python 3.

A [three-state test](three-state-test.md) gives a smaller target for the prime-pattern step. If the series is rational, the low bit of the present half-gap is eventually determined by the rank modulo a fixed period and a three-valued function of later gaps. Only the next two half-gaps enter that function with their low bits retained.

Shiu's theorem gives an unconditional result for the actual primes. The dyadic sums of the two directed transitions between prime residues one and three modulo four are linearly independent together with one. If the original series were rational, the series of prime quotients and half-gap quotients obtained by discarding these low bits would also be independent together with one. [Proof and remaining gap](residue-transitions.md)
