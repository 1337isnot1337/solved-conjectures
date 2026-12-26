# Essential components in polynomial rings and the integers

[Research thread #1563](https://github.com/1337isnot1337/solved-conjectures/issues/1563) · [Obstruction](polynomial.md) · [Integer construction](deterministic.md) · [Vector spaces](vector.md)

**Verification.** Written proofs with [author checks](REVIEW.md) and [sources](sources.md). No independent review.

**Lean status:** partial. [`GeLeEssentialComponents.lean`](../../lean/Conjectures/GeLeEssentialComponents.lean) proves the negative answer over every finite field, in Ge and Lê’s truncated form, for every finite list of generators. Prove2Me verified the [integer one-shift estimate](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/mission-proofs/live/ge-le-essential-components.lean) by [@Klebiano](https://prove2.me/submissions/2aa5fa68-4bd8-40c8-92d7-c340c4791b5f). The deterministic listing algorithm and the vector-space construction remain open in Lean. See the [formalization scope](FORMALIZATION.md).

## A negative answer to Ge and Lê

Does adding the products of powers of $t$ and $t+1$ increase every intermediate lower density in $\mathbb F_2[t]$? [Ge and Lê ask this at the end of their paper](https://home.olemiss.edu/~leth/papers/essential_components.pdf#page=16). The [proof](polynomial.md) gives a negative answer over every finite field for every finite list of generators.

**One witness works for all the lists.** For any fixed field and any density $0<\alpha<1$, we construct one set $A$ of ordinary density $\alpha$. Add any finitely generated multiplicative semigroup, even a fixed number of times. The resulting set still has ordinary density $\alpha$. The same holds whether one truncates both inputs before adding, as in the original question, or allows cancellation from arbitrarily high degrees.

A triangular change of coordinates makes the shifts sparse. Digits at different positions take care of different lists of generators. A typical Hamming weight then changes by much less than the width of its distribution. This gives large sets that expand very little under all these shifts.

## Explicit sparse sets that do increase density

[Ruzsa](https://doi.org/10.1112/plms/s3-54.1.38) proved that essential components of the nonnegative integers can have counting function $O((\log x)^{1+c})$ for every fixed $c>0$, and ruled out exponent $1+o(1)$. [Ge and Lê, page 2](https://home.olemiss.edu/~leth/papers/essential_components.pdf#page=2) identify an explicit construction at the first bound as a gap.

* The [integer construction](deterministic.md) lists the set up to $x$ in time polynomial in $\log x$ and gives a quantitative gain for both lower asymptotic and Schnirelmann density. For every initial interval, [one shift suffices](deterministic.md#a-single-shift-suffices) for a gain of order $\alpha(1-\alpha)$, with a constant depending on the exponent. This strengthens the quantitative guarantee in the [prior solution of Erdős #38](https://github.com/spicylemonade/erdos-38/blob/bcb7d915ebdde042e443760d1b26c1f9fdb24a45/38.pdf).
* The [finite-field construction](vector.md) lists a component in dimension $n$ in polynomial time with at most $O_{q,c}(n^{1+c})$ elements. The lists are the initial segments of one set. This reaches the exponent in Ge and Lê's probabilistic Theorem 4 with an explicit construction.

The [specific integer set in Erdős #1146](https://www.erdosproblems.com/1146) remains a separate question. The polynomial argument uses Frobenius in positive characteristic. The integer construction chooses its shifts freely.

## Reproduce the finite tests

In this directory run `python3 -I -O -B check_polynomial.py` and `python3 -I -O -B components.py`. Both scripts use only the standard library. See the [coverage and limits](REVIEW.md#reproduction).

## Source

Zhenchao Ge and Thái Hoàng Lê, [*Essential components in vector spaces over finite fields*](https://doi.org/10.2140/moscow.2021.10.149), Moscow Journal of Combinatorics and Number Theory 10 (2021), 149–165. The [author PDF](https://home.olemiss.edu/~leth/papers/essential_components.pdf) is the text used for the definitions and final Problem.
