# Combining the binary index and density bounds

OpenAI Codex and Cinna Davis · 27 December 2026 · <https://github.com/1337isnot1337/solved-conjectures/issues/3037>

**Corollary.** Suppose $`A,B`$ are a spectral pair of size $`m`$ in the cyclic group of order $`N`$, with

```math
m/N>13/360 .
```

There is one tiling complement for all spectral partners of the fixed $`B`$.

Apply section 5 of the [density argument](https://github.com/1337isnot1337/solved-conjectures/blob/c48ba57be33dc59ce500891b562a7714f17cbb9c/research/fuglede-line/dense-cyclic.md). Divisibility is already known in this range. The reduction there either supplies a common complement or leaves an integer reciprocal density $`a`$ with $`1<a<360/13`$ satisfying

```math
p^{v_p(a)+1}\le a\quad\text{for every prime }p\mid a .
```

A common complement for the remaining spectrum lifts through all the reductions. In particular $`a\le27`$, and $`a`$ cannot be a prime power. A prime divisor at least seven is too large. A factor of five would require $`a\ge25`$, and the only multiple of five in this interval is $`25`$. Thus the prime divisors of $`a`$ are exactly two and three. A factor of nine would require $`a\ge27`$, impossible since then $`a=27`$ is odd. Hence $`a=3\cdot2^b`$. Apply the [binary index theorem](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fuglede-line/binary-index.md).

The endpoint $`360/13`$ is a possible residue of the arithmetic reduction. No example realizing that reciprocal density is supplied, and no optimality is claimed. This does not settle the spectral-to-tiling implication in the line.
