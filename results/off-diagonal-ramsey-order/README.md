# Off-diagonal Ramsey numbers for fixed clique size

**Related work.** [Kaizhe Chen](https://arxiv.org/pdf/2612.25670#page=2) cites the bound here and removes the iterated logarithm for $`s=4`$, giving $`r(4,t)=\Theta(t^3/(\log t)^2)`$. The bound here treats every fixed $`s\ge4`$. The same improvement for every larger clique size does not follow from the four-clique result.

**Partial result.** The Ramsey number $r(s,t)$ is the smallest number of vertices forcing either a clique of size $s$ or an independent set of size $t$. For every fixed integer $s\ge4$ and all sufficiently large $t$ we obtain

```math
 r(s,t)\ge c_s\frac{t^{s-1}}{(\log t)^{s-2}(\log\log t)^{s-2}},
 \qquad c_s>0 .
```

For example, the four-clique denominator is $(\log t)^2(\log\log t)^2$. The upper bound of Ajtai, Komlós and Szemerédi has denominator $(\log t)^2$ in this case. Removing the full factor $(\log\log t)^{s-2}$ for all larger fixed $s$ is a [separate question](https://github.com/1337isnot1337/solved-conjectures/issues/1531).

## Why the rate matters

Earlier results give the sharp exponent of $\log t$, permitting any fixed positive loss in that exponent. The factor here grows more slowly than $(\log t)^\epsilon$ for every fixed $\epsilon>0$. It comes from bounding the independence number of an ordered stream of $`\lfloor q^{s-1}\log q\,\log\log q\rfloor`$ projective flags by $`O_s(q\log q\,\log\log q)`$.

## Exact order for a family of graphs

The vertices are positions in a list of incident point–hyperplane pairs. Join two positions if the earlier point lies on the later hyperplane and the later point misses the earlier hyperplane. In projective dimension $d=s-1$ this excludes $s$-cliques. For a large prime $q$ and $N\ge q^d\sqrt{\log q}$ the smallest independence number attainable over all such lists of length $N$ is

```math
 \Theta_d\left(q\log q\,\log\log q+N/q^{d-1}\right).
```

A random list of independent uniform flags attains this order with high probability. The lower bound on independence applies over all prime powers, even with repeated flags. In fact [optimizing over all lengths and all prime fields](field-sizes.md) can improve the Ramsey estimate above by at most a constant factor. This uses a separate incidence argument for shorter lists relative to the field. The general Ramsey question permits other constructions.

## Reading the proof

* [Unavoidable independent sets](flag-obstruction.md) gives the deterministic direction. In a projective plane, take groups at a sequence of scales, working backwards so each step preserves enough earlier groups. This proof can be read on its own.
* [Optimizing the field](field-sizes.md) rules out a better bound from shorter lists by restricting to earlier neighbors and estimating incidences in a plane.
* [Proof](proof.md) gives the schedule, handles the three types of positions and proves the bound. [Flags and entropy](foundations.md) gives the selection, marking, two-pass exposure and endpoint estimates used there.
* [Ordered pairs](ordered.md) explains why a single projection can be used for many pairs of sets. In smaller dimensions a [smoothed score](short-rows.md) estimates which hyperplanes would be missed in a longer sample. Consecutive tests in opposite orders share the cost of narrowing the domains.
* [Full sparse-pair estimate](sparse-pairs.md) treats the exceptional sizes. It uses OpenAI's geometric arguments with a change to the high moment. [Sources](sources.md) gives the prior bounds, precise imports and bounded priority search.

**Verification.** The [self-review and reproducible checks](review.md) cover the proof and the scope of three diagnostic scripts. There is no Lean formalization or independent mathematical review of the new bounds.

[Research derivation](https://github.com/1337isnot1337/solved-conjectures/blob/306b6f3f4a6139c18d64dd8448257888cc7bc709/research/off-diagonal-ramsey-order/flag-streams.md) · [Smoothing checks](check_smoothing.py) · [Projection checks](check_projection.py) · [Flag checks](check_flags.py)
