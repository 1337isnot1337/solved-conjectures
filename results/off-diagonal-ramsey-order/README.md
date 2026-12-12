# Off-diagonal Ramsey numbers for fixed clique size

**Partial result on an open question.** The Ramsey number $r(s,t)$ is the smallest number of vertices forcing either a clique of size $s$ or an independent set of size $t$. For every fixed integer $s\ge4$ and all sufficiently large $t$ we obtain

```math
 r(s,t)\ge c_s\frac{t^{s-1}}{(\log t)^{s-2}(\log\log t)^{s-1}},
 \qquad c_s>0 .
```

For example, the four-clique denominator is $(\log t)^2(\log\log t)^3$. The upper bound of Ajtai, Komlós and Szemerédi has denominator $(\log t)^2$ in this case. Removing the full factor $(\log\log t)^{s-1}$ for each fixed $s$ remains [open here](https://github.com/1337isnot1337/solved-conjectures/issues/1531).

## Why the rate matters

Earlier results give the sharp exponent of $\log t$, permitting any fixed positive loss in that exponent. The factor here grows more slowly than $(\log t)^\epsilon$ for every fixed $\epsilon>0$. It comes from bounding the independence number of an ordered stream of $\lfloor q^{s-1}\log q\rfloor$ projective flags by $`O_s(q\log q\,\log\log q)`$.

## Reading the proof

* [Proof](proof.md) gives the schedule, handles the three types of positions and proves the bound. [Flags and entropy](foundations.md) gives the selection, marking, two-pass exposure and endpoint estimates used there.
* [Ordered pairs](ordered.md) explains why a single projection can be used for many pairs of sets. In smaller dimensions a [smoothed score](short-rows.md) estimates which hyperplanes would be missed in a longer sample. Consecutive tests in opposite orders share the cost of narrowing the domains.
* [Full sparse-pair estimate](sparse-pairs.md) treats the exceptional sizes. It uses OpenAI's geometric arguments with a change to the high moment. [Sources](sources.md) gives the prior bounds, precise imports and bounded priority search.

**Verification.** The [self-review and reproducible checks](review.md) cover the proof and the scope of two diagnostic scripts. There is no Lean formalization or independent mathematical review of the new bound. The constant-factor question remains open.

[Research derivation](https://github.com/1337isnot1337/solved-conjectures/blob/adc16e4af5fecd042a2ce2e82d0f2e4e9c7e0ee3/research/off-diagonal-ramsey-order/all-cliques.md) · [Smoothing checks](check_smoothing.py) · [Projection checks](check_projection.py)
