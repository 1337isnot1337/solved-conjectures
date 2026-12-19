# Completing the spare-vertex embedding

[Spare-vertex theorem](SPARE.md) · [Counts](SPARE-COUNTS.md) · [Transversal theorem](PAIR.md)

## 1. The reserve works for any small set of slots

Set $`\delta=b^2/(10^5m)`$. With probability tending to one every set of at most $`\delta t`$ slots has a system of distinct representatives from the three reserve alternatives at each. This holds uniformly for every successful seed.

Indeed, by Hall's theorem a failure gives $`j\le\delta t`$ slots with all alternatives in some set of at most $`j`$ reserve colors. By the [output probability bound](SPARE-COUNTS.md) the union bound is at most

```math
\sum_{j=1}^{\lfloor\delta t\rfloor}
\binom{tm}{j}\binom{w}{j}(2j/w)^{3j}
\le \sum_{j=1}^{\lfloor\delta t\rfloor}
\left(\frac{8\exp(2)tmj}{w^2}\right)^j=o(1).
```

Indeed $`w\ge bt/3`$, so the base is always less than $`1/2`$ and tends to zero for fixed $`j`$. Repeated choices inside one slot cause no problem.

## 2. Deleting primary options

Use the union of roles in [the counting argument](SPARE-COUNTS.md). We only delete primaries, keeping every reserve alternative available.

* For each block meeting the seed and each missing tuple consistent with the seed, delete one primary involved. Such a primary exists since all-reserve completions were ensured. Fully seeded blocks are already legal.
* On a whole block failing any of the one- or two-role tests (1), delete all primary options at its positions. That block then has only reserve roles and satisfies both tests. Other deletions cannot increase any count, since we keep the denominator $`m`$.
* Now for each role with incident sum $`Y>B`$ in (2), delete one primary in each missing tuple counted at that role that uses a primary. The number of required deletions at this role is at most $`m^{r-1}Y`$. All its blocks now have summands at most $`a`$, so $`Y/B`$ is at most the satisfied weight of its sum certificates at the start. In fact the certificates using the still available roles alone suffice, by the disjoint-block count in [Section 1](SPARE-COUNTS.md). The remaining sum either vanishes or is bounded by the reserve-only sum.

These operations suffice simultaneously, since all the tests are monotone under deletion. The expected number of blank slots after the operations, counting only successful seed outcomes, is at most

```math
mt\exp(-c q)+(rm+Bm^{r-1})t\exp(-c_*h)+o(t)
```

by the initial [blank estimate](SLOTS.md) and [the union estimates](SPARE-COUNTS.md). The coefficients in the exponent depend only on the constants chosen before $`q`$. Take $`q`$ sufficiently large that the two main terms sum to at most $`\delta t/4`$. The seed succeeds with probability tending to one, as does the reserve property of Section 1. Thus by Markov's inequality there is an outcome with both properties and at most $`\delta t`$ blank slots.

## 3. Applying the matching input

Fill those blank slots from their reserve alternatives, all with different colors, and discard all unused alternatives. Each position now has exactly $`m`$ distinct choices: primary lists gave no repeat within a position and the two pools are disjoint. Each primary color is offered at most $`q`$ times and each reserve color at most once. Thus right degrees are at most $`(1-\xi)m`$.

For edges entirely outside the seed forbid the tuples with distinct colors forming missing sets in $`J`$. The surviving counts in (1) and (2) are exactly the bounds needed on the conditional probabilities through a pair and through one assignment respectively, since we have exactly one choice per slot. Thus the pair bound is at most $`d\le\gamma`$ and the sum through an assignment at most $`B`$. These edges form a linear system. Apply the [transversal theorem](PAIR.md), with no exceptional blocks. All edges meeting the seed are legal under the resulting injection by the first deletion rule and the reserve-only condition. Its colors are disjoint from the seed colors. This proves the [spare-vertex theorem](SPARE.md). $`\square`$
