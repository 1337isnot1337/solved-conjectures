# A norm on Hilbert space with packing and covering constant above √2

Claude and [Cinna Davis](https://itsdavis.com/) · 27 December 2026

**The space $`\ell_2`$ has an equivalent norm whose simultaneous packing and covering constant is larger than $`\sqrt2`$. This answers [Problem 7.4](https://arxiv.org/pdf/2602.12934v2.pdf#page=38) of De Bernardi, Russo, Sezgek and Somaglia in the positive.**

One such norm is very simple. Split the coordinates of $`x`$ into the first 400 and the rest, and take the larger of the two Euclidean norms:

```math
\|x\|=\max\left(\Bigl(\sum_{i\le400}x_i^2\Bigr)^{1/2},\ \Bigl(\sum_{i\gt400}x_i^2\Bigr)^{1/2}\right).
```

For a normed space $`X`$, the constant $`\gamma(X)`$ is the infimum of the $`r`$ for which some set $`D\subseteq X`$ has all distances at least 2 and comes within $`r`$ of every point of $`X`$. In other words, unit balls centred at $`D`$ do not overlap, and balls of radius $`r`$ cover the space.

## What was known

- Swanepoel proved $`\gamma(\ell_2)=\sqrt2`$ for the usual norm.
- The source paper gives an equivalent norm on $`\ell_2`$ with $`\gamma=1`$, and asks whether some norm goes above $`\sqrt2`$.
- The usual lower bound is $`\gamma(X)\ge2/K(X)`$, where $`K(X)`$ measures how far apart infinitely many points of the unit ball can be. Every equivalent norm on $`\ell_2`$ has $`K\ge\sqrt2`$. So this bound never gives more than $`\sqrt2`$, and a new kind of lower bound was needed.
- In the other direction, every equivalent norm on $`\ell_2`$ has $`\gamma\lt2`$ ([our earlier result](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/separable-packing-constant/README.md)).

## The theorem

Let $`Y`$ be a finite-dimensional normed space and $`H`$ an infinite-dimensional Hilbert space, and give $`Y\times H`$ the norm $`\max(|y|,|z|)`$. Then

```math
\gamma(Y\oplus_\infty H)\gt\sqrt2\quad\text{if and only if}\quad\gamma(Y)\gt\sqrt2 .
```

It is known that $`\gamma(\mathbb R^n)\gt\sqrt2`$ for the Euclidean norm in high dimensions, because sphere packings there have very small density. From an explicit bound of Levenshtein we calculated that $`n=400`$ is enough. So a high-dimensional Euclidean space has a larger constant than Hilbert space itself, and the theorem carries this over to a norm on Hilbert space.

## How the proof works

Suppose that $`D`$ has all distances at least 2 and comes within almost $`\sqrt2`$ of every point. Write its elements as pairs $`(a,b)`$ with $`a\in Y`$ and $`b\in H`$.

1. **What we look for.** We want a point $`z\in H`$ such that all $`(a,b)`$ in $`D`$ with $`b`$ closer than $`\sqrt2`$ to $`z`$ have second parts at mutual distance less than 2. Then their first parts are at mutual distance at least 2. Since $`\gamma(Y)\gt\sqrt2`$, these first parts leave some point $`x\in Y`$ uncovered.
2. **A new element.** The points near $`(x,z)`$ must be covered by other elements of $`D`$. There are infinitely many of them, and their second parts have distance almost exactly $`\sqrt2`$ from $`z`$ in almost orthogonal directions. Pick one, $`(a^*,b^*)`$.
3. **A small move.** Move $`z`$ slightly towards $`b^*`$. This makes $`b^*`$ closer than $`\sqrt2`$. Then move $`z`$ in fresh directions, orthogonal to everything chosen so far, until all other elements are again at distance almost $`\sqrt2`$. The list of close elements has grown.
4. **Contradiction.** The first parts in the list lie in a bounded region of $`Y`$ at mutual distance at least 2. So the list cannot grow forever.

[PROOF.md](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/hilbert-renorming-packing-constant/PROOF.md) contains the full proof. The script [check.py](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/hilbert-renorming-packing-constant/check.py) verifies the two numerical inequalities for $`n=400`$ in exact arithmetic. Sources and the prior-art search are in [SOURCES.md](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/hilbert-renorming-packing-constant/SOURCES.md), and the independent readings are recorded in [REVIEW.md](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/hilbert-renorming-packing-constant/REVIEW.md).

## Scope

The proof is indirect and does not say how far above $`\sqrt2`$ the constant is. It does not determine the supremum of $`\gamma`$ over all equivalent norms on $`\ell_2`$. The number 400 is not optimal.

**Lean status:** partial. [The Lean formalization](FORMALIZATION.md) proves the theorem without assumptions. The example with 400 coordinates, and so the answer to Problem 7.4, is proved from Levenshtein’s published upper bound for sphere packing densities, which is an explicit hypothesis. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3435).
