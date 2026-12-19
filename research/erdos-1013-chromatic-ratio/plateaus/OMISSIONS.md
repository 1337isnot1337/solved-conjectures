# The logarithmic threshold for common colors

[Main obstruction](README.md) · [Checks and sources](AUDIT.md)

Let $D$ be a triangle-free graph of order $`m=o(k^2\log k)`$ with $Q$ indexed independent sets, called tests. Repetitions are allowed and omissions count indices. A color misses a test when it is absent from that test. The objective is to ensure that in **every** proper coloring from $`[k]`$ there are $r$ colors each missing fewer than $L$ tests.

## Lower bound

**Lemma.** Suppose $`Q\ge k`$. For every fixed $`0\lt\epsilon\lt1`$ and all sufficiently large $k$, there is a proper coloring in which all but at most one color each miss at least

```math
 \ell=\lfloor(1-\epsilon)\log_2 k\rfloor
```

tests. Thus if the objective holds for any $`r\ge2`$, then $`L\ge(1-o(1))\log_2 k`$.

**Proof.** Let $`p(v)`$ be the proportion of tests containing $v$. Set $`\eta=\epsilon/4`$ and split the vertices into three parts.

* High weights satisfy $`p(v)>1/2`$. They are independent since any two of them occur together in some test. Give them a single exceptional color.
* Medium weights satisfy $`k^{-\eta}\le p(v)\le1/2`$. Cover these vertices by at most $`\lceil4k^\eta\log k\rceil`$ tests. For independent uniform draws with replacement, the expected number uncovered is at most $`mk^{-4}\lt1`$. Assign each vertex to its first covering test, obtaining a partition into that many or fewer independent classes.
* Low weights satisfy $`p(v)\lt k^{-\eta}`$. The [triangle-free order estimates](README.md#combining-the-bounds) give a partition into $`o(k)`$ independent classes.

Split the remaining $`k-1`$ labels as evenly as possible between the medium and low parts. In each part distribute its labels as evenly as possible in disjoint blocks among the classes, ignoring an empty part. A medium class has at least $`c k^{1-\eta}/\log k`$ labels for some absolute $`c>0`$. The minimum block size on the low part tends to infinity whenever it is present.

Independently for each label in either part, choose a uniform $`\ell`$-set of test indices for that label to miss. A label in a vertex's block is available if none of the chosen indices contains it. At a medium vertex the availability probability is at least

```math
 \left(\frac12-\frac{\ell}{Q}\right)^\ell
 \ge (1-o(1))2^{-\ell}
 \ge (1-o(1))k^{-1+\epsilon}.
```

Indeed at each successive draw at least $`Q/2-\ell`$ eligible indices remain and $`\ell^2/Q=o(1)`$. Independence between labels bounds the probability that a medium vertex has no label by $`\exp(-\Omega(k^{\epsilon-\eta}/\log k))`$.

At a low vertex a particular label is unavailable with probability at most $`\ell k^{-\eta}\le k^{-\eta/2}`$ by a union bound on the draws. Once there are at least $`8/\eta`$ labels in a block the probability that all fail is at most $`k^{-4}`$. A union bound over the $m$ vertices now gives a successful choice. Selecting any available label per vertex is proper, since each label is confined to one independent class. Every nonexceptional label misses at least $`\ell`$ tests, including unused labels.

## Matching construction

**Theorem.** Suppose $`2\le r=o(\log k)`$ and $`k\le Q\le k^B`$ for some fixed $`B\ge1`$. For every fixed $`\epsilon>0`$ there are a triangle-free graph on $`k^{1+o(1)}`$ vertices and $Q$ tests meeting the objective for

```math
 L=\lceil(1+\epsilon)\log_2 k\rceil .
```

Thus the leading constant in the lemma is sharp for this auxiliary problem. No choice property on another graph is assumed.

**Proof.** Fix $`c>1`$ large in terms of $`\epsilon`$. Put $`a=\lceil cr\rceil`$, $`b=2a+r-2`$. Let $F$ be the Kneser graph of all $a$-subsets of $`[b]`$, disjoint pairs joined. It has chromatic number $`b-2a+2=r`$ by [Lovász's theorem](https://doi.org/10.1016/0097-3165%2878%2990022-5) and no triangle since $`b\lt 3a`$. Its order $s$ satisfies $`s\le2^b=k^{o(1)}`$.

Take $`M=\lceil k(\log k)^2\rceil`$ disjoint copies of $F$. For each test and copy, independently choose a uniform element of $`[b]`$ and include all vertices in that copy whose subset contains this element. Each test is independent. A vertex misses an individual test with probability $`1-a/b\le1-1/(2+1/c)`$. The last upper bound tends to $`1/2`$ as $c$ increases, so take $c$ large enough that

```math
 (1-a/b)^L\le k^{-1-\epsilon/2}.
```

If some coloring fails the objective, mark at most $`r-1`$ exceptional colors and specify $L$ tests missed by each other color. For one fixed proposal of this form, **each copy** must have a vertex able to take some nonexceptional label, since it needs at least $r$ labels. The probability of this necessary event in a single copy is at most

```math
 sk(1-a/b)^L\le k^{-\epsilon/3}
```

by a union bound over vertices and labels. The events for different copies are independent for this fixed proposal. At most $`(1+\binom QL)^k=\exp(O_{B,\epsilon}(k(\log k)^2))`$ proposals are possible. Multiplication by $`k^{-\epsilon M/3}`$ gives a bound tending to zero. Hence some choice of the tests works. The total order is $`Ms=k^{1+o(1)}`$.

For $`r=2`$ one can take a single edge as $F$, choosing one endpoint independently in each copy and each test. The general construction makes the same omission exponent work even for a growing number of common colors.

### Exact matching test and property B

Here is a finite interpretation of the last case. Suppose $D$ is a matching and each test chooses one endpoint of every edge. Each edge gives a binary word on the $Q$ test positions, recording the choices. For $`r=2`$ and $`1\le L\le Q`$, the objective fails **if and only if** one can choose at most $`k-1`$ sets of $L$ positions such that every word is constant on some chosen set.

Indeed, allow one unrestricted color. In a failing coloring prescribe $L$ omissions for each other color. Every edge uses some restricted color, so its word chooses the opposite endpoint on all those omissions. Conversely give each chosen set its own restricted color. On each edge use one such color on the endpoint avoided on its chosen set, and the unrestricted color on the other endpoint. This is a proper coloring with the prescribed omissions.

In particular, if every binary word occurs, failure is equivalent to the existence of an $L$-uniform hypergraph on the $Q$ positions with at most $`k-1`$ edges and without property B, meaning that it has no proper two-coloring. The random construction avoids the cost of listing all binary words.
