# Exact BEC packing across separate expanding components

**Status:** An exact-product packing theorem for a disconnected host class. It follows from a small positive degree-product margin for the earlier two-hit host theorem. Direct written self-audit; no independent review, Lean, priority claim, or unrestricted BEC resolution.

Use the host conditions of the [two-hit theorem without local clustering](https://github.com/1337isnot1337/solved-conjectures/blob/830de4be9dcebab8ea4454f222bca11c2ccc0a3e/research/bec-balanced-two-hit-without-local-clustering.md): upper singleton counts with exceptions, global lower two-hit counts, and cutwise lower two-hit counts with exceptions. Parameters retain the same definitions in terms of the local order and degree caps.

## A positive margin on the product

Let $`n,a,b`$ obey $`(\log n)^{10}\le a\le b`$ and $`ab\ge n/2`$. For a sufficiently small absolute $`c>0`$, the same packing conclusion holds with
$`ab\le(1+c\gamma^3)n`$,
where $`\gamma=1/[2(\lceil4\log(2n)\rceil+1)]`$. The degree-product condition here uses raw caps, not the conjectured product of caps plus one.

Here is the margin audit. The tentative conflict bound uses a hypergeometric mean at most $`1+o(1)`$ instead of one; its upper tail at D remains negligible. For each capped high target and source the mean of the exactly-two sampling formula stays between two fixed positive constants. For instance $`b/(n-a)=O(1/a)`$ and at most a avoidance factors are used, so their product stays bounded below. The pair exposure, transposition arguments and local-minimum scheme give the same positive constants, or smaller absolute ones. Their concentration scales depend only on $`ab=O(n)`$ and $`a\le O(\sqrt n)`$, so the same simultaneous controls hold. In the local nonclique-deficit calculation, $`8\kappa\gamma n/a`$ is now at least $`7\kappa\gamma b`$ for all sufficiently large n, still larger than the subtracted $`3\kappa\gamma b`$. The good-column margin and the row reserves are therefore unchanged in order.

After choosing $`\epsilon=\zeta\gamma^3`$ the raw pointwise shortfall becomes at most
$`2\epsilon n+c\gamma^3(1-\gamma+\epsilon)n`$.
The proof's worst positive reserve is a fixed positive multiple of $`\gamma^3n`$; choose both $`\zeta`$ and c smaller than that constant. The cut argument gains an additional raw cost at most $`c\gamma^3|S||T|`$, which is smaller order than its positive overlap reserve $`\Omega(\gamma^2|S||T|)`$. Exceptions still cost $`o(\gamma^2|S||T|)`$ and the pointwise rotation parameter still has order $`\gamma^3`$. Thus the existing Kim–Liu rotation finishes. The spectral alternative to the upper singleton condition also works: its main term increases by the same factor $`1+c\gamma^3`$, and its error estimate is unchanged.

## Several components at the exact global threshold

Let $`a\le b`$, $`a\ge(\log n)^{14}`$ and assume $`(a+1)(b+1)\le n+1`$ and $`ab\ge n/2`$. Suppose F is a disjoint union of at least two graphs $`F_i`$ with orders $`n_i\ge n/(\log n)^2`$ and degree caps b. Set

~~~math
A_i=a n_i/n,\qquad
a_i=\left\lceil A_i+10\sqrt{A_i\log n}+10\log n\right\rceil.
~~~

Whenever $`a_i b\ge n_i/2`$, require $`F_i`$ to satisfy the three deterministic host conditions at its own parameters $`(n_i,a_i,b)`$. Then every n-vertex source H of degree at most a packs with F.

To prove this, partition the source uniformly into classes $`X_i`$ of the prescribed orders. For a fixed x and i, $`|N_H(x)\cap X_i|`$ is hypergeometric with mean at most $`A_i`$. The usual binomial upper tail for sampling without replacement gives probability at most $`n^{-4}`$ of exceeding $`a_i`$, with the constants in the display. A union bound over at most $`n^2`$ pairs supplies a partition where every induced source class has maximum degree at most $`a_i`$. This partition may depend on H, but the host hypotheses do not.

Since $`A_i\ge(\log n)^{12}`$, the local lower degree condition holds, and $`a_i=A_i(1+O((\log n)^{-11/2}))`$. Each part leaves at least $`n/(\log n)^2`$ vertices in other parts, so $`a_i\le a\le b`$ for large n. Also

~~~math
a_i b\le \frac{n_i}{n}ab(1+O((\log n)^{-11/2}))
\le n_i(1+o(\gamma_i^3)),
~~~

where $`\gamma_i`$ is the same local parameter with order $`n_i`$. If $`a_i b<n_i/2`$, use the classical [Sauer–Spencer packing theorem](https://doi.org/10.1016/0095-8956(78)90005-9). Otherwise the positive-margin result applies to the local host conditions and packs the induced source with $`F_i`$. Edges crossing two source classes never conflict because F has no crossing edges between the corresponding components. Gluing the bijections completes the packing.

For example take even a,b with $`a=b`$, $`n=ab+a+b`$, and two equal parts. Each local order is of order n and each cap $`a_i`$ is asymptotic to $`a/2`$. The binomial construction and final maximum-degree adjustment from the balanced two-hit proof give both required host components of actual maximum degree b. With an a-regular source, the global degree product is exactly n plus one. Such a disconnected target cannot satisfy the whole-graph robust cutwise two-hit condition: take T within one full component and Y in the other outside the exceptional set. The latter component has linear size, while the exceptional set and Y are sublinear. That yields zero two-hit targets on T.

## Audit and attribution

This uses [Kim–Liu v1](https://arxiv.org/html/2612.10346v1) for the rotation and the source notes for the single-host overlap method. The audit checked the positive product error at both min-degree and cut scales, the local degree caps after partitioning, the band below Sauer–Spencer, and the disconnected equality example. The proof treats a deterministic union of expanding components, not arbitrary disconnected targets. No independent review or unrestricted resolution is claimed.
