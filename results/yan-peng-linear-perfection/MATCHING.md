# Matching lemma with a fixed amount of slack

[Embedding theorem](ROBUST.md) · [Overview](README.md)

We use the following consequence of [Delcourt and Postle, Theorem 1.16, arXiv:2204.08981v4](https://arxiv.org/pdf/2204.08981v4#page=7). The reduction from small constants to power savings follows the halving argument of [Dai and Gan, Lemma 3.1](https://arxiv.org/pdf/2610.28468v1#page=6). We give the details for two degree conditions on a bipartite graph.

**Lemma.** Fix $`0\lt\xi\lt1/20`$ and $`K_0\ge1`$. There are $`\gamma>0`$ and $`q_0`$ such that the following holds for $`q\ge q_0`$. Let $`P`$ be a finite simple bipartite graph with left degrees between $`(1+\xi)q`$ and $`2q`$ and right degrees at most $`q`$. A conflict is a matching of size two or three in $`P`$. Suppose that

* each edge of $`P`$ occurs in at most $`\gamma q`$ conflicts of size two and at most $`K_0q^2`$ conflicts of size three, and
* each pair of edges occurs together in at most $`\gamma q`$ conflicts of size three.

There is a matching covering the left side and containing no conflict.

## A single halving

At scale $`s`$ suppose the maximum graph degree is at most $`3s`$, the maximum number of triples per edge is at most $`2K_0s^2`$, and the two other upper bounds are at most $`s`$. Keep each graph edge independently with probability $`1/2`$.

For a vertex the new degree has mean half its degree. For a fixed single edge in a size-two conflict or pair in a size-three conflict, count the conflicts in which the other edge survives. The mean is half the previous count. For a single edge in a size-three conflict, count the triples with both other edges kept. The mean is one quarter of the previous count. In these last three tests we ignore the survival of the specified edges themselves.

All counts with one random edge per term differ from their means by at most $`s^{2/3}`$, and those with two by at most $`s^{5/3}`$, simultaneously with positive probability for large $`s`$. Indeed for the first type the sum of squared change bounds is at most $`3s`$. In the second type, changing one Bernoulli variable affects at most $`s`$ terms and the sum of the change bounds is at most $`4K_0s^2`$. Hence the sum of their squares is at most $`4K_0s^3`$. The bounded differences inequality gives each failure probability at most $`2\exp(-c s^{1/3})`$ with $`c=c(K_0)>0`$. Each test uses $`O_{K_0}(s^2)`$ variables and each variable occurs in $`O_{K_0}(s^2)`$ tests by counting its incident conflicts and endpoints. The symmetric local lemma applies.

Thus at the next scale $`s/2`$ the degrees divided by the scale, and triple degrees divided by its square, change by at most $`4s^{-1/3}`$ for all surviving features. Discarded features require no further tests.

## Stopping at a large constant

Take a sufficiently large constant $`Q`$, then choose $`0\lt\gamma\le Q^{-1/3}`$ and $`q_0=2Q`$. Start at $`s=q`$ and halve until $`Q\le s\lt2Q`$. The sum of normalized errors is $`O(Q^{-1/3})`$ by a geometric series. In particular the provisional bounds in the previous section hold throughout. At the end left degrees are at least $`(1+3\xi/4)s`$ and right degrees at most $`(1+\xi/4)s`$. There are at most $`2K_0s^2`$ triples through an edge, and the remaining two conflict bounds are $`O(Q^{-1/3}s)`$.

Use Delcourt and Postle with graph uniformity two, conflict size bound three, $`\beta=1/5`$ and $`D=\lceil(1+\xi/3)s\rceil`$. Their constant $`\alpha>0`$ is fixed before choosing $`Q`$. For sufficiently large $`Q`$, the left minimum is at least $`(1+D^{-\alpha})D`$ and the right maximum is at most $`D`$. The graph codegrees are at most one. The triple degree bound is at most $`\alpha D^2\log D`$. Both other conflict bounds are at most $`D^{1-\beta}`$, which is also at most $`\alpha D\log D`$. The common two-degree of the conflict system and the mixed two-codegree with the graph are each bounded by the maximum number of size-two conflicts through a graph edge. All hypotheses thus hold. The resulting matching works in the original graph since we retained all conflicts on surviving edges. $`\square`$
