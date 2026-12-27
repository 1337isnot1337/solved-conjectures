# One finite clique count per remainder

Consider [Kirsch and Radcliffe, Problem 1(a)](https://arxiv.org/pdf/2207.02336v2#page=19) for a vertex degree bound. Fix $`2\le s\lt r\le k`$. Let $`F(n)`$ be the maximum number of $`r`$-cliques in a simple $`s`$-uniform hypergraph on $`n`$ vertices with maximum vertex degree at most $`\binom{k-1}{s-1}`$. No bound on the number of neighbours of a vertex is assumed. These clique counts are an application of the [support restrictions](ranks.md) arising in the [star problem](README.md).

With $`n=ak+b`$, $`0\le b\lt k`$, write
```math
R(n)=a\binom kr+\binom br,\qquad
A=\binom{k-1}{r-1},\qquad
B_b=bA-r\binom br.
```
Set $`C_b=\max\{b,B_b-r\}`$ and let $`N_b`$ be the largest integer at most $`C_b`$ congruent to $`b`$ modulo $`k`$.

**Theorem.** For every $`n\gt C_b`$ of this residue,
```math
F(n)=F(n-k)+\binom kr.
```
Moreover $`F(n)=R(n)`$ for **all** orders of this residue if and only if $`F(N_b)=R(N_b)`$. Thus one finite calculation per remainder suffices. Even if a test fails, $`F(n)-R(n)`$ is constant for $`n\ge N_b`$ in this residue.

For example, to count four-cliques in triples of maximum vertex degree ten take $`k=6`$. The six test orders in increasing order of the residue are $`0,1,14,21,28,23`$. The first two are immediate. The [six-vertex deletion argument](ten.md) gives the remaining four maxima $`30,45,61,50`$ in that order, together with all equality cases. The [smaller case of degree six](four.md) has a separate proof at all orders.

## A vertex at equality

We use the link count of [Kirsch and Radcliffe, Theorem 21 and Corollary 22](https://arxiv.org/pdf/2207.02336v2#page=7) and the [equality argument](https://arxiv.org/pdf/2207.02336v2#page=15). At a vertex $`x`$, remove $`x`$ from each incident $`r`$-clique. The $`(s-1)`$-shadow of the resulting family is contained in the host link of $`x`$. The Kruskal–Katona theorem bounds its number of members by $`A`$. Equality forces the complete $`(r-1)`$-uniform family on $`k-1`$ vertices.

Add $`x`$ to these vertices to get $`X`$. Every $`s`$-set of $`X`$ belongs to a clique through $`x`$ because $`s+1\le r`$. Thus the host on $`X`$ is complete. Each of its vertices has already used its entire degree allowance. No host edge crosses the boundary, and no clique can cross it either, since $`s\ge2`$. This is a local form of the block argument in [Theorem 47](https://arxiv.org/pdf/2207.02336v2#page=16).

## Deficit and recurrence

Disjoint complete blocks of sizes $`k,\ldots,k,b`$ give $`F(n)\ge R(n)`$. Adding a complete $`k`$-set to any smaller host shows that
```math
F(n)-R(n)\ge F(n-k)-R(n-k)\qquad(n\ge k).
```
Write $`d_x`$ for the number of cliques containing $`x`$ in an extremal host. Counting incidences and using $`kA=r\binom kr`$ gives
```math
\sum_x(A-d_x)=nA-rF(n)=B_b-r(F(n)-R(n)).
```
If $`n\gt C_b`$ and $`F(n)\gt R(n)`$, the right side is at most $`B_b-r\lt n`$. Some summand vanishes by integrality. Deleting the complete component through that vertex removes exactly $`\binom kr`$ cliques. This gives the reverse inequality. When $`F(n)=R(n)`$ the reverse inequality follows from the construction on $`n-k`$ vertices. The excess therefore stays constant from $`N_b`$ onward, and monotonicity gives the claim at smaller orders as well.

The same count shows that if $`n\gt B_b`$, **every** optimizer splits off a complete block. Its complement is optimal on the remaining vertices, since replacing it by a better host would improve the original count. Iterating leaves at most $`B_b`$ vertices, as $`B_b\ge b`$ by $`A\gt\binom{b-1}{r-1}`$ for positive $`b`$.

## Verification

The [Lean proof](StarVertexTest.lean) uses $`j=s-1`$, $`t=k-1`$. The [binomial equality proof](StarKKEquality.lean) starts from [Mathlib's colex comparison](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Combinatorics/SetFamily/KruskalKatona.lean).

Take exactly $`\binom tm`$ sets of size $`m`$, with $`u`$-shadow of size at most $`\binom tu`$, where $`1\le u\lt m\le t`$. If the support exceeds $`t`$ points, some point has degree $`d`$ strictly between zero and $`\binom{t-1}{m-1}`$ by averaging. Compare the families through and away from it separately with colex segments. For the first family use its link. For the second, the initial $`\binom{t-1}m`$ members already give $`\binom{t-1}u`$ shadow members. The remaining layer uses a new point. This leaves two $`(m-1)`$-uniform families on $`t-1`$ points, of sizes $`d`$ and $`\binom{t-1}{m-1}-d`$. By [strict local LYM](StarStrictLYM.lean) their $`(u-1)`$-shadows together, counted separately, exceed $`\binom{t-1}{u-1}`$. The resulting lower bound contradicts the given shadow size. The support therefore has exactly $`t`$ points and every possible member occurs.

[Link saturation](StarVertexDegree.lean) and the [forced block lemma](StarVertexPeel.lean) give the [recurrence](StarVertexRecurrence.lean). The [finite maximum](StarVertexMaximum.lean) is independent of [ambient type](StarVertexGround.lean). The [verifier](verify_suffix.sh) checks the recurrence, the test for all remainders and the six test orders displayed above. The statement describing repeated removal for all optimizers is a written consequence of the one-block argument.
