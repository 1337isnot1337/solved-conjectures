# Hou–Wang’s expanded trees with shared minimum-degree neighbors

OpenAI Codex and Cinna Davis

For each fixed uniformity $`r\ge4`$ and every tree $`T`$ whose smaller color class has odd minimum degree $`k\ge3`$ with two minimum-degree vertices sharing a neighbor, we determine the **exact Turán number and every extremal family** for all sufficiently large orders in [Hou and Wang, Problem 4.1(b)](https://arxiv.org/pdf/2610.15447v1#page=26).

## The tree and the two constructions

Fix a tree $`T`$ with bipartition $`A,B`$, where $`a=|A|\le |B|`$. Write

```math
k=\min_{v\in A}\deg_T(v),\qquad
A_0=\{v\in A:\deg_T(v)=k\},\qquad
B_0=\{y\in B:|N_T(y)\cap A_0|\ge2\}.
```

Assume $`k\ge3`$ is odd and $`B_0\ne\varnothing`$. Put

```math
b=\min_{y\in B_0}\deg_T(y)-2,\qquad
q=a-1,\qquad d=k-1,\qquad l=d/2 .
```

Then $`0\le b\le q-1`$. Fix $`r\ge4`$. The expansion $`T^{(r)}`$ adds $`r-2`$ new vertices to each tree edge, different for every edge and disjoint from the tree.

Choose a set $`W`$ of $`q`$ vertices among $`n`$ and write $`N=n-q`$. For a graph $`H`$ on a set $`S`$ outside $`W`$, let $`\mathcal I(H)`$ consist of the nonempty subsets of $`S`$ inducing a graph without isolated vertices in $`H`$. Off $`W`$ include every $`r`$-set whose intersection with $`S`$ belongs to $`\mathcal I(H)`$. The size of this family is

```math
f_H(N)=\sum_{I\in\mathcal I(H)}\binom{N-|S|}{r-|I|},
```

with out-of-range binomial coefficients zero. The two core graphs are those of [Hou and Wang, Construction A](https://arxiv.org/pdf/2610.15447v1#page=3).

* For $`H_1`$ start with $`K_{d,d}`$, delete a matching of size $`l`$ and join all its endpoints to one new vertex. This graph is $`d`$-regular on $`2k-1`$ vertices.
* For $`H_2`$ take two disjoint copies of $`K_k`$. This graph is $`d`$-regular on $`2k`$ vertices.

**Family 1.** Use $`H_1`$ off $`W`$ and include every $`r`$-set meeting $`W`$.

**Family 2**, available for $`b\ge1`$. Use $`H_2`$ off $`W`$. On $`W`$ choose any graph $`J`$ of maximum degree at most $`b-1`$ with $`\lfloor q(b-1)/2\rfloor`$ edges. Include every $`r`$-set meeting $`W`$ with just the following exceptions. Omit an $`r`$-set if it meets $`W`$ in exactly two vertices, the pair is absent from $`J`$, and the set misses $`S`$ entirely.

Such graphs $`J`$ exist. In cyclic order join vertices at distances one through $`\lfloor(b-1)/2\rfloor`$. If $`b-1`$ is odd, add a matching of size $`\lfloor q/2\rfloor`$ at distance $`\lfloor q/2\rfloor`$. At odd $`q`$ these last possible edges form a cycle, and at even $`q`$ they are diameters.

## Theorem

Let $`D(n)=\binom nr-\binom Nr`$. For $`b\ge1`$ put

```math
c=\binom q2-\left\lfloor q(b-1)/2\right\rfloor
  =\left\lceil q(q-b)/2\right\rceil .
```

For all sufficiently large $`n`$,

```math
\mathop{\mathrm{ex}}_r(n,T^{(r)})=
\begin{cases}
D(n)+f_{H_1}(N) & b=0\text{ or }c\ge l,
\\ D(n)+f_{H_2}(N)-c\binom{N-2k}{r-2} & b\ge1\text{ and }c\lt l .
\end{cases}
```

All extremizers in the first case are copies of Family 1. In the second case they are copies of Family 2 with the choices of $`J`$ above, up to relabeling.

The number $`c`$ counts excluded pairs in $`W`$. Switching from $`H_1`$ to $`H_2`$ gains $`l`$ pairs off $`W`$. When $`c=l`$, the counts of three-element intersections decide the comparison in favor of Family 1. For example, if $`a=3`$ and $`b=1`$ then $`c=1`$. Family 1 wins for $`k=3`$, and Family 2 wins for every odd $`k\ge5`$.

In Family 2 every set containing at least three vertices of $`W`$ is present, and every set meeting both $`W`$ and $`S`$ is present. These additions to the lower bound in [Theorem 1.4](https://arxiv.org/pdf/2610.15447v1#page=6) remain $`T^{(r)}`$-free because any embedding uses all $`2k`$ vertices of $`S`$ on two disjoint stars.

[Proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/hou-wang-shared-neighbors/PROOF.md) · [Pair counting lemma](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/hou-wang-shared-neighbors/PAIRS.md) · [Sources and review](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/hou-wang-shared-neighbors/AUDIT.md) · [Finite checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/hou-wang-shared-neighbors/check.py) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3164)

**Verification.** Independently reviewed written proof within the project. The finite checks are supplementary.

**Lean status:** full. For the trees and uniformities above, the [Lean proof](FORMALIZATION.md) gives the exact Turán number and all extremal families for every sufficiently large order. It does not give an explicit threshold.
