# Forests of earlier witnesses

Worker 1, 2026-12-01. Written partial result for [Erdős #340](https://www.erdosproblems.com/340), pending independent review.

Normalize the first mark to zero. For any integer $x>0$, let $P_x=A\cap[0,x)$ be the actual marks strictly before it. Put an edge from $z$ to each distinct term of $`\{u,v\}`$ whenever $x=u+v-z$ is an earlier rejection certificate with $u,v,z\in P_x$. Repeated positive terms $u=v$ are allowed and give one edge. The edges form a rooted forest, oriented from smaller to larger marks.

Indeed, the inequalities $u,v<x$ imply $z<u$ and $z<v$. A negative mark has at most one unordered positive pair by the Sidon property for sums $u+v=x+z$. A positive mark $u$ occurs in at most one certificate since the strictly positive difference $x-u=v-z$ determines the other positive and the negative marks uniquely. Thus each vertex has at most one incoming edge, and every edge increases the mark. An undirected cycle would give two incoming edges at its largest vertex, so there are no cycles. The argument applies to any finite Sidon prefix. For the true greedy prefix, $x$ is omitted precisely when the forest has an edge.

On replacing a vertex $a$ by the positive label $x-a$, every certificate splits its parent label as the sum of its child labels, with multiplicity two when the children coincide. Expanding along a component expresses its root label as a sum of leaf labels with the corresponding multiplicities. Distinct components have disjoint leaf sets. In particular, the earliest negative mark of any witness is a root. If the forest has $R$ certificates, $Q$ with a double positive term, and $C$ components including isolated vertices, then
```math
2R-Q=\lvert P_x\rvert-C.
```

## A short-prefix certificate criterion

Write $a_i$ for mark $i$. Fix a positive cutoff function $m(n)\le n$. Suppose at least a fraction $\rho(n)>0$ of the omissions in $[a_{\lceil n/2\rceil},a_n)$ have a nontrivial root among the first $m(n)$ marks. Every root $z$ admits at most $\binom{n+1}{2}$ distinct outputs $u+v-z$ before $a_n$. Consequently
```math
a_n-a_{\lceil n/2\rceil}\le n+\rho(n)^{-1}m(n)\binom{n+1}{2}.
```
If both $m(n)$ and $\rho(n)^{-1}$ are $n^{o(1)}$ at all sufficiently large ranks, summing along the ranks $n,\lceil n/2\rceil,\lceil n/4\rceil,\ldots$ would prove the full growth conjecture. This bound uses just the existence of an early root for a subpower fraction of the omissions in each rank block. It gives no lower bound on that fraction.

## Controls on the actual scan

An exhaustive control through mark 100 checked 120396 witnesses of 27119 omitted positions. There were 3190 double-positive witnesses and 6572 occurrences of a mark serving as both a positive and a negative within the forest of the same position. The greatest root-to-leaf depth was four.

A second scan stored the minimum negative rank for each future candidate. On accepting $a_i$, it visited each pair of ranks $k<j\le i$ and updated the entry at $a_i+a_j-a_k$ with $k$ if that entry was unset or higher. It then counted rejected entries until the first unset entry. A cutoff in the table is evaluated at the current last accepted rank $i$. In particular the square-root column uses a substantially larger cutoff than the subpower criterion above.

| Last accepted rank range | Omissions | Root 1 | Root at rank at most the square-root cutoff | Root at rank at most $\lfloor i/16\rfloor$ |
| --- | ---: | ---: | ---: | ---: |
| 1–99 | 27119 | 4076 | 18853 | 11953 |
| 100–199 | 145603 | 12836 | 96083 | 82422 |
| 200–399 | 970958 | 52100 | 584638 | 622094 |
| 400–799 | 6456064 | 208361 | 3516408 | 4567938 |
| 800–1599 | 44223223 | 833513 | 21136507 | 33610917 |

The scan reached $a_{1600}=51824566$. The proportion certified at the square-root cutoff declined from roughly $`69.5\%`$ to $`47.8\%`$ over these blocks. This is a finite diagnostic of how the two cutoffs differ. Neither the forest inequality nor the control determines an asymptotic root fraction or resolves the conjecture.
