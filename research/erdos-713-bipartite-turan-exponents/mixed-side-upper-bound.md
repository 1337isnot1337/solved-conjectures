# An upper bound for the mixed quadrilateral chain

**Partial result toward Erdős #713.** Let $H$ be the ten-vertex chain of quadrilaterals obtained by attaching two quadrilaterals to adjacent vertices of a central one, with no other intersections. Its extremal number satisfies

```math
\mathrm{ex}(n;H)\le \sqrt{\frac{5-\sqrt5}{8}}\,n^{3/2}+O(n^{7/5}).
```

The coefficient is about $0.588$. The [lower bound](mixed-side-counterexample.md) gives a coefficient greater than $1/2$. The exact coefficient and its existence remain open here.

## Reduction to bounded degree and blockers

Let $D=\lceil n^{9/10}\rceil$. Since $H$ is a subgraph of $K_{5,5}$, any $H$-free graph $G$ satisfies $\sum_v\binom{d(v)}5\le4\binom n5$. The sum of the degrees of vertices of degree at least $D$ is $O(n^5D^{-4})=O(n^{7/5})$. Delete the edges incident with these vertices and keep all vertices. Call the remaining graph $G_0$.

Put a vertex in $Q$ if it lies on ten quadrilaterals of $G_0$ pairwise disjoint outside that vertex. Put the other vertices in $P$. Write $q=|Q|$ and $p=|P|$. Every $v\in P$ has a set $S_v$ of at most 27 other vertices meeting all its rooted quadrilaterals. Take the vertices other than $v$ in a maximal family disjoint outside $v$. Delete every edge from $v$ to $S_v$ for each $v\in P$, losing at most $27n$ edges. Write $G_1$ for the remaining graph.

The following restrictions hold in $G_1$. Attachments used to establish a contradiction can use the disjoint quadrilaterals in $G_0$.

1. If a pair $u,v$ has at least two common neighbors and $v\in P$, then $u\in S_v$. The pair and any two common neighbors form a quadrilateral. Both common-neighbor edges incident to $v$ survived, so neither common neighbor belongs to $S_v$. There are at most $27n$ pairs meeting $P$ with codegree greater than one.
2. A quadrilateral has no two adjacent vertices of $Q$. Otherwise attach a disjoint outside quadrilateral at each of the two adjacent vertices. Each previously used vertex other than the attachment rules out at most one of ten choices. In particular, a pair in $Q$ with at least two common neighbors has every common neighbor in $P$.
3. For $b,b'\in P$, call the pair strong if it has at least four common neighbors in $Q$. For a fixed $b$, two strong partners $b',b''$ cannot share any common neighbor $x\in Q$ of $b,b',b''$. Indeed, choose a quadrilateral on $b,b',x$ and one other common neighbor in $Q$. Attach another quadrilateral at $b$ using $b''$ and two of its common neighbors with $b$ other than the two vertices of the first quadrilateral in $Q$. Complete the chain by attaching a quadrilateral of $G_0$ at $x$, avoiding the other selected vertices.
4. Only $O(n)$ pairs in $Q$ have three or more common neighbors. For each such pair, choose three common neighbors in $P$. At most one of the three pairs among these is strong, by item 3. The others each have two or three common neighbors in $Q$, since they include the given pair in $Q$. By item 1 there are $O(n)$ such pairs in $P$, and each covers at most three pairs in $Q$.

Item 3 gives a more local restriction for further work. At a vertex $x\in Q$, the strong pairs on its neighbors in $P$ form a matching.

## Degree counts

Use degrees in $G_1$. Let $a(v)$ be the number of neighbors of $v$ in $Q$, and $b(v)$ the number in $P$. Counts by pairs of endpoints give

```math
\begin{aligned}
\sum_v\binom{b(v)}2&\le\binom p2+O(nD),
\\ \sum_v a(v)b(v)&\le pq+O(nD),
\\ \sum_v\binom{a(v)}2&\le2\binom q2+O(nD),
\\ \sum_{v\in Q}\binom{a(v)}2+\frac12\sum_{v\in P}\binom{a(v)}2
&\le\binom q2+O(nD).
\end{aligned}
```

Each exceptional pair contributes at most $D$. In the final line the weight is one on a common neighbor in $Q$ and one half on a common neighbor in $P$. Each pair with at most two common neighbors has total weight at most one by item 2.

Write $d=a+b$. Since all linear degree terms contribute $O(nD)$, the first three inequalities give $\sum_v d(v)^2\le n^2+q^2+O(nD)$. Put $w(v)=1$ on $Q$ and $w(v)=1/2$ on $P$. The first, second and fourth inequalities give $\sum_v w(v)d(v)^2\le n^2+O(nD)$. Ordinary and weighted Cauchy–Schwarz yield

```math
\begin{aligned}
(2e(G_1))^2 &\le n(n^2+q^2+O(nD)),
\\ (2e(G_1))^2 &\le (q+2p)(n^2+O(nD)).
\end{aligned}
```

For $u=q/n$ in $[0,1]$, the maximum of $`\min\{1+u^2,2-u\}`$ occurs where the increasing and decreasing terms meet. It equals $(5-\sqrt5)/2$. The error from taking square roots is $O(D\sqrt n)=O(n^{7/5})$. Add back at most $O(n^{7/5})$ deleted edges to obtain the claim.
