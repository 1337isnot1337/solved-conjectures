# Coupled degree counts for the mixed quadrilateral chain

**Partial result toward Erdős #713.** For the [mixed-side quadrilateral chain](mixed-side-counterexample.md) $H$, the [paired-vertex reduction](paired-vertices.md) gives the sharper bound

```math
\mathrm{ex}(n;H)\le \frac12\sqrt{\frac76}\,n^{3/2}+O(n).
```

The coefficient is about $0.54006$. The matching construction gives a lower coefficient about $0.51803$. The proof below counts the edges between paired and unpaired vertices in both of their roles and avoids a maximum-degree cutoff.

By the paired-vertex reduction, it suffices up to $O(n)$ edges to consider a graph $G$ with matched vertices $A$ and singleton vertices $B$ in which every quadrilateral consists of one nonadjacent matched pair and two singleton vertices. Write $a=|A|$, $b=|B|$, $a+b=n$. Let $d_A(v)$ and $d_B(v)$ be the corresponding neighbor counts, and set $D_A=\sum_v d_A(v)$ and $D_B=\sum_v d_B(v)$. Give each vertex of $A$ weight $w(v)=1/2$ and each vertex of $B$ weight one.

Two endpoints in $A$ from different pairs have at most one common neighbor, because any quadrilateral with these endpoints either has no matched pair or has a matched pair across from two other matched vertices. Any pair of endpoints in $B$ has common-neighbor weight at most one. If they have two common neighbors these must be matched to one another, and three common neighbors are impossible. For a matched pair $u,u'$, its codegree is at most $(d(u)+d(u'))/2$. Since the pairs are disjoint, all matched-pair codegrees sum to at most $D_A/2$. Counting paths of length two by their endpoints gives

```math
\sum_v d_A(v)^2\le a^2+2D_A,
\qquad
\sum_v w(v)d_B(v)^2\le b^2+D_B.
```

For the first inequality use $2\binom a2+D_A$ as an upper bound on the total ordered distinct-neighbor pairs, then add $D_A$ for the diagonal. For the second inequality use $2\binom b2$ for the weighted ordered distinct-neighbor pairs and add at most $D_B$.

Cauchy–Schwarz gives $D_A^2\le n(a^2+2D_A)$ and $D_B^2\le(n+a)(b^2+D_B)$. Solving the inequalities yields $D_A\le a\sqrt n+2n$ and $D_B\le b\sqrt{n+a}+n+a$. In particular the square roots of the two degree-moment bounds are at most $a+2\sqrt n$ and $b+2\sqrt n$, respectively.

Let $e_A$ and $e_B$ count edges within the corresponding sets and $m$ the number across them. Apply Cauchy–Schwarz with coefficient $4/3$ on the $d_A$ degrees at vertices in $B$. For $d_B$, use coefficient $2/3$ on $A$ with the weight $w$. The resulting bounds are

```math
\begin{aligned}
2e_A+\tfrac43 m
&\le \sqrt{a+\tfrac{16}9 b}\,(a+2\sqrt n),
\\ 2e_B+\tfrac23 m
&\le \sqrt{b+\tfrac89 a}\,(b+2\sqrt n).
\end{aligned}
```

The coefficient squares in the second bound are divided by $w(v)$, giving $8/9$ on $A$. The left sides sum to twice the full edge count. With $p=a/n$ and $q=b/n$, the leading upper coefficient for this sum, divided by $n^{3/2}$, is

```math
p\sqrt{p+\tfrac{16}9q}+q\sqrt{q+\tfrac89p}
\le \sqrt{1+\tfrac23 pq}\le\sqrt{\tfrac76}.
```

The first inequality is concavity of square root with weights $p,q$. The final inequality uses $pq\le1/4$. The discarded edges and the errors from the square-root bounds cost $O(n)$ uniformly in the two class sizes.

At equality in this relaxation the two class sizes would approach equality, and the two degree counts would require different proportions of cross edges. The displayed upper bound leaves room for tighter estimates from that compatibility, and the more consequential remaining step is to show that the extremal count in the matching class has a limiting coefficient at all. The direct rational-exponent conjecture also requires an argument for all bipartite forbidden graphs.
