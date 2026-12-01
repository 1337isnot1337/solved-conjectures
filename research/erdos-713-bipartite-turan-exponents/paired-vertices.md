# Paired vertices in graphs avoiding the mixed quadrilateral chain

**Partial result toward Erdős #713.** Let $H$ denote the [mixed-side quadrilateral chain](mixed-side-counterexample.md). The normalized lower and upper bounds improve to

```math
\begin{aligned}
L&\le\liminf_{n\to\infty}\frac{\mathrm{ex}(n;H)}{n^{3/2}}
\le\limsup_{n\to\infty}\frac{\mathrm{ex}(n;H)}{n^{3/2}}\le U,
\\ L&=\frac{1+2r-r^2}{2(1+r)^{3/2}},\quad r=\sqrt{10}-3,
\\ U&=\frac{x^2-1+(2-x^2)x}{2},\quad x=\frac{1+\sqrt7}{3}.
\end{aligned}
```

The values are about $0.5180$ and $0.5563$. Both bounds apply over all large $n$. The difference leaves the existence and value of the limit unsettled.

## A matching inside the doubled set

In the [lower-bound construction](mixed-side-counterexample.md), start again with an $N$-vertex $C_4$-free graph $F$ and choose $m=\lfloor rN\rfloor$ vertices $X$. Duplicate each vertex of $X$ and keep the edges from both copies to its unduplicated neighbors. For each base edge inside $X$, keep a matching of two edges between the two pairs of copies. Such matchings can be chosen independently. Keep all edges between unduplicated vertices.

Any quadrilateral projects to a repeated opposite pair, since $F$ is $C_4$-free and adjacent images are distinct. The two vertices above that repeated image have common neighbors only among the unduplicated vertices. Hence every quadrilateral again uses two twins and two unduplicated vertices. As before, $H$ has no embedding. The graph has $N+m$ vertices. Taking the mean over all $m$-subsets, each base edge contributes once with both endpoints unduplicated and twice otherwise. Thus the limiting multiplier in the expected edge count is $1+2r-r^2$. Using the quadrilateral-free asymptotic and padding with at most one isolate proves the lower bound for all large $n$. Differentiating the resulting coefficient as a function of $r\in[0,1]$ gives its maximum at $r=\sqrt{10}-3$.

## All remaining quadrilaterals have one matched pair

Apply the [blocker argument](mixed-side-upper-bound.md) with the original host as $G_0$, and let $G_1$ denote the graph after deleting edges from each $v\in P$ to its blockers. The argument defining $P,Q$ and the blockers uses no degree bound. Here strong pairs are pairs of $P$ vertices with at least four common neighbors in $Q$, measured in $G_1$.

First, the strong pairs form a matching on all of $P$. If $b\in P$ has two different strong partners, choose two common vertices of $Q$ for the first pair and then two different common vertices of $Q$ for the second. These give two quadrilaterals intersecting only at $b$. Attach an outside quadrilateral in $G_0$ at one of the good vertices in the first quadrilateral. This produces $H$.

Moreover every quadrilateral through an endpoint $b$ of a strong pair contains its partner $b'$. Otherwise the quadrilateral has at most two vertices of $Q$, since adjacent vertices of $Q$ are excluded on a quadrilateral. There are at least two fresh common neighbors in $Q$ for $b,b'$. They give another quadrilateral meeting the first only at $b$, and an outside attachment at one of the fresh good vertices completes $H$. Delete edges between the endpoints of the strong pairs, at cost at most $n/2$. Afterward any quadrilateral through a matched vertex contains its partner opposite it. A matched pair has no common neighbor in the matched set. If $a$ is such a neighbor, take a common neighbor $x\in Q$ of the matched pair in $G_1$. The edges of the quadrilateral through $a,x$ survive partner-edge deletion. This quadrilateral contains $a$ and lacks its partner, a contradiction.

Finally, only $O(n)$ quadrilaterals of $G_1$ contain no strong pair. To see this, any pair of vertices has at most $55$ common neighbors in $P$. Indeed, these common neighbors form a clique in the graph of exceptional pairs, since two of them share both original vertices. Each exceptional edge can be oriented from a vertex $v\in P$ toward a member of $S_v$, so outdegree is at most 27. The clique therefore has at most $2\cdot27+1$ vertices. Every quadrilateral has a vertex of $P$ by the restriction on adjacent good vertices. Its opposite pair is exceptional and there are $O(n)$ such pairs. If this pair lies in $P$ and is weak, it has at most three common neighbors in $Q$ and at most 55 in $P$. If its other endpoint lies in $Q$, no common neighbor lies in $Q$ whenever the codegree is at least two, by the same adjacent-good restriction. Thus each eligible opposite pair supports only $O(1)$ such quadrilaterals. Delete one edge from each of these quadrilaterals, losing $O(n)$ edges.

Write $A$ for the set of matched vertices, $B$ for all other vertices, and $G_2$ for the graph after these deletions. Every quadrilateral of $G_2$ consists of one matched pair across from two members of $B$. In particular choosing one of each matched pair induces a quadrilateral-free graph. For any distinct endpoints in different groups, where the groups are the matched pairs and the singleton vertices in $B$, common neighbors lie in at most one group. Otherwise a quadrilateral survives with no matched pair. There is no edge within a group.

Conversely, if a graph admits a matching of nonadjacent vertex pairs such that every quadrilateral consists of one matched pair and two unmatched vertices, it is $H$-free. All quadrilateral edges go between matched and unmatched vertices. Any embedding of $H$ would map one of its two attachments to a matched vertex, forcing the corresponding two cycles to share its partner as well. Thus the maximum edge count in this matching class differs from $\mathrm{ex}(n;H)$ by only $O(n)$.

## A bound from the degree moments

For the quantitative bound, first remove edges incident with degree at least $D=\lceil n^{9/10}\rceil$, at cost $O(n^{7/5})$ as in the [previous degree count](mixed-side-upper-bound.md), and apply the same matching cleanup. Let $a=|A|$, $b=|B|$, and write $d_A(v),d_B(v)$ for the two degrees in $G_2$. Distinct endpoints in $A$ which are not partners have at most one common neighbor. Partners contribute at most $D$ each. It follows that

```math
\sum_v\binom{d_A(v)}2\le\binom a2+O(nD).
```

For two endpoints in $B$, there is at most one common neighbor unless there are precisely two, which then form a matched pair in $A$. To justify the bound of two, if three common neighbors exist, two lie in distinct groups and make a quadrilateral without a matched pair. Assign weight $w(v)=1/2$ when $v\in A$ and one otherwise. Then

```math
\sum_v w(v)\binom{d_B(v)}2\le\binom b2.
```

Adding the linear terms in these binomial coefficients changes the corresponding second-moment bounds by $O(nD)$. Ordinary Cauchy–Schwarz and its version with weights $w(v)$ imply

```math
\begin{aligned}
\sum_v d_A(v)&\le a\sqrt n+O(n\sqrt D),
\\ \sum_v d_B(v)&\le b\sqrt{n+a}+O(n\sqrt D).
\end{aligned}
```

The error follows from $\sqrt{u+v}\le\sqrt u+\sqrt v$ for nonnegative $u,v$ and is uniform even when one class is small. The original choice $D=\lceil n^{9/10}\rceil$ makes this error $o(n^{3/2})$. Sum the inequalities and divide by $2n^{3/2}$. With $p=a/n$, the main term is bounded by $(p+(1-p)\sqrt{1+p})/2$. Substituting $y=\sqrt{1+p}$, its numerator is $y^2-1+(2-y^2)y$. Its maximum over $[1,\sqrt2]$ is attained at $x=(1+\sqrt7)/3$. This yields the claimed upper bound.

A tighter count must account for the fact that edges between $A$ and $B$ contribute to both degree sums. The two applications of Cauchy–Schwarz above treat those sums separately. Also, identifying each matched pair can create a projected quadrilateral whose edges choose incompatible representatives. A quotient argument needs to track that constraint.

An exact enumeration checked the matched-cycle property and absence of the chain in four instances built from polarity graphs at prime orders 3, 5, 7 and 11, with pseudorandom choices of duplicated vertices and matchings. The four hosts have 15, 36, 66 and 154 vertices and a total of 1,230 quadrilaterals. The limiting inequalities use the written arguments above.
