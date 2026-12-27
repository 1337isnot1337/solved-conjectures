# Sparse pairs in every partition into $k-3$ large sets

**Theorem.** Fix an integer $k\ge6$ and put $r=k-3$. Let $G$ run over a sequence of $k$-chromatic graphs of order $n\to\infty$ in which every edge deletion lowers the chromatic number. Suppose $r$ disjoint parts, each of size $\Omega(n)$, cover all but $o(n)$ vertices. It is impossible that the following holds.

> For every $\delta>0$ there exists $\eta>0$ such that for all sufficiently large orders, for any two different parts $I,J$ and any $X\subseteq I,Y\subseteq J$ of size at least $\delta n$ each, we have $e(X,Y)\ge\eta n^2$.

In particular, given any $\alpha,p>0$ there exist $c>0$ and $N$ such that for $n\ge N$, if each part has size at least $\alpha n$ and at most $cn$ vertices are outside, some two parts contain subsets each of size at least $cn$ with density below $p$ between them. Otherwise take counterexamples with $c\to0$ and $n\to\infty$ and use $\eta=p\delta^2$ in the theorem.

For six colors this excludes a cover by three large parts with positive density throughout their large subpairs. The densities may vary and the internal graphs are arbitrary. It strengthens the partition obstructions in this directory. The unrestricted question in [Erdős 917(ii)](https://www.erdosproblems.com/917) remains open.

## Preliminaries

Assume the displayed condition on all cross pairs. For fixed $\alpha,\rho>0$ there exists $\gamma>0$ such that, for any $X$ of size at least $\alpha n$ in one part, all but at most $\rho n$ vertices in another part have at least $\gamma n$ neighbors in $X$. Otherwise apply the condition at $\delta=\min(\alpha,\rho)$ with $\gamma<\eta$.

Consequently, for a linear-sized set $X$ in one part and any $\rho>0$, for some $\gamma>0$ we have

```math
|X\cap N(u)\cap N(z)|\ge\gamma n
```

for all but $\rho n^2$ ordered pairs $u,z$ in the other parts, allowing both in the same part. First apply the degree estimate to $X$, then for each good $u$ to $X\cap N(u)$, dividing the exception budget between the applications and the parts. The same conclusion holds for the number of edges of a fixed linear-sized matching inside the first part with one end adjacent to $u$ and the other to $z$. Orient each matching edge arbitrarily, apply the first estimate to the set of first ends, then use the corresponding second ends for the second estimate. In particular, pairs where either count is at most a prescribed $o(n)$ are $o(n^2)$ in number.

Let $h$ be two plus the maximum side of a balanced empty rectangle between distinct parts. Then $h=o(n)$. For each deleted cross edge fix a proper $(k-1)$-coloring after deletion. The original graph has exactly one monochromatic edge in this coloring. Call its color $0$. Both endpoints see each other color, since otherwise recoloring one of them gives a proper $(k-1)$-coloring of the graph.

A color is large in a part if used at least $h$ times there. Every part has at least one large color. A color cannot be large in two parts, since removing a vertex would still leave an empty rectangle of side $h-1$. Pass to a subsequence on which the maximum matching size in each part divided by $n$ converges. Call a part matched if this limit is positive. A matched part must use at least two large colors on every cross-edge deletion, since otherwise fewer than $(k-1)h$ vertices cover its matching. There are $r+2$ colors, so at most two parts are matched.

## Step 1. At most one part is unmatched

Suppose two parts $B,C$ are unmatched. Remove the endpoints of a maximum matching in each, leaving both parts independent. Put the removed vertices and the previously uncovered vertices in $W$, with $|W|=o(n)$. Keep the same names for the remaining parts. The condition on large subsets still holds.

Choose a clique of anchors, one vertex in each part, such that there are linear-sized sets $X\subseteq B,Y\subseteq C$ of nonanchors whose members see every anchor outside their own part. To do this maintain a linear-sized candidate set in each part, initially the whole part. Choose each anchor from its current set, with a linear number of neighbors in every other current set. The degree estimate permits this simultaneously since there are only boundedly many sets. Intersect the other sets, including those in previously used parts, with its neighborhood, and remove it from its own set. This preserves linear size in a fixed number of steps.

Fix a deletion $xy$ between $X,Y$. The anchors have $r$ distinct colors other than $0$. Write $b,c$ for the anchors in $B,C$. Choose a neighbor $u$ of $x$ of the color of $b$, and a neighbor $v$ of $y$ of the color of $c$. Then

```math
P=X\cap N(u),\qquad Q=Y\cap N(v)
```

contain $x,y$ respectively. Both sets use only $0$ and the one other nonanchor color $1$. On $P\times Q$ the function

```math
\mathbf1_{p\text{ has color }0}-\mathbf1_{q\text{ has color }1}
\qquad(p\in P,\ q\in Q)
\tag{1}
```

is one on $xy$ and zero on every other edge. We may interchange the two sides in (1).

By independence $u\notin B$ and $v\notin C$. Add to $W$ as exceptional witnesses the vertices outside $B$ with at most $2h$ neighbors in $X$ and those outside $C$ with at most $2h$ neighbors in $Y$. There are only $o(n)$ by the degree estimate. This change designates witnesses and does not alter $X,Y$.

### Both witnesses ordinary

Suppose $u,v\notin W$. Now $|P|,|Q|>2h$. Any color occurring at least $h$ times in one of $P,Q$ occurs fewer than $h$ times in the other. Thus one color predominates on $P$ and the other on $Q$, with fewer than $h$ exceptions on each side.

Take real matrices $F$ on $X\times Y$ supported on the edges of this case. For each pair $(u,q)$ with $u\notin B\cup W$, $q\in Y$ and $|X\cap N(u)\cap N(q)|\le h+1$, impose

```math
\sum_{p\in X\cap N(u)} F_{pq}=0.
\tag{2}
```

Impose the transposed row equations at pairs $(v,p)$ satisfying the corresponding conditions. There are $o(n^2)$ equations by the common-neighbor estimate.

If $0$ predominates on $Q$ and $1$ on $P$, then for each $p\in P$ of color $0$, at most $h+1$ neighbors of $p$ lie in $Q$. Similarly for each $q\in Q$ of color $1$ there are at most $h+1$ neighbors in $P$. Thus the sum of $F$ times (1) on $P\times Q$ vanishes by the specified row and column equations. It is also $F_{xy}$. If the majorities are reversed, interchange the sides in (1). In either case all entries vanish. Counting equations gives $o(n^2)$ edges of this case.

### At least one exceptional witness

Suppose $v\in W$, allowing $u$ to be exceptional too. Fix $\epsilon>0$. Choose a set $D\subseteq X$ of size bounded independently of $n$ such that at most $\epsilon n^2$ pairs $(u,q)$ with $u\notin B\cup W,q\in Y$ satisfy

```math
D\cap N(u)\cap N(q)=\varnothing.
\tag{3}
```

Indeed, all but $\epsilon n^2/2$ pairs have at least $\gamma n$ common neighbors in $X$ for some fixed $\gamma>0$. A sufficiently large constant number of independent uniform samples from $X$ misses each such intersection with probability at most $\epsilon/2$. Use a sample with at most the expected number of misses and ignore repetitions.

Discard the $O_\epsilon(n)$ edges incident with $D$. Take matrices supported on the remaining edges in this case and impose (2) for pairs satisfying (3) and for every $u\in W,q\in Y$. Partition $Y$ by the sets $N(q)\cap D$. In each row impose zero sums over $N(v)\cap Y'$ for every $v\in W$ and every class $Y'$ of this partition. The total equation count is at most $\epsilon n^2+o(n^2)$ for fixed $\epsilon$.

Use the class of $y$ and put $Q'=Q\cap Y'$. If $D\cap P\cap N(y)$ is nonempty, a vertex in it sees $y$ and differs from $x$, hence has color $1$. It sees all of $Q'$, forcing that set to have color $0$ throughout. The row equation at $x$ gives $F_{xy}=0$. Otherwise all $q\in Q'$ satisfy (3) with $u$, so (2) holds throughout $Q'$. Summing $F$ times (1) on $P\times Q'$ gives $F_{xy}=0$ again. Letting $\epsilon$ tend to zero gives $o(n^2)$ edges. The same applies when $u\in W$ by interchanging the sides.

This accounts for only $o(n^2)$ edges between $X,Y$, a contradiction. Thus at most one part is unmatched. For $r\ge4$ this already finishes the proof.

## Step 2. The two matchings when $k=6$

Return to the original parts. We have two matched parts $A,B$ and one unmatched part $C$. In every cross-edge deletion coloring, $A,B$ use two large colors each and $C$ one, exhausting the five colors.

For $I=A$ or $B$, call an ordered pair of distinct vertices in the other two parts exceptional for $I$ if there exists a chosen coloring in which both vertices use colors large in $I$. There are only $o(n^2)$ such pairs. Indeed, if the two colors are different, their common neighborhood in $I$ has size at most $3h+2$. If the colors are the same, fix a linear-sized matching in $I$. Among its edges with one end seen by each vertex, all but at most two have an end outside the two large classes in $I$. So this count too is at most $3h+2$. The estimates in the preliminaries apply irrespective of the coloring.

Start a fresh set $W$ with the vertices outside the parts and the endpoints of a maximum matching in $C$. Add all vertices of $A,B$ with at most $5h$ neighbors in $C$. Finally fix one cross-edge deletion coloring and add the vertices of $A$ outside its two large classes. Thus $|W|=o(n)$. Write

```math
H=G[A\setminus W],\qquad C'=C\setminus W.
```

The graph $H$ is bipartite, with a fixed bipartition $P,R$ coming from that last coloring. Name the sides so $P$ has linear size. The set $C'$ is independent. In every chosen coloring the large color of $C$ is absent from $(A\cup B)\setminus W$, since each vertex there sees more than one vertex of that class.

There are $\Omega(n^2)$ edges $xy$ between $P$ and $C'$ even after discarding pairs exceptional for $B$. For each remaining deletion $xy$ with $x\in P,y\in C'$, color $0$ must be large in $A$. Denote the other large color there by $1$. We may restrict to $\Omega(n^2)$ such deletions for which **one fixed vertex** $d\in V(H)$ sees $y$ and has color $1$. Indeed, by the degree estimate we may first restrict to $y$ having at least $\gamma n$ neighbors in $H$ for some constant $\gamma>0$, losing fewer than half the edges. All but $3h+1$ of these neighbors have color $1$. Sum over $d$ and average. Denote the retained edge family by $E_*$.

## Propagating a source on one side

For each $z\in C'$ let $f_z$ be a real column on $V(H)$ supported on the vertices $p\in P$ for which $pz\in E_*$. There are $|E_*|$ free source entries. Define $h_z$ by the invertible linear system

```math
(1+\deg_H p)h_z(p)-\sum_{s\in N_H(p)}h_z(s)=f_z(p)
\qquad(p\in V(H)).
\tag{4}
```

The homogeneous system has only the zero solution, by taking a largest absolute value. Our use of (4) extends the [harmonic recoloring argument](https://github.com/1337isnot1337/solved-conjectures/blob/e134975b88badf9ae12ba81975ac29c393a1f6dd/research/erdos-917-six-critical/HARMONIC.md). The source is supported on edges, but its solution need not be.

Impose these additional linear equations.

1. For every $z\in C'$, require $h_z(p)=0$ if $(p,z)$ is exceptional for $B$.
2. For every $z\in C'$ and $u$ either in $W$, equal to $z$, or forming a pair $(u,z)$ exceptional for $A$, require the sum of $h_z$ over $N(u)\cap P$ and the sum over $N(u)\cap R$ both to vanish.
3. For each $w\in W$, require the column sum $\sum_{z\in C'\cap N(w)\cap N(d)}h_z$ to vanish as a vector.

There are $o(n^2)$ scalar equations, using the exceptional pair estimates and $|W|=o(n)$. Hence a nonzero source family satisfies all of them.

Take $xy\in E_*$ with $f_y(x)>0$, reversing all signs if necessary. Use its coloring. The vertex $y$ has a neighbor $w$ of the large color of $C$. It belongs to $W$ by independence of $C'$ and exclusion of that color from $(A\cup B)\setminus W$. Split

```math
Q=C'\cap N(w)\cap N(d)=Q_0\sqcup Q_B
```

according as the color is $0$ or one of the two large colors of $B$. These are all possibilities since $w,d$ exclude the other two colors. We have $y\in Q_0$. Put

```math
H_* = \sum_{z\in Q_0}h_z=-\sum_{z\in Q_B}h_z,
\qquad F_* = \sum_{z\in Q_0} f_z .
```

The equality is condition 3. Any vertex $p$ of $H$ using a color large in $B$ has $H_*(p)=0$ by the second expression and condition 1. Every vertex $u$ outside $H$ of color $0$ or $1$ has zero sums of $H_*$ on its neighbors in each side. Indeed, for every $z\in Q_0$ we have $u\in W$, $u=z$, or $(u,z)$ exceptional for $A$, so condition 2 applies.

Call $1$ the intended color on $P$ and $0$ the intended color on $R$. Call a vertex reversed if it currently has the other of these two colors. In particular $x$ is reversed. **On the reversed vertices the only nonzero source $F_*$ is at $x$, where it equals $f_y(x)>0$.** There are no sources on $R$. A reversed vertex of $P$ has color $0$, so it has no neighbors in $Q_0$ except for the unique monochromatic edge $xy$. This proves the assertion about the sources.

Every neighbor in $H$ of a reversed vertex is reversed or uses a color large in $B$. In the latter case $H_*$ vanishes there. Thus on the reversed vertices (4) for $H_*,F_*$ has zero boundary values and one positive source. A negative minimum is impossible by (4). The value at $x$ is strictly positive, and so is every value on its component of reversed vertices by following paths in (4).

Give all vertices of that component their intended colors. This is proper inside $H$, including at the boundary of the component. It repairs $xy$. Any new conflict would involve an outside vertex $u$ of color $0$ or $1$ and a changed neighbor on the side with that intended color. Every neighbor of $u$ on that side was reversed or used a color large in $B$. Indeed, the only old conflict was $xy$ and the intended color at $x$ is different from the color at $y$. Thus the sum of $H_*$ over those neighbors is nonnegative with a strictly positive term, contrary to its vanishing. This gives a proper five-coloring of $G$, the final contradiction.
