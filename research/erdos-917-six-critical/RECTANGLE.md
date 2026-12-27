# A large empty rectangle at the half-degree threshold

**Theorem.** Let a six-chromatic graph in which every edge deletion lowers the chromatic number have a vertex partition $A,B,C,S$. Write $s=|S|$ and $a=\min(|A|,|B|,|C|)$. Fix $0<\varepsilon<1/2$. Assume each vertex of each of the first three parts sees at least a $1/2+\varepsilon$ fraction of each of the other two. Let $h$ be two plus the largest integer $t\ge0$ such that two of those parts contain $t$-element subsets with no edge between them. Put $r=\lceil4h/\varepsilon\rceil$. Then

```math
a\le 8(1+1/\varepsilon)(s+4r).
```

Thus if the three parts have linear size and $s=o(n)$, two of them contain **linear-sized subsets with no edges between them**. In particular no sequence with these degrees and all three cross pairs quasirandom is possible. There are no conditions on internal edges. This is a conditional result on [Erdős 917(ii)](https://www.erdosproblems.com/917).

## Large colors and matchings

It suffices to consider $a\ge 10h/\varepsilon$, since otherwise the conclusion is immediate. For each deleted cross edge fix a proper five-coloring after deletion. In the original graph exactly that edge is monochromatic. Call its color $0$. Both ends see every other color, since otherwise recoloring one of them gives a proper five-coloring of the whole graph.

A color is large in a part if it occurs there at least $h$ times. It cannot be large in two parts, since removing a single vertex would still leave an empty rectangle of side $h-1$. Each part has a large color. Call a color private to a part if it occurs there and in neither other part, ignoring $S$. A part with at most two large colors has a private color. Indeed its largest class has size at least $(|I|-4h)/2$ in that part $I$, so every vertex of the other two parts has more than one neighbor in the class. Thus **at least two parts have private colors** in every coloring.

At most one part can have a matching of size $r$. Otherwise take such matchings in $A,B$, renaming parts for now. Each matched pair in $A$ has at least $2\varepsilon|B|$ common neighbors in $B$. At least $\varepsilon |B|$ vertices of $B$ therefore see both ends of at least $\varepsilon r$ matched pairs. Indeed if fewer did, the incidence count would be less than $2\varepsilon r |B|$. Interchanging the parts gives a corresponding set in $A$. Both sets have size at least $h$, so there is an edge $xy$ between them, with $x\in A$.

In the coloring after deleting $xy$, each of $A,B$ has at least two large colors since fewer than $4h$ vertices outside a single large class cannot cover the matching. Thus $A,B$ have two each, $C$ has one, and all five colors are large somewhere. Color $0$ cannot be large in $C$ since its only large class is private. If $0$ is large in $A$, among the at least $4h$ matched pairs seen by $y$ at most one meets $x$ and fewer than $3h$ meet a vertex outside the two large classes of $A$. A remaining pair avoids color $0$ since both vertices see $y$. Its ends have the same other large color, a contradiction. The same argument excludes $B$.

We can now name the parts so that both $B,C$ have maximum matching size less than $r$. Remove the endpoints of maximal matchings from these parts to get independent sets $B',C'$. Write $W=S\cup(B\setminus B')\cup(C\setminus C')$, so $|W|\le s+4r$. All references to large and private colors and to the degree hypotheses still use the original parts.

## When an endpoint's part lacks a private color

Consider the deletions $xy$ between $B'$ and $C'$, with $x\in B'$. First count those where $B$ has no private color. There are private colors of $A$ and $C$. The vertex $y$ must see the private color of $C$ at some $w\in W$, by independence of $C'$.

Fix $x,w$ and let $D$ be the set of possible $y$ for this choice. Some $b\in B\setminus\{x\}$ sees a set $Y\subseteq D$ of size at least $|D|/2$, by the degree hypothesis into $B$ and averaging. For each $y\in Y$ examine its own coloring. The colors other than the two chosen private colors are $0,i,j$, where $b$ has color $j$ since it sees $y$. Every $z\in Y\setminus\{y\}$ sees $w,x,b$ and belongs to $C$, so its color must be $i$.

As $B$ lacks a private color there is a vertex $t_y\in A\cup C$ of color $j$. Consequently the set

```math
D_y=(B\setminus\{x\})\cap N(y)\cap N(t_y)
```

has size at least $2\varepsilon|B|-1\ge\varepsilon|B|$. It misses $N(z)$ for every other $z\in Y$, since a vertex in the intersection would see all three colors allowed in $B$ and is not an endpoint of the deleted edge. Hence the sets $D_y$ are pairwise disjoint, even though the colors may depend on $y$. We obtain $|Y|\le1/\varepsilon$ and $|D|\le2/\varepsilon$.

Allowing either endpoint part to lack a private color gives at most

```math
(2/\varepsilon)|W|(|B'|+|C'|)
```

such edges.

## Ordering by the common neighborhood

For every remaining edge $xy$ between $B',C'$ choose private colors of $B,C$ and corresponding neighbors $u,v\in W$ of $x,y$ in its coloring. All vertices in the following three sets

```math
P=N(u)\cap B',\qquad Q=N(v)\cap C',\qquad A
```

have one of the three other colors $0,i,j$. Define $k(p,q)=|A\cap N(p)\cap N(q)|$. The number of vertices of color $0$ in $A$ is at most

```math
|A|-|A\cap N(x)|-|A\cap N(y)|+k(x,y)<k(x,y).
```

If an edge $pq$ in $P\times Q$ has endpoint colors $i,j$ in either order, all its common neighbors in $A$ have color $0$. Thus $k(p,q)<k(x,y)$. This strict ordering handles the third available color even when $A$ has no private color.

Use the [neighborhood rank argument](https://github.com/1337isnot1337/solved-conjectures/blob/b9062ae9a23d395e75abdb43e6ad4f248eabaf74/research/erdos-917-six-critical/PROOF.md) as follows. Take real matrices $F$ on $B'\times C'$ supported on the remaining edges. For each $w\in W$ require every column to sum to zero over $N(w)\cap B'$ and every row to sum to zero over $N(w)\cap C'$. If a nonzero such matrix exists, choose $xy$ of **minimum** $k$ on its nonzero support. Use its coloring and the rectangle $P\times Q$ above. Each nonzero entry there other than $xy$ has exactly one endpoint of color $0$, since the other two colors together would give smaller $k$. Thus

```math
\sum_{p\in P,\,q\in Q} F_{pq}
\left(\mathbf 1_{p\text{ has color }0}+\mathbf 1_{q\text{ has color }0}-1\right)=F_{xy}.
```

But the row and column sums give zero on the left, a contradiction. The number of remaining edges is therefore at most the number $|W|(|B'|+|C'|)$ of equations.

At most $|W|(|B|+|C|)$ edges from $B$ to $C$ meet the vertices removed to get $B',C'$. Combining the bounds gives

```math
\frac a4(|B|+|C|)\le \tfrac12 |B||C|\le e(B,C)
\le (2+2/\varepsilon)|W|(|B|+|C|).
```

This proves the claim.
