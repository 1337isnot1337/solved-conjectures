# The case of a red endpoint of degree six

[Mikita Aharodni](https://github.com/qqhgdkktu) with OpenAI Codex, 29 December 2026

This lemma complements the [clique argument](ORE.md) for simple graphs
of Ore-degree at most nine. It uses only a short rational calculation.

Let $G$ be a finite simple graph of Ore-degree at most nine, $H=L(G)^2$
and $Q$ a clique of $H$ with $d_H(e)\ge24$ for all its members.
Call the edges of $Q$ red. Write $d_x=d_G(x)$, $h(e)=d_H(e)$ and

```math
f(d)=(d-1)(9-d),\qquad w(t)=\frac{3}{107-3t}.
```

**Lemma.** If some endpoint of a red edge has degree six in $G$, then
$\sum_{e\in Q} w(h(e))\lt 2$.

## Degree accounting

For an edge $xy$, put $`X=(N(x)\cup N(y))\setminus\{x,y\}`$.
The identity $h(xy)=\sum_{v\in X}d_v-|E(G[X])|$ gives the bound

```math
h(xy)\le f(d_x)+f(d_y).
```

We can lower this bound by $9-d_x-d_v$ for each known neighbor
$v\ne y$ of $x$, and likewise at $y$. This charges actual neighbor
degrees instead of their maxima. Counting a common neighbor twice only
gives an upper bound. We can also subtract any known edges inside $X$.
In particular $h\le31$, and the ends of every red edge have degrees
between three and six by the Ore bound.

Fix a red endpoint $u$ of degree six, let $A=N(u)$ and let
$`S=\{a\in A:ua\in Q\}`$, $k=|S|\ge1$. Each $a\in A$ has degree at
most three, with equality if it is a red endpoint. No edge inside
$A$ is red. Such an edge would have degree bound $2f(3)=24$ but the
common neighbor $u$ is counted twice. Split $Q$ into the edges meeting
$A$ and the remaining edges $D$. Every edge of $D$ lies outside
$`A\cup\{u\}`$.

## Red edges meeting $A$

Call $ua$ a spoke. A red spoke has $h(ua)\le27$. Every red edge $az$
with $a\in A$, $z\ne u$ has $h(az)\le28$. At most one can attain 28.
Indeed this requires $d_z=5$, the other neighbor of $a$ besides $u,z$
to have degree six, and every neighbor of $z$ besides $a$ to have
degree four. Two such edges must have distinct ends. Their degree-five
ends cannot be adjacent, and the degree-three end of either has
both other neighbors of degree six. Thus the two edges could not conflict.

Call $a$ double if both edges from $a$ other than $ua$ are red.
Write their other ends as $`Z_a=\{z,v\}`$, necessarily outside
$`A\cup\{u\}`$. The pair $z,v$ is nonadjacent. Otherwise in bounding
$h(az)$ we may omit $v$ on the $z$ side as a duplicate, giving at most
$6+d_v+f(d_z)-(9-d_z)\le22$. Put $m_z=|N(z)\cap A|$. We have

```math
h(az)\le 6+d_v+f(d_z)-(m_z-1)(7-d_z). \qquad (1)
```

Each of the other $m_z-1$ neighbors in $A$ costs at least $6-d_z$
in the neighbor-degree sum and one edge to $u$ inside $X$.

**At most two vertices are double.** First, any two pairs $Z_a,Z_b$
intersect. Otherwise conflict between each red edge from $a$ and each
from $b$ requires all four edges between $Z_a$ and $Z_b$. Choose an
end $z$ of minimum degree among these four vertices, say in $Z_a$,
so $d_z\le4$. Both edges from $v$ to $Z_b$ are inside $X$ for $az$.
At $d_z=3$ this gives $h(az)\le6+6+12-2=22$. At $d_z=4$ the two
neighbors in $Z_b$ each have degree at most $9-d_v$, so

```math
h(az)\le6+d_v+15-2-2\max(0,d_v-4)\le23.
```

If two distinct pairs are $`\{z,v\}`$ and $`\{z,v'\}`$, then the red
edges to $v,v'$ force $vv'$ to be present. Thus the family cannot
contain the three pairs of a triangle, since each pair is nonadjacent.
Pairwise intersecting two-element sets with no triangle have a common
element $z$, allowing repetitions. With three or more doubles we would
have $m_z\ge3$, whence (1) forces $d_z\ge5$ and $d_v\ge5$ for every
partner $v$. Distinct partners would have to be adjacent, violating
the Ore bound. If three doubles use the same pair $`\{z,v\}`$, then for
$az$ the edges from $v$ to the other two doubles are additional edges
inside $X$. Subtracting two more in (1) gives at most 23. This proves
the assertion.

There are therefore at most $k+8$ red edges meeting $A$. At most one
has $h=28$ and all others have $h\le27$. Denote their total weight by
$W_A$. We obtain

```math
W_A\le (k+7)w(27)+w(28).
```

For $k=1$ we use the sharper estimate

```math
W_A\le w(24)+w(25)+6w(27)+w(28). \qquad (2)
```

With at most eight edges we already have $7w(27)+w(28)$ as an upper
bound, which is smaller than the right side of (2). With nine edges
there must be two doubles
$a,b$ with a common partner $z$. If their other partners $v,v'$ differ,
they are adjacent, and (1) with $m_z\ge2$ forces both degrees at least
four. Thus one has degree four and the other at most five. By (1),
$h(az),h(bz)$ are bounded by 24 and 25 in some order. If the two
pairs are identical, all four edges from the doubles to their partners
have $h\le25$, since in (1) we may subtract the additional edge from
the other partner to the other double inside $X$. Here
$4w(25)\le w(24)+w(25)+2w(27)$ gives (2).

## Edges outside $A$

For $a\in S$ put $`B_a=N(a)\setminus\{u\}`$. Its two vertices are
outside $A$, since a common neighbor of $u,a$ would cost six in the
bound $h(ua)\le27$ by omitting the duplicate on the $a$ side.
Write $`B_a=\{z,v\}`$. These two are nonadjacent, since otherwise
$h(ua)\le15+d_z+d_v-1\le23$. Each edge of $D$ must meet $B_a$
in order to conflict with $ua$. In particular $D$ has no triangle.
For $k\ge2$ each edge of $D$ has $h\le29$. Indeed a degree-six
endpoint gives at most 27, and otherwise the $k$ distinct neighbors
from $S$ each cost at least one off the bound 31.

Suppose $k\ge3$. Then $D$ cannot contain two disjoint edges.
Otherwise every $B_a$ chooses one end of each. For any of their four
ends $z$ let $n_z=|N(z)\cap S|$. For each $a\in S$,

```math
24\le h(ua)\le17+\sum_{z\in B_a}(d_z-n_z),
```

since the five other neighbors of $u$ contribute at most 15 and
each $z$ sends at least $n_z-1$ edges to $`A\setminus\{a\}`$.
Summing gives $\sum_z n_z(d_z-n_z)\ge7k$. Yet for either disjoint
edge $zv$ we have $n_z+n_v=k$, $d_z+d_v\le9$ and $|d_z-d_v|\le3$.
Writing $b=|n_z-n_v|$ gives

```math
\begin{aligned}
 &n_z(d_z-n_z)+n_v(d_v-n_v)
\\ &\qquad\le (9k+3b-k^2-b^2)/2 \lt 7k/2,
\end{aligned}
```

since $3b-b^2\le9/4$ and $k\ge3$. This is a contradiction.
Thus for $k\ge3$ the nonempty $D$ is a star. If it has at least
three edges then every $B_a$ must contain its center, which leaves
at most $6-k$ neighbors outside $A$. Consequently
$W(D)\le\max(2,6-k)w(29)$.

For $k=2$ with distinct pairs $B_a,B_b$, there are at most five
edges in $D$. Two disjoint pairs allow at most four. If the pairs
intersect, their common vertex has at most four neighbors outside $A$,
and just one additional edge is possible between the two other ends.
This gives $W(D)\le5w(29)$.

## One common pair of centers

It remains to consider $k=1,2$ when all $B_a$ coincide with
$`\{z,v\}`$. Write $s=d_z\ge t=d_v$. The bound $h(ua)\le17+\sum_{y\in B_a}(d_y-n_y)$
holds for each spoke regardless of $k$, with $n_y=|N(y)\cap S|$.
Thus $s+t\ge7+2k$, and both degrees lie between three and six
since each is adjacent to a vertex of degree three. Every edge of $D$ is
incident with one of these two nonadjacent centers.

Among the other endpoints of edges of $D$, count $p$ neighbors of $z$
not adjacent to $v$, $q$ neighbors of $v$ not adjacent to $z$, and
$r$ common neighbors. These sets only count vertices incident to an
edge of $D$. Then $p+r\le s-k$ and $q+r\le t-k$.

For an edge $zx\in D$ put $d=d_x$. Start with

```math
h(zx)\le f(s)+f(d)-k(6-s),
```

using the $k$ neighbors of $z$ in $S$. We have $3\le d\le9-s$.

* If $x$ is one of the $p$ private neighbors, each of the $q$ opposite
  private neighbors is adjacent to it, by conflict. Thus $d\ge q+1$.
  Subtract $q\max(0,t-d)$ for the degrees of those neighbors, which
  are at most $9-t$. Also subtract $q(p-1)$ for the required edges
  between them and the remaining private neighbors on the first side,
  all inside $X$ for $zx$.
* If $x$ is common, then $d+t\le9$. Subtract $9-d-t$ for its neighbor
  $v$ and $k+r-1$ for the edges inside $X$ from $v$ to $S$ and to the
  other common neighbors.

Maximize the weight of the resulting bound over $d$, allowing only
bounds at least 24. Use zero if there is no such value.
Interchange $s,t$ and $p,q$ for the opposite side. Charge each
private neighbor its side's maximum, rejecting a positive private
count with zero maximum. Charge each common neighbor both maxima,
even if only one edge is red.

The [short rational check](ore_six.py) loops over precisely these five
integer parameters. The maximum for $k=1$ is $129/130$ at
$(s,t,p,q,r)=(5,5,1,1,3)$. For $k=2$ it is $261/455$ at
$(6,6,2,0,2)$.

Combining the bounds, the largest upper sum is at $k=1$, where (2)
gives $W_A+W(D)\le667923/334880\lt 2$. The same script checks the addition
for all six values of $k$. This proves the lemma.
