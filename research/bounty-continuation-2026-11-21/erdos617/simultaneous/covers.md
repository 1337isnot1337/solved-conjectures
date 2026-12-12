# How many rows can be nearly full?

Cinna Davis and OpenAI GPT-6.3 Astra, 12 December 2026. [Issue 45](https://github.com/1337isnot1337/solved-conjectures/issues/45) · [pivot reduction](README.md) · [original question, Conjecture 1 on page 80](https://users.renyi.hu/~gyarfas/Cikkek/92_splitandbalanced.pdf#page=2).

## Theorem

Let $r\ge13$. At the stopping configuration of [repeated row removal](README.md#the-stopping-configuration), arrange the positive deficits in decreasing order $d_1\ge\cdots\ge d_s$. Then

* $d_2\ge2$ for every such $r$.
* More generally, let $v\ge1$ be an integer, $w=r-1$ and $g=\max(r,r+v^2-2v)$. Then
```math
 r>v^2+3v+3+\lfloor\sqrt{g}\rfloor\binom{v+2}{2}
 \quad\Longrightarrow\quad d_2>v.
 \tag{1}
```
* There are also bounds on subsequent deficits. For $k\ge1$ and $h=k+1$, suppose $r>4h+2$ and $r\ge10k(k-1)$. Then $s>k$. If
```math
 \frac{w}{h+1}-\frac{h^2}2>\sqrt{\binom h2 w}
 \tag{2}
```
then $d_{k+1}\ge2$. In particular the number of deficits at least two grows at least on the scale $r^{1/4}$ as $r$ increases.

These bounds hold for **each** second color, with no upper bound on its original double count. Thus, for $L=\lceil r/9\rceil$, one may replace $L$ in the simultaneous bounds (1) and (2) of the [preceding note](README.md#statement) by $L+1$, and by $L+v$ whenever (1) here holds. Indeed $t'=1+\sum_i d_i\ge s+d_1+d_2-1$. We use the same large-deficit input for $d_1$ as there.

The mechanism is to delete a short list of points together with each nearly full row. An obstruction to such a list gives a small family requiring a large vertex cover. Every point of the row almost supplies that cover by its own neighborhood.

## Extension rules

Work in the second graph $H$ on the remaining $sr+1$ vertices. Recall that the active pivots are independent and the active support of a point is the set of active pivots in its closed neighborhood. This has order one or two. The singleton rows $C_i$ are cliques of order $r-d_i$. For any set $U$ the number of missing pairs in $H$ is at least $w(|U|-r)$.

If $s\le 2h$ and $r>4h+2$, there is no independent set of size $s+1$. Indeed $q=r-s>s+2$ in the [ordered extension bound](README.md#why-an-iteration-cannot-end-with-just-one-pivot). For $s>2h$ we need only that an independent set of size $s+1$ containing an active pivot is impossible. In particular for $h=2$ every independent set supported on at most four indices has size at most the number of its indices. Add all untouched pivots to see this, using the stronger conclusion when no untouched index remains.

For general $k$ under the numerical hypotheses, if $s\le k$ then the [quadratic gap, local conclusion](../surplus.md) applied with parameter $s$ gives a contradiction. Here $s\ge2$ and $r\ge10s(s-1)$. Thus $s>k$.

For a row $C$ of order $r-d$, let $p(x)$ count the neighbors of an outside point in $C$. If $A$ is a set of $m$ outside points and $W(A)$ counts its missing pairs, the bound on missing pairs of $C\cup A$ gives
```math
 \sum_{x\in A}p(x)\le wd-(d-1)m+W(A).
 \tag{3}
```
Between two rows of deficits $d,e$ there are at most $r-d-e+de$ edges. For $d,e\le v$ this is at most $g$.

## Reducing to one remaining index

Keep just index 1. Suppose all the other rows, called small-deficit rows, have deficits at most $v$. Remove these rows first. The set $Y$ left over has size $r+1+\sum_{i>1}d_i$. We seek to delete at most $d_i$ further points of $Y$ for each removed row $i$, so that the survivors form a clique. This would give a clique of size at least $r+1$.

For an independent set $T$ in $Y$ let $U_i(T)$ be the subset of $C_i$ outside the neighborhoods of $T$. At each removed index $i$ make a family of singletons and pairs as follows.

1. For a point $x$ of $Y$ with neither support at index 1, its two indices $i,j$ are removed. The sets $`U_i(\{x\}),U_j(\{x\})`$ are completely joined. Otherwise $x$ and a nonadjacent pair on these two indices violate the extension rule. Put the singleton $`\{x\}`$ at a smaller of the two sets, meaning at its row index.
2. For a nonadjacent pair $`T=\{x,y\}`$ in $Y$ with both supports containing 1, at least one further index occurs. If just one other index $i$ occurs then $U_i(T)$ must be empty. Assign $T$ to $i$. If two others $i,j$ occur, $U_i(T),U_j(T)$ are completely joined by the extension rule on three indices. Assign $T$ to an index of smaller list size. Always use an empty list when available.

In each assignment to $i$, $|U_i(T)|\le\ell=\lfloor\sqrt g\rfloor$. Indeed in the two-list case their size product is at most the number of edges between the two rows. A set meeting every assigned singleton or pair is called a cover of that family. Covers of size at most $d_i$ give exactly the desired deletions.

## A cover from the row

Suppose a family assigned to a row of deficit $d$ has no cover of size $d$. Choose an inclusion-minimal subfamily with this property. It has covering number $d+1$. Write $b$ for its number of members and $m$ for the order of its union $A$. We use the classical bounds
```math
 b\le\binom{d+2}{2},\qquad m\le2(d+1).
 \tag{4}
```
For context see [Füredi on set pairs and critical graphs, slides 34–35](https://8pcc.wmi.amu.edu.pl/Content/Presentations/Zoltan_Furedi_presentation.pdf#page=34). Here are short proofs including the singleton convention.

For each member $E$ there is a disjoint $d$-set meeting all other members. In a random permutation of the union the probability of putting all of $E$ before its associated set is at least $1/\binom{d+2}{2}$. These events are disjoint by the two cross intersections, proving the first bound by the Bollobás set-pairs argument.

In the minimal family each singleton is disjoint from all other members. Delete the singletons and their points. The remaining graph has no isolated vertices and deleting any edge lowers its covering number. In this graph every independent set $X$ satisfies $|N(X)|\ge |X|$. Otherwise take an inclusion-minimal violating set. For every nonempty $B\subseteq N(X)$ the proper subset $X\setminus N(B)$ has at most $|N(X)|-|B|$ members by minimality. Thus $|X\cap N(B)|>|B|$. No maximum independent set can meet $N(X)$, since its intersection $B$ with $N(X)$ could be replaced by $X\cap N(B)$. But deleting an edge into $X$ gives a larger independent set containing both endpoints. Removing the endpoint in $X$ gives a maximum independent set meeting $N(X)$, a contradiction. A maximum independent set therefore has at most half the vertices. Taking complements proves the Erdős–Gallai bound for the graph. Restoring singletons gives the second assertion of (4).

For $z\in C_i$, start with its neighbors in $A$ and add one point of every missed family member. The result is a cover, hence has at least $d+1$ points. Each family member is missed by at most $\ell$ points $z$. Summing and using (3) gives
```math
 (r-d)(d+1)-b\ell
 \le\sum_{x\in A}p(x)
 \le wd-(d-1)m+\binom m2 .
```
As $d+1\le m\le2d+2$, the last two terms on the right involving $m$ total at most $3d+3$. Thus $r\le d^2+3d+3+b\ell$, contradicting (1). This proves the second assertion of the theorem.

## Rows of deficit one, including the boundary order

Now suppose every removed row has size $w=r-1$. We prove the first assertion for the entire range $w\ge12$.

An assigned singleton has $p(x)\ge w-\lfloor\sqrt w\rfloor$. For every assigned pair $T$ we can take the stronger bound $|U_i(T)|\le3$. In the two-list case let the smaller and larger sizes be $u,z$. Apply (3) at the smaller-list row with $A$ consisting of the two prescribed points and the larger list. There are at most $1+2z$ missing pairs in $A$, since the larger list is a clique. Therefore
```math
 w-u+uz\le w+1+2z .
```
The case $z\ge u\ge4$ is impossible. In particular the two contact counts of an assigned pair total at least $w-3$.

If one point cannot cover a family, it contains two disjoint members or the three pairs of a triangle. Two disjoint members involving a singleton are impossible by (3), since the required total contacts would exceed $w+\binom{m}{2}$ for $m=2$ or $3$.

For two disjoint pairs (3) gives $2(w-3)\le w+6$. Hence $w=12$ and equality is forced. All four points of their union $A$ are independent. For a triangle of pairs, at least two of its three vertices have support $`\{1,i\}`$, as every pair has to use index $i$. The pair of those vertices has empty list at $i$, so summing the three bounds gives $2\sum_{x\in A}p(x)\ge3w-6$. Again (3) forces $w=12$ and equality. Here $A$ already is independent.

In either equality case $A$ has exactly two points with support $`\{1,i\}`$. At least two were needed to meet the assigned pairs. Three would violate the extension rule on those two indices. The two points together see all of $C_i$, so among the remaining points of $A$ one, say $y$, has $p(y)\le3$. In detail, the total contact count is $18$ for four points or $15$ for three points.

Take an assigned pair containing $y$. Its list at $i$ has size three, by equality in the contact bounds. Thus there is a further index $j$ and a point $z$ on its other list, since an empty list would have been preferred. This point sees all three points on the first list. It must see at least one point of $A$, since $`A\cup\{z\}`$ uses at most $|A|$ indices. Indeed the two points with support $`\{1,i\}`$ use two indices and each other member of $A$ contributes at most one more, including $j$. The extension rule applies since $|A|\le4$.

Equality in (3) for $A$ means equality in the missing-pair bound on $C_i\cup A$. Adding one point to such a tight set of size $w+m$ permits at most $m$ new edges. For $m=3$ the four required neighbors of $z$ are already impossible. For $m=4$ the larger set is tight again. Every vertex in a tight set has at most $w$ nonneighbors there, by deleting it. But $y$ misses at least nine points of $C_i$, the other three members of $A$ and $z$. This contradicts $w=12$. Hence all covers exist, proving $d_2\ge2$.

## Removing many rows of size one below full

Finally suppose $s>k$ and $d_{k+1}=1$. Remove all rows except those on the first $k$ indices. In each removed row mark an exterior point of maximum contact with that row, using the original remainder as the universe. Delete each marked point still present. At least $kr+1$ points remain in a set $Y$.

For any $p\le h$ distinct points of $Y$, the sum of their contacts at any removed row is at most
```math
 \frac{p}{p+1}\left(w+\binom{p+1}2\right)
```
by adjoining its marked point in (3). Thus the list avoiding all $p$ points has order at least $w/(p+1)-p^2/2$. In particular every point of $Y$ has at least one retained index. Otherwise choose one point in each of its two removed rows avoiding it. Their lists have size product greater than $w$, so they can be chosen nonadjacent, a contradiction on two indices.

If $T\subseteq Y$ is an independent set of order $h$, it uses at most $h$ removed indices. Choose one point uniformly and independently from each corresponding list avoiding $T$. The expected number of edges among those choices is at most
```math
 \binom h2 w\left(\frac{w}{h+1}-\frac{h^2}2\right)^{-2}<1
```
by (2). Choose a realization with no edge and add the untouched removed pivots. This gives $s+1$ independent points. Either $s\le2h$, when the whole remainder forbids this, or an untouched pivot is present since at most $k+h$ indices were used. Both are impossible. Hence $\alpha(H[Y])\le k$. Apply the [local conclusion](../surplus.md) on any $kr+1$ of its points for $k\ge2$, or the clique bound for $k=1$. This contradiction proves the last assertion. For example, taking $k=\lfloor r^{1/4}/2\rfloor$ satisfies its hypotheses for all sufficiently large $r$ by division by $r^{3/4}$ in (2).

These are structural restrictions on a hypothetical counterexample. The argument leaves open configurations with several large deficits. No independent review or Lean verification is claimed.
