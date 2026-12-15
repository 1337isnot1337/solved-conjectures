# Small color classes in the one-intersection problem

**Earlier partial bound, 12 December 2026.** The [subsequent counterexample](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/gyarfas-one-intersection/PROOF.md) settles [Blázsik and Lemons, Problem 3.3](https://arxiv.org/pdf/2406.12118v1#page=5) and [Gyárfás, Riasanovsky and Sherman-Bennett, Question 12](https://arxiv.org/pdf/1509.00551) by taking odd $k\ge3$ and even uniformity at least four. The bounds below restrict the order of such examples. They also apply to even $k\ge4$ with the same minimum-size hypothesis. The separate even-color conjecture is tracked in [issue #842](https://github.com/1337isnot1337/solved-conjectures/issues/842).

## Theorem

Suppose every edge of a finite hypergraph has size at least $r\ge3$, and its edges are partitioned into $k\ge3$ types. No two edges of the same type meet in exactly one vertex. Equivalently the graph joining pairs that meet in exactly one vertex admits a proper $k$-coloring. If the hypergraph has at most $kr$ vertices, its vertices admit a weak proper $k$-coloring, in which no edge is monochromatic.

We prove a structural statement for arbitrary orders. Saturate each type separately by adding sets of size at least $r$ until no more can be added without a one-point intersection within that type. Different types may overlap. Suppose the saturated hypergraph is not weakly $k$-colorable. In any proper coloring omitting one vertex,

- every color occurs at least $r-1$ times,
- if a color occurs $r-1$ times, then $r\ge k+1$ and every other color occurs at least $r+1$ times.

This gives the order bound. Otherwise take a counterexample of minimum order and saturate it. The saturated system is still uncolorable. Deleting one vertex gives a colorable system by minimality, since repeated edges may be assigned any one of their types. When no class is small there are at least $1+kr$ vertices. In the exceptional case there are at least $1+(r-1)+(k-1)(r+1)=kr+k-1$.

## Exchanges

Call a coloring omitting one vertex a state and the omitted vertex its hole. This part adapts the [hole exchange lemma](blazsik-lemons-one-intersection/hole.md) to saturation with a size threshold.

At the hole $x$ every color is blocked by an edge through $x$ whose remaining vertices have that color. Otherwise we can color $x$. This proves the first assertion about class sizes. Blockers for different colors meet just at $x$. Since there are $k$ colors and $k$ types, each color has all its blockers in exactly one type and these labels are distinct.

For any one color, its blocker tails (the blockers minus $x$) have a common point. Indeed, let $U$ be their union. If $|U|\lt r$, all tails equal $U$ since each has at least $r-1$ points. Otherwise $U$ is monochromatic, so by saturation some edge of the blocking type meets $U$ in just one point $y$. It must contain $x$ by comparison with a blocker using $y$. Comparing with every other blocker now shows that all of them contain $y$ as well.

We can therefore fill the hole with the chosen color and leave such a common point uncolored. Every edge that could become monochromatic contains the new hole. Throughout, when a color has exactly $r-1$ vertices, the set formed by these vertices and the hole is itself an edge of size $r$. All its points can serve as the hole with the other colors fixed. Call such an edge realized. Its type is unique by the distinct-label property.

## Adjacent realized edges have the same type

Let $A$ and $B$ be realized edges differing by one replacement, with $a$ in $A$ only and $b$ in $B$ only. They may come from different states. Assume their types $s,t$ are different. Choose distinct $x,y$ in their intersection, using $r\ge3$.

In a state realizing $A$ with hole $x$, every blocker of type $t$ must contain $b$. Indeed it has a color different from that on the rest of $A$, so without $b$ it would meet $B$ in just $x$. Exchange the hole with $b$. Now the set

```math
D=(A\cup B)\setminus\{x\}
```

is realized. Its type differs from $t$ because a previous type-$`t`$ blocker meets $D$ only at $b$. Starting instead at $B$ with hole $x$ and exchanging with $a$ proves that its type also differs from $s$.

Finally realize $A$ with hole $y$. Both $B$ and $D$ contain $y$ and have only $b$ outside $A$. Thus the blockers of their two different types both require $b$, forcing it to have two different colors. This contradiction proves the assertion.

## Minimizing the intersection

Suppose a color has size $r-1$. Start at this state and use all possible exchanges. The realized edge for this color stays the same or changes by one replacement. It always has the same type $t$ by the preceding argument.

Choose a reached edge $A$ and an arbitrary size-$`r`$ edge $F$ of type $t$ to minimize their **positive** intersection size $h$. Such a pair exists since we can use the starting edge twice, and $h\ge2$. Take $x$ in the intersection as the hole. For each other color, all possible exchange points must lie in $F$ outside $A$. Indeed exchanging with any point outside $F$ reduces the intersection to $h-1$, still positive.

Consequently $r-h\ge k-1$, so $r\ge k+1$. A second class of size $r-1$ would have all its points available for exchange, more than $r-h$. We need only rule out another color class $C$ of size exactly $r$.

There are at least two points of $C$ outside $F$. For each such point $z$ the set

```math
(A\setminus\{x\})\cup\{z\}
```

is independent. If it were an edge, its type could not be $t$ by the minimality of $h$. Take a second point $y$ of the intersection of $A$ and $F$ as the hole, keeping the other colors fixed. All blockers of the alleged edge's type must contain $z$, since otherwise they meet that edge only at $y$. Hence we could exchange $y$ with $z$, again reducing $h$.

Return to the hole $x$. Moving $z$ into the small class now leaves a state with $C$ minus $z$ as the new small class. Its realized edge consists of those $r-1$ vertices and $x$. Varying $z$ between two choices shows that **every vertex of** $W=A\cup C$ **can serve as a hole** while all colors outside $W$ stay fixed.

The induced hypergraph on $W$ cannot be two-colored, since this would finish a proper coloring. Yet every vertex of $W$ lies in edges of at most two types inside $W$. To see this, make that vertex the hole. Each of the $k-2$ fixed colors outside $W$ has a blocker there, and any internal edge through the hole intersects each of these blockers just in the hole. The next lemma gives a contradiction.

## Local two-type lemma

On $2r$ points, with $r\ge4$ and all edges of size at least $r$, suppose every point belongs to at most two types, each with no one-point intersections. Then a proper two-coloring exists.

Ignore empty types. At most two types globally is [Blázsik and Lemons, Theorem 1.4](https://arxiv.org/pdf/2406.12118v1#page=3), with the one-type case also immediate by greedy coloring. If one type uses every point, all others have pairwise disjoint supports and can be combined. Otherwise we can assume there are three or four types, with support sizes between $r$ and $2r-1$ and sum at most $4r$. Write $N=\binom{2r}{r}$.

Only edges of size exactly $r$ matter for balanced partitions. We claim there are fewer than $N/2$ of them, so some complementary pair of $r$-sets avoids every edge.

- Four supports have size $r$ each, giving at most four such edges.
- With three supports, if one has size $2r-1$, its size-$`r`$ edges through each point use at most half the possible tails. Two complementary tails on the remaining $2r-2$ points would give a one-point intersection. Summing degrees gives at most $\binom{2r-1}{r}/2=N/4$ such edges. The other supports contribute at most $r+2$ altogether.

With three supports of size at most $2r-2$, the sum of the three binomial coefficients is at most

```math
\binom{2r-2}{r}+\binom{r+2}{r}+1.
```

Indeed increasing the sum of support sizes to $4r$ can only increase the bound, and moving a unit from a smaller to a larger support while respecting the bounds cannot decrease it, by Pascal's identity. The extreme sizes are $2r-2,r+2,r$.

Here $\binom{2r-2}{r}\lt N/4$ and $\binom{r+2}{r}+1\lt N/4$. The latter holds at $r=4$ and persists since $N$ grows by a factor greater than three at every step while the left side grows by a factor less than two. This completes the proof.

The local lemma cannot simply be applied at every order. Take three disjoint triples of vertices and, for each pair of triples, include all four-subsets of their union as a type. Two edges in one type intersect in at least two points. Each vertex belongs to exactly two types. Every two-coloring avoiding monochromatic edges would place exactly three red vertices in each of the three six-point unions, counting each red vertex twice for an impossible total of nine. This system has a proper three-coloring by giving each triple a different color.

## Scope and checks

The source is [the June 2024 preprint](https://arxiv.org/abs/2406.12118) and its [journal version](https://doi.org/10.1016/j.disc.2025.114810). The earlier [equal-block proof](blazsik-lemons-one-intersection/README.md) and [four-part matching argument](blazsik-lemons-one-intersection/four-parts.md) have different hypotheses. A bounded 12 December search covered the source and citing literature, author publications, DataCite, Semantic Scholar, OpenAlex records, the project venue indices, formal library searches, issues, pull requests and both branches. Some checks were by index only. OpenAlex citation lists and some GitHub searches were rate-limited. I found no general resolution and make no priority claim for the order bound. This is a written research note with no independent review or Lean verification.
