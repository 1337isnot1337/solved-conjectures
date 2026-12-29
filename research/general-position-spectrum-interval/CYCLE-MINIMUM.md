# Exact minimum for cycles with independent copies

Consider the [same family](CYCLE-CLONES.md). Start with a cycle on $`m\ge5`$ positions, enlarge a nonempty set of pairwise nonadjacent positions to independent sets of arbitrary sizes, and retain the two original neighbours of each copy. Assume at least one position actually has more than one vertex. Write $`M\ge L\ge K`$ for the three largest sizes, counting singleton positions. The distance between two positions below is their distance on the original undirected cycle.

**Theorem.** Put

```math
U=\min\left(M,\left\lceil\frac{M+L+1}{2}\right\rceil\right).
```

The minimum general position number over all orientations is $`U`$, with the following exception. It is $`U-1=(M+L)/2`$ when **all three** conditions hold.

1. $`M\gt L`$ and both are even.
2. $`K\le L/2`$.
3. The two largest positions have distance at least three, or $`m=5`$.

For one enlarged position the minimum is $`\lceil M/2\rceil+1`$. In general the minimum is two exactly when $`M=2`$. Together with the [interval result](CYCLE-CLONES.md), this determines the entire spectrum.

For example, take two positions of sizes four and two on a six-cycle, with the other positions singletons. At distance two the spectrum is $`[4,10]`$. At distance three it is $`[3,10]`$. With the same sizes at distance two on a five-cycle it is $`[3,8]`$. All intervals here are integer intervals.

The pure cycle has minimum two by [Chandran et al., Theorem 4.25](https://arxiv.org/pdf/2604.15909v1#page=23). For $`m=4`$ the graph is $`K_{r,2}`$ with $`r=n-2`$ and minimum $`\max(2,\lceil r/2\rceil)`$. For $`r\ge4`$ this is [their Theorem 4.28](https://arxiv.org/pdf/2604.15909v1#page=24). For $`r=2,3`$ the [cyclic orientation](CYCLE-CLONES.md) already gives two. The criterion on the largest size above thus requires $`m\ge5`$. A position of size three opposite a singleton on a square gives $`K_{4,2}`$, which still attains two.

For completeness, the lower bound for the square follows by fixing one vertex $`u`$ on the side of size two. Among the $`r`$ vertices at least $`\lceil r/2\rceil`$ have the same direction at $`u`$. Reverse all arcs if necessary so they receive from $`u`$. No directed path can contain three of them, since the first two would have the same immediate successor, the other neighbour. To attain the bound, distribute the $`r`$ vertices as evenly as possible between opposite positions of a directed square, as in the [four-cycle construction](BIPARTITE.md).

## Paths and positions

Write $`g(D)`$ for the largest size of a set in general position in an orientation $`D`$. This means that no shortest directed path contains three members of the set. A triple on such a path is called collinear. Distances below are directed unless otherwise specified.

In an enlarged position every vertex is a source, a sink, or a **transit vertex**, with one incoming and one outgoing arc. Fix a clockwise direction on the cycle. Label a transit vertex $`+`$ or $`-`$ according as it goes clockwise or counterclockwise. Call a position **split** if both signs occur.

The singleton positions divide the cycle into links between successive singletons. Each link is a single edge or a two-edge passage through an enlarged position. A passage can be used in both directions exactly when that position is split. A directed path cannot repeat a singleton, so between its first and last singleton it proceeds in one cyclic direction. In particular, between transit vertices at distinct split positions the clockwise route, when available, costs the clockwise spacing plus two per endpoint of sign $`-`$. At such a starting endpoint one must first go back one step and then traverse the starting position through a different copy. The same adjustment is made at the other end. The counterclockwise rule reverses the signs. These lengths describe walks. A candidate repeating a singleton cannot be shortest. The same counting rule applies when a route has a third marked transit position internally, where its sign must agree with the direction. To see necessity, list the singletons visited by a shortest path. There are at least three singletons.

## Lower bounds from two positions

At a position select all sources and sinks and all transit vertices of a single sign. A shortest path starting or ending at a selected vertex cannot have another selected vertex of that same position internally. Indeed a source or sink cannot be internal. For two equal-sign transit copies the common successor or predecessor gives a shortcut. A source already points to both neighbours, and both point to a sink.

If the position is split, a shortest path between equal-sign copies has length four through an opposite-sign copy and the two singleton neighbours. The two singleton neighbours are nonadjacent and all their common neighbours lie in this enlarged position, since $`m\ge5`$. A shortest path between different selected types at this position has length at most two whenever it exists. In particular no vertex from another enlarged position is internal on these paths.

Consequently at two split positions of sizes $`M,L`$ we can take all the indicated vertices simultaneously, choosing the larger sign class in each. This gives

```math
g(D)\ge \lceil M/2\rceil+\lceil L/2\rceil.
```

If the largest position is not split, its whole set gives $`g(D)\ge M`$. Suppose instead it is split with $`a`$ sources and sinks in total and transit sizes $`p,q`$. Either sign class, together with its sources and sinks, can be supplemented by any one vertex outside this position and its neighbours. In particular $`g(D)\ge a+\max(p,q)+1`$.

Suppose a second enlarged position of size $`r`$ is not split. Its full set can be combined with all $`a`$ extremes and at least one of the two transit classes at the largest position. To see this, a shortest path between selected vertices in the second position can only meet the largest position when joining two equal-sign transit vertices. Such a route must make the full lap, since the opposite sign is unavailable at the second position. Its direction is determined by the common sign. At the largest position select the opposite sign. This proves

```math
g(D)\ge a+\min(p,q)+r.
```

The same bound with $`r=1`$ follows from the previous paragraph. Using $`r=L`$ and adding the two bounds gives $`2g(D)\ge M+L+1`$.

These inequalities give $`g(D)\ge U`$ except possibly when $`M\gt L`$ are both even. In this case they give $`g(D)\ge T=(M+L)/2=U-1`$. Attaining $`T`$ requires both largest positions to be split, each with exactly half its vertices of each sign and no sources or sinks. Indeed at even size $`h`$ retaining the extremes and the larger class already gives at least $`h/2`$ and equality requires this balance.

## Upper bounds by splitting one or two positions

The cyclic orientation has score $`M`$. We give a second construction. Start with one representative at each position, directed cyclically. At one position add a single reverse transit vertex. Alternatively do this at two positions of distance at least three, or at two nonadjacent positions of a five-cycle. This small orientation has score two.

To verify that claim, let $`a_i,b_i`$ be the preceding and following cycle neighbours of a position $`i`$ with a reverse copy $`w_i`$. The path starting with $`w_i\to a_i`$ and continuing around the cycle until just before revisiting $`a_i`$ contains all original vertices. With one reverse vertex it is shortest. With two at distance at least three it is still shortest. Indeed to use the other reverse vertex $`w_j`$ one must traverse $`b_j\to w_j\to a_j`$. Unless the path starts that passage at $`b_j`$ or at its sole predecessor, the original representative of $`j`$, it has already visited $`a_j`$. The start $`a_i`$ is outside those three positions. Thus this construction works separately for each reverse vertex. A shortest path from $`w_i`$ to $`w_j`$ follows the cycle from $`a_i`$ to $`b_j`$, since neither reverse vertex can occur internally. Together the two directions of this pair cover every original vertex. For the five-cycle, number the split positions 0 and 2. The path from $`w_0`$ through positions $`4,0,1,2,3`$ to $`w_2`$ is already a spanning geodesic. This proves the claim.

Replace any of these vertices by copies having the same arcs. A triple projecting to three distinct original vertices of this small orientation remains collinear. Between distinct types paths project to walks, and shortest paths lift with freely chosen copies. Thus a set in general position uses at most two types. If the two types are the opposite signs of one split position, at most two vertices in total can be used, by the four-edge path through the opposite sign.

For $`M\gt L`$ split just the largest position into $`p`$ forward and $`q`$ reverse copies, where

```math
q=\lfloor(M+1-L)/2\rfloor,\qquad p=M-q.
```

Direct every other position forward. Between two copies in any other enlarged position a shortest path makes the full lap. This path may include any one chosen forward vertex of any other position. Hence a general position set using only forward types has size at most $`p+1`$. Indeed $`p\ge L`$, and if it uses two forward types, at most one vertex comes from each ordinary position. A set containing reverse copies has size at most $`\max(2,q+L)`$, by the two-type rule. In particular the score is at most $`\max(p+1,q+L)=U`$.

In the exceptional case of the theorem split both largest positions exactly in half and orient all remaining positions forward. The two-type rule applies by condition 3. Since each type outside the largest position has size at most $`L/2`$, two types at different positions give at most $`M/2+L/2=T`$. The same-position case is already bounded by two. This proves attainability.

## Why the two balanced positions must be separated

It remains to prove necessity of conditions 2 and 3 when $`T`$ is attained. Write $`I,J`$ for the two balanced split positions just obtained. For **each choice of signs** at $`I,J`$, the two full sign classes form a general position set of size $`T`$. For every vertex $`z`$ outside these positions and their neighbours, adding $`z`$ must therefore give a collinear triple. By the four-edge observation this triple uses one vertex from each class and $`z`$. All copies within a sign class are interchangeable.

We prove that, for $`m\ge6`$, **neither arc of the cycle between $`I,J`$ is traversable in both directions**. Here traversing an arc uses a transit of the appropriate sign at each internal enlarged position. The signs of the endpoints are free. Equivalently each internal link can be traversed both ways, with the two half-links incident with $`I,J`$ allowed automatically. In particular an arc of length two through one common singleton is always traversable both ways.

Suppose otherwise. Write $`s`$ for the length of a bidirectionally traversable arc from $`I`$ to $`J`$ and $`b=m-s`$ for the complementary length. If both arcs qualify take the shorter one. Take $`I`$ to $`J`$ along the chosen arc as clockwise. Its internal positions alternate singleton neighbours and split positions, so $`s`$ is even. If $`b=2`$ then that shorter arc would have qualified, so $`b\ge3`$.

### An exterior route must exist

Let $`A`$ be the singleton just before $`I`$ and $`C`$ the singleton just after $`J`$. They are joined on the complementary side by a segment of length $`b-2`$. Call this the exterior segment. Some directed route traverses this segment from end to end. This is automatic for length one. Otherwise suppose neither direction is possible.

Choose an inward pair $`x^+,y^-`$ at $`I,J`$. Between these vertices either direction takes $`s+2`$ steps by the bidirectional arc, since the exterior segment cannot be traversed. Neither shortest path can continue at its end, because the next singleton has already occurred immediately before entering the final position on the way to its outer neighbour. No interior vertex $`z`$ of the exterior segment lies on these paths. Collinearity with $`z`$ therefore requires a shortest path starting at $`z`$ and passing through the pair. The reversed argument with the outward pair requires a shortest path ending at $`z`$ and passing through that pair. Thus every such $`z`$ can reach the ends of the segment and is reachable from them, allowing the rest of the graph.

In particular no interior copy is a source or sink, so each link in the segment can be traversed in at least one direction. If two successive one-way links, ignoring intervening two-way links, have opposite directions, the chain between them cannot be entered or cannot be left. It contains an interior singleton, a contradiction. All one-way links therefore agree, proving the assertion.

### A long bidirectional arc

If $`s\ge b`$, choose the labelling so that the exterior route goes from $`C`$ to $`A`$. Choose a split position $`Z`$ strictly inside the bidirectional arc, as close as possible to its midpoint. This is possible since $`s\ge4`$. Write $`a,c`$ for the lengths from $`I`$ to $`Z`$ and from $`Z`$ to $`J`$. Then $`|a-c|\le2\lt b`$.

Consider signs $`+,-,+`$ at $`I,Z,J`$ respectively. A geodesic having $`Z`$ in the middle would cost $`s+4`$ by the route rule, but the other route from $`J`$ to $`I`$ costs $`b`$. One with $`I`$ in the middle costs $`b+a+2`$, while the competing route costs $`c+2`$. One with $`J`$ in the middle costs $`c+b+2`$, while the competing route costs $`a+2`$. All three are impossible. This contradicts the required collinearity of the two positive classes with the negative vertex at $`Z`$.

### A short bidirectional arc

Now $`s\lt b`$ and $`b\ge4`$. Arrange again that the exterior route goes from $`C`$ to $`A`$. Let $`z`$ be a midpoint vertex of this directed route, with lengths $`p`$ from $`C`$ to $`z`$ and $`q`$ from $`z`$ to $`A`$, where $`|p-q|\le1`$. These are also the corresponding undirected distances, so $`d(C,z)=p`$ and $`d(z,A)=q`$.

For the inward pair $`x^+,y^-`$ the two directed distances are $`s+2`$. The alternative route, if available, costs $`b+2\gt s+2`$. As above, neither shortest path can continue at its end. Thus $`z`$ must come first in a geodesic with this pair. Their unique incoming neighbours are $`A,C`$ respectively, so

```math
|d(z,A)-d(z,C)|=s+2.
```

Reversing all directions and using the outward pair gives $`|d(A,z)-d(C,z)|=s+2`$. Since $`d(z,C)\ge p`$, $`d(A,z)\ge q`$ and $`|p-q|\le1`$, we obtain

```math
d(z,C)=q+s+2,\qquad d(A,z)=p+s+2.
```

Finally take the two negative vertices $`x^-,y^-`$ at $`I,J`$. We have

```math
\begin{array}{ll}
d(z,x^-)=q+3,&d(z,y^-)=q+s+3,
\\ d(x^-,z)=p+s+3,&d(y^-,z)=p+3.
\end{array}
```

Indeed $`y^-`$ is entered from $`C`$ and $`x^-`$ exits to $`A`$. To reach $`x^-`$ from $`z`$, go to $`A`$ and through a positive copy at $`I`$, then into $`x^-`$. Entering from the far side through $`C`$ cannot improve this. The other three-step extension is the reverse argument.

If $`z`$ came first or last, the differences in the display would require $`d(x^-,y^-)=s`$. But the two routes cost $`s+4`$ and, when available, $`b\gt s`$. If $`z`$ were internal from $`y^-`$ to $`x^-`$, the length would be $`p+q+6=b+4\gt s`$, while the direct negative route costs $`s`$. In the other direction a route through $`z`$ costs $`p+q+2s+6\gt s+4`$. This contradicts collinearity and proves the assertion.

## Excluding a third split

For $`m\ge6`$ the assertion already gives condition 3. Suppose there is another split position $`Z`$. Between consecutive members of $`I,J,Z`$ consider the three cyclic gaps. A vertex of sign $`+`$ at a marked position can be the middle of a collinear triple on these positions only if both incident gaps can be traversed clockwise. A vertex of sign $`-`$ needs both gaps counterclockwise.

If at every marked position some sign fails this necessary condition, choosing those signs gives a triple with no possible middle. Otherwise two incident gaps can both be traversed in both directions. They give a bidirectionally traversable arc between $`I,J`$, either directly or through $`Z`$, contradicting the assertion. For $`m=5`$ there cannot be three enlarged positions at all.

Thus if $`K\gt 1`$, its position is not split. Combining it with either suitable half of the largest position as in the lower bound gives $`M/2+K\le T`$, or $`K\le L/2`$. The same inequality is automatic for $`K=1`$. This proves condition 2 and completes the proof.

## Lean verification

In [GPCycleMinimum.lean](GPCycleMinimum.lean), `Cycle.exists_top` chooses the three positions in decreasing order of size, allowing ties. For $`m\ge5`$, `Cycle.exact_spectrum` gives the full interval and `Cycle.formula` evaluates the lower endpoint above when a position is enlarged. The statements `Cycle.score_two_iff` and `Cycle.one_enlarged` give the two corollaries. The [replay instructions](INTERVAL.md#lean-verification) cover these proofs. The four-cycle lower endpoint for $`r\ge4`$ is cited separately.
