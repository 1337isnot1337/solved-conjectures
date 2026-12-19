# The half-order bound with a perfect fractional matching

**Theorem.** Let $`G`$ be word-representable, of order $`n\ge4`$. Suppose the vertices can be partitioned into edges and odd cycles of $`G`$. Then

```math
 R(G)\le \lfloor n/2\rfloor .
```

This proves [Kitaev's bound](README.md#primary-statements) whenever $`G`$ has a perfect fractional matching. Indeed the partition gives weights one on the separate edges and one half on each odd cycle, summing to one at each vertex. Conversely such weights imply $`|N(U)|\ge |U|`$ for every vertex set $`U`$, by summing its incident weights over the vertices of $`U`$ and then over their neighbors. Here $`N(U)`$ is the union of the open neighborhoods. Hall's theorem between two copies of the vertex set gives a permutation along graph edges. Split even cycles of the permutation into pairs.

The [earlier tour estimate](blocks.md) can use one copy too many at odd orders. We will join three odd tours at a time. The main step is then to insert matched edges into an odd tour. A failed insertion forces binary sequences with highly constrained positions of the zeros. We use them to change the cost matrix and make an insertion possible. The argument allows steps of the tour that are nonedges of the graph.

## Costs and exchanges

Use a nonnegative integer matrix $`c`$ with diagonal zero satisfying the triangle inequality and

```math
 c(u,v)+c(v,u)=2-[uv\in E(G)]\quad(u\ne v).
```

The [usual costs](tour.md#the-vectors) from a semi-transitive orientation give one such matrix. A tour through all vertices gives a representing word with as many copies as its total cost, also for **any** such matrix. In fact visit the rows $`c(u,\cdot)`$ in order, adding $`c(u,v)`$ to the cumulative shift at each step to $`v`$, including the closing step. The triangle inequality gives coordinatewise increase. The [unit-increment argument](width.md#stronger-inequalities-on-counts) works because zero costs on distinct vertices form a strict partial order. Along an edge the difference of the two counts lies in an interval of length one, and on a nonedge the two rows attain differences two apart.

A tour below means a cyclic ordering of a subset, without repeats. For steps $`u\to U`$ and $`v\to V`$ on two disjoint tours, exchanging the heads joins the tours and changes the total cost by

```math
 \Delta=c(u,V)+c(v,U)-c(u,U)-c(v,V).
```

For lengths $`l,m`$, costs $`p,q`$ and $`e`$ graph edges between the tours, the mean over the $`lm`$ exchanges is

```math
 2-p/l-q/m-e/(lm).
```

This follows by summing the opposite costs. There is always an exchange costing at most one, since both tours have positive cost. When both cost half their lengths and $`e\gt0`$, some exchange costs at most zero.

## Combining odd tours

Call an odd tour of length $`2a+1\ge3`$ good when its cost is at most $`a`$. An odd graph cycle in the cheaper direction is good by the opposite-cost sums. Any three disjoint good tours can be joined into one good tour.

Indeed we can spend one beyond the sum of the three respective bounds. If any tour is strictly below its bound, use two exchanges. If any pair admits an exchange costing at most zero, use it first and spend at most one more. In the remaining case each exchange costs at least one. For lengths $`l,m`$ the proportion of pairs of steps costing more than one is at most

```math
 \frac1{2l}+\frac1{2m}\le\frac13
```

by the mean. We can select one step per tour so all three pairwise exchanges cost one. Otherwise a uniform independent choice would have at least one bad pair and expectation at most one, so every choice would have exactly one. Equality forces three lengths of three and exactly three bad pairs between each two tours. No step could then belong to bad pairs with both other tours. But three distinct bad pairs between two tours use at least four steps in total, requiring at least twelve distinct steps across the three pairs of tours when only nine are available.

Cut at the selected steps. Join the resulting three lists in the two cyclic orders, keeping their internal directions. As in the [two-order lemma](blocks.md#a-bound-for-joining-blocks), the two cost increases sum to the three exchange costs. The cheaper increase is at most one.

If the number of odd cycles is positive and even, first reduce it to two by this rule and then use one exchange. We have a tour of cost at most half its length. With just matched edges start with one edge. In either case add the remaining matched edges one at a time, taking an edge with a link to the current set whenever the graph is connected. The mean bound preserves the half-length inequality, since if the current cost is strictly lower we can afford an extra one. It suffices to work in connected graphs. Each component inherits a partition, a single edge or triangle needs just one copy, and we can pad and concatenate component words as in the [component reduction](blocks.md#reduction-to-connected-graphs).

It remains to handle an odd number of odd cycles. Reduce it to one good tour $`C`$ with a perfect matching on the remaining vertices.

## An odd tour with no cheap insertion

Among all permitted cost matrices and all such choices of a good tour with a matching left over, choose a longest tour. Write its vertices as $`u_i`$ with subscripts modulo $`2a+1`$. Suppose a matched edge remains. The tour must cost exactly $`a`$ or we could add one edge by an exchange. For each matched edge, taken as a tour of cost one, every exchange with $`C`$ costs at least one. The same is true for any tour of cost two formed on the ends of two matched edges. A cheaper tour on those four vertices is impossible because we could join it to $`C`$ for at most one more.

Write $`k_i=c(u_i,u_{i+1})`$ and define for exterior vertices $`v,w`$

```math
 \begin{aligned}
 b_i(v)&=k_i+c(u_{i+1},v)-c(u_i,v),
 \\ h_i(v,w)&=c(u_i,v)+c(v,w)-c(u_i,w).
 \end{aligned}
```

These are nonnegative integers by the triangle inequality. They satisfy

```math
 \sum_i b_i(v)=a,\qquad
 h_{i+1}(v,w)=h_i(v,w)+b_i(v)-b_i(w).
 \tag{1}
```

For every step $`v\to w`$ in a matched edge tour or a tour of cost two on two matched pairs, the exchange with $`u_i\to u_{i+1}`$ costs at least one. Substituting the opposite cost of $`c(v,u_{i+1})`$ gives precisely

```math
 b_i(v)+h_i(v,w)+[u_{i+1}v\in E(G)]\le1.
 \tag{2}
```

In particular the $`b_i(v)`$ are binary. For a matched edge $`vw`$ the opposite $`h_i`$ values sum to one. So $`b_i(v),b_i(w)`$ never both equal one. They are both zero at exactly one index by (1). At every other index, a one in $`b_i(v)`$ forces $`h_i(v,w)=0`$ and $`h_{i+1}(v,w)=1`$, and a one in $`b_i(w)`$ does the reverse. Thus the ones alternate between the endpoints, with a single unused position. At the unused position the $`h`$ values do not change.

Each individual sequence $`b(v)`$ has $`a`$ ones with no consecutive ones and exactly one consecutive pair of zeros, read cyclically. That pair determines the sequence completely. We will also use the implication for mates

```math
 b_i(v)=b_{i+1}(v)=0\quad\Longrightarrow\quad h_i(v,w)=1.
 \tag{3}
```

Indeed $`b_i(w)=1`$ already gives this. Otherwise $`i`$ is unused and $`b_{i+1}(w)=1`$, giving it at both indices.


## The edge meeting the tour

By connectedness choose a matched edge $`xy`$ with $`x`$ adjacent to $`u_{r+1}`$. By (2), $`r`$ is its unused position and $`h_r(x,y)=0`$. This also shows each matched pair has at most one edge to the tour. By alternation,

```math
 b_r(x)=b_r(y)=b_{r+1}(y)=0,\qquad
 b_{r+1}(x)=b_{r-1}(y)=1.
 \tag{4}
```

We claim that **every neighbor $`z`$ of $`y`$ satisfies**

```math
 h_r(y,z)=1,\qquad zu_r\notin E(G).
 \tag{5}
```

This holds already for $`x`$. Every other such $`z`$ is exterior and has a mate $`t`$. Consider the two exchanges between the pairs which use the graph edge $`yz`$, one in each direction. Their increases sum to $`(1+2-[xt\in E(G)])-2\le1`$. One of them costs at most zero and hence exactly zero by maximality. Thus we have a tour of cost two with one of the following two pairs of new steps, to which (2) applies.

* If the steps are $`z\to y`$ and $`x\to t`$, suppose $`h_r(y,z)=0`$. Then $`h_r(z,y)=1`$, forcing $`b_r(z)=0`$. By (1) and (4), $`h_{r+1}(z,y)=1`$, so $`b_{r+1}(z)=0`$ too. Therefore $`b(z)=b(y)`$ by the unique double zero. This makes $`h_i(z,y)`$ identically one by (1), contradicting (2) at any one of $`b(z)`$.
* If the steps are $`y\to z`$ and $`t\to x`$, the zero-cost exchange gives
  $`h_r(y,z)+h_r(t,x)=1+h_r(t,z)`$
  since $`h_r(y,x)=1`$. If $`h_r(y,z)=0`$, then $`h_r(t,x)=1`$ and $`h_r(t,z)=0`$. As in the first case, now using $`b_r(x)=0`$, we have $`b_r(t)=b_{r+1}(t)=0`$. This contradicts (3) for mates $`t,z`$.

This proves the first part of (5). Suppose next that $`z`$ is adjacent to $`u_r`$. Applying (4) with $`(x,y,r)`$ replaced by $`(z,t,r-1)`$ gives

```math
 b_{r-1}(z)=b_r(t)=0,\qquad b_r(z)=b_{r+1}(t)=1 .
```

In the first case, (2) gives $`h_{r-1}(z,y)=0`$ by the edge to $`u_r`$. Now (1) and $`b_{r-1}(y)=1`$ give a negative $`h_r(z,y)`$. In the second case $`h_r(t,z)=1`$ since $`b_r(z)=1`$. The exchange identity and the first part of (5) give $`h_r(t,x)=1`$, hence $`h_{r+1}(t,x)=1`$ by (1). This contradicts (2) since $`b_{r+1}(t)=1`$. This proves (5).

## Changing the costs

Put $`p=u_r`$. First change the origin of the counts by using

```math
 d(v,w)=c(p,v)+c(v,w)-c(p,w).
```

The triangle inequality gives nonnegativity, and opposite sums, triangle inequalities and tour costs are preserved. All costs out of $`p`$ are zero. By (5) the neighbors of $`y`$ have cost zero into $`y`$ and cost two into $`p`$.

Remove $`y`$ temporarily. On the remaining vertices add one to each off-diagonal cost out of $`p`$ and subtract one from each cost into $`p`$, obtaining $`d'`$. This is another change of origin, with nonnegative costs. In particular $`d'(z,p)=1`$ for every neighbor $`z`$ of $`y`$.

Let $`W=N(y)`$. In the order given by zero costs of $`d'`$, write $`U`$ for the upward closure of $`W`$, including $`W`$. Two facts hold.

1. Between any two members of $`W`$ the cost is at most one, by the path through $`y`$ in $`d`$.
2. Every point between two members of $`W`$ belongs to $`W`$. Such a point $`v`$ cannot be $`p`$ since $`p\notin U`$. If $`w\preceq v\preceq z`$ with $`w,z\in W`$, then in $`d`$ we have $`d(v,y)\le d(z,y)=0`$ and $`d(y,v)\le d(y,w)=1`$. The opposite sum gives the edge.

Keep $`d'`$ and extend it at $`y`$ by assigning $`(D(y,v),D(v,y))`$ as follows, with diagonal zero.

```math
 \begin{cases}
 (0,1)& v\in W,
 \\ (0,2)& v\in U\setminus W,
 \\ (1,1)& v\notin U .
 \end{cases}
```

This is a permitted matrix. For a triangle with $`y`$ as endpoint, each of the two columns of values varies by at most one, so it suffices to check monotonicity along zero steps. The first entry is nonincreasing by upward closure. The second is nondecreasing by the second fact above. For a triangle through $`y`$, only $`D(v,y)=1`$ and $`D(y,w)=0`$ need consideration. If $`v\in W`$, the first fact and $`w\in U`$ give $`d'(v,w)\le1`$. If $`v\notin U`$, a cost two from $`v`$ to $`w`$ would put $`w\preceq v`$, impossible.

The tour cost on $`C`$ is unchanged. Exchange the steps $`p\to u_{r+1}`$ and $`x\to y`$. Both cost one, while $`D(p,y)=1`$ and $`D(x,u_{r+1})\le1`$ by the attachment edge. Thus the exchange costs at most zero and the longer odd tour is good. This contradicts maximality and proves the theorem.

## Checks and scope

This is a written partial answer to [issue 1451](https://github.com/1337isnot1337/solved-conjectures/issues/1451). The [original audit](AUDIT.md) and [sources](README.md#primary-statements) apply. On 12 December 2026 I also searched for the representation number with perfect fractional matchings, perfect 2-matchings, odd cycles, the half-order bound and Kitaev's question. I found the [bipartite result](https://arxiv.org/abs/2609.35842) and [other representation-number bounds](https://www.sciencedirect.com/science/article/pii/S0097316526000580), with no previous resolution of this case in the searches. The [subsequent argument](sharp.md) proves the bound at every order from four on. No independent review or Lean verification.

Run [the checker](check_fractional.py) under Python 3.12 with assertions enabled. It constructs the tours, checks the changed matrices, interpolates unit moves and verifies every multiplicity and two-letter projection. The first inputs use all forward arc subsets on four and five vertices and the first 400 [fixed samples](check_schedule.py) per order from six through eleven, filtering for connectedness, semi-transitivity and the partition. These gave 540 words, including 15 cost changes and one insertion of two matched pairs together. Another 36 examples use an odd cycle through a middle vertex alternating between higher and lower neighbors, with a complete bipartite graph attached on one side at the middle vertex. All 36 triggered a change, including 30 with a second neighbor of $`y`$. Nine chains of triangles exercised 25 triple joins. These are author checks on homelab. The proof of the theorem is the argument above.
