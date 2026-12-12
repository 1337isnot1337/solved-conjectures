# A minimum assignment and a free round

Use the costs $`c`$ of the [first construction](tour.md), with $`c(x,x)=0`$. For the assignment problem only, change the diagonal to one, writing $`b`$ for that matrix. Set

```math
 q=\min_{\pi\in{\mathfrak S}_V}\sum_{x\in V} b(x,\pi(x)).
```

**Theorem.** Every word-representable graph of order $`n\ge3`$ satisfies, for the costs from any one semi-transitive orientation,

```math
 R(G)\le\min\{2q-1,\ \max\{2,n-q+1\}\}
 \le\left\lfloor\frac{2n+1}{3}\right\rfloor .
```

The bound by $`n-q+1`$ when $`q\lt n`$ improves the corresponding [width estimate](width.md) in two ways. The assignment can give a larger set of letters to handle together, and we can always save the last copy when the joining costs are maximal.

## Joining the cycles

Each cycle costs at least one. Off the diagonal a zero forces a strict increase in the reachability order. Consider two cycles of lengths $`a,b'`$ with respective costs $`r,s`$. For one arc $`x\to X`$ in the first and one $`y\to Y`$ in the second, replace them by $`x\to Y`$ and $`y\to X`$. This joins the cycles. The mean cost increase over all choices is

```math
 \frac{\sum_{x,y}(c(x,y)+c(y,x))}{ab'}-\frac{r}{a}-\frac{s}{b'}
 \ \le\ 2-\frac{r}{a}-\frac{s}{b'}\ \lt\ 2 .
```

This holds also for loops, whose old cost is one. Some choice increases the cost by at most one by integrality. An optimal assignment has at most $`q`$ cycles, so repeated joins give a single tour costing at most $`2q-1`$. Now apply the [tour construction](tour.md).

## What the assignment counts

Call a set $`A`$ admissible for this paragraph if there are integer labels $`t_a`$ such that

```math
 c(a,a')=1+t_{a'}-t_a\qquad(a,a'\in A,\ a\ne a').
 \tag{1}
```

In particular every antichain works with constant labels. The maximum size of such a set is exactly $`q`$.

Indeed each cycle of an assignment pays at least the number of its visits to $`A`$. For at least two visits, shortcut between consecutive visits by the triangle inequality and sum (1). For one visit, use positivity. This proves $`|A|\le q`$.

Conversely, fix a minimum assignment $`\pi`$. Put arcs from $`\pi(i)`$ to each $`j`$ of length $`b(i,j)-b(i,\pi(i))`$. A negative simple cycle would reassign its distinct target columns cyclically and improve the assignment. Thus shortest distances $`t_j`$ from an extra source with zero arcs to all vertices are finite integers. Set $`p_i=b(i,\pi(i))-t_{\pi(i)}`$. We have

```math
 p_i+t_j\le b(i,j),\qquad
 \sum_i(p_i+t_i)=q,\qquad p_i+t_i\le1.
```

At least $`q`$ indices satisfy $`p_i+t_i=1`$, since all other terms in the sum are nonpositive integers. Take these indices as $`A`$. The two inequalities for any distinct $`a,a'\in A`$ sum to $`2\le c(a,a')+c(a',a)\le2`$. Both must be equalities, giving (1).

## Moving the origin of each count

Put

```math
 s_x=\min_{a\in A}(t_a+c(a,x)),\qquad
 d(x,y)=s_x+c(x,y)-s_y .
```

Formula (1) gives $`s_a=t_a`$ for $`a\in A`$. The triangle inequality gives $`d\ge0`$, and the new costs still satisfy the triangle inequality and have the same sums on opposite pairs. They are one between distinct letters in $`A`$. For each $`x`$ outside $`A`$ some $`a_0\in A`$ satisfies $`d(a_0,x)=0`$. Therefore for all $`a\in A`$,

```math
 0\le d(a,x)\le 1,\qquad 1\le d(x,a)\le 2 .
 \tag{2}
```

For the upper bound in the first inequality go through $`a_0`$. For the lower bound in the second, use $`d(a_0,a)\le d(x,a)`$ if $`a_0\ne a`$ and the opposite-pair sum otherwise.

As in [the width proof](width.md), require the current counts to obey $`h(y)-h(x)\le d(x,y)`$. Equivalently $`h+s`$ obeys the original inequalities. The same single-increment lemma applies, and a closed sequence of moves still gives alternation on edges. In particular there is no directed cycle of distinct vertices on zero costs, since every directed cycle has unchanged total cost under this change of origin.

## Prescribing part of a route

Between two coordinatewise ordered admissible vectors $`h\le g`$, any sequence of unit increments on $`A`$ going from $`h|_A`$ to $`g|_A`$ with the counts there always within one of each other can be used as the projection of the moves. Indeed for each intermediate vector $`z`$ on $`A`$ use the extension

```math
 F_z(x)=\max\left\{h(x),\ \max_{a\in A}(z(a)-d(x,a))\right\}.
```

It agrees with $`z`$ on $`A`$. It is admissible because every term is admissible by the triangle inequality, and coordinatewise maxima preserve the constraints. It lies between $`h`$ and $`g`$ by admissibility of $`g`$. The extensions increase coordinatewise with $`z`$. Interpolate between successive extensions, and to the endpoints, using the single-increment lemma. No extra increment on $`A`$ can occur.

## Saving a round

Let $`m=n-q`$. If $`m=0`$, the graph is empty and two copies suffice. Otherwise take a linear extension $`u_1,\ldots,u_m`$ of the strict order on the remaining vertices given by zero cost on distinct vertices. Use the [paired vectors](width.md)

```math
 P_u(z)=d(u,z),\qquad M_u(z)=2-d(z,u).
```

Visit $`P_u,M_u`$ successively in that order for each listed vertex. Each pair needs no shift and covers all its nonedges incident to $`u`$. Each join from $`M_u`$ to $`P_v`$ needs the additional common shift $`2-d(v,u)`$, by the triangle inequality with equality at $`z=u`$. Internal joins cost at most one. Including the last join back to the beginning, the total $`k`$ is between two and $`m+1`$.

When $`k\le m`$, insert one round reversing an existing permutation of $`A`$, exactly as in the [width proof](width.md). This uses at most $`m+1`$ copies. Otherwise the closing join costs two. Subtracting its starting shift, the join goes from $`M_{u_m}`$ to $`P_{u_1}+2\mathbf1`$. By (2) its starting counts on $`A`$ are in $`\{1,2\}`$ and its ending counts are in $`\{3,4\}`$.

Thus within this join alone the counts on $`A`$ pass from all two to all three. This whole permutation of $`A`$ is free to choose. First take any route. Viewed cyclically from a time of equality on $`A`$, its projection consists of $`k\ge2`$ permutations. Keep all other permutations and reverse one of them in the free position. The preceding extension argument realizes this change with the same join endpoints. Every pair in $`A`$ now occurs in both orders. All paired vectors are retained, so no other nonedge is lost.

This proves the second bound. For $`q\lt n`$, taking weights $`1/3`$ and $`2/3`$ on $`2q-1`$ and $`n-q+1`$ respectively gives $`(2n+1)/3`$. For $`q=n\ge3`$ the bound two suffices.
