# Charging only the neighbors of an antichain

The two kinds of visits in the preceding proofs can also be used in different parts of one graph. Fix any semi-transitive orientation and let $`A`$ be a nonempty antichain in its reachability order. Put $`S=N_G(A)`$ and $`T=V(G)\setminus(A\cup S)`$. Write $`a,s,t`$ for their respective sizes.

**Theorem.** Assume $`s\ge2`$. If $`T`$ has a cyclic ordering of cost $`r`$ in the [original costs](tour.md), then

```math
 R(G)\le s+1+r .
 \tag{1}
```

Use $`r=0`$ for $`T`$ empty and $`r=1`$ for a singleton. Costs on $`T`$ are restricted from the whole graph. Reachability may pass through other vertices.

For example, suppose $`T`$ has a partition into edges and odd cycles of $`G`$. Then $`r\le\lfloor t/2\rfloor+1`$, so the [half-order conjecture](README.md) holds when $`a\ge s+4`$. If $`G[T]`$ is connected then $`r\le\lceil t/2\rceil`$, so $`a\ge s+3`$ suffices, or $`a\ge s+2`$ when $`t`$ is even.

Indeed, take the cheaper direction around each odd cycle. Its cost is at most half its length rounded down. Join the odd cycles by [the two block orders](blocks.md), and then add the edges as cycles of cost one, starting with an edge if necessary. The argument for cycles of cost at most half their length in that note gives $`\lceil t/2\rceil`$ with connectedness. Even without connectedness it gives $`\lfloor t/2\rfloor+1`$, because a join costs at most one extra and adding an edge when already strictly above half the current length costs nothing extra.

## Choosing the costs at the antichain

As in [the assignment proof](assignment.md), put $`s_z=\min_{x\in A}c(x,z)`$ and $`d(i,j)=s_i+c(i,j)-s_j`$. This makes $`d(x,z)\le1`$ and $`d(z,x)\ge1`$ for $`x\in A`$ and $`z`$ outside $`A`$. Keep all costs within $`U=S\cup T`$ fixed. Write $`u\preceq v`$ on $`U`$ for $`d(u,v)=0`$. This is a partial order by the triangle inequality and positivity on cycles.

For $`x\in A`$ let $`B_x`$ be the set of vertices of $`U`$ at or below at least one neighbor of $`x`$. Use the following adjusted costs $`D`$ between $`x`$ and $`u`$. Keep all remaining costs, including those within $`A`$, unchanged.

```math
 (D(x,u),D(u,x))=
 \begin{cases}
 (0,1)&xu\in E(G),
 \\ (1,1)&u\in B_x,\ xu\notin E(G),
 \\ (0,2)&u\notin B_x .
 \end{cases}
```

The first two rows agree with $`d`$. In the second row, if $`u\preceq v`$ with $`v`$ adjacent to $`x`$, then $`d(u,x)\le d(v,x)=1`$.

Here are details that the adjusted costs still satisfy the triangle inequality. For $`u\preceq v`$, one has $`D(u,x)\le D(v,x)`$ since $`B_x`$ is closed downwards. Also $`D(x,u)\ge D(x,v)`$. Indeed if $`v\in B_x`$ so is $`u`$, and we can use the original inequality. These two monotonicities suffice for paths with $`x`$ as an endpoint, since each of the two columns of values in the display varies by at most one, and any nonzero cost within $`U`$ is at least one.

For a path through $`x`$ the only possible failure is

```math
 d(u,v)=2,\qquad D(u,x)=1,\qquad D(x,v)=0 .
```

Then $`v\preceq u`$ and $`u\in B_x`$, so $`v\in B_x`$ too. Both costs through $`x`$ agree with $`d`$, excluding a failure. Triangles containing at least two distinct letters of $`A`$ satisfy the inequality because distinct letters there have mutual cost one, $`D(x,u)\in\{0,1\}`$, and $`D(u,x)\in\{1,2\}`$. There are no new zero cycles, since no zero arc enters $`A`$ from another vertex. The opposite-pair sums are unchanged.

## The route

Use admissible counts for $`D`$ as in [the width proof](width.md). The same move lemma applies. The two vectors for a letter $`u`$ are

```math
 P_u(z)=D(u,z),\qquad M_u(z)=2-D(z,u).
```

Start at the all-zero vector. In a linear extension of $`S`$ for $`\preceq`$, visit $`P_u,M_u`$ for each vertex. Charge one common shift at each internal join, sufficient since the next vertex has nonzero cost to the preceding one. End at the all-zero vector translated by $`s+1`$. The first move needs no shift and the last charges two. This also proves (1) for $`T`$ empty once the within-$`A`$ orders below are imposed.

If $`T`$ is nonempty, we can choose the linear extension and a consecutive pair $`i,j`$ in it with

```math
 \sum_{y\in T}d(y,i)\ge\sum_{y\in T}d(y,j).
 \tag{2}
```

If $`S`$ contains comparable distinct vertices, choose a cover relation of its induced order and place its two vertices consecutively. For example, first list the strict predecessors of the upper vertex other than the lower vertex, then the pair, then complete the extension. The triangle inequality gives (2) term by term. Otherwise any order is possible.

For the tour on $`T`$ let $`w(z,y)=d(z,y)`$ denote an arc cost, using one instead on a singleton loop. The cost around the tour is still $`r`$ since the shifts telescope. By (2),

```math
 \sum_{z\to y}\big(w(z,y)+d(y,i)-d(z,j)\big)\ge r\gt0 .
```

Choose an arc with summand at least one. Replace the join from $`M_i`$ to $`P_j`$ by all the $`P`$ vectors of $`T`$ in tour order starting at $`y`$ and ending at $`z`$. The required shift is

```math
 2-d(y,i)+r-w(z,y)+d(z,j)\le 1+r.
```

These transition costs follow from the triangle inequality just as in [the earlier notes](width.md). Thus the total is at most $`s+1+r`$.

## Which pairs are witnessed?

All incident nonedges of $`S`$ are covered by the paired vectors, and all nonedges within $`T`$ by the visits to their $`P`$ vectors. Edges alternate by the count inequalities.

Let $`x\in A`$, $`y\in T`$. If $`y\notin B_x`$, the difference at $`x`$ minus that at $`y`$ is two at $`P_y`$ and zero initially. Otherwise this difference is one at $`P_y`$. Choose a neighbor $`u\in S`$ of $`x`$ with $`y\preceq u`$. At $`P_u`$ the count of $`x`$ is one, omitting the common shift. If $`yu`$ is missing, the count of $`y`$ there is two, as required. If $`yu`$ is an edge, both counts are one. During the moves to $`M_u`$ we can put $`y`$ before $`x`$, obtaining the missing difference.

All these last choices can be made simultaneously. From $`P_u`$ to $`M_u`$ the two copies of $`u`$ enclose one copy of each neighbor and no other letters, by the edge inequalities. Among the neighbors, only inequalities tight at the start can prescribe an order, since each moves once. No tight arc goes between nonadjacent neighbors of $`u`$. Indeed for such neighbors $`v,w`$, the triangle inequality through $`u`$ gives

```math
 D(v,w)+D(u,v)-D(u,w)\le1
```

and the analogous inequality in the other direction. The two left sides sum to two, so each is one. Also a tight path would give a tight arc by the triangle inequality. In particular no tight path goes from a neighbor in $`A`$ to one in $`T`$. Hence we may require all neighbors in $`T`$ before all neighbors in $`A`$ in a topological order. This does not change either endpoint.

Finally the counts on $`A`$ stay within one. The initial move from zero to the first $`P`$ contains a full permutation of $`A`$, since every starting target there is at least one. Take any route respecting the neighbor orders and replace that first permutation with the reversal of another permutation in the projection onto $`A`$. There are at least two permutations because a paired visit increments its own letter twice. The [projection extension argument](assignment.md) allows this change without altering the endpoints or the neighbor orders. This covers all pairs in $`A`$ and completes the proof.
