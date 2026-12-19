# Two constructions from the width of the reachability order

Fix a semi-transitive orientation $`D`$ of a graph on $`n\ge2`$ vertices. Write $`w`$ for the largest size of an antichain in the reachability order. The letters in an antichain are mutually incomparable, a stronger requirement than being independent.

**Theorem.** Every such graph satisfies

```math
 R(G)\le \min\{2w,\ n-w+2\}
 \le\left\lfloor\frac{2n+4}{3}\right\rfloor .
```

In particular the [half-order conjecture](README.md) holds if the orientation has width at most $`n/4`$ or at least $`\lceil n/2\rceil+2`$. The orientation is used to construct a word. Its canonical first-occurrence orientation may be different.

## Small width

By Dilworth's decomposition theorem partition the vertices into $`w`$ chains. List the vertices of each chain in increasing order and concatenate the lists cyclically. The [count-vector construction](tour.md) charges zero for a step within a chain and at most two per join, including the closing join. This gives the first bound.

## Stronger inequalities on counts

For the second construction extend the directed costs from [the first note](tour.md) by $`c(x,x)=0`$. Recall that $`h_u(z)=c(u,z)`$. These costs satisfy the triangle inequality, since they are the maximum coordinate drops between the corresponding vectors. For distinct vertices their two directions sum to one on an edge and two on a nonedge.

Call a vector admissible when

```math
 h(y)-h(x)\le c(x,y)\qquad\text{for all }x,y .
 \tag{1}
```

These inequalities imply all the edge inequalities in the first note. They hold for every $`h_u`$ by the triangle inequality. Translations by a common integer preserve them.

If $`h\le g`$ are admissible integer vectors, move from $`h`$ to $`g`$ by legal single increments as follows. At the current vector put an arc $`x\to y`$ for a tight inequality (1) with $`x\ne y`$. These arcs have no directed cycle. Indeed a cycle would have total cost zero, so all its arcs would be strict increases in the reachability order. If $`y`$ still needs an increment, every predecessor also needs one by (1) at $`g`$. A source among the vertices needing an increment can therefore move, and integrality protects all nontight inequalities.

We will also need a prescribed order of increments. Write $`\mathbf1`$ for the all-ones vector. To move from $`h`$ to $`h+\mathbf1`$, any topological order of the tight arcs at $`h`$ works. A slack of at least one is sufficient for a pair to be incremented in either order. If an antichain $`A`$ has all its counts equal at $`h`$, the increments of $`A`$ can be prescribed in **any** order. A path of tight arcs between two distinct elements of $`A`$ would have total cost zero and would make them comparable. Hence there is no such path, and imposing the chosen order on $`A`$ preserves acyclicity.

## Covering all nonedges at one vertex

In addition to $`h_u`$, use the vector

```math
 g_u(z)=2-c(z,u).
```

This too is admissible by the triangle inequality. The increase from $`h_u`$ to $`g_u`$ is two at $`u`$, one at each neighbor, and zero at each nonneighbor other than $`u`$. Thus these moves alone prevent alternation between $`u`$ and each of its nonneighbors. For a move from $`g_u`$ to a translate of $`h_v`$ the exact shift required is

```math
 \max_z (2-c(z,u)-c(v,z))=2-c(v,u).
 \tag{2}
```

The triangle inequality gives the upper bound and $`z=u`$ gives equality. Formula (2) also works for $`u=v`$.

## Large width

Take an antichain $`A`$ of size $`w`$. List the remaining $`s=n-w`$ vertices as $`u_1,\ldots,u_s`$ in a linear extension of their induced reachability order. If $`s=0`$, a permutation followed by its reversal represents the empty graph. Otherwise visit

```math
 h_{u_1},g_{u_1},h_{u_2},g_{u_2},\ldots,h_{u_s},g_{u_s},h_{u_1}
```

with cumulative translations according to (2). The moves from $`h_u`$ to $`g_u`$ add no translation. For each internal join $`c(u_{i+1},u_i)\ge1`$, so it costs at most one. The closing join costs at most two. The total shift $`k`$ satisfies $`2\le k\le s+1`$, since the first vertex already moves twice.

This closed sequence of moves covers every missing pair with an endpoint outside $`A`$. It remains to handle the pairs in $`A`$. At each stage the counts on $`A`$ differ by at most one by (1). At the first step when their minimum increases they are all equal, because a single count moves and none could exceed the new minimum just before that step.

Start the sequence there, repeating the original sequence translated by $`k\mathbf1`$ as needed to complete one period. The difference for any pair attaining two values two apart still does so, by periodicity. Starting at equal counts on $`A`$, the projection onto $`A`$ is a concatenation of $`k`$ permutations. No letter there can move twice until all have moved once. At the end insert one more round adding $`\mathbf1`$ in which the order on $`A`$ reverses its first permutation. This is possible by the prescribed-order observation. Every pair of $`A`$ now occurs in both orders among these permutations, so cannot alternate. The edge inequalities continue to hold, and a covered nonedge remains covered.

We have used at most $`s+2`$ copies. The weighted average with weights $`1/3,2/3`$ of the bounds $`2w`$ and $`n-w+2`$ is $`(2n+4)/3`$. Taking the integer part proves the theorem.

## Relation to earlier approaches

The use of a chain to group nonedges and of an antichain at the remaining vertices is related to the path ideas in [Halldórsson, Kitaev and Pyatkin's 2008 preprint](https://arxiv.org/abs/0810.0310). The second bound above relies on joining the two prescribed count vectors for each vertex with exact cost (2). This avoids budgeting a separate two-copy word per vertex. The extra round for the antichain is justified at a common count level.
