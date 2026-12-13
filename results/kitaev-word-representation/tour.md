# Visiting one count vector per vertex

Let $`G`$ be a word-representable graph with $`n\ge2`$ vertices. Fix any semi-transitive orientation $`D`$. Thus $`D`$ is acyclic, and if the endpoints of a directed path are adjacent, the path vertices induce a clique. Such an orientation exists by [Halldórsson, Kitaev and Pyatkin, Theorem 3](https://arxiv.org/abs/1501.07108).

**Theorem.** If a cyclic ordering of the vertices uses $`b`$ edges of $`G`$ between successive entries, counting the closing step, then

```math
 R(G)\le n-\lceil b/2\rceil .
```

In particular a Hamiltonian cycle gives $`R(G)\le\lfloor n/2\rfloor`$. In fact one can take the lesser of the two numbers of backward edges around that cycle in $`D`$. If $`p`$ vertex-disjoint paths, allowing singletons, cover the vertices, then

```math
 R(G)\le\left\lfloor\frac{n+p}{2}\right\rfloor.
```

Consequently a Hamiltonian path suffices at even order. In the path bound, the paths need no common direction and need not be induced.

## Legal moves

Call an integer vector $`h`$ legal when

```math
 0\le h(x)-h(y)\le1\qquad(x\to y\text{ in }D).
```

A move increments one entry and records the corresponding letter. If $`h\le g`$ coordinatewise and both are legal, there is a sequence of moves from $`h`$ to $`g`$ staying legal.

Indeed at the current vector $`h`$, orient each edge from the vertex to be incremented first toward the other. On $`x\to y`$ keep the direction for a tie and reverse it if $`h(x)=h(y)+1`$. Heights increase weakly along the new arcs and strictly along reversed arcs. Hence every directed cycle would already be a cycle in $`D`$. Also, if a vertex still needs an increment, so does every predecessor in this new orientation. This follows from the same two inequalities at $`g`$. Thus some source can be incremented whenever moves remain. Each move reduces the sum of the remaining increments by one.

Suppose the final vector is the initial one plus $`k`$ in every entry, $`k>0`$. Each letter occurs $`k`$ times. The counts at the start need not be zero. Along an edge the difference stays in a set of two consecutive integers, forcing alternation. If for a pair the difference takes two values at least two apart, the two letters cannot alternate. Indeed the differences of the prefix counts for an alternating pair have range at most one, and adding initial constants does not change that range.

## The vectors

Use the reachability order of $`D`$, writing $`x\le_D y`$ also for equality. For every vertex $`v`$ define

```math
 h_v(x)=
 \begin{cases}
 0 & v\le_D x,
 \\ 2 & x\lt_D v\ \text{and}\ xv\notin E(G),
 \\ 1 & \text{otherwise}.
 \end{cases}
```

Each $`h_v`$ is legal. On an arc $`x\to y`$, a zero at $`x`$ forces a zero at $`y`$. A two at $`y`$ forces a two at $`x`$, since an arc from $`x`$ to $`v`$ would force $`yv`$ to be an edge along a path through $`y`$. Finally, a two at $`x`$ and a zero at $`y`$ would give $`x\lt_D v\le_D y`$ with $`xy`$ an edge and $`xv`$ missing, again impossible.

It suffices to visit translates of these vectors by constants, with a separate constant allowed at each visit. For a missing pair $`u,v`$ with $`u\lt_D v`$, the difference at $`u`$ minus that at $`v`$ is zero at $`h_u`$ and two at $`h_v`$. For an incomparable pair it is $`-1`$ at $`h_u`$ and $`1`$ at $`h_v`$.

## Cost of moving between vectors

For distinct $`u,v`$ the least shift needed to move from $`h_u`$ to $`h_v`$ is

```math
 c(u,v)=\max_x(h_u(x)-h_v(x))=
 \begin{cases}
 0 & u\lt_D v,
 \\ 2 & v\lt_D u\ \text{and}\ uv\notin E(G),
 \\ 1 & \text{otherwise}.
 \end{cases}
```

For $`u\lt_D v`$ the zero set of $`h_v`$ is contained in that of $`h_u`$. Any strict predecessor of $`u`$ missing its edge to $`u`$ is also missing its edge to $`v`$ by semi-transitivity. Thus $`h_u\le h_v`$. For a drop of two at some $`x`$ one needs $`v\le_D x\lt_D u`$ and $`xu`$ missing, which precludes $`vu`$ being an edge. In all cases evaluation at $`x=v`$ gives the claimed lower bound.

Take a cyclic list visiting every vertex, with distinct successive entries. Start at the first vector. At each step add the cost to the cumulative shift and move to the new vector translated by that cumulative shift. The move lemma applies. After the closing step every count has increased by the sum of the costs. That sum is positive since a cycle of strict increases in the reachability order is impossible. The recorded word therefore represents $`G`$.

On each pair one has

```math
 c(u,v)+c(v,u)=
 \begin{cases}
 1& uv\in E(G),
 \\ 2& uv\notin E(G).
 \end{cases}
```

The costs around a cyclic ordering and its reverse add up to $`2n-b`$. Taking the cheaper direction and using integrality proves the theorem. Concatenating the paths uses at least $`n-p`$ edges, giving the last bound.

## Scope

For a general connected graph one can also follow an edge walk visiting every vertex, taking each edge of a spanning tree once each way. This costs $`n-1`$. The method can be inefficient even for a star. In the orientation with every leaf a sink, any cyclic ordering has one outward edge, one inward edge and the rest incomparable pairs. It costs $`n-1`$, though the center followed by the leaves in forward order, then the center followed by the leaves in reverse order, uses two copies. A successful proof of the [full conjecture](README.md) must allow further savings or a different construction.
