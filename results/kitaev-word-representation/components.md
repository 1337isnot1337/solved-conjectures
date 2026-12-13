# Contracting separate trees of surplus one

**Theorem.** In a word-representable graph of order $`n\ge4`$, let $`X`$ be a smallest independent set maximizing $`|X|-|N(X)|`$. Keep just the edges between $`X`$ and $`S=N(X)`$ on these two sets. Suppose every connected component of this bipartite graph has one more vertex in $`X`$ than in $`S`$. Then

```math
 R(G)\le\lfloor n/2\rfloor .
```

The total surplus can be arbitrarily large. The components can interact through edges inside $`S`$ and paths outside the bipartite graph. In particular we impose no condition on comparisons between the components in a semi-transitive orientation. The [earlier order condition](splice.md) is not used.

The proof gives an alternative to requiring compatible potentials simultaneously on all the trees. Each incompatible pair gives an even tour costing at most half its length. After exhausting these pairs we can replace each tree by one representative and use an assignment on the representatives to decide which trees to omit.

## The partition and a budget

We can work in connected graphs. The smallest maximizing set restricts to one in every connected component, and the bipartite components do not change. Use [padding and concatenation](blocks.md#reduction-to-connected-graphs), allowing two copies for components of order at most three. Use the [usual costs](tour.md) of the entire semi-transitive orientation of a connected graph. We will use a slightly more general partition. In addition to edges and good odd tours, allow disjoint trees on independent sets $`X_i`$ with distinct edge labels $`S_i`$ outside their vertex sets. All sets in this partition, including all label sets, are disjoint. Require that the vertices in the trees together are independent, each label is adjacent in the graph to both ends of its tree edge, and

```math
 N(X_i)=S_i,\qquad |X_i|=|S_i|+1.
```

Tree edges are auxiliary. We call each $`X_i`$ together with its labels one part. An odd tour of length $`2k+1\ge3`$ is good if its cost is at most $`k`$. A tour of positive even length is balanced here if its cost is at most half its length.

For the stated theorem the [surplus reduction](tree.md#reduction) gives edges and odd graph cycles on the remaining vertices. Orient the cycles in the cheaper direction. The matching and tree growth in that proof work in each bipartite component since a nonempty subset of its label set has more neighbors than its size. Thus we have the partition.

In any part with one label the two tree vertices are leaves at that label. Put one aside and replace the part by the edge on the other leaf and the label. A part without labels would be an isolate, impossible by connectedness. Removing the indicated leaves preserves connectedness and the costs of all remaining pairs. For a residual graph on fewer than four vertices use two copies. Otherwise prove the bound there and pad to at least two. Restore the leaves by the [leaf insertion](tree.md#reduction), keeping the multiplicity. We may therefore suppose all parts have at least two labels. Edges and good tours alone suffice by the [odd-tour theorem](fractional.md#combining-odd-tours).

Here is the budget we will use. Suppose a nonempty set $`A`$ satisfies

```math
 c(x,y)=1+t_y-t_x\quad(x\ne y,\ x,y\in A),
 \qquad s=|N(A)|\ge2,\qquad \sigma=|A|-s\ge1.
```

Such a set is called admissible. Suppose the vertices outside $`A\cup N(A)`$ are partitioned into balanced even tours, good odd tours, and at most $`\sigma`$ singletons. Then the half-order bound holds.

Indeed, combine any good odd tours by the [triple and pair rules](fractional.md#combining-odd-tours) to a single tour at cost at most the floor of half their total size. Insert the singletons, one at a time, for at most one each by the [insertion average](assignment.md#joining-the-cycles). Without odd tours start with a singleton at cost one if there is one. If neither occurs, start with any one even tour. If nothing remains at all, use the [assignment lower bound](assignment.md#what-the-assignment-counts) and the [one-copy improvement](half.md).

The chosen tour of size $`b`$ costs at most $`\lfloor(b+\sigma)/2\rfloor`$. Use the [open list](open.md#open-lists) with all $`s`$ full visits. Its internal cost is at most

```math
 B_0=s+\lfloor(b+\sigma)/2\rfloor-2.
```

Insert the remaining even tours by the [open-list average](forest.md#two-insertion-facts), increasing $`b`$ by each inserted size. Indeed $`2B_0\gt s+b-3`$ since $`s\ge2`$ and $`\sigma\ge1`$. Thus an insertion at equality costs at most half the inserted length, and with slack at most one more. The two end units give the desired integer bound.

## Pairing incompatible parts

Inside a part use a root of label zero and put

```math
 t_y-t_x=c(x,u)+c(u,y)-1
```

for each tree edge $`xy`$ labeled $`u`$. Traversing the expanded path from $`x`$ to $`y`$ through $`k`$ labels costs $`k+t_y-t_x`$. By the [path argument](tree.md#the-two-outcomes), if the vertex set fails admissibility with these labels, we can replace its part by a good odd tour and a matching. Do this everywhere possible.

If any parts remain, set **one** aside temporarily. Its only possible charge to the budget will be one singleton, since it can be matched toward any chosen vertex. On the other remaining parts define

```math
 L_{ij}=\min_{x\in X_i,\ y\in X_j}(t_x+c(x,y)-t_y)\qquad (i\ne j).
```

For a cycle on distinct indices, choose a minimizing pair for each step. In each part connect the incoming vertex to the outgoing one by the expanded tree path, possibly just a single vertex. These paths are disjoint across parts. If their total number of labels is $`k`$, the resulting tour in the original graph has length twice $`k`$ plus the number of indices, and costs

```math
 k+\sum_{i\to j} L_{ij}.
```

All remaining vertices of the used parts are matched toward these paths. In particular we can remove two indices whenever $`L_{ij}+L_{ji}\le1`$, obtaining a balanced even tour and matching the rest.

Exhaust these pairs. Between any two remaining indices all the adjusted costs in the minimum are identical. In fact each value added to its opposite gives two by independence, so the sum of the minima is two minus the range of the values. Now take each root $`r_i`$ as a representative. The adjusted costs have become simply $`L_{ij}=c(r_i,r_j)`$.

## The representative problem

Whenever there is a cycle of at least two remaining representatives with cost at most half its length, remove its indices. The construction just proved gives a balanced even or good odd tour and a matching. Repeat until no such cycle remains.

If nothing remains, take $`A`$ to be the tree vertices of the part set aside. Its surplus is one and there is no singleton. Otherwise write $`m`$ for the number of remaining representatives. Every assignment on them has cost strictly greater than $`m/2`$, using loop cost one. This follows cycle by cycle. The [assignment duality argument](assignment.md#what-the-assignment-counts) applies to the restricted costs and gives an admissible set of $`h\gt m/2`$ representatives. Write $`b_i`$ for their admissibility labels.

Take $`A`$ to be the union of the corresponding tree vertex sets. It is admissible with labels $`b_i+t_x`$ for $`x\in X_i`$. Within a tree this was checked initially. Across two trees it follows from

```math
 t_x+c(x,y)-t_y=c(r_i,r_j)=1+b_j-b_i .
```

Its neighborhood consists of exactly the label sets in those parts, so $`\sigma=h`$. Match each other remaining part toward a root, including the part set aside. This leaves $`m-h+1\le h`$ singletons. The budget applies, proving the theorem.

## Checks and scope

The [checker](check_components.py) verifies the path and contraction identities, the assignment step by exhaustive permutations of up to six representatives, the lift of admissibility and the final partition and budget. The fixed inputs use two to seven parts, with each part built from a five-vertex path or three parallel paths of two edges between two labels. On homelab 1,320 inputs passed the semi-transitivity filter, including 640 of odd order. They gave 135 incompatible pairs, 173 further cycles of representatives (including three odd ones), 549 cases omitting multiple trees and 1,154 singletons after the reductions. The [open](open.md) and [odd-tour](fractional.md) constructions have separate word checks.

This continues [issue 1451](https://github.com/1337isnot1337/solved-conjectures/issues/1451) and the [source audit](AUDIT.md). When one incidence component has multiple unmatched roots, its tree vertices can have neighbors among the labels of a different tree. The path and assignment calculations still work, but the neighborhood of the omitted set can be larger and can meet the contracted tours. The last budget calculation then needs a new argument. The [subsequent argument](sharp.md) proves the bound at every order from four on. No Lean or independent review.
