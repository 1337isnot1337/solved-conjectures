# Two-sided deletion test

This strengthens [the packing proof](PACKING.md). Condition 3 can be replaced by the assumption that all points at distance three or less from the marked point have degree three. Marks of either kind can be counted in the same disjoint family. This is still a partial result.

## Eliminate the mixed split by using both orders

Keep the notation and induction of the packing proof. The first deletion stays connected in either order by situation 1. Suppose the second deletion disconnects. For each order the two-versus-four and fully crossing cases are already impossible. Thus on each side there are three terminals for $x$ and three for $y$, in the mixed pattern for each, and the slack of each side is between four and six.

Let $L$ be the component avoiding $v$. Its $x$-terminals and $y$-terminals are disjoint, all of degree two in $L$. Write $p,q,r$ for the $y$-terminals with $p$ the singleton. The [compatibility test](PACKING.md#compatibility) forces $p$ adjacent to both $q,r$. Likewise the $x$-terminals form a connected triple in the adjacency graph.

The edges in $L$ through $p$ or $q$ are exactly

```math
pqa,\qquad prb,\qquad qcd.
```

Here $q,r$ are nonadjacent. Delete $p,q$. Their incompatibility gives a loss of exactly one in the transversal number. As in the adjacent-pair calculation, there are two remaining components with no new isolates, total slack at most one, and each meets at least two of the three deleted edges. Indeed, for $k$ remaining components the total slack is $s(L)-11+6(k-1)$ with $k\le2$.

The points $r,c,d$ must lie together. Otherwise choose minimum transversals through $r$ and whichever of $c,d$ is in the other component. Adjoining $p$ gives a minimum transversal through $p,r$, impossible. Thus $a,b$ lie together in the opposite component since the latter needs two boundary points. Call that component $A$ and the one containing $r$ component $B$.

Both components need an $x$-terminal.

- If $A$ has none, $a,b$ both have degree two there. Their only degree losses are from $pqa,prb$ respectively. They are within distance three of $v$, and no other $y$-terminal lies in $A$. By compatibility they can be chosen together in a minimum transversal. With a minimum transversal of $B$ through $c$ this covers $L$ too cheaply.
- In $B$ the point $r$ is a leaf. Its surviving edge has two other points, at most one of them in the pair $c,d$ by linearity. If $B$ has no $x$-terminal, at least one of those two points still has degree three. Indeed, it is within distance three of $v$ and is neither a terminal nor incident to any of the three deleted edges. The leaf test forbids this.

But the $x$-terminals stay connected. The first two deleted edges each contain at most one such terminal, and any two on the last edge are $c,d$, already in the same component. This contradicts the separation. The connected second deletion was already ruled out by the leaf test.
