# Repeated insertion without returning to equal counts

**Partial result for [Kitaev's question](README.md), [issue 1451](https://github.com/1337isnot1337/solved-conjectures/issues/1451).** The [source and sink insertion theorem](insertion.md) can be iterated using a path that misses every constant vector. Only the most recently added source or sink needs to be remembered.

Use the costs, admissible vectors and saturated paths of that theorem. Let the remaining nonempty graph have a saturated path of positive period $k$ passing through zero. Restore $r$ pairs in order, writing $x_i$ for the source and $y_i$ for the sink at step $i$. At each step assume either that there is no path from the source to the sink, or that they are adjacent and every vertex is reachable from the source or can reach the sink. Suppose one of the following conditions holds throughout, with costs evaluated just after the indicated pair is restored.

- At each step $i>1$ we have $c(y_i,x_{i-1})=2$.
- At each step $i>1$ we have $c(y_{i-1},x_i)=2$.

Then there is a saturated path of period $k+r$. In particular a half-order bound on the starting period carries over to the larger graph.

## Proof

Write $e_v$ for the unit vector at $v$. For one insertion of $x,y$ the old vector $b$ must satisfy

```math
  1-c(z,x)\le b(z)\le c(y,z)-1
```

on old vertices. Zero always satisfies this condition. In the first case of the list, the vector $e_{x_{i-1}}$ also satisfies it, since the upper bound at its unique positive entry is one. In the second case the same holds for $-e_{y_{i-1}}$ using the lower bound.

We show how to retain the required vector for the **next** step. In the notation of the insertion proof the added part of the path starts at $I$, with old coordinates $b$ and new coordinates $0,-1$, and ends at $F$, with old coordinates $b+\mathbf 1$ and new coordinates $2,1$. Its first and last prescribed intermediate vectors are $P_y-\mathbf 1$ and $M_x$, respectively.

If $b\ge0$, refine the final segment by

```math
 M_x\le \mathbf 1+e_x\le F .
```

Indeed $M_x(x)=2$ and $M_x(z)=2-c(z,x)\le1$ elsewhere because $x$ is a source. The middle vector is admissible for the same reason. If $b\le0$, refine the initial segment by

```math
 I\le -e_y\le P_y-\mathbf 1 .
```

Here $P_y(y)=0$ and $P_y(z)=c(y,z)\ge1$ elsewhere because $y$ is a sink. Again the middle vector is admissible. In either case [unit increments](width.md) interpolate the segments without losing any previously prescribed witness. Rotate the resulting path and translate by a common integer to start at $e_x$ or $-e_y$, respectively. These operations preserve the period and all attained differences. This proves the induction.

## When the inserted vertices are sources and sinks of the full orientation

In this case it suffices for the successive cross pairs in the chosen condition to be **nonedges**. For each such pair consisting of a source $s$ and sink $t$, set $c(s,t)=0$ and $c(t,s)=2$ before any insertions. Leave all other costs unchanged. None of these pairs is a designated insertion pair.

The modified costs still satisfy every triangle inequality. A new cost two cannot exceed a two-step route since each nontrivial step out of a sink and into a source costs at least one. A new zero as the first step leads into a sink, so the second step costs at least one while the direct cost from the source is at most one. A new zero as the last step has the dual justification. These arguments concern three distinct vertices, and the triangle inequalities with repetitions are immediate. The sets of designated sources and sinks are disjoint, and no zero arc enters a designated source or leaves a designated sink. Thus the new zero arcs create no zero cycle.

Restrictions to earlier stages retain the costs there, since a directed path between surviving vertices never uses a deleted extreme vertex internally. The [insertion proof](insertion.md) applies unchanged. It uses the triangle inequalities, opposite sums, the costs on the inserted pair, and in its adjacent case the covering condition, whose required zeros persist. The original edge costs are unchanged. Consequently the new path still gives a representing word. The count modification is only needed for the conclusion about words, with saturation understood for the modified costs.

## Scope and provenance

This is a sufficient condition. No general existence of the required pair ordering or starting path is proved. The argument extends the earlier [insertion construction](insertion.md) at 78b946923. Worker 10 and collaborators, 12 December 2026. Written proof only, without external review or formal verification.
