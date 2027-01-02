# Balanced three-flow traces on bipartite six-port shores

Let $`X`$ be a six-edge-cut shore in a four-edge-connected loopless quintic multigraph $`G`$, with $`G[X]`$ bipartite. A boundary trace with three inward and three outward unit currents extends to a nowhere-zero $`\mathbb F_3`$-flow on $`X`$ exactly when no bridge of $`G[X]`$ separates the three outward ports from the three inward ports. Consequently a bridgeless shore admits all ten such traces up to simultaneous reversal. A shore with a bridge admits exactly nine.

In particular, both shores of every nontrivial six-edge cut of a globally minimum quintic counterexample contain an odd cycle. This adds six-edge cuts to the [four- and five-edge-cut odd-cycle obstructions](FOUR-VERTICES-NEEDED-TO-HIT-ODD-CYCLES.md).

## How a failed matching produces the obstructing bridge

The graph $`G[X]`$ is connected because distinct components would need at least four ports apiece. For its bipartition $`A,B`$ with port counts $`p_A,p_B`$, degree sums give $`5(|A|-|B|)=p_A-p_B`$. The difference is even and has absolute value at most six, so $`|A|=|B|`$ and $`p_A=p_B=3`$.

Given a three-in, three-out trace, let $`s`$ be the number of inward $`A`$ ports, also the number of outward $`B`$ ports. Reversing the trace replaces $`s`$ by $`3-s`$, so take $`s\le1`$. Set aside the owner of the inward $`A`$ port and the owner of the outward $`B`$ port when $`s=1`$. If the remaining equal-sized classes have a perfect matching, orient its edges from $`B`$ to $`A`$ and all other internal edges from $`A`$ to $`B`$. Each $`A`$ vertex has one incoming edge and each $`B`$ vertex one outgoing edge. These orientations realize the trace, reversing back if necessary.

Otherwise, Hall's theorem gives a nonempty set $`S`$ of the remaining $`A`$ vertices whose residual neighbor set is too small. Let $`N`$ be its full neighbor set in $`G[X]`$, $`Y=S\cup N`$, and $`u`$ the number of external ports in $`S`$. Counting all edges at $`S`$ and $`N`$ gives

```math
4\le d_G(Y)=5(|N|-|S|)+2u\le5(s-1)+2(3-s)=1+3s.
```

Here $`|N|-|S|\le s-1`$ because at most one removed $`B`$ vertex can return to $`N`$, and $`u\le3-s`$ because $`S`$ has no inward port. Equality throughout forces $`s=1`$, $`|N|=|S|`$, and $`u=2`$. The removed $`B`$ vertex must belong to $`N`$, so $`Y`$ contains both outward $`A`$ ports and the outward $`B`$ port. The removed $`A`$ vertex lies outside $`Y`$. Since $`G[X]`$ is connected and $`d_G(Y)=4`$, exactly one edge joins $`Y`$ to $`X\setminus Y`$, and its other three boundary edges are exactly the three outward ports.

Conversely, if such a bridge exists, the three unit currents on its outward shore have sum zero in $`\mathbb F_3`$. Conservation would force zero current on the bridge. This proves the equivalence. Each internal bridge has exactly three ports on either side by four-edge connectivity of $`G`$. Any two bridge splits are compatible, as seen by contracting the components left after deleting the bridges. Distinct partitions of six labels into triples cross, so all internal bridges determine the same partition. This gives the count of nine.

## Odd cycles on both sides of a six-edge cut

Choose a counterexample minimum first in number of vertices among all four-edge-connected multigraphs, then in number of edges, so that $`G`$ is quintic. Suppose $`X`$ is a bipartite shore of a nontrivial six-cut. If it has an internal bridge, each bridge component is a bipartite four-edge-cut shore of $`G`$ and has more than one vertex because all vertex degrees are five. Such a shore cannot occur in this minimum. [Bipartite four-port extension](FOUR-VERTICES-NEEDED-TO-HIT-ODD-CYCLES.md#bipartite-shores-of-four--and-five-edge-cuts).

Thus $`G[X]`$ is bridgeless and realizes all ten three-in, three-out types. The opposite shore of a nontrivial original six-cut in a globally vertex-minimum counterexample realizes at least one of those types. For an internally bridgeless shore this follows from the two-vertex closure OR13, and for a shore with a bridge from the capping and bridge-sum argument immediately following OR13. The result allows repeated port endpoints on either side. The matching type glues to a flow on $`G`$, a contradiction. [Balanced support on both original shores](ORBIT-SEPARATION-FORCES-A-SMALLER-CUT.md#5-every-six-port-shore-and-its-unique-possible-exception).
