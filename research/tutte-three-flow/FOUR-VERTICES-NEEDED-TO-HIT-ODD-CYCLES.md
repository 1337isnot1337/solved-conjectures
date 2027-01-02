# Odd cycles survive any three vertex deletions in a minimum counterexample

Assume a four-edge-connected graph without a nowhere-zero three-flow exists. Choose a loopless multigraph $`G`$ of minimum order among all such counterexamples, breaking ties by minimum size. This choice is simple and quintic. Every set of at most three vertices of $`G`$ misses an odd cycle. Also, both shores of every nontrivial four- or five-edge cut of $`G`$ contain an odd cycle. [Choice of the quintic minimum](REMOTE-WALLS-IN-A-MINIMUM-OBSTRUCTION.md).

## Bipartite shores of four- and five-edge cuts

In any four-edge-connected quintic multigraph, a bipartite shore $`X`$ of a four- or five-edge cut extends every nonzero boundary assignment with sum zero in $`\mathbb F_3`$. Represent currents by inward or outward unit edges at $`X`$. Let $`A,B`$ be the bipartition and $`p_A,p_B`$ the port counts, with repeated incidences distinguished. The degree sum gives

```math
5(|A|-|B|)=p_A-p_B.
```

For five ports, interchange the classes so all ports belong to $`A`$ and $`|A|=|B|+1`$. Reverse the currents if needed so exactly one port is inward, at $`a`$. To match $`B`$ to $`A-\{a\}`$, take $`S\subseteq B`$ with neighbor set $`N`$ in $`A`$. All $`5|S|`$ incident edges meet $`N`$, so $`|N|\ge |S|`$. Equality saturates all degrees of $`N`$, keeping the port owner $`a`$ outside $`N`$. Hall's theorem supplies the matching.

For four ports, there are two on each side and $`|A|=|B|`$. Up to reversal, the number $`s`$ of inward $`A`$ ports equals the number of outward $`B`$ ports and is either zero or one. Delete the owner of each such port. A Hall violation in the residual graph gives a nonempty set $`S`$ of remaining $`A`$ vertices. Its full neighbor set $`N`$ in $`B`$ satisfies $`|N|-|S|\le -1+s`$. Write $`u`$ for the number of ports incident with $`S`$, at most $`2-s`$. Counting degrees on $`S\cup N`$ yields

```math
d_G(S\cup N)=5(|N|-|S|)+2u\le -1+3s\le2,
```

contrary to four-edge connectivity. Thus the remaining classes have a perfect matching. In both constructions orient the matching from $`B`$ to $`A`$, and the other internal edges from $`A`$ to $`B`$. Every $`A`$ vertex has indegree one and every $`B`$ vertex outdegree one, giving a three-flow at every shore vertex. Reverse all edges back when required.

In the chosen minimum $`G`$, contracting a nontrivial bipartite shore to a vertex would give a smaller four-edge-connected multigraph after discarding loops. Its flow would extend across the original shore. Thus neither side of a nontrivial four- or five-cut can be bipartite. For example, when there are $`h\ge2`$ distinct nontrivial four-cuts, their disjoint smaller shores supply $`h`$ vertex-disjoint odd cycles. [Disjoint smaller shores, FCT4–FCT6](AT-MOST-FOUR-ORIGINAL-FOUR-CUTS.md).

## A four-port shore containing one exceptional vertex

Suppose deleting three vertices $`Z`$ makes $`G`$ bipartite, with residual classes $`A_0,B_0`$. The [three-deletion orientation argument](SMALL-ODD-CYCLE-TRANSVERSALS-IN-QUINTIC-GRAPHS.md) gives a nontrivial four-cut shore $`X`$ meeting $`Z`$ in precisely one vertex $`z`$. For the bisection placing $`z`$ in the positive class with $`A_0`$, the positive class outnumbers the negative class by two in $`X`$. Its only monochromatic edges in $`X`$ join $`z`$ to three distinct vertices of $`A_0`$. Every port owner in $`X`$ belongs to $`A_0\cup\{z\}`$. The shore supports exactly two of the three projective boundary types, where reversal identifies complementary sign assignments. No proper nonempty subset of $`X`$ has boundary four. Indeed, singleton degrees are five, and a proper nontrivial subshore would have to support strictly more types than $`X`$, whereas every four-cut shore in this minimum supports at most two. [Support order, FCT1–FCT2](AT-MOST-FOUR-ORIGINAL-FOUR-CUTS.md).

Move $`z`$ to the negative class inside $`X`$ and denote the resulting equal-sized classes by $`A',B'`$. Write $`b`$ for the number of ports at $`z`$. There are no $`A'`$-internal edges. The $`B'`$-internal graph consists of a star at $`z`$ with $`r=2-b`$ edges and isolated vertices. Allow the star to be a singleton. All $`B'`$ ports belong to $`z`$.

Fix a trace of the missing boundary type. Let $`s`$ count outward $`B'`$ ports and $`t`$ inward $`A'`$ ports. There are two inward ports in total, hence $`t=r+s`$. For $`b=1`$ choose the reversal with $`s=0`$, and for $`b=2`$ choose $`s\le1`$. For $`b=0`$ use either reversal.

If the $`t`$ inward $`A'`$ ports have distinct owners, set those owners aside. Treat each $`B'`$-tree as one matching vertex, setting aside the star when $`s=1`$. The remaining classes have equal size since there are $`|B'|-r`$ trees. A perfect matching across physical edges completes this trace. Orient the matched edges from $`B'`$ to $`A'`$, the other edges between the classes from $`A'`$ to $`B'`$, and each tree toward its matched or outward-port vertex. Every $`B'`$ vertex now has exactly one outgoing edge, and every $`A'`$ vertex exactly one incoming edge.

If the matching fails, let $`S`$ be a nonempty violating set of remaining $`A'`$ vertices and $`N`$ its neighboring trees before setting aside any tree. Put $`Y=S\cup\bigcup N`$, $`k=|N|-|S|`$, and let $`u`$ be the external port count on $`S`$. Write $`r_N`$ for the number of internal edges in these trees. The degree count gives

```math
d_G(Y)=5k+3r_N+2u,\qquad
k\le -1+\mathbf1_{\{s=1,\ z\in Y\}},\qquad u\le2-s.
```

Indeed, the trees in $`N`$ have $`|N|+r_N`$ vertices and $`r_N`$ internal edges. All $`5|S|-u`$ edges from $`S`$ within $`X`$ meet these trees. The bound on $`u`$ counts the outward $`A'`$ ports. If $`z\notin Y`$, then $`r_N=0`$ and this cut has size at most $`-1`$. If $`b=1`$, then $`k\le-1`$, $`r_N\le1`$, and the cut has size at most two. For $`b=2`$, one has $`r_N=0`$ and the bound is again at most two. In these last two cases $`t\le1`$, so the distinct-owner condition always holds. Consequently the missing type forces $`b=0`$.

## Crossing five-cuts and the final closure

Now $`r=2`$ and all four ports are at $`A'`$ vertices. For each reversal of the missing type there is a five-cut shore $`Y\subset X`$ that contains $`z`$ and exactly the two outward ports. If the inward owners are distinct, the failed Hall test forces $`z\in Y`$ and

```math
4\le d_G(Y)=5k+6+2u\le5,\qquad k\le-1,\quad u\le2.
```

The only possibility is $`k=-1`$, $`u=2`$, $`d_G(Y)=5`$. The inward owners were set aside. If instead the two inward ports belong to one vertex $`w`$, no third port can belong to it because $`d_G(X-\{w\})=4+5-2p_w\ge4`$, where $`p_w`$ is its port count. Take $`Y=X-\{w\}`$, of boundary five. Each such $`Y`$ contains $`z`$ and an outward owner distinct from $`z`$.

Let $`Y_1,Y_2`$ be the resulting five-cut shores from opposite traces. They cross, since both contain $`z`$, each has port owners excluded by the other, and both miss the exterior of $`X`$. One of their four corners has boundary four. Indeed, opposite corner boundary sizes sum to at most ten by uncrossing. If all four were five, two adjacent corners and their union would all have odd boundary, contradicting the degree sum. The intersection and both differences are proper nonempty subsets of $`X`$. Therefore the exterior corner has boundary four, as does $`Y_1\cup Y_2`$. This union must equal $`X`$. The two differences $`Q_1,Q_2`$ have odd boundary since they adjoin the four-cut exterior to form the complements of the five-cut shores. Their boundary sizes sum to at most ten, so both equal five. [Crossing five-cut identities FFC5–FFC6](UNIFORM-BOUND-ON-ORIGINAL-FIVE-CUTS.md).

Both $`Q_i`$ avoid $`z`$ and are bipartite. By the first lemma, each is a singleton, say $`u,v`$. Each vertex owns its pair of outward ports in one of the two traces. Close $`G[X]`$ by adding one edge $`uv`$. A cut separating $`u,v`$ had at least three internal crossing edges, since adding the two ports on either side gives an original cut of size at least four and no proper subset of $`X`$ has boundary four. The new edge raises its size to at least four. For a cut keeping $`u,v`$ together, the side avoiding both already had boundary at least four in $`G`$.

This closure has fewer vertices than $`G`$, so it has a nowhere-zero three-flow. Replace the outward current $`a`$ of the new edge at $`u`$ by two outward currents $`a/2`$ at its original ports, and use $`-a/2`$ at both ports of $`v`$. These currents are nonzero in $`\mathbb F_3`$ and preserve conservation. They realize precisely the type that had been missing. This contradiction proves that three deletions cannot suffice in $`G`$.

The closure uses minimality among all four-edge-connected counterexamples. Whether every four-edge-connected quintic graph with a three-vertex odd-cycle transversal has a three-flow remains open.
