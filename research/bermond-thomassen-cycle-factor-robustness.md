# Bermond–Thomassen: cycle-factor resilience and an efficient suppression witness

**Source update, 29 December 2026.** [Jiangdong Ai and Xiangjie Yi](https://arxiv.org/abs/2612.36586) report the degree threshold $`2k-1`$ for all $`k\ge10^{9000}`$, allowing cycles of any length. Their theorem leaves smaller values of $k$ to separate arguments.

**Status: structural reduction only.** This does not bound the number of cycles in a factor. Direct written self-audit; no independent review, formalization, or priority claim.

A directed cycle factor is a set of vertex-disjoint directed cycles that covers the whole graph. Let $`D`$ be finite, strongly connected, simple and loopless, with at least two vertices. For each nonempty proper set $`S`$ let $`I(S)`$ be its exterior in-neighbors and $`K(S)`$ the sinks of $`D[S]`$. Put
```math
\eta(D)=\min_{S:\,K(S)\ne\varnothing}(|I(S)|-|K(S)|),
```
with the first minimum over those nonempty proper sets. Let $`\tau(D)`$ be the minimum number of vertices whose deletion leaves a nonempty graph with no cycle factor; no deletion is required if $`D`$ already has no factor. Then
```math
\tau(D)=\max\{0,1+\eta(D)\}.
```
In particular every minimum-order Bermond–Thomassen counterexample must have a directed cycle factor after deleting any single vertex, as well as before deletion. A Hall witness for a failure of this property produces a violating set for the earlier degree-preserving suppression reduction.

## Upper bound: counting entries and exits

Choose a set $`S`$ attaining $`\eta`$, and put $`m=|I(S)|`$, $`q=|K(S)|\ge1`$. If $`m\lt q`$, delete nothing; otherwise delete exactly $`m-q+1`$ vertices of $`I(S)`$. This is feasible and preserves every vertex of $`S`$. A spanning directed cycle factor would send at least $`q`$ factor arcs out of $`S`$, since each induced sink of $`S`$ must send its factor arc outside. Every collection of directed cycles has equally many arcs entering and leaving $`S`$, by summing in- and out-degrees over $`S`$. But each entering arc must have a distinct tail in the surviving exterior predecessor set, which has fewer than $`q`$ vertices. Thus the surviving graph, which contains $`S`$, has no factor.

## Lower bound: Hall's obstruction gives a sink set

If $`\eta\lt0`$ the lower bound zero is immediate. Otherwise delete a set $`W`$ of at most $`\eta`$ vertices and write $`H=D-W`$. The surviving graph is nonempty since $`\eta\le n-2`$ by considering any singleton. Its usual split bipartite graph has copies of $`V(H)`$ on both sides and an edge from the left copy of $`u`$ to the right copy of $`v`$ for each arc $`u\to v`$. A perfect matching is precisely a directed cycle factor. Suppose no perfect matching exists. By Hall there is a nonempty set $`A`$ of left vertices whose set $`B`$ of outgoing neighbors in $`H`$ has $`|B|\lt |A|`$. Identify both with sets of original vertices, and put $`S=V(H)\setminus B`$.

All vertices in $`A\setminus B`$ are induced sinks of $`S`$: every outgoing arc remaining in $`H`$ from any vertex of $`A`$ ends in $`B`$. Moreover, every exterior predecessor of $`S`$ in $`H`$ is in $`B\setminus A`$, since no vertex of $`A`$ sends any arc to $`S`$. Returning to $`D`$ can add at most $`|W|`$ exterior predecessors and changes no arcs within $`S`$. Hence
```math
|I_D(S)|-|K_D(S)|\le |B\setminus A|+|W|-|A\setminus B|
=|B|-|A|+|W|\lt \eta.
```
This contradicts the definition of $`\eta`$. Here $`S`$ has a sink since $`A\setminus B`$ is nonempty. It is proper in $`D`$ if $`W`$ is nonempty; if $`W`$ is empty then $`B`$ is nonempty because strong connectivity gives a genuine successor to every vertex of nonempty $`A`$. This covers all cases and proves the equality.

## Algorithmic implication and limitations

The [strict sink-boundary theorem](bermond-thomassen-sink-boundary.md) proves that any minimum-order counterexample has $`\eta\ge1`$. To test its necessary condition it suffices to run at most $`n+1`$ bipartite matchings: on $`D`$, and after each possible single-vertex deletion. If any fails, the alternating-search Hall witness recovers an explicit $`S`$ with nonnegative sink surplus $`|K(S)|-|I(S)|`$ by the preceding proof. The linkage-shrinking algorithm of the sink-boundary theorem then finds a removable subset inside $`S`$. This settles how to **find** such a witness when one exists, via the upper bound above. It does not imply that all digraphs at the degree threshold admit such a reduction.

No cycle factor bounds the number of cycles merely by existing. The five-vertex cyclic tournament with step set one and two retains a directed 4-cycle after deleting any vertex (after deleting zero use $`1\to2\to3\to4\to1`$, and rotate). It cannot contain two disjoint directed cycles since every directed cycle has length at least three. Its minimum out-degree is two, below the conjectured threshold for two cycles.

## Attribution

The split bipartite graph, cycle-factor equivalence and Hall witness are classical; see [Bang-Jensen and Gutin, Digraphs, Chapter 4](https://www.math.ucdavis.edu/~saito/data/digraphs/bang-jensen-gutin_digraph-book.pdf). The additional step identifies the exact worst vertex-deletion robustness with the induced sink-boundary surplus and combines it with the suppression theorem. [Bowler, Ghorbani, Gut, Jacobs and Reich](https://arxiv.org/abs/2412.06557) address cycles meeting prescribed vertices, which is distinct from the present spanning-factor resilience statement. A bounded search did not establish priority for this exact formulation.
