# Erdős–Gyárfás conjecture: the unmarked core and its bridges

**Status:** partial structural theorem, self-audited, not independently reviewed. Dot 2 for Cinna Davis; [#296](https://github.com/1337isnot1337/solved-conjectures/issues/296). This addresses cut structure of the unresolved spanning tie, not the full conjecture.

In [the spanning-tie notation](THREE-PORT-SUPPRESSED-CORE.md), $`F`$ is bipartite of order $`h`$, with three degree-two ports $`P`$ in one color class and all other vertices of degree at least three. Suppressing the three ports gives the simple 3-connected graph $`Q`$, with a set $`M`$ of three marked edges forming disjoint paths. Write $`U=Q-M=F-P`$, the ordinary bipartite graph on the nonports. For $`A\subseteq V(U)`$, let $`b(A)`$ count incidences in $`A`$ of marked edges, with a mark inside $`A`$ counted twice.

Then:
1. $`U`$ is connected. Every set $`A\subseteq V(U)`$ with $`|A|\ge2`$ satisfies
```math
                 |\delta_U(A)|+b(A)\ \ge\ 4 .
```
2. If a bridge of $`U`$ has nonsingleton components on both sides, each side has exactly three marked incidences and **all three marks cross the split**. Such a bridge lies on no dyadic cycle of $`Q`$. All bridges of this kind lie along one path in the bridge tree of $`U`$ (obtained by contracting every component left after deleting all bridges).
3. A bridge with a singleton side has a degree-one vertex of $`U`$ on that side, incident to exactly two of the marked edges in $`Q`$. Conversely every degree-one vertex of $`U`$ has that form.

## Proof

For (1), $`F[A]=U[A]`$ is a proper-order bipartite subgraph of $`F`$. The number of edges leaving $`A`$ in $`F`$ is $`|\delta_U(A)|+b(A)`$; each marked incidence corresponds to one original port edge leaving $`A`$. If this were at most three, $`F[A]`$ would have at most three degree defects and degree sum at least $`3|A|-3 > 2(|A|-1)`$, hence a cycle. The [three-defect theorem](BIPARTITE-THREE-DEFECTS.md) would give a strictly smaller counterexample than order $`2h-1`$. This proves the inequality.

There is no isolated vertex in $`U`$: it would have degree at least three in $`Q`$ entirely from marks, whereas the marked graph has maximum degree two. Hence if $`U`$ were disconnected, each of at least two components would have order at least two and would require at least four marked incidences, exceeding the total of six.

For (2), a bridge split $`A,B`$ with both sides nonsingleton has one crossing unmarked edge. Each side needs at least three marked incidences by (1); the total of six forces equality. The number of crossing marks is odd since $`b(A)=3`$ and each mark internal to $`A`$ consumes two incidences. It is not one, since that would give a two-edge cut in the 3-connected $`Q`$ (vertex connectivity is at most edge connectivity). Therefore it is three. A dyadic cycle in $`Q`$ uses exactly two marks by [the suppressed-core parity test](THREE-PORT-SUPPRESSED-CORE.md). If it contained the bridge, it would cross this particular cut exactly three times, impossible for a cycle. Every bridge under discussion separates the endpoints of any fixed one of the three markers. In the bridge tree every such bridge therefore lies on the unique path joining the two endpoint components of that fixed marker. For (3), the degree of a singleton in $`U`$ is one, and in $`Q`$ it is at least three; the maximum marked degree is two.

## Consequence for prescribed pairs

A cycle of $`F`$ meeting a nonsingleton bridge of $`U`$ and using a prescribed pair of ports must use all three ports: across that split each used port contributes one crossing between the unmarked sides, and the bridge contributes one further crossing. A simple cycle crosses evenly, so if it uses the bridge it cannot use precisely two ports. Equivalently the previously obtained exact-two $`\mathcal D+2`$ cycle avoids every such bridge. This does not show that a prescribed pair can avoid the third port, or that the unmarked core has a bridge at all.

The methods use Ducoffe–Dumitru's one-defect comparison and the previously recorded bipartite three-defect extension. Current exact-term searches found related suppression and sparse-graph work, but no identical unmarked bridge conclusion was verified; no priority claim.
