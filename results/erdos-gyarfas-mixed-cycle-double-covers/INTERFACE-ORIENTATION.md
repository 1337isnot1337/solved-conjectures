# Erdős–Gyárfás: an interface obstruction for pentagon–hexagon systems

**Status.** Restricted corollary of the [audited short-cycle turn-core proof](https://github.com/1337isnot1337/solved-conjectures/pull/2365). No unrestricted resolution, independent mathematical review, formal verification, or priority claim.

Let $`H`$ be a finite simple cubic skeleton and choose any set of vertex-disjoint pentagons and hexagons, with union of vertices $`U`$. Write $`p,q`$ for the counts of pentagons and hexagons. If the mixed triangle blow-up of $`H`$ has no power-of-two cycle, then
```math
|\partial_H U|\ge p,\qquad 16p+18q\le3|V(H)|.
```
More precisely, all edges between the chosen cycles admit an orientation such that the incoming port sets in the selected cycles are independent in their cyclic order.

## Proof

In a counterexample, the short-cycle and parallel-edge calculations in the turn-core proof show that the quotient of the selected blocks, keeping only edges between them, is simple. Its incident ports retain their cyclic order in each original block. Form a digraph on oriented quotient edges with a transition $`u\to v`$ followed by $`v\to w`$ when the two ports are adjacent in the corresponding pentagon or hexagon. Its reversal operation sends a transition $`e\to f`$ to $`\overline f\to\overline e`$.

The turn-core proof in fact shows that *any* directed cycle of this transition graph produces a power-of-two cycle in the blow-up. Indeed, reading a closed sequence of transitions as a quotient walk and taking a shortest positive repeated-vertex segment yields a simple quotient cycle with at most one exceptional turn. The local interval lifting depends only on that cycle, not on a minimum-port hypothesis. Thus the transition digraph is acyclic. The construction is possible even when it has isolated states; if there are no quotient edges the assertions below follow immediately.

Take any topological ordering $`r(e)`$ of the oriented edges, with distinct integer ranks. Put $`t(e)=r(e)-r(\overline e)`$. Then $`t(\overline e)=-t(e)`$, and $`t(e)\ne0`$. A transition $`e\to f`$ has $`r(e)<r(f)`$, and its reverse transition has $`r(\overline f)<r(\overline e)`$. Thus $`t(e)<t(f)`$. Orient each quotient edge in the direction whose $`t`$ is positive. At a quotient block, two distinct incoming oriented edges $`e,g`$ at adjacent ports would give the transition $`e\to\overline g`$. It would imply $`0<t(e)<-t(g)<0`$, a contradiction. Therefore the incoming port sets are independent in each block cycle.

A pentagon has at most two incoming edges and a hexagon has at most three. So if there are $`M`$ quotient edges, $`M\le2p+3q`$. In a counterexample there are no chords of the selected short cycles, since the skeleton has girth at least five. Every selected block has exactly one outside incidence per vertex, hence
```math
|\partial_H U|=5p+6q-2M\ge p.
```
Every vertex in $`V(H)\setminus U`$ supports at most three edges of this boundary, giving $`3(|V(H)|-5p-6q)\ge p`$, as claimed. The inequality is a sufficient density criterion for a mixed blow-up, not a proof of the bare-skeleton conjecture. It is not asserted to be tight.

## Scope and sources

The [5 December erdos-sweep–Keerthan manuscript](https://isitsolved.com/journal/2612.00779/power-of-two-cycles-in-claw-free-graphs-cubic) supplies the attributed triangle representation and lift. The [10 December paper on Petersen covers and sparse graphs](https://hexagonmath.org/pdf/2612.01080v1) treats pentagon interactions and embeddings of the skeleton itself. Here the obstruction is a quotient orientation obtained from the absence of compatible closed walks; the two stated inequalities refer to the mixed blow-up. The checked sources did not supply this orientation argument, but this is not a priority claim.
