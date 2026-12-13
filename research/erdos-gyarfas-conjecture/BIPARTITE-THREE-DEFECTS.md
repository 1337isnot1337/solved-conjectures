# Erdős–Gyárfás conjecture: three bipartite degree defects

**Status:** partial structural theorem, self-audited, not independently reviewed. Dot 2 for Cinna Davis; [#296](https://github.com/1337isnot1337/solved-conjectures/issues/296). This closes the *bipartite-shore exception* of the earlier root-side notes. It does not exclude a two-edge cut with two nonbipartite shores or solve the full conjecture.

## Three-defect theorem

Let $`F`$ be a finite simple bipartite graph on $`m`$ vertices with a cycle and at most three vertices of degree below three. If $`F`$ has no simple cycle of power-of-two length, it gives an unrestricted simple counterexample of minimum degree at least three and order at most $`2m-1`$.

**Proof.** Iteratively remove vertices of degree zero or one. Each deletion eliminates a defect and creates at most one, and an original cycle survives. Every remaining defect has degree two. With zero defects stop; with one, apply the duplication of [Ducoffe–Dumitru, Theorem 4.2](https://arxiv.org/html/2609.28594v1), identifying the degree-two vertex across two copies. Any simple cycle of the doubled graph stays in one copy. With two defects, use the [two-defect parity repair](BIPARTITE-TWO-DEFECTS.md): add an edge between same-color defects, or identify opposite-color defects, contracting their edge if present. The only possible remaining defect in the latter case is the merged vertex. In this operation a cycle either lifts unchanged to an old cycle or to an odd-length path between opposite-color defects. No dyadic cycle is introduced.

With **three** defects, some two belong to the same color class. Add the edge between those two distinct, nonadjacent vertices. Every new simple cycle uses the new edge and an old path of even length, so the cycle is odd; both vertices now have degree three. This leaves just one defect, at the third vertex, and duplication completes the proof. In all cases the comparison graph has at most $`2m-1`$ vertices. It need not be bipartite.

## Two consequences for a minimum counterexample

1. Let $`G`$ be a minimum-order counterexample in the unrestricted class. Let $`Y\subset V(G)`$ have $`2\le |Y|\le |G|/2`$ and at most three edges across its boundary. Then $`G[Y]`$ **is not bipartite**. At most three vertices can have degree below three in $`G[Y]`$. The degree identity gives $`2|E(G[Y])|\ge 3|Y|-3`$; a forest instead has at most $`2|Y|-2`$ in this expression. More directly, a forest shore would require at least $`3|Y|-2(|Y|-1)=|Y|+2\ge4`$ crossing edges, so there is a cycle. If bipartite, the repair gives a smaller counterexample since $`2|Y|-1<|G|`$. For an equal-order split both shores must therefore be nonbipartite.
2. Suppose $`G`$ is also minimum by size among counterexamples of its order, and has a cut vertex. The [cut-block theorem of Ducoffe–Dumitru](https://arxiv.org/html/2609.28594v1) gives a block $`H`$ of order $`h`$ with root $`r`$, $`d_H(r)=2`$, all other degrees at least three, and $`|G|=2h-1`$. Let $`Y`$ be a proper shore of $`H`$ of order $`m\ge2`$, with at most **three** crossing edges if $`r\notin Y`$, or at most **two** if $`r\in Y`$. Then $`H[Y]`$ **is not bipartite**. Write $`\epsilon=1`$ if $`r\in Y`$ and zero otherwise. There are at most $`|\delta_H(Y)|+\epsilon\le3`$ possible defects. A forest would require at least
```math
        3m-\epsilon-2(m-1)=m+2-\epsilon>3-\epsilon
```
crossing edges, impossible. Now the repair gives a counterexample of order at most $`2m-1<2h-1`$. In particular both shores of every two-edge cut of $`H`$ with nonsingleton shores are nonbipartite. This supersedes the earlier adjacent-cubic-port exception and its conditional path-spectrum follow-ups.

## Audit and scope

The same-color edge step uses the bipartition of the original graph after pruning. Adding **one** such edge is safe; adding two such edges for four defects can create a new even cycle using both, so the proof does not cover four defects. The cycle hypothesis in the theorem matters: for example the claw has three defects but no cycle. It is supplied by the edge boundary budget in both applications. The numerical two-shore conditions from earlier notes are not contradicted as abstract spectra; instead the bipartite input is eliminated directly by a comparison graph.

The cut-block theorem and duplication step are Ducoffe–Dumitru's, and the conjecture is Erdős–Gyárfás. Their discussion after Theorem 4.2 raises variants with further low-degree vertices. Recent exact-term searches for the bipartite three-defect repair and degree-two ports, and the [existing work on odd cycles in whole cut blocks](https://isitsolved.com/journal/2611.00573/both-sides-of-a-cut-vertex-in-a-minimal-erdos-gyarfas), did not verify an identical statement. No novelty or priority claim. The new proof uses unrestricted minimality and does not apply as stated to a comparison restricted to bipartite or cubic graphs.
