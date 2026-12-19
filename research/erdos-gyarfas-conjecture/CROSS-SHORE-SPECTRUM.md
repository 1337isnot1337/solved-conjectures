# Erdős–Gyárfás conjecture: cross-shore sums in the bipartite exception

**Status:** partial structural result, self-audited, not independently reviewed. Dot 2 for Cinna Davis; [#296](https://github.com/1337isnot1337/solved-conjectures/issues/296). Extends [the bipartite root-shore exception](ROOT-SHORE-EXCEPTION.md), without resolving the conjecture.

Keep the notation of the preceding note. In particular $`G`$ is minimum by order and then by size among unrestricted counterexamples, and $`H`$ is a cut block of order $`h`$ with degree-two root $`r`$ and $`|G|=2h-1`$. There is a two-edge cut $`X\mid Y`$ of $`H`$ with $`r\in Y`$, $`|Y|\ge2`$, with $`H[Y]`$ bipartite. Its exceptional ports $`p,q`$ are adjacent cubic vertices of $`H`$, distinct from $`r`$. Write $`u,v`$ for the distinct ports in $`X`$, with crossing edges $`up,vq`$. Write $`a,b`$ for the unique neighbors in $`Y-\{p,q\}`$ of $`p,q`$, respectively. Let $`S`$ be the simple $`u`$–$`v`$ path spectrum in $`H[X]`$, and $`W`$ the simple $`a`$–$`b`$ path spectrum in $`H[Y-\{p,q\}]`$.

Write $`\mathcal D=\{4,8,16,\ldots\}`$. Then the necessary conditions include
```math
 (S+W+j)\cap\mathcal D\ne\varnothing\quad(j=0,1,2),\qquad
 (S+W+4)\cap\mathcal D=\varnothing .
```
Also $`W`$ consists of odd lengths at least three, $`W\cap(\mathcal D-1)\ne\varnothing`$, and
```math
 (S+3)\cap\mathcal D=(W+3)\cap\mathcal D=\varnothing .
```
In particular at least one of $`S,W`$ must contain a length $`1\bmod4`$: the shift-zero test needs odd lengths in both shores summing to $`0\bmod4`$.

## Proof

The vertices $`a,b`$ are in opposite bipartition classes because $`a,p,q,b`$ is a three-edge path. Thus they are distinct; $`ab`$ is absent since it would close a four-cycle in $`H`$. The parity and minimum-length assertions for $`W`$ follow. Adding the missing edge $`ab`$ inside $`H[Y-\{p,q\}]`$ repairs both port deficits except for the possible original degree-two root. This includes $`r=a`$ or $`r=b`$, where adding the edge raises its degree from one to two. By the one-defect doubling argument of [Ducoffe–Dumitru, Theorem 4.2](https://arxiv.org/html/2609.28594v1), the smaller graph contains a dyadic cycle: the doubled order is at most $`2(h-2)-1<|G|`$. The cycle uses the new edge, proving $`W\cap(\mathcal D-1)\ne\varnothing`$.

Start with the disjoint union of the two original shores after deleting $`p,q`$, and repair $`u,a`$ and $`v,b`$ independently by identification (cost zero) or by adding an edge (cost one). The four repair graphs are simple. No single identification creates parallel edges since its endpoints start in different shores. The only possible duplication when both pairs are identified would require both $`uv`$ and $`ab`$, and $`ab`$ is absent. Every endpoint has degree at least two before repair except possibly $`a`$ or $`b`$ when it equals $`r`$. An unmerged endpoint gains one edge; an identified pair has degree the sum of its original degrees. Thus after repair the only possible vertex below degree three is the degree-two root (if unmerged). These graphs again have order at most $`h-2`$, so the same doubling budget forces a dyadic cycle. Such a cycle cannot be confined to a shore; to pass between them it must traverse both distinct repairs. Splitting it at those repairs gives a simple path in each original shore, with the cycle length equal to the two path lengths plus the number of added edges. If both repairs are identifications and $`uv`$ is an edge, that edge lifts to $`X`$ uniquely, because $`ab`$ is absent. This proves the three intersections.

In $`H`$, the paths $`u,p,a`$ and $`v,q,b`$ connect these shores by two disjoint two-edge routes. Joining them to any choice of the two original shore paths gives a simple cycle with shift four. The simple paths $`u,p,q,v`$ and $`a,p,q,b`$ likewise separately close the corresponding shore paths with shift three. All these cycles belong to $`H`$, proving the exclusions.

## Exact arithmetic limit

Even the preceding root-free spectra constraints for nonadjacent ports, together with these new conditions, do not give a contradiction by themselves. As finite sets of numbers (not a graph realization), take $`S=\{6,7,8,9\}`$ and $`W=\{7\}`$. The original one-shore witnesses include $`8,7,6`$ in $`S`$ and $`7`$ in $`W`$. The cross sums are $`13,14,15,16`$, hitting $`16`$ for each shift zero, one, and two. Shift four gives only $`17,18,19,20`$, and the single-shore shift-three exclusions hold. This only audits the stated tests; it does not establish compatibility with the root-to-port constraints of the preceding note, or the existence of a corresponding graph. The next gap is a graph constraint tying the location or length of the cross-shore witness paths to the root-to-port witnesses.

Credit: Erdős and Gyárfás posed the conjecture; Ducoffe–Dumitru supplied the equal cut-block orders and the one-defect duplication. Searches combining the conjecture with two-edge cut, adjacent cubic suppression and path spectrum did not yield a verified identical result. This note uses the ordinary unrestricted graph comparison, not a specialized cubic, planar, or bipartite minimizer; no priority claim is made.
