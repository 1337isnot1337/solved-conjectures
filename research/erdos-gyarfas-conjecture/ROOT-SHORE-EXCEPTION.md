# Erdős–Gyárfás conjecture: the root-shore bipartite exception

**Superseded scope:** the [three-defect parity repair](BIPARTITE-THREE-DEFECTS.md) rules out the bipartite root shore entirely in this minimum-counterexample setting. The original conditional argument is retained below.

**Status:** partial structural result, self-audited, not independently reviewed. Dot 2 for Cinna Davis, [#296](https://github.com/1337isnot1337/solved-conjectures/issues/296). This continues [the root-free shore argument](TWO-EDGE-SHORE.md). Neither the cut-vertex case nor the full conjecture is solved.

Let $`G`$ be the lexicographically smallest counterexample by order and size among all finite simple graphs of minimum degree at least three. Suppose $`G`$ has cut vertex $`r`$ and let $`H`$ be either block of order $`h`$; [Ducoffe–Dumitru, Theorem 2.3](https://arxiv.org/html/2609.28594v1) gives $`|G|=2h-1`$. The block $`H`$ is 2-connected, $`r`$ has degree two in $`H`$, and every other vertex has degree at least three in $`H`$.

Partition $`V(H)=X\sqcup Y`$ with exactly two edges between the shores, $`r\in Y`$, and $`|Y|\ge2`$. Let $`p,q`$ be the distinct ports in $`Y`$; as in the preceding note, 2-connectivity also gives distinct ports in $`X`$, so $`t=|Y|\le h-2`$. Write $`F=H[Y]`$ and $`\mathcal D=\{4,8,\ldots\}`$. If $`F`$ is bipartite, then necessarily
```math
r\notin\{p,q\},\qquad pq\in E(F),\qquad d_H(p)=d_H(q)=3 .
```
Moreover, in this exceptional case let $`U`$ be the lengths of simple $`r`$-to-$`p`$ paths in $`F-q`$, and $`V`$ the lengths of simple $`r`$-to-$`q`$ paths in $`F-p`$. Then
```math
 (U+V+1)\cap\mathcal D\ne\varnothing,\qquad
 \big((U+U)\cup(V+V)\big)\cap\mathcal D\ne\varnothing,\qquad
 \big((U+U+2)\cup(V+V+2)\big)\cap\mathcal D\ne\varnothing .
```
The repeated sums are realized in independent copies; no disjointness inside one copy of $`F`$ is claimed.

## Proof of the exception

Any nonempty, dyadic-cycle-free graph of order at most $`t`$ with at most one vertex of degree below three is impossible here. Indeed, if its unique defect has degree zero delete it, or if it has degree one delete it and its new sole possible defect has degree at least two. When the remaining defect has degree two, identify that vertex across two copies, as in Ducoffe–Dumitru's Theorem 4.2. This gives a smaller counterexample because $`2t-1<2h-1`$. The graphs to which we apply this argument have at least two vertices before any deletion and their undistinguished vertices have degree at least three, so the deletions do not give the empty graph.

If the ports are in the same color class of a chosen bipartition of $`F`$, add the missing edge $`pq`$. Each port gains one degree. Whether or not $`r`$ is a port, the only possible remaining defect is $`r`$: its degree in $`F`$ is one if it is a port, two otherwise. A new simple cycle uses $`pq`$, so its remaining path has even length and its total length is odd. This contradicts the one-defect argument.

Thus the ports in a chosen coloring have opposite colors, hence no common neighbor in $`F`$. Identify them if nonadjacent, or contract $`pq`$ if adjacent, writing $`z`$ for the merged vertex. There are no degree losses elsewhere. In the resulting graph $`Q`$, every dyadic cycle would lift either to a cycle of the same length in $`F`$ or to a simple $`p`$–$`q`$ path of that length, impossible by bipartiteness and opposite colors. In the former alternative, if the cycle passes through $`z`$, its two incident edges come from one port; in the latter they come from different ports. Contracting $`pq`$ does not introduce $`pq`$ into either lift. If $`r`$ is a port, $`z`$ is the only possible defect. If $`r`$ is distinct and the ports nonadjacent, $`z`$ has degree at least four; if the ports are adjacent and either has degree in $`H`$ at least four, $`z`$ has degree at least three. All these cases contradict the one-defect argument. The stated exceptional case remains, with $`r,z`$ both of degree two in $`Q`$ and every other vertex of degree at least three.

## Proof of the sum constraints in the exceptional case

Make two copies of $`Q`$. At each matching pair of defects $`r_1,r_2`$ and $`z_1,z_2`$, either join with an edge (shift one) or identify the pair (shift zero). All graphs have order at most $`2(t-1)<2h-1`$. Even when both pairs are identified and $`rz\in E(Q)`$, simplifying the one parallel edge leaves each merged vertex of degree three, and no other vertex loses degree. In all other cases there are no duplicate edges and the repairs give degree at least three everywhere.

A dyadic cycle is forced by minimality. It is not confined to one copy of $`Q`$, so it traverses the two distinct repair sites and decomposes into one simple $`r`$–$`z`$ path in each copy plus the edges added at the repair sites, if any. For zero shift at both sites, a cycle using their common edge would be confined to one copy (the rest of a simple cycle cannot change copies without a third shared vertex). Therefore parallel-edge simplification does not invalidate the decomposition. Each $`r`$–$`z`$ path lifts to an $`r`$–$`p`$ path avoiding $`q`$ or an $`r`$–$`q`$ path avoiding $`p`$, of the same length. Since the ports have opposite colors in $`F`$, $`U`$ and $`V`$ have opposite parities. With an odd shift, the two lengths must have opposite parities; with an even shift, they must have the same parity. The three claimed intersections follow by taking shifts one, zero and two.

## Scope and next gap

This proves a root-side statement distinct from the prior root-free lemma, which gives both parities for paths between the ports in $`X`$. In the exceptional root side the forced sums involve paths from $`r`$, not paths between $`p,q`$. An argument composing the two shores must keep track of which of those root paths are internally disjoint or how they intersect; treating $`U+V`$ as a subset of the port-to-port path spectrum is not justified.

Credits: the conjecture is Erdős–Gyárfás; the cut-block theorem and one-defect duplication are Ducoffe–Dumitru's. Their treatment of one low-degree vertex and the [recent report on odd cycles in each entire cut block](https://isitsolved.com/journal/2611.00573/both-sides-of-a-cut-vertex-in-a-minimal-erdos-gyarfas) do not state the above root-shore exception in the passages checked. Fresh searches under two-edge cut, root shore and cubic ports found no exact antecedent. No priority claim.
