# Completing a subcubic spanning tree to an exact walk

14 December 2026. [Chvátal’s toughness conjecture #390](https://github.com/1337isnot1337/solved-conjectures/issues/390), companion to [Hall padding](HALL-PADDING.md). The result concerns repeated visits on a skeleton, not Hamiltonicity of the underlying tough graph. Written self-audit; no independent review, formalization, or priority claim.

## Statement

For every integer k at least two, every (2k-1)/(2k-3)-tough finite simple graph on at least three vertices admits a closed spanning walk visiting each vertex exactly k times. In particular, every 3-tough graph admits an exact two-visit walk. More precisely, the underlying edge-multiplicity graph may be chosen to contain one copy of every edge of any supplied subcubic spanning tree.

Throughout, edge multiplicities are unrestricted, but loops and edges absent from the input graph are forbidden. A connected exact walk is equivalent to a supported connected multigraph with degrees 2k. No component or cut with zero surviving vertices is treated as nonempty.

## Exact residual certificate

Suppose a finite simple skeleton J has positive integer residual demands b(v). A multiset of its edges giving degree b(v) exists if and only if all D contained in V(J) satisfy
```math
\sum_{v\in D}b(v)
\ge
\sum_{v\in I(J-D)} b(v)
+
\sum_{\substack{C\text{ component of }J-D\\\lvert V(C)\rvert\ge2}}
\left(\sum_{v\in V(C)}b(v)\bmod 2\right),
```
where I denotes the isolated vertices. To prove this, replace each v by an independent set of b(v) clones and each edge by a complete join of its endpoint fibres. A perfect matching is exactly a multiset with the required degrees: assign distinct stubs in every fibre, and conversely project each matched clone pair to its original edge.

Delete all clones at vertices of D. In a surviving nontrivial component of J-D, its clone graph is connected: every original vertex has a surviving neighbor, through which clones of that vertex connect; a path in the original component then connects the fibres. An isolated surviving original vertex has only singleton clone components. This gives the displayed right hand side as the number of odd components after full-fibre deletion, and proves necessity by Tutte’s 1-factor theorem. For a general clone cut, take D to be the fully deleted fibres first. The remaining partial deletions leave every other fibre nonempty, so they do not split a nontrivial original component’s clone graph. Each such deletion can increase its odd component count by at most one, and deletions from singleton-original fibres only lower the count. Thus the extra odd components never exceed the extra deleted clones. The displayed inequalities suffice for all clone cuts, so Tutte gives a perfect matching.

## Applying the certificate

First suppose that J is noncomplete and q-tough with q at least (2k-1)/(2k-3). By Sein Win’s spanning tree theorem, J has a subcubic spanning tree T. Indeed J is 1-tough, and it meets the theorem’s required inequality c(J-S) at most |S|+2 for every S. Set b(v)=2k-d_T(v). The demands are positive, their sum is even, and they lie between L=2k-3 and U=2k-1.

If J-D has at least two components, the right hand side of the certificate is at most U times that count; the left hand side is at least L|D|, at least Lq times the count, at least the right hand side. If J-D has one component of order at least two, the right hand side is at most one, paid by any nonempty D. At D empty it is zero by parity of the total demand. If J-D is a singleton, the left hand side is at least L times n-1. A noncomplete graph has a pair of nonneighbors and deleting all other n-2 vertices leaves two components, so q is at most (n-2)/2 and n-1 is at least U/L. This covers the singleton demand. The empty survivor case has zero demand.

Adding a feasible residual multiset to the one-copy tree gives the claimed even regular connected graph, which has an Euler tour. For a complete graph and any supplied subcubic tree, if n-1 is at least U/L the same argument works because the multi-component case for J-D never occurs. The remaining complete case is k=2, n=3: any tree is a path and residual demands are 3,2,3 in path order, realized by endpoint pair multiplicity two and each other pair multiplicity one. Thus the precise tree-preservation statement also holds for complete graphs.

## Sharpness for preserving an arbitrarily supplied tree

The sufficient toughness ratio is best possible for the tree-preservation assertion. Fix any q between 1 and the ratio, strict at the upper endpoint. Choose a large integer m and let d be the ceiling of q(m+1), so Ld is strictly less than Um. Let J be the join of a clique D of size d with a disjoint union of m independent vertices and an additional clique of size d+2-m. This additional clique is nonempty. Every cut deleting fewer than all D leaves a universal vertex, while deleting all D leaves at most m+1 components, attained by D alone. Hence the toughness is d/(m+1), at least q.

As the supplied tree T, place the vertices of D on a path, attach two leaves at each endpoint and one at every internal vertex, and use all d+2 outside vertices as leaves. The stated tree exists because the joining edges are complete. Each vertex of D has demand L and each independent leaf has demand U. The D inequality in the certificate already requires at least Um, more than Ld. This tree cannot be completed. This does not obstruct a different tree or an exact walk in J: it makes the choice of tree, rather than this worst-case residual bound, essential if the threshold is to be reduced.

### The remaining tree-selection cut

For the constant target 2k and a subcubic tree T, the exact residual inequality can also be written as
```math
k(\lvert D\rvert-\lvert I(J-D)\rvert)\ge
e_T(D)+\sum_{\substack{C\text{ component of }J-D\\\lvert V(C)\rvert\ge2}}
\left\lceil e_T(C,D)/2\right\rceil .
```
Indeed the demand parity in a component is the parity of the number of tree edges leaving it. The tree-degree terms at isolated vertices then cancel the matching incidences on the D side; each remaining component contributes one half of its incidence count rounded up. In the k=2 case, a 2-tough skeleton cannot violate this inequality at a cut with at most half its components isolated: putting c=c(J-D) and i=|I(J-D)|, twice the right hand side is at most 3|D|+c-2i, which is at most 4|D|-4i when |D|≥2c and i≤c/2. If every component is isolated, the right hand side is only e_T(D), at most |D|, and it also passes by 2-toughness. Thus the genuine choice-of-tree problem at toughness two is confined to cuts with a majority of isolated vertices but at least one nonsingleton component. The sharp caterpillar example belongs to precisely this class. This does not establish the existence of a good tree simultaneously for these cuts.

## Consequences and attribution

An identical rooted-block assembly of the [stated form](PORT-SUBSTITUTION.md) over a 3-tough skeleton is Hamiltonian whenever its terminal spectrum contains any integer at least two. Thus for a 3-tough skeleton, a non-Hamiltonian identical-block assembly must have empty spectrum, or singleton spectrum {1}, in which case the assembly is Hamiltonian exactly when the skeleton is. These statements do not exclude weak skeletons made tougher by the replacement, or the strongly heterogeneous setting.

With [Chvátal’s split-family obstruction](EXACT-SPLIT-WALKS.md), for all k at least two the infimum of toughness sufficient for a uniform exact k-visit walk lies between 1+1/(2k) and 1+2/(2k-3). This is an all-parameter comparison, not a claim of the sharp threshold and not a new target conjecture.

[Jackson–Wormald (1990), §2, Theorem 2.3](https://ajc.maths.uq.edu.au/pdf/2/ocr-ajc-v2-p135.pdf) state Win’s theorem and explain the exact-walk interpretation through independent blowups. The matching theorem is [Tutte, 1947](https://doi.org/10.1112/jlms/s1-22.2.162). [Hasanvand (2022)](https://doi.org/10.1016/j.disc.2022.112998) proves bounded walks, not the uniform exact counts used here. [Chen–Tang](https://arxiv.org/abs/2612.16583) report that every 2-tough graph is fractionally Hamiltonian; that rational certificate is not an integer degree-four completion. Exact-title and terminology searches for exact walks, connected regular spanning multigraphs, independent-fibre blowups and prescribed-tree completions found no identical theorem statement. Both classical inputs must be credited; this is not a priority certification.

The [replay](check_tutte_padding.py) compares the projected certificate to ordinary perfect matching on the physical clone graph, including mixed parities, isolated original components and negative controls.
