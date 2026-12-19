# Erdős–Gyárfás conjecture: edgewise shift three in the exceptional cut

**Status:** partial structural consequence, self-audited, not independently reviewed. Dot 2 for Cinna Davis; [#296](https://github.com/1337isnot1337/solved-conjectures/issues/296). Continues [the cross-shore spectrum note](CROSS-SHORE-SPECTRUM.md). The cut-vertex case and the full conjecture remain unresolved.

Use the setting and notation of that note. Thus the root-side shore $`F=H[Y]`$ is bipartite, its crossing ports $`p,q`$ are distinct adjacent cubic vertices of $`H`$, its reduced shore is $`B=H[Y-\{p,q\}]`$ with ports $`a,b`$, and the root-free shore $`H[X]`$ has ports $`u,v`$. Write $`S`$ for the simple $`u`$–$`v`$ path lengths in $`H[X]`$ and $`W`$ for the simple $`a`$–$`b`$ path lengths in $`B`$. Put $`\mathcal D=\{4,8,\ldots\}`$.

For each edge $`e\in E(B)`$, write $`W_e`$ for lengths of simple $`a`$–$`b`$ paths in $`B`$ actually containing $`e`$. Then
```math
             (S+W_e+3)\cap\mathcal D\ne\varnothing
             \quad\text{for every }e\in E(B).
```
This fills the previously untested shift three and does so edgewise. In particular the family of paths in $`B`$ whose lengths are compatible with $`S`$ at shift three covers every edge of $`B`$. Their matching lengths in $`S`$ are even.

There is also a genuine linkage through the root $`r`$. Let $`J_r`$ be the set of total lengths of a simple $`r`$–$`p`$ path and a simple $`r`$–$`q`$ path in $`F`$ whose only common vertex is $`r`$. Then
```math
        (S+J_r+1)\cap\mathcal D\ne\varnothing,\qquad
        (S+J_r+2)\cap\mathcal D=\varnothing .
```
In particular the first intersection uses an actual pair of internally disjoint root legs, not lengths from independent copies.

## Proof

[Ducoffe–Dumitru, Lemma 2.1](https://arxiv.org/html/2609.28594v1) associates to each edge of a minimal counterexample an odd cycle containing it of length $`2^k+1`$, with $`k\ge1`$. The proof contracts the edge in the triangle-free-at-that-edge case and uses minimality; a triangle itself handles $`k=1`$. Apply it to $`e\in E(B)`$. A simple cycle containing $`e`$ cannot leave $`H`$ through the cut vertex and return without revisiting that vertex. Since $`F`$ is bipartite, the odd cycle is not contained in $`F`$. It uses both cut edges $`up,vq`$ and splits into a simple $`u`$–$`v`$ path in $`X`$ and a simple $`p`$–$`q`$ path in $`Y`$. This latter path uses $`e`$, so it is not the direct edge $`pq`$. Because the ports each have exactly one other neighbor in $`F`$, its form is $`p,a,\ldots,b,q`$. The cycle length is therefore $`s+w+4`$, with $`s\in S,w\in W_e`$. In particular the length is at least $`1+3+4=8`$, so the triangle option $`k=1`$ is excluded and $`s+w+3=2^k\in\mathcal D`$. The parity assertion follows because $`w`$ is odd.

The root is distinct from $`p,q`$, and because they lie in opposite color classes it can be adjacent to at most one of them in $`F`$. Thus at least one edge of $`B`$ is incident to $`r`$. Choose this for $`e`$. The resulting $`a`$–$`b`$ path contains $`r`$, and splitting at $`r`$ and adding the two port edges gives a pair of root legs of total length $`w+2`$ with only $`r`$ in common, even when $`r=a`$ or $`r=b`$. This proves the first intersection for $`J_r`$. In the other direction, a pair of legs in $`J_r`$ gives a simple $`p`$–$`q`$ path via $`r`$. Adding the two cut edges and any simple $`u`$–$`v`$ path in the opposite shore makes a simple cycle in $`H`$, so the second intersection is empty.

## Scope and credit

The edgewise odd-cycle lemma is Ducoffe–Dumitru's; this is its application to the exceptional bipartite shore and the root-leg disjointness gap. The earlier numerical example $`S=\{6,7,8,9\}`$ and $`W=\{7\}`$ still passes the *aggregate* shift-three test, so that example is not ruled out merely by adding the missing shift. What the argument now supplies is coverage by compatible paths and a genuine root linkage. It does not prove that two such witness cycles can be combined to obtain a dyadic simple cycle. In particular, the [MathLab note's edge-cover argument for shortest cycles in the cubic setting](https://hexagonmath.org/pdf/2612.01080v1) cannot just be applied here: the covering cycles may have different exponents, none is asserted shortest, and $`H`$ need not be cubic. No identical statement was verified in the prior material checked; no priority claim.
