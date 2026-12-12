# A limit of the correspondence-colouring approach to Erdős 567(iii)

We examine the [12 December attempt](https://github.com/1337isnot1337/solved-conjectures/issues/1390#issuecomment-7650216000) to extend a blue embedding in a complete graph whose red graph $`R`$ avoids $`H_5`$, the one-edge subdivision of $`K_4`$. The question is whether every opponent with $m$ edges and no isolates embeds in blue on $`O(m)`$ vertices. The argument below gives no improvement to the [existing degree split](common-pages.md#3-embed-the-core-first).

## What the embedding requires

Fix a blue embedding of a core of the opponent. Let $J$ be the graph induced by the remaining vertices. For each $u$ in $J$, take a list $`A_u`$ of unused host vertices blue-adjacent to the images of all its neighbours in the core. Make one part of the conflict graph for each $u$, with vertices $`(u,x)`$ for $`x\in A_u`$. Between distinct parts put an edge exactly when

```math
x=y \quad\text{or}\quad
\bigl(uv\in E(J)\ \text{and}\ xy\in E(R)\bigr).
```

An independent choice of one vertex per part is precisely an injective blue extension using these lists. The equality conflicts matter even for nonadjacent vertices of $J$.

[Anderson, Dhawan and Kuchukova, *Coloring locally sparse graphs*, v5, Definition 1.9 and Theorem 1.13](https://arxiv.org/pdf/2402.19271v5#page=3) require the edges between each two parts to form a matching (CC3). One may take the underlying graph on the parts to be complete to allow equality conflicts. This leaves the matching requirement intact.

Already for $`J=K_2`$, take disjoint lists containing $x$ on one side and $y,z$ on the other, with red edges $xy,xz$ and all other edges blue. The red graph is a forest, the lists can be padded arbitrarily with red-isolated vertices, and the conflict graph is triangle-free. Yet one choice conflicts with two choices in the opposite part. Decomposing those edges into matchings and retaining just one loses a forbidden pair. Thus even a small maximum degree of $J$ and locally sparse conflicts do not justify the direct application.

## A sufficient extra condition

Suppose the lists are pairwise disjoint and the red edges across the lists of every edge of $J$ form a matching. Then the conflict graph is a correspondence cover over $J$ and has maximum degree at most $`\Delta(J)`$. Projection to the host is injective, so the conflict graph is isomorphic to a subgraph of $R$.

Every neighbourhood in $R$ is $`K_{2,2}`$-free. Indeed, a four-cycle $`a b c d a`$ in the neighbourhood of $w$ gives the four branch vertices $`w,a,b,d`$, with the edge $bd$ replaced by $`b c d`$. Extra edges do not matter. The same local restriction therefore holds for the conflict graph under these additional list assumptions.

For fixed $`\varepsilon>0`$ and sufficiently large integer $`D\ge\Delta(J)`$, [Theorem 1.13, p. 5](https://arxiv.org/pdf/2402.19271v5#page=5) with $`s=t=2`$ and $`k=1`$ now gives an extension if each list has size at least

```math
\frac{(4+\varepsilon)D}{\log D}.
```

This is a conditional use of the cited theorem. Disjointness alone would require at least the sum of these list sizes in unused host vertices. No construction here supplies that budget and the matching property for general opponents. Moreover, the [greedy deletion order](common-pages.md#3-embed-the-core-first) controls the number of already embedded neighbours at each step, which need not bound $`\Delta(J)`$. The linear Ramsey question remains open. This is a written check of the approach, without independent review or Lean verification.
