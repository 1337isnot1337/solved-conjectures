# Which stars attain the ordinary Ramsey lower bound?

Let $S_\ell^r$ be the $r$-uniform star with $\ell$ edges. The edges share a center and are otherwise disjoint. Fix $\ell,t\ge2$. Write $R$ for the ordinary $t$-color Ramsey number of this star and $C=\chi(S_\ell^r,t)$ for its chromatic Ramsey number. In the [terminology of Gyárfás, Riasanovsky and Sherman-Bennett](https://users.renyi.hu/~gyarfas/Cikkek/176_disc_10594.pdf#page=4), the star is $t$-good if

```math
C=L,\qquad L=1+\left\lceil\frac{R-1}{r-1}\right\rceil.
```

The lower bound $C\ge L$ comes from the complete $r$-uniform host on $R-1$ vertices. The authors ask whether it can fail to be sharp for trees.

**Theorem.** For every even $r\ge4$, the star $S_\ell^r$ is $t$-good exactly when $t=\ell=2$. More precisely, let $d=t(\ell-1)$. Then

```math
\begin{aligned}
 C &= d+2 &&\text{if at least one of }t,\ell\text{ is odd},
 \\ d+1 &\le C\le d+2 &&\text{if both are even}.
\end{aligned}
```

Thus the gap $C-L$ is unbounded even for fixed $r$ and fixed $\ell$. We do not determine $C$ in all cases of the second line.

## Lifting the uniformity

Suppose a $q$-uniform hypergraph $F$ of chromatic number $m\ge2$ has a $t$-edge-coloring with no monochromatic $S_\ell^q$. For any $s\ge1$ there is a $qs$-uniform host of chromatic number $m$ with no monochromatic $S_\ell^{qs}$ in some $t$-edge-coloring.

Take $(s-1)t(m-1)+1$ disjoint copies of the colored $F$. Form each new edge by taking one old edge in each of $s$ distinct copies, always with the same edge color. Give the union that color. Its parts can be recovered by intersecting it with the copies.

If the new host had a monochromatic star centered at $x$, restrict its edges to the copy containing $x$. These restrictions are old edges of its color, all containing $x$. Any two meet only at $x$ and are distinct since $q\ge2$. This gives the forbidden old star.

Repeat a proper $m$-coloring on all copies for the upper bound on vertex chromatic number. Conversely, any $(m-1)$-coloring gives at least one monochromatic old edge in every copy. Record the edge color and its common vertex color. There are at most $t(m-1)$ possible records, so some record occurs in $s$ distinct copies, giving a monochromatic new edge.

By the [vertex deletion argument](PROOF.md#chromatic-ramsey-consequence) this also proves

```math
\chi(S_\ell^{qs},t)\ge\chi(S_\ell^q,t).
```

For clarity, every attainable smaller chromatic number down to two inherits the avoiding coloring. Missing edge colors can be supplied on disjoint isolated edges since $\ell\ge2$.

## Applying the lift to graphs

The general upper bound $C\le d+2$ is Proposition 6 of the paper. In a greedy vertex coloring, witnesses for distinct forbidden colors meet only in the vertex being colored. At most $\ell-1$ such witnesses can have each edge color, so at most $d$ vertex colors are forbidden.

For a graph, avoiding the star means that every vertex has degree at most $\ell-1$ in each edge color. We use the following complete graphs.

- If $d$ is odd, partition the pairs of $K_{d+1}$ into $d$ perfect matchings by the [round-robin construction](PROOF.md#all-parameters). Group them into $t$ classes of $\ell-1$ matchings.
- If $d$ is even and $\ell$ is odd, label the vertices of $K_{d+1}$ by residues modulo $d+1$. For each $1\le j\le d/2$, the pairs with difference $\pm j$ form a spanning graph of degree two. These graphs partition the pairs. Group them into $t$ classes of $(\ell-1)/2$ graphs.
- If $t,\ell$ are both even, take the $d-1$ perfect matchings of $K_d$. Put $\ell-1$ in each of the first $t-1$ classes and $\ell-2$ in the last. An empty last class is harmless. For $d=2$ the single pair itself is the perfect matching.

The lift with $q=2$ and $s=r/2$ now gives hosts of chromatic number $d+1$ in the first two cases and $d$ in the last, proving the stated bounds.

## Comparing the two Ramsey numbers

Set $a=(t-1)(\ell-1)$. In a complete $r$-uniform hypergraph on $1+\ell(r-1)+a$ vertices, fix a vertex $x$. Give every $(r-1)$-set off $x$ the color of its extension by $x$. By [Alon, Frankl and Lovász, Theorem 1.1](https://web.math.princeton.edu/~nalon/PDFS/Publications/The%20chromatic%20number%20of%20Kneser%20hypergraphs.pdf#page=2), among the $\ell(r-1)+a$ remaining vertices there are $\ell$ pairwise disjoint such sets of one color. Adjoining $x$ gives the star. Consequently

```math
R\le 1+\ell(r-1)+a,\qquad
L\le 1+\ell+\left\lceil\frac{a}{r-1}\right\rceil.
```

Since $d=a+\ell-1$, in the first two cases $C-L\ge a-\lceil a/(r-1)\rceil$. This is positive because $a\ge2$ and $r-1\ge3$. In the both-even case the estimate loses one. Unless $t=\ell=2$, we have $a\ge3$ and $a-\lceil a/3\rceil\ge2$, so the gap remains positive.

Finally let $t=\ell=2$. An avoiding two-edge-coloring makes the one-intersection graph bipartite. If it has an edge, [Blázsik and Lemons, Theorem 1.4](https://arxiv.org/pdf/2406.12118v1#page=2) gives a proper vertex two-coloring. If it has no edges, the same follows by the greedy argument with at most one forbidden color. Thus $C\le3$. Since the star needs $2r-1$ vertices, $R\ge2r-1$ and $L\ge3$, proving equality.

## Scope and checks

This settles the existence of trees failing the paper’s lower-bound equality and classifies the stars in even uniformities at least four. The two-edge case with odd $t$ is the [one-intersection counterexample](PROOF.md). The proof makes no claim that all acyclic graphs or all odd-uniform trees have been classified.

The [source audit](AUDIT.md) also applies here. A follow-up search on 12 December 2026 covered the journal proof and preprint, their citations, “chromatic Ramsey” with stars and trees, $t$-goodness, the source identifiers and authors, and the same project and registry checks. The [similarly titled work on stars](https://arxiv.org/abs/2512.16599) uses subsets of edge colors in complete graphs. The graph decompositions and the matching theorem are existing tools. The step used here is the preservation of chromatic number and star avoidance under the lift. No preceding proof of this star classification was located in the material checked. The search was bounded and the proof has only been self-checked.
