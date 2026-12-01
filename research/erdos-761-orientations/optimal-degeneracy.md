# Optimal degeneracy for a high-girth orientation over an arbitrary host

**Partial result for Erdős 761.** Let $F$ be any finite simple graph of ordinary chromatic number $s\ge2$, and let $g\ge3$. There is a finite oriented graph $D$ whose underlying graph $J$ maps homomorphically to $F$, has girth greater than $g$, and satisfies

```math
\chi(J)=\vec\chi(D)=s,\qquad \mathop{\mathrm{degeneracy}}(J)=2s-2.
```

This degeneracy is the smallest possible for *any* orientation needing $s$ colours. Put $q=s-1$. If an undirected graph is $(2q-1)$-degenerate, insert its vertices in an order with at most $2q-1$ earlier neighbours each. At least one of $q$ colours occurs on at most one earlier neighbour. That colour can be assigned without closing a directed cycle. Thus every orientation is $q$-dicolourable.

The result realizes the full chromatic number on a graph above $F$ under a homomorphism. The construction adds vertices and incidences. It supplies no orientation of $F$ itself, which is the direction required in the full problem. The ordinary high-girth constructions of Tutte–Zykov type and their degree constraints are discussed by Bradač, Fox, Steiner, Sudakov and Zhang and by Kostochka and Nešetřil. [Recent treatment and original references](https://arxiv.org/abs/2601.15245)

## A step that forces an additional colour in a fibre

Start with an oriented graph $H$ of girth greater than $g$ mapping to $F$, with at least one vertex over every base vertex. Write $h=|V(H)|$. Build an extension from $N$ disjoint copies of $H$ and a new independent set. A new vertex over $x\in V(F)$ has a type given by a list of $k$ distinct vertices $u_1,\ldots,u_k$ of $H$, where $1\le k\le q$ and each $u_i$ maps to a neighbour of $x$. The type includes $x$. Take $M=\lceil CN\rceil$ new vertices of every type for a sufficiently large constant $C$ fixed before choosing $N$.

For each new vertex $z$, independently take a uniform ordered sample of $2k$ distinct copy indices from $[N]$. For each $i$, direct an arc from the copy of $u_i$ in position $2i-1$ of the sample to $z$, and from $z$ to the copy of $u_i$ in position $2i$. There are no other new edges. The resulting projection is a homomorphism of underlying graphs to $F$.

Put $\alpha=q^{-h}$. We need the following simultaneous property, retained after ensuring girth. For any type and any specification of $2k$ sets of copy indices, each of size at least $\alpha N/3$, there is a vertex of that type whose ordered sample hits the specified sets in the indicated positions. These sets may overlap. At each draw there remain at least $\alpha N/3-2q$ eligible indices, so the probability of a match is at least $p=(\alpha/4)^{2q}$ for $N$ large. The independent trials for a given type and a Chernoff bound give probability at most $\exp(-pM/8)$ of fewer than $pM/2$ matches. There are at most $2^{2qN}$ lists per type and finitely many types. Choose $C$ so that $pC/8>2q\ln 2+1$. With probability tending to one, all lists have at least $pM/2$ matches.

Make a bipartite incidence graph on the $N$ copies and the new vertices by joining each new vertex to each copy it touches. There is at most one such edge per pair by sampling without replacement. The expected number of incidence cycles of length at most $g$ is bounded independently of $N$. Indeed, for length $2j$ there are at most $N^j O(N)^j$ choices of the ordered distinct vertices. Each of the $j$ new vertices must hit two specified distinct copies, an event of probability at most $(2q)^2/(N(N-1))$. These events are independent for distinct new vertices. The constants can depend on $H,F,q,g$. Thus with probability tending to one there are at most $\sqrt N$ such cycles.

Choose a realization having both properties and delete one new vertex from each short incidence cycle. The simultaneous matching property survives. Any cycle in the underlying extension that uses a new vertex projects, on contracting the old copies, to a nonempty closed trail of length at most that of the original cycle. The incidence edges in the trail are distinct because each corresponds to exactly one actual edge. Such a trail contains a cycle. Consequently a short cycle could only lie entirely within a copy of $H$, where the girth assumption excludes it.

## Palette growth

For a colouring define the palette at $x$ to be the set of colours actually used on vertices above $x$. Suppose the extension has a $q$-dicolouring. Its restrictions to the $N$ copies of $H$ have at most $q^h$ distinct labelled colour patterns, so some set of at least $\alpha N$ copies has the same pattern. Let $P(x)$ be the palette at $x$ in that pattern.

There is a base vertex $x$ such that every colour of $P(x)$ occurs at some neighbour of $x$. Otherwise at each vertex we could choose a colour absent at all neighbours, yielding a proper $q$-colouring of $F$. For each distinct colour in $P(x)$ choose an old vertex $u_i$ of that colour from a neighbouring fibre in the common pattern. These witnesses define a type above $x$.

Fix a topological order of each entire colour class of the putative dicolouring. The copies of $u_i$ in the identical-pattern set have its assigned colour. Take an early half and a late half of these copies in that colour's order, each of size at least $\alpha N/3$ for large $N$. For each $i$ specify the late half for the incoming endpoint at $z$ and the early half for the outgoing endpoint. The simultaneous property supplies one new vertex meeting all these requirements. If $z$ had the colour of $u_i$, its two incident arcs for index $i$ would force the late endpoint to precede the early endpoint. Hence the colour of $z$ lies outside $P(x)$. All the old palettes occur in the extension, so the sum of its fibre palette sizes is at least one larger than the sum for the common pattern.

Start with one isolated vertex over each vertex of $F$. The initial sum is at least $|V(F)|$ for every $q$-dicolouring. At each step the conclusion applies to **every** possible dicolouring, using the inductive lower bound on the repeated old pattern. After $(q-1)|V(F)|+1$ steps, a $q$-dicolouring would require a sum greater than $q|V(F)|$, which is impossible. Every new vertex has at most $2q$ earlier neighbours if all new vertices follow the old copies. The constructed graph is therefore $2q$-degenerate inductively. Projection gives an ordinary $s$-colouring, and the proved orientation lower bound and greedy degeneracy bound give equality throughout.

## Consequences for sparse high-chromatic examples

Choosing the [near-antipodal net](near-bipartite-orientations.md) for $F$ gives further simultaneous properties. For any $\epsilon>0$, the fractional chromatic number of $J$ can be at most $2+\epsilon$, by pulling a fractional colouring back from $F$. In any subgraph of $J$ with $a$ vertices there are at most $(2s-2)a$ edges by degeneracy. A uniform random central hyperplane cut of the net leaves each edge monochromatic with probability $O(\eta)$ for mesh $\eta$. Pulling the cut back and taking $\eta$ sufficiently small gives a bipartition with at most $\epsilon a$ monochromatic edges on each requested subgraph. The partition can depend on the subgraph. These conclusions hold simultaneously with arbitrary prescribed girth and the minimum possible degeneracy $2s-2$.

In particular, small fractional chromatic number and large girth do not themselves force the ordinary chromatic number to be sublinear in the degeneracy. These examples also have the full orientation demanded by the conjecture. Controlling maximum degree uniformly in the number of palette-growth steps is a separate question.
