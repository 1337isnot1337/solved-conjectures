# A specified optimal colouring can defeat every tournament orientation

**Obstruction to a proof strategy for Erdős 761.** For every $s\ge3$, $g\ge3$ and real $\epsilon>0$ there is a finite simple graph $G$ of girth greater than $g$, chromatic number $s$, and fractional chromatic number at most $2+\epsilon$, with the following two properties.

1. There is a specified optimal proper $s$-colouring such that **every** orientation that assigns a uniform direction between each pair of its colour classes is acyclic.
2. There is an orientation of the same graph with dichromatic number exactly $s$.

Thus even an optimal proper colouring can lose every directed cycle when its colour pairs are used as the sole orientation data. The quantifier in (1) concerns one specified colouring. Property (2) puts these examples on the positive side of the original conjecture.

## Lifting one orientation at a time

Start with any finite graph $F$ of chromatic number $s$ and a fixed proper $s$-colouring. For an orientation $D$ of $F$, make a finite graph $J$ on pairs $(u,i)$, with $u\in V(F)$ and $1\le i\le M$. For each arc $u\to v$ of $D$ join $(u,i)$ to $(v,j)$ whenever $i<j$. Projection is a graph homomorphism onto the base vertices, and the orientation induced by $D$ on $J$ is acyclic since layer indices strictly increase.

If $M>(s-1)^{|V(F)|}$ then $\chi(J)=s$. Indeed, suppose $J$ has an ordinary $(s-1)$-colouring. Two entire layers have identical colour patterns on $V(F)$ by the pigeonhole principle. For every base arc place its tail in the earlier layer and its head in the later layer. They are adjacent there, so the common pattern properly colours $F$, a contradiction. The projected $s$-colouring gives the matching upper bound.

Now enumerate the finitely many tournaments on the $s$ labels. For each tournament apply this lift to the current graph, taking $D$ from the current label map. An earlier acyclic tournament orientation stays acyclic under projection because a directed cycle cannot map to a closed directed walk in an acyclic digraph. This gives a finite graph $H$ with the first property, still mapping to $F$ and still of chromatic number $s$.

For the fractional bound choose $F$ to be the Kneser graph on the $r$-subsets of an $(2r+s-2)$-set, with edges between disjoint sets. Lovász's theorem gives $\chi(F)=s$. The independent sets consisting of all $r$-sets containing a given ground element give a fractional colouring of weight $(2r+s-2)/r$. Choose $r$ large enough and pull the colouring back. [Lovász's theorem and its application to the dichromatic conjecture](https://arxiv.org/abs/1510.05982)

## A sparse lift retaining a full-strength orientation

Fix $H$, $g$ and $s$. Replace each vertex of $H$ by $N$ independent clones. Between clones of adjacent base vertices, include edges independently with probability $p=N^{-1+1/(2g)}$. When included, orient an edge independently and uniformly. We establish two simultaneous properties as $N$ grows.

For any two adjacent fibres and sets $A,B$ in them of size at least $N/(2s)$, the digraph between $A$ and $B$ contains a directed cycle with probability tending to one **simultaneously for every choice**. For a fixed choice and a fixed linear order, consistency of all the cross edges with that order has probability $(1-p/2)^{|A||B|}$. Union bound over the at most $|E(H)|4^N(2N)!$ choices of base edge, sets and order gives a failure probability at most

```math
|E(H)|4^N(2N)!\exp\big(-pN^2/(8s^2)\big)=o(1).
```

The expected number of undirected cycles of lengths $3$ through $g$ is at most $\sum_{j=3}^g(|V(H)|Np)^j=O_{H,g}(N^{1/2})$. Distinct edges of a simple cycle have independent inclusion variables even when its projected walk repeats a base edge. Markov's inequality gives at most $N^{3/4}$ such cycles with probability tending to one.

Fix a realization with both properties. Delete one vertex from each listed cycle, taking the union of the deletions. Every fibre retains at least $N/2$ vertices for large $N$. If the remaining orientation had an acyclic $(s-1)$-colouring, choose a most frequent colour in each fibre. Its class occupies at least $N/(2s)$ surviving vertices. Two adjacent fibres choosing the same colour would contain a monochromatic directed cycle, entirely on surviving vertices. The choices would therefore properly $(s-1)$-colour $H$, an impossibility. The proper base $s$-colouring shows equality for both ordinary and dichromatic numbers. Projection retains all the tournament constraints and the fractional bound from the previous step.

The sparse lift uses the familiar large-girth homomorphism construction, with independent arc directions and the indicated linear-order estimate to retain directed cycles. [Nešetřil–Zhu on sparse graphs with prescribed homomorphisms](https://www.sciencedirect.com/science/article/pii/S0095895603000820)

## Consequence for the remaining problem

Choosing a random tournament, however favourably, cannot repair the specified colouring on these graphs. A proof for arbitrary graphs needs either an argument for selecting a better colouring or orientation choices that distinguish edges whose endpoints have the same pair of colours. The sparse lift illustrates one way that distinguishing such edges can recover the entire chromatic number.

The obstruction also survives any refinement into at most $b$ sublabels per original label. Number each original class's sublabels separately from 1 to $b$. Within the vertices of any fixed sublabel number, a tournament on the refined labels restricts to an orientation induced by a tournament on the original labels. The latter is acyclic, so the sublabel numbers themselves give a dicolouring with at most $b$ colours. To attain the full dichromatic number $s$ with a tournament on a refinement, at least one original class must therefore be split into at least $s$ sublabels.
