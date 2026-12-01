# Terminal clique orientations from distinct original edges

**Reduction for the full Erdős 761.** Let $G$ have ordinary chromatic number $s\ge2$. There is a finite family of tests, determined before orienting $G$, each producing an oriented clique on
```math
t=1+\max\{j\ge1:j(j-1)\le s-2\}
```
vertices. Thus $t=\sqrt{s}+O(1)$. Within every single test the $\binom{t}{2}$ directions come from **distinct original edges**, with specified reference signs. The test clique can contain virtual edges. Every acyclic $q$-colouring of any orientation of $G$ restricts on the vertices of at least one test to an acyclic $q$-colouring of that clique.

Consequently each individual test is exactly a uniform random tournament when the original edges receive independent fair directions. Different tests may reuse the same edges. This improves the [completion criterion](colour-preserving-completion.md) by eliminating within-test repetitions unconditionally, at the price of smaller cliques.

## Building the tests

Keep a list of vertices forming a virtual clique and a remaining candidate set $U$. Every listed vertex has an actual or virtual arc to every candidate. All these arcs and all arcs of the clique use distinct original edge bits. Call an edge inside $U$ available if it is original and has not been used for a previous spoke. Bits may be kept unavailable even after their spokes have been discarded. The working graph on $U$ contains just the available edges. The ordinary chromatic number used to count progress is always that of the **full original** $G[U]$.

Initially the list is empty and all edges are available. Fix choices using the unoriented data at every node. When the current list has $r$ vertices, choose any $b\in U$. Mark its neighbours on currently available edges, keeping their actual spokes to $b$. While there is an available edge $ac$ between two unmarked vertices other than $b$, branch as follows. One child marks $a$ and adds a spoke between $a$ and $b$. The other marks $c$ and adds a spoke between $b$ and $c$. If the pivot is $a\to c$, the respective new directions are $a\to b$ and $b\to c$. Reverse both prescriptions for $c\to a$.

A dicolouring of the working graph, including the whole old clique and its spokes, survives unchanged in at least one child. If the three vertices have the same hue, use a topological order of the entire hue class. For $a\to c$ either $a$ precedes $b$ or $b$ precedes $c$. Otherwise at least one proposed spoke joins different hues. Keeping or dropping the original pivot after testing it does not invalidate this implication.

Each pivot is used at most once in a stage on a branch, because one endpoint becomes marked. The pivots in one stage also form an undirected forest. For each pivot, direct an auxiliary edge from the endpoint just marked to the other endpoint. The latter is unmarked at that instant. These auxiliary arcs therefore point forward in order of marking, with the vertices never marked placed last, and each vertex sends at most one arc. An undirected cycle would have its earliest vertex sending two arcs along it.

At the end keep all marked vertices as the next $U$ and append $b$ to the clique. The new spokes use distinct previously unused bits. Their original edges were either pivots or edges incident to $b$. In the next candidate set $b$ is absent, so only pivots can cause new unavailability inside that set. In particular after $r$ earlier stages all unavailable original edges inside the current candidate set lie in the union of $r$ forests. This persists under restriction. Using only available edges for the next stage guarantees that two arcs in the eventual clique never copy the same bit.

## How much chromatic number is lost

The discarded set $W$ consists of $b$ and the vertices never marked at this stage. It is independent on the available edges, since every available neighbour of $b$ was marked at the start and no available edge joins final unmarked vertices. Thus $G[W]$ in the original graph is a subgraph of the union of the $r$ earlier forests. Its ordinary chromatic number is at most $1$ when $r=0$ and at most $2r$ for $r\ge1$. Indeed every nonempty induced subgraph on $k$ vertices then has at most $r(k-1)$ edges and admits a vertex of degree less than $2r$.

Since the chromatic numbers of $W$ and the retained candidates sum to at least $\chi(G[U])$, the first $j\ge1$ stages lose at most $1+j(j-1)$ ordinary colours in total. Whenever $j(j-1)\le s-2$, a nonempty candidate set remains on every branch. Append one last candidate using its previously established spokes. Every branch gives the promised $t$-vertex test, and each original successful colouring survives along at least one branch. The choices of pivots and surviving test vertices require no knowledge of the original direction bits.

## Dependence across tests

For one test and $1\le q<t$, the probability of a $q$-dicolourable tournament is at most
```math
p=(qt)^t\,2^{-t(t-q)/(2q)}.
```
Indeed a colouring and a total order prescribe the orientations of at least $t(t-q)/(2q)$ monochromatic pairs. If the number of tests is less than $1/p$, the union bound gives an orientation of $G$ requiring more than $q$ hues. If at most $v$ tests use any one original edge, the same holds under $ep(1+\binom{t}{2}(v-1))\le1$ by the local lemma. One can discard duplicate tests with identical bad events in either bound.

In particular, if $\delta(G)\le q$, then for fixed $q$ and large $s$ **every** test family produced this way has at least $\exp(\Omega_q(s))$ distinct bad events. After retaining one representative for each event, some original edge must influence at least $\exp(\Omega_q(s))$ of the tests, with a possibly smaller positive constant in the exponent. The first bound follows from $mp\ge1$ for $m$ events. For the second use the contrapositive of the local lemma and absorb the factor $\binom{t}{2}$ into the exponential. This concerns dependence within a proof on the original graph. The proof may branch extremely widely, and no bound on reuse across branches sufficient for the full conjecture is established here.
