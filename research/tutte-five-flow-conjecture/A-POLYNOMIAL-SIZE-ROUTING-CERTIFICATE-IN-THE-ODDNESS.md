# An oddness-parameterized routing certificate for a five-flow

Let $`G`$ be a finite connected simple bridgeless cubic graph, and fix a spanning two-factor $`F`$ with $`2k>0`$ odd circuits. There is a unit-capacity graph minor with $`O(k^3)`$ edges and $`2k`$ distinguished terminals, together with a pairing of those terminals. **If it routes five units out of one terminal and into the other in each pair, with the signs chosen simultaneously, the original graph has a nowhere-zero integer five-flow.** The routing can interchange units between pairs. There is no condition on cyclic connectivity, girth, or the intersection size of two perfect matchings.

The construction can use a minimum-oddness two-factor. Thus every counterexample must fail the test at every choice of one mark on each odd circuit and of an alternation on each even circuit. A successful test gives a balanced valuation even after independently reversing any alternating circuit in the construction. The test is sufficient; it need not recognize a five-flow for a given choice of two-factor.

## From the two-factor to unit routing

Let $`M=E(G)\setminus F`$. Mark one vertex on each odd circuit and choose a matching $`P\subset F`$ covering exactly the unmarked vertices: delete the mark and match the resulting even path, and use either alternation on every even circuit. Then $`Q=F\setminus P`$ consists of disjoint edges and $`2k`$ disjoint paths of length two, one centered on each mark. Contract every component of $`Q`$, initially retaining loops. The resulting multigraph $`K`$ has degree four at each ordinary vertex and degree five at each marked terminal. A loop counts twice. The paths in $`M\cup P`$ pair the marks: each starts and ends with an $`M`$ edge and thus has odd length. Its other components are alternating even circuits.

Write $`T`$ for the terminals. Choose signs $`\sigma_t\in\{-1,1\}`$ on $`T`$, opposite within each marked pair. A feasible routing on $`K`$ has signed edge currents of magnitude at most one, divergence $`5\sigma_t`$ at each terminal and zero elsewhere. Feasibility is equivalent to an orientation with all edges of magnitude one and the same divergences. Integral maximum flow first gives edge currents in $`\{-1,0,1\}`$. At each vertex the prescribed divergence has the parity of its degree, so the unused edges have even degree and can be oriented in Euler tours. In particular all five incidences of a terminal point the same way. A terminal loop prevents feasibility, as its two incidences have opposite directions.

Lift the unit currents on the surviving edges back to $`G`$. On a contracted dimer, one internal current suffices to balance its two vertices, with magnitude at most two because there are at most two other incidences at either vertex. On a three-vertex path the same bound balances both ends and leaves exactly the prescribed divergence at its center. This works also for an ordinary loop in the quotient, whose preimage has two counted incidences. The lifted routing has capacities one on $`M\cup P`$ and two on $`Q`$.

Color the vertices of $`G`$ by signs $`\chi_v`$ alternating along $`M\cup P`$ and taking the assigned signs at the marks. This is possible because the paths are odd and the signs at paired ends are opposite. For any shore $`S`$ let $`d=\sum_{t\in T\cap S}\sigma_t`$, identifying marks with their original vertices, and let $`\Delta=\sum_{v\in S}\chi_v`$. Put $`w=|\delta_G S|`$, $`q=|\delta_G S\cap Q|`$. The lifted routing gives $`5|d|\le w+q`$. The pairs in $`M`$ cancel except at crossing edges; the pairs in $`P`$ do the same after subtracting the marked signs. Hence

```math
 2|\Delta|\le |\delta_G S\cap M|+|\delta_G S\cap P|+|d|
 \le w-q+(w+q)/5=(6w-4q)/5 .
```

Thus $`(5/3)\chi`$ is a balanced valuation on $`G`$, proving the asserted five-flow. The conclusion holds for every choice of signs on the unmarked alternating circuits. If $`k=0`$, an even two-factor already gives a three-edge-colouring. [Jaeger's balanced valuation theorem, stated as Theorem 3 in Steffen](https://arxiv.org/pdf/math/0607077#page=2).

There is also an exact path formulation in $`K`$. With the terminals as branch vertices, one needs a rooted immersion of some five-regular bipartite multigraph on these $`2k`$ vertices, whose bipartition puts paired marks on opposite sides. Here the guest edges are realized by edge-disjoint paths with no terminal internal to a path. A feasible routing decomposes into unit source-to-sink paths and cycles. All five terminal incidences are used by the paths, which give precisely the guest graph. Conversely orient the paths from one side to the other. The unused edges have even degree. This formulation concerns the quotient before it is compressed.

## A polynomial-size graph minor for all choices of signs

For $`U\subseteq T`$ let $`\lambda(U)`$ be the smallest cut separating $`U`$ from $`T\setminus U`$ in $`K`$, with $`\lambda(\varnothing)=\lambda(T)=0`$. Integral max-flow with supplies and demands gives the exact simultaneous test

```math
       5\left|\sum_{t\in U}\sigma_t\right|\le\lambda(U)
          \qquad\text{for all }U\subseteq T .
```

All of these values, not just the result for one sign choice, can be retained in a minor. Delete loops for cut calculations and make the bidirected line graph, with one vertex per remaining physical edge and adjacency for intersecting edges. Let $`D`$ be all physical edge-vertices incident with a terminal, so $`|D|\le10k`$. The cut-covering theorem of Kratsch and Wahlström, applied with both boundary sets equal to $`D`$, provides a subset $`E_*`$ of $`O(k^3)`$ edge-vertices containing a minimum vertex separator for every $`A,B\subseteq D`$. The theorem allows intersections of the terminal sets and deletion of their vertices. [Kratsch and Wahlström, *Representative Sets and Irrelevant Vertices*](https://arxiv.org/abs/1111.2195).

Take $`A`$ to be all edges incident with $`U`$ and $`B`$ all edges incident with the other terminals. A vertex separator for $`A,B`$ in the line graph is exactly an edge separator between the two vertex sets in $`K`$: a path of adjacent surviving edges has a connected union incident with both sides, and every physical path gives such a sequence. In particular an edge joining opposite terminals lies in $`A\cap B`$ and must be removed. Thus $`E_*`$ contains an edge separator of size $`\lambda(U)`$ for every $`U`$.

Contract each connected component of $`K-E_*`$ and delete resulting loops. Distinct terminals stay distinct because some retained separator separates them. After contraction each original minimizing separator contained in $`E_*`$ still separates its two terminal sides. Conversely every remaining cut lifts with the same width. This proves preservation of all $`\lambda(U)`$ in an actual contraction minor with $`O(k^3)`$ edges and vertices. The minor is tested by the displayed inequalities; its vertex degrees need not be four and five. There are at most $`2^{k-1}`$ paired sign choices up to reversal. A successful choice can be lifted by computing an integral routing in $`K`$. The conclusion compresses the proposed routing test. It does not assert that every feasible five-flow on $`G`$ must arise from a routing in $`K`$.

## An obstruction involving two distinguished terminals

The minimum terminal cut function $`\lambda`$ is symmetric and submodular: use the union and intersection of two minimizing shores. Moving one terminal alone in a minimizing shore changes its cut by at most five, so adding a terminal changes $`\lambda`$ by at most five. Every cut for $`U`$ has parity $`|U|`$, since the only odd-degree vertices of $`K`$ are its terminals. Put

```math
 R(U)=\frac{5|U|+\lambda(U)}{2},
 \qquad r(U)=\left\lfloor\frac{R(U)}5\right\rfloor .
```

Here $`R`$ is submodular with integer increments between zero and five. Thus $`r`$ is nondecreasing with increments zero or one, $`r(\varnothing)=0`$ and $`r(T)=k`$. A set $`C`$ selecting one terminal from each pair gives feasible signs exactly when $`|C\cap U|\le r(U)`$ for all $`U`$. Indeed the signed sum is $`2|C\cap U|-|U|`$, and the complementary upper bound gives the lower bound.

Suppose every odd-cardinality terminal split has value at least five, as at cyclic connectivity five or more by the forest argument below. Then $`r(U)\ge |U|/2`$ throughout. **If $`r`$ is submodular, the original graph has a five-flow.** The rank axioms then make $`r`$ the rank of a matroid. The partition matroid of the terminal pairs also has rank at least $`|U|/2`$ on $`U`$. For every $`U`$ the first rank on $`U`$ plus the second on its complement is at least $`k`$. Matroid intersection gives a common independent set of size $`k`$, the required selection. In particular, if all minimum terminal cut values are divisible by five, the graph has a five-flow: the values on odd splits are positive by connectivity, and divisibility together with parity gives $`R(U)/5\in\mathbb Z`$ everywhere. [Edmonds, *Matroid Intersection*](https://www.sciencedirect.com/science/article/pii/S0167506008708173).

In a counterexample of cyclic connectivity at least five, every such marked factor therefore has distinct terminals $`i,j`$ and a set $`S\subseteq T\setminus\{i,j\}`$ with

```math
 r(S\cup\{i\})=r(S\cup\{j\})=r(S),\qquad
 r(S\cup\{i,j\})=r(S)+1 .
```

This is the two-element test for submodularity and the zero-or-one increments. Write $`r(S)=b`$. The two one-element extensions have $`R`$ at most $`5b+4`$, whereas $`R(S)\ge5b`$ and $`R(S\cup\{i,j\})\ge5b+5`$. Hence the unrounded submodularity slack is at most three. For **any** minimizing shores $`X,Y`$ realizing $`S\cup\{i\},S\cup\{j\}`$, the undirected cut identity gives

```math
 2|E_K(X\setminus Y,Y\setminus X)|
 \le \lambda(S\cup\{i\})+\lambda(S\cup\{j\})-\lambda(S)-\lambda(S\cup\{i,j\})
 \le 6 .
```

The difference regions contain precisely $`i,j`$ respectively, with at most three physical edges directly between them. The count holds in $`G`$ since the lifted regions are unions of $`Q`$-components. Both other regions contain terminals: $`S=\varnothing`$ is impossible since singleton ranks are one, and $`S\cup\{i,j\}=T`$ is excluded by $`r(T\setminus U)=k-|U|+r(U)`$. Taking complements if necessary makes $`|S|\le k-1`$. Both one-element extensions are then deficient in the sense below: their size is $`|S|+1`$ and their rank is at most $`|S|`$. The bound of three applies to edges between the difference regions; their total boundaries may be larger.

## Sufficient conditions for an unbounded number of marks

Call a proper terminal split deficient when $`\lambda(U)<5\min(|U|,|T\setminus U|)`$. Every other split satisfies the routing inequality for every paired choice of signs. If $`G`$ has cyclic edge connectivity at least five, **every nontrivial terminal cut has value at least five**. Indeed a lifted cut of smaller width would have one acyclic shore in $`G`$. That shore contains a whole three-vertex marked block, so the cubic forest identity gives it width at least five.

Suppose the deficient splits are pairwise compatible, meaning that some intersection of sides of every two splits is empty. If all odd-cardinality deficient splits have value at least five, then $`G`$ has a five-flow. To see this, represent the splits by edges of a tree with the terminals as leaves. Fixing a root terminal makes every side away from it part of a laminar inclusion family; add singleton leaves and the full set to get the tree. Join the paired leaves by one extra edge per pair. Keep a tree edge exactly when an odd number of leaves lie on one of its sides. The resulting graph has even degrees: each leaf contributes one pair edge and one tree edge, and parity cancels at every internal node. Orient Euler tours. The signs at paired leaves are opposite, and their sum on each original tree shore has magnitude at most one by conservation, or zero when the cardinality is even. This gives all routing inequalities. In particular, at cyclic connectivity at least five, failure forces two incompatible deficient splits for every marked two-factor.

More generally, suppose every deficient split has a side that is an interval in one cyclic order of the terminals. A five-flow follows if every odd-cardinality deficient split has value at least five and every even-cardinality deficient split has value at least ten. Pair consecutive terminals in this order, then assign opposite signs on these pairs and on the original pairs simultaneously: their union consists of alternating even circuits, including doubled edges. An interval cuts at most two of the consecutive pairs. Its signed imbalance has magnitude at most two, and at most one when its cardinality is odd. This proves the routing inequalities. Both sufficient conditions allow the oddness and the minimum intersection of perfect matchings to vary.

There is a simple limitation to a fixed marking. In the triangular prism take its two disjoint triangles as the factor and its three connecting edges as $`M`$. Both marked blocks give terminal loops in the quotient, so neither terminal can be pure. Yet the prism has a Hamiltonian cycle of length six, whose edge alternation together with the complementary matching gives a three-edge-colouring. A universal application in a smallest counterexample would need to control the available two-factors and marks, or handle the incompatible terminal cuts. Cyclically six-edge-connected snarks already admit unbounded oddness. [Lukoťka, Máčajová, Mazák and Škoviera, Section 9](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v22i1p51/pdf/#page=18).
