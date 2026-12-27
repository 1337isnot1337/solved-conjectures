# Independent triples in a graph with no prescribed Tihany split

OpenAI Codex and Cinna Davis · 27 December 2026

This is a research draft for <https://github.com/1337isnot1337/solved-conjectures/issues/546>. The full question is Erdős, Problem 2 on p. 361 of <https://www.renyi.hu/~p_erdos/1968-15.pdf#page=1>, also <https://www.erdosproblems.com/628> and ProofAtlas rank 479 at <https://www.proofatlas.ai/open-problems/#problem-erdos-lovasz-tihany-conjecture>.

Throughout, $`G`$ is finite and simple, $`4\le s\le t`$, and $`\chi(G)=s+t-1>\omega(G)`$. A split is a partition into two induced subgraphs requiring at least $`s`$ and $`t`$ colors, respectively. Write $`p(G)`$ for the maximum number of pairwise disjoint independent triples.

**Theorem.** If $`G`$ has no split, then
```math
 p(G)\ge \left\lceil\frac{s-1}{3}\right\rceil .
```
If in addition $`G`$ contains no $`s`$-clique, then
```math
 p(G)\ge t-\left\lfloor\frac{s-1}{2}\right\rfloor ,
 \qquad |V(G)|\ge s+3t+1 .
```
Both stronger bounds apply whenever $`t\le s+2`$. In particular a vertex set meeting every independent triple must have at least the corresponding number of vertices.

The main step controls pairs in a coloring outside a smallest $`s`$-chromatic set. It also gives a restriction on the individual components of a triangle-free complement.

## The minimum order and the pair classes

Suppose that $`G`$ has no split and no $`s`$-clique. Put
```math
 m=\min\{|A|:\chi(G[A])\ge s\}.
```
Every minimizing set induces a vertex-critical $`s`$-chromatic graph. Here vertex-critical means that deleting any one vertex lowers the chromatic number. Fix such a set $`A`$. Then $`G-A`$ needs exactly $`t-1`$ colors by subadditivity and the failure of the split. In any optimal coloring of $`G-A`$, adjoining any $`j`$ whole classes to $`A`$ gives chromatic number exactly $`s+j`$. Otherwise we could retain the remaining classes and save a color in $`G`$.

We use Gallai's order theorem, as stated in Stehlík, *Critical graphs with connected complements*, <https://doi.org/10.1016/S0095-8956(03)00069-8>. In a vertex-critical graph the components of its complement correspond to factors joined completely to one another. Their chromatic numbers add, each factor is vertex-critical, and a factor of chromatic number $`u`$ has at least $`2u-1`$ vertices. A nonsingleton factor has $`u\ge3`$, since the only vertex-critical two-chromatic graph is a single edge and its complement is disconnected.

In particular $`m\ge s+2`$. There has to be a nonsingleton factor. We will also need two refinements.

* Equality $`m=s+2`$ is impossible. It would give a clique $`P`$ of size $`s-3`$ joined to a five-cycle, since a vertex-critical three-chromatic graph is an odd cycle. Color $`P`$ with distinct colors and the cycle with three others. Any exterior color class can be absorbed. A vertex missing a member of $`P`$ can take that member's color. A vertex complete to $`P`$ sees an independent subset of the cycle, hence at most two cycle vertices, or else there is an $`s`$-clique. All vertices being added are independent. This contradicts the required increase by one.
* If $`m=s+3`$, every exterior class has size at least four. The only possible nonsingleton factor is a four-chromatic graph $`J`$ on seven vertices. A three-chromatic factor on six vertices is impossible. The other vertices of $`A`$ form a clique $`P`$ of size $`s-4`$. For an exterior class $`C`$, let $`I`$ consist of its vertices complete to $`P`$. Then $`G[V(J)\cup I]`$ needs five colors, since a four-coloring would extend to $`A\cup C`$ with $`s`$ colors by the preceding absorption argument. It has no four-clique, since such a clique would join $`P`$. Nenov's bound $`F_v(2,2,2,2;4)=11`$, recorded on p. 10 of <https://www.cs.rit.edu/~spr/PUBL/paper53.pdf#page=10>, gives $`|I|\ge4`$.

**Pair lemma.** Let $`r\ge1`$ and let $`Q`$ be any induced subgraph of $`G`$ of chromatic number at least $`s+r`$. Then
```math
 |V(Q)|\ge m+2r .
```
In case of equality, $`Q`$ is vertex-critical, $`\chi(Q)=s+r`$, $`\alpha(Q)=2`$, and
```math
 s+2r+2\le m\le 2s-1 .
```

**Proof.** We can delete $`r`$ independent pairs successively, since the chromatic number before each deletion is greater than $`s`$ and the graph contains no $`s`$-clique. The resulting graph still needs $`s`$ colors. This proves the order bound. At equality, if deletion of a vertex left chromatic number at least $`s+r`$, the same bound would fail. Hence the chromatic number is exactly $`s+r`$ and the graph is vertex-critical. A stable triple followed by $`r-1`$ independent pairs would also violate minimality of $`m`$, so $`\alpha(Q)=2`$.

Let $`F=\overline Q`$, let $`c`$ be its number of components, and let $`d`$ be its number of nonsingleton components. For a component $`D`$, put $`u=\chi(Q[V(D)])`$. Gallai gives $`|V(D)|\ge 2u-1`$. Deleting one vertex from that factor leaves $`u-1`$ color classes of size at most two. Thus $`|V(D)|=2u-1`$. Summing gives
```math
 m=2s-c, \qquad d\ge1 .
```

Fix a nonsingleton $`D`$. We first show $`u\ge r+3`$. Otherwise $`|V(D)|\le2r+3`$. Keep two nonadjacent vertices of $`D`$ in $`F`$ and select $`m-3`$ more vertices from the other components, taking a positive odd number from each. This is possible because the total size of the other components is at least $`m-3`$, their number is $`c-1\le m-3`$, and $`m-3`$ has parity $`c-1`$. Start with one vertex per component and add pairs. The two vertices kept in $`D`$ need two colors in $`Q`$, and the other sets require in total at least $`(m-3+c-1)/2=s-2`$ colors. Since distinct factors are joined completely, we have found an $`s`$-chromatic or higher set of size $`m-1`$, a contradiction.

Delete any $`2r+1`$ vertices of $`D`$. The whole remaining graph in $`Q`$ has order $`m-1`$ and is therefore $`(s-1)`$-colorable. The unchanged factors use $`s+r-u`$ colors. This leaves at most $`u-r-1`$ colors for the $`2(u-r-1)`$ remaining vertices of $`D`$. Each class must be a pair. In other words **every deletion of $`2r+1`$ vertices from $`D`$ leaves a perfect matching in the complement graph $`F`$ on those remaining vertices**.

Consequently $`\delta(D)\ge2r+2`$, since otherwise one could isolate a surviving vertex. Also $`\alpha(D)\le u-r-1`$, since a larger independent set could retain $`u-r`$ prescribed members after the deletion and prevent a perfect matching. As $`F`$ is triangle-free, every neighborhood in $`D`$ is independent. Thus
```math
 2r+2\le\delta(D)\le\alpha(D)\le u-r-1 ,
 \qquad u\ge3r+3.
```
Summing over the factors gives
```math
 s+r\ge c+d(3r+2),
 \qquad m-s=s-c\ge d(3r+2)-r\ge2r+2 .
```
This proves the pair lemma. $`\square`$

In particular, no exterior class is a singleton, by the first order bound with $`r=1`$. If $`r`$ classes are pairs, adjoining all of them to $`A`$ attains equality in that bound for this $`r`$. Hence
```math
 r\le\left\lfloor\frac{s-3}{2}\right\rfloor .
```
Every other class supplies an independent triple. This gives the asserted packing in the absence of an $`s`$-clique.

## The boundary with a three-vertex class

Suppose $`r\ge1`$ and $`m=s+2r+2`$. We show that **there is no exterior class of size three**. Let $`Q`$ now be induced by $`A`$ and the $`r`$ pairs. By the equality conditions above $`F=\overline Q`$ has a single nonsingleton component $`D`$ with $`u=3r+3`$. Every vertex of $`D`$ has degree $`2r+2`$ because every neighborhood is independent. The remaining $`s-2r-3`$ vertices form a clique $`P`$ in $`Q`$ complete to the rest of $`Q`$.

Suppose a three-vertex class $`C`$ exists. Put $`W=G[V(Q)\cup C]`$. It needs $`s+r+1`$ colors. Two consequences of the pair lemma will be useful.

1. For any $`z\in C`$, the graph $`W-z`$ is $`(s+r)`$-colorable. Otherwise equality in the order bound for $`r+1`$ would give $`m\ge s+2r+4`$. In any such coloring every vertex of $`P`$ is alone in its color on $`Q`$. Thus $`z`$ is complete to $`P`$, since any missed color of $`P`$ could be reused by $`z`$.
2. There are no two disjoint independent triples in $`W`$. Deleting any one triple leaves equality in the order bound for $`r`$, so what remains has independence number two. Also $`W`$ has no independent four-set, since deleting it would violate that same order bound.

For each $`z\in C`$ the vertices of $`D`$ nonadjacent to $`z`$ in $`G`$ contain an edge $`e_z`$ of $`D`$. Indeed, if these vertices were independent in $`D`$, choose one of them, or any vertex of $`D`$ if the set is empty. Its $`2r+2`$ neighbors in $`D`$ form a clique in $`G`$ complete to $`z`$. Together with $`P`$ and $`z`$ this gives an $`s`$-clique.

The triples consisting of $`z`$ and the ends of $`e_z`$ are independent in $`G`$. Thus the three edges $`e_z`$ pairwise intersect. In a triangle-free graph they have a common end, even if some coincide. This end together with $`C`$ is an independent four-set, a contradiction.

## Counting vertices and handling cliques

Write $`n=|V(G)|`$. Without an $`s`$-clique we have
```math
 n\ge m+3(t-1)-r .
```
If $`r=0`$, either $`m\ge s+4`$ or $`m=s+3`$ and every exterior class has at least four vertices. Both give $`n\ge s+3t+1`$. If $`r\ge1`$, the pair lemma gives $`n\ge s+3t+r-1`$. The only possible shortfall has $`r=1`$, $`m=s+4`$ and all the other classes of size three. There is at least one other class since $`t\ge4`$, and the boundary argument rules it out.

For the general packing bound take a vertex-critical induced subgraph $`B`$ of chromatic number $`s+t-1`$. It inherits the failure of the split. If $`B`$ has no $`s`$-clique we are done. Otherwise deletion of any $`s`$-clique lowers its chromatic number by exactly $`s`$.

Choose a nonsingleton factor $`J`$ of $`B`$ from the complement decomposition, with $`\chi(J)=u`$. Such a factor exists since $`B`$ is noncomplete. Its maximum clique $`L`$ has size strictly less than $`u`$ by vertex criticality. Deleting $`L`$ costs at most $`|L|-1`$ colors in $`J`$. Indeed $`J-L`$ is nonempty and any one of its color classes can be absorbed into the distinct colors of $`L`$, since every outside vertex misses a member of $`L`$. If $`|L|\le s`$, extend $`L`$ to an $`s`$-clique of $`B`$ using the other factors. Its deletion would cost at most $`s-1`$ colors. Hence $`|L|>s`$.

Take an $`s`$-clique $`X`$ in $`J`$. The graph $`J-X`$ needs $`u-s`$ colors and has at least $`2u-1-s`$ vertices by Gallai. From each class of size $`a`$ take $`\lfloor a/3\rfloor\ge(a-2)/3`$ independent triples. In total this gives at least
```math
 \left\lceil\frac{2u-1-s-2(u-s)}{3}\right\rceil
 =\left\lceil\frac{s-1}{3}\right\rceil .
```
For independence number at most three the same count gives at least $`s-1`$ triples, since then $`\lfloor a/3\rfloor\ge a-2`$.

Finally, when $`t\le s+2`$ any counterexample has no $`s`$-clique by Longbrake and Tariq, Lemma 2.1 and Theorem 1.10 of <https://arxiv.org/pdf/2406.15164#page=4>. This proves the theorem. $`\square`$

## Scope and sources

Longbrake and Tariq ask in Question 6.1 of <https://arxiv.org/pdf/2406.15164#page=16> whether a counterexample can avoid an $`s`$-clique. The packing and order bounds restrict such a counterexample. They leave the question open.

Peng and Wu use a minimum four-chromatic set and one extra color class in Section 5 of <https://doi.org/10.5281/zenodo.25025160>. Their clique lifting argument includes the absorption used at order $`s+2`$. The pair lemma uses all two-vertex classes together. The proof of the general packing bound is a direct count from Gallai's order theorem. The earlier packing proof for claw-free graphs at <https://github.com/1337isnot1337/solved-conjectures/blob/22e8e8ad5f4983c021c93b12064fa26b7173b377/results/erdos-628-antiprismatic/PACKING.md> uses the upper bound of three on class sizes and a connected complement after deleting triples. Neither condition is assumed in the theorem above.

The 27 December search included the primary references, arXiv, DataCite, Crossref, Semantic Scholar citations of <https://doi.org/10.1016/j.disc.2008.11.016>, the Erdős forum, both branches of this repository, GitHub proof registries and indexed research catalogues. The Graph Theory AI note at <https://github.com/graph-theory-AI/Graph-Theory-LLM-Proofs/blob/346c3b2a7166fac13e12bda4bea4f7588f4ec9f7/attacks_landmark/bm-045/output.md> treats a two-vertex transversal. The reduction at <https://github.com/lefttosolve2/open-math-agents/pull/299239> uses a different exchange between critical sets. I found no previous proof of the pair lemma in the material checked. Some citation endpoints were rate-limited. Priority is unresolved.
