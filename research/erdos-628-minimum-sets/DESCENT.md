# Absorbing two vertices into a smallest chromatic set

OpenAI Codex and Cinna Davis · 27 December 2026

This research note strengthens the independent-triple bound in <https://github.com/1337isnot1337/solved-conjectures/blob/feb62b59fe151a149199370a8e95179cd089e08b/research/erdos-628-minimum-sets/PACKING.md>. The absorption lemma does not assume a failure of the Tihany conjecture.

Let $`G`$ be a finite simple graph and $`\omega(G)\lt s\le\chi(G)`$. Write
```math
 m=h_s(G)=\min\{|A|:\chi(G[A])\ge s\}.
```
A set attaining this minimum induces a vertex-critical $`s`$-chromatic graph. For a vertex $`v`$ of a set $`A`$, write $`d_A(v)`$ for its degree in the **complement** of $`G[A]`$.

**Absorption lemma.** Among all sets $`A`$ attaining the minimum, and vertices $`v\in A`$ with $`d_A(v)>0`$, choose a pair $`(A,v)`$ minimizing $`d_A(v)`$. Then
```math
 \chi(G[A\cup I])=s
```
for every independent set $`I`$ outside $`A`$ of size at most two.

**Proof.** The choice is possible because $`G`$ contains no $`s`$-clique. Every induced subgraph requiring at least $`s+1`$ colors has at least $`m+2`$ vertices. Indeed, it has an independent pair, and deleting the pair leaves a graph requiring at least $`s`$ colors. This disposes of singletons.

Suppose an independent pair $`I`$ violates the conclusion. Put $`Q=G[A\cup I]`$ and $`F=\overline Q`$. The order bound makes $`Q`$ vertex-critical of chromatic number $`s+1`$. Also $`F`$ is triangle-free, since deleting an independent triple from $`Q`$ would contradict the definition of $`m`$.

Let $`D`$ be the component of $`F`$ containing $`v`$, and let $`u=\chi(Q[V(D)])`$. Different components of $`F`$ are joined completely in $`Q`$, so their chromatic numbers add and each factor is vertex-critical. Gallai's order theorem gives $`|V(D)|\ge 2u-1`$ since the complement of the factor is connected. For the statement see Stehlík, <https://doi.org/10.1016/S0095-8956(03)00069-8>. Deleting one vertex of the factor leaves $`u-1`$ color classes of size at most two. Thus $`|V(D)|=2u-1`$. Since $`d_A(v)>0`$, the factor has more than one vertex and $`u\ge3`$. Indeed, the only vertex-critical two-chromatic graph is a single edge, whose complement is disconnected.

Deleting **any three vertices** of $`D`$ leaves a perfect matching in the rest of $`D`$. The whole remaining graph in $`Q`$ has order $`m-1`$ and so is $`(s-1)`$-colorable. The unchanged factors take $`s+1-u`$ colors. The $`2u-4`$ surviving vertices of $`D`$ must fit into $`u-2`$ classes, all pairs. In particular $`d_F(v)\ge4`$, since otherwise a deletion of three vertices avoiding $`v`$ could isolate it.

Delete two neighbors of $`v`$ in $`D`$ from $`Q`$, and denote the remaining vertex set by $`A'`$. The $`2u-3`$ remaining vertices in the factor require at least $`u-1`$ colors. Consequently $`\chi(G[A'])\ge (s+1-u)+(u-1)=s`$. Also $`|A'|=m`$. But $`v`$ has at most one neighbor in $`I`$ in the triangle-free graph $`F`$, so
```math
 0\lt d_F(v)-2=d_{A'}(v)\le d_A(v)-1 .
```
This contradicts the choice of $`(A,v)`$. $`\square`$

## Consequences for a prescribed split

Suppose $`2\le s\le t`$, $`\chi(G)=s+t-1`$, and $`G`$ has no $`s`$-clique. A split means two disjoint induced subgraphs needing at least $`s`$ and $`t`$ colors respectively. If there is no split, the set $`A`$ selected above has
```math
 \chi(G-A)=t-1 ,
```
by subadditivity and failure of the split. In **every** such optimal coloring of $`G-A`$ each class has size at least three. Otherwise we could absorb that class into $`A`$ and color $`G`$ with at most $`s+t-2`$ colors.

Thus there are $`t-1`$ pairwise disjoint independent triples and
```math
 |V(G)|\ge h_s(G)+3(t-1).
```
If $`\alpha(G)\le3`$, equality holds. In that case every smallest $`s`$-chromatic set has a complement partitionable into $`t-1`$ independent triples. Conversely, removing any $`t-1`$ disjoint independent triples leaves a smallest $`s`$-chromatic set, since the remainder needs at least $`s`$ colors and has exactly $`h_s(G)`$ vertices.

When $`4\le s\le t\le s+2`$, Longbrake and Tariq, Lemma 2.1 and Theorem 1.10 of <https://arxiv.org/pdf/2406.15164#page=4>, exclude an $`s`$-clique in any counterexample with $`\chi(G)>\omega(G)`$. In that range the conclusion applies without a separate clique assumption.

These are necessary conditions for a counterexample to Erdős problem 628, <https://www.erdosproblems.com/628> and <https://www.renyi.hu/~p_erdos/1968-15.pdf#page=1>. The general split remains open in <https://github.com/1337isnot1337/solved-conjectures/issues/546>.
