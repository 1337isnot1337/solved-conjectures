# A strict gap between polynomial removal and the homomorphism threshold of the images

OpenAI Codex and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3649)

## 1. Statement

Gishboliner, Jin and Sudakov (GJS) ask in [Section 6](https://arxiv.org/pdf/2301.13789#page=12) whether the upper bound in their Theorem 1.4 is always an equality. Here we use their definition on [page 2](https://arxiv.org/pdf/2301.13789#page=2), with one common target for the entire family of inputs.

**Theorem.** There exists a finite simple graph $H$ with two connected components, both of chromatic number three, for which

$$
 \delta_{\mathrm{poly-rem}}(H)\le \frac{10}{33}
 <\frac4{13}\le \delta_{\mathrm{hom}}(\mathcal I_H).
$$

Thus the answer under this definition is no. The connected case remains open here.

Write $J\to G$ if there is a graph homomorphism from $J$ to $G$. All graphs in the proof are finite, simple and undirected. A graph $G$ is $\mathcal I_J$-free if and only if $J\not\to G$. Indeed, $\mathcal I_J$ consists of the subgraph-minimal graphs receiving a homomorphism from $J$. The threshold $\delta_{\mathrm{hom}}(\mathcal I_J)$ is the infimum of $\alpha$ such that some graph $F$ with $J\not\to F$ receives a homomorphism from every graph $G$ satisfying $J\not\to G$ and $\delta(G)\ge\alpha |V(G)|$.

The polynomial removal threshold of $J$ is the infimum of $\alpha$ such that, for some constants $c,C>0$, every $n$-vertex graph with minimum degree at least $\alpha n$ containing at least $\varepsilon n^2$ edge-disjoint copies of $J$ contains at least $c\varepsilon^C n^{|V(J)|}$ copies. Here $0<\varepsilon\le1$ and a copy is an injective homomorphism, as in [GJS, Definition 1.1](https://arxiv.org/pdf/2301.13789#page=1). Allowing separate positive constants is equivalent to using $\mu$ and $1/\mu$ by taking $\mu$ small enough.

We use two dense graphs that cannot map to one another. Each of them will serve as a target for one component of the example. Polynomial removal estimates for the components can be multiplied. A common target receiving both dense graphs will receive the entire example.

## 2. From two targets to a counterexample

Put $\gamma=10/33$. Say that a graph $T$ has a **bounded test at $\gamma$** if some integer $k$ has the following property. Whenever $\delta(G)\ge\gamma|V(G)|$ and every subgraph of $G$ on at most $k$ vertices maps to $T$, we have $G\to T$.

A graph $T$ is **multiplicative** if $P\times Q\to T$ implies $P\to T$ or $Q\to T$. The product has the Cartesian product of the vertex sets, with adjacency requiring adjacency in both coordinates.

Suppose $A,B$ are connected, triangle-free and nonbipartite, and neither maps to the other. Suppose both are multiplicative and have bounded tests at $\gamma$. For each $T\in\{A,B\}$ increase its test size to at least $\max(3,|V(A)|,|V(B)|)$. Form $P_T$ as the categorical product of one copy of every connected graph on at most this many vertices that does not map to $T$, up to isomorphism. This is the product construction used for circular cliques in [the density paper, Section 2](https://github.com/1337isnot1337/solved-conjectures/blob/00b5929c1a7844d7189f259b502ac804bd10ab28/research/polynomial-removal-thresholds-dense/PROOF.md).

* No factor is bipartite. Each admits walks of every sufficiently large length between any two fixed vertices, by walking to an odd cycle, choosing the required parity there and adding backtracks. Taking the same length in every coordinate shows that $P_T$ is connected.
* Multiplicativity gives $P_T\not\to T$. The factor $K_3$ gives a projection to $K_3$, so $P_T$ has chromatic number three.
* If $P_T\not\to G$, every subgraph of $G$ of order at most the test size maps to $T$. Otherwise one of its connected components would be a factor and projection would give $P_T\to G$. Thus all such $G$ of minimum degree at least $\gamma|V(G)|$ map to $T$. By [GJS, Theorem 1.4](https://arxiv.org/pdf/2301.13789#page=2),

$$
 \delta_{\mathrm{poly-rem}}(P_T)\le \delta_{\mathrm{hom}}(\mathcal I_{P_T})\le\gamma .
$$

Set $H=P_A\sqcup P_B$. For any $\alpha>\gamma$, an edge-disjoint family of copies of $H$ restricts to an edge-disjoint family of the same size for each component. We obtain at least $c\varepsilon^C n^h$ pairs of component copies by multiplying the two estimates at $\alpha$, with $h=|V(H)|$. At most $\binom h2 n^{h-1}$ pairs have a collision. If $n\ge2\binom h2/(c\varepsilon^C)$, at least half the lower bound remains. Otherwise even one copy gives normalized density at least $(c\varepsilon^C/(2\binom h2))^h$. Hence $\delta_{\mathrm{poly-rem}}(H)\le\gamma$.

On the other hand $H\not\to A$ and $H\not\to B$, whereas $P_A\to B$ and $P_B\to A$ by projection. In particular no $\mathcal I_H$-free graph can receive maps from both $A$ and $B$. Suppose each of $A,B$ has a blow-up with minimum degree at least $4/13$ times its order, using nonempty independent classes joined completely across edges. Each blow-up is homomorphically equivalent to its original, by projection and by choosing representatives. At every density up to and including $4/13$ these two inputs rule out a common target. This proves $\delta_{\mathrm{hom}}(\mathcal I_H)\ge4/13$. They can also be blown up uniformly to arbitrarily large orders.

## 3. The pair

Let $A=K_{13/5}$, the circular clique on $\mathbb Z_{13}$ with differences $5,6,7,8$ allowed on edges. It is connected, triangle-free and nonbipartite. Indeed the step 5 gives a spanning odd cycle and three circular gaps of length at least 5 cannot fit around the circle. Its degree is 4.

For $B$ take the eight-vertex graph from [Remark 2 of the density paper](https://github.com/1337isnot1337/solved-conjectures/blob/00b5929c1a7844d7189f259b502ac804bd10ab28/research/polynomial-removal-thresholds-dense/PROOF.md). It has two disjoint edges $a_1a_2$ and $b_1b_2$ and four more vertices $w_{ij}$ with neighbours $a_i,b_j$, for $i,j\in\{1,2\}$. It is connected, has a 5-cycle, and has no triangles or 4-cycles. Indeed it is a subdivision of $K_4$ with two opposite edges left intact and the other four subdivided once each. A blow-up with two vertices at each $a_i,b_j$ and one at each $w_{ij}$ is 4-regular on 12 vertices.

**Incomparability.** Suppose $B\to A$. By symmetry take the images of $a_1,a_2$ to be $0$ and $5$ or $0$ and $6$. Vertices of $A$ with a common neighbour differ by at most three in circular distance. Thus both $b_j$ must map into the intersection of the two radius-three intervals around the images of $a_1,a_2$. This intersection is $\{2,3\}$ or $\{3\}$, and contains no edge.

Conversely suppose $A\to B$. The vertices $i$ and $i+1$ have the three common neighbours $i+6,i+7,i+8$. The first and last of these have different images, since there is a three-edge walk between them (take three steps of 5 modulo 13) and $B$ has no triangle. In $B$ two distinct vertices have at most one common neighbour. Thus $i$ and $i+1$ have the same image for every $i$, an impossibility.

**Multiplicativity.** For $A$ this is Tardif's theorem for circular cliques of ratio below 4. For $B$ it is Wrochna's theorem for graphs without a 4-cycle. See [Wrochna, pages 1–2](https://arxiv.org/pdf/1601.04551#page=1) for both results.

**Bounded tests for circular cliques.** We use [Theorem 2 of the density paper](https://github.com/1337isnot1337/solved-conjectures/blob/00b5929c1a7844d7189f259b502ac804bd10ab28/research/polynomial-removal-thresholds-dense/PROOF.md). For relatively prime positive $p,q$ with $2<p/q<3$, the circular clique $K_{p/q}$ has a bounded test at every density strictly above $1-2q/p$. This gives the test for $A$ since $3/13<\gamma$, and also for $C_5=K_{5/2}$ since $1/5<\gamma$. We next prove the required test for $B$.

## 4. A bounded test for the eight-vertex graph

First, any proper induced subgraph of $B$ maps to $C_5$. Deleting one of the four degree-three vertices leaves a 5-cycle with two leaves. For deletion of $w_{21}$ send $a_1,a_2,b_1,b_2$ to $0,1,2,3$ around a 5-cycle. Each remaining cross pair has a common neighbour there, so the other three $w_{ij}$ can be placed. Symmetry handles the other deletions. In particular every map to $B$ from a graph not mapping to $C_5$ uses every vertex of $B$.

**Fibre bound.** Suppose $D\not\to C_5$, $\delta(D)\ge t|V(D)|$ and $t>3/10$. In every map $D\to B$ each fibre has size strictly less than $t|V(D)|$.

Write $\alpha_i,\beta_j,x_{ij}$ for the proportions sent to $a_i,b_j,w_{ij}$, and put $x=\sum x_{ij}$. Surjectivity implies that the total proportion on the neighbours of each vertex of $B$ is at least $t$. At the $w_{ij}$ this gives $\alpha_i+\beta_j\ge t$, hence $1-x\ge 2t$. Summing the four inequalities at $a_i,b_j$ gives $1+x\ge4t$.

The two inequalities at $b_1,b_2$ imply $\alpha_1+\alpha_2\le1-2t$. Both $\beta_j$ are at least $t-\alpha_2$, so

$$
 1\ge \alpha_1-\alpha_2+2t+x\ge 2\alpha_1+8t-2.
$$

Thus $\alpha_1\le3/2-4t<t$, and likewise for the three other degree-three vertices. The inequalities at $a_2,b_2$ give $\alpha_1+\beta_1\ge 2t-2(x-x_{11})$. Adding $\alpha_2+\beta_2\ge t$ and the proportion $x$ gives

$$
 1\ge 3t-x+2x_{11}\ge5t-1+2x_{11}.
$$

Consequently $x_{11}\le1-5t/2<t$, and the same holds for the other $x_{ij}$. This proves the bound.

**Choosing a small set.** Fix $3/10<t<\gamma$ and $0<\rho<\gamma-t$. Let $k_5$ be the test size for $C_5$ at $\gamma$. Let $G$ have $n$ vertices and minimum degree at least $\gamma n$. If $G\to C_5$, then $G\to B$. Otherwise it contains a set $W$ of at most $k_5$ vertices with $G[W]\not\to C_5$.

There is a constant $s$ depending only on $t,\rho,\gamma,k_5$ and a set $S\supseteq W$ of size at most $s$ such that

1. every vertex of $S$ has at least $t|S|$ neighbours in $S$,
2. all but at most $\rho n$ vertices of $G$ have at least $t|S|$ neighbours in $S$.

For details take $t<r<\gamma$. Sample $m$ independent uniform vertices with replacement. Each fixed vertex has fewer than $rm$ sampled neighbours with probability at most $\exp(-2(\gamma-r)^2m)$ by Hoeffding's inequality. For a sampled vertex, condition on it and use the other $m-1$ trials. For large $m$ the failure probability is at most $\exp(-(\gamma-r)^2m/2)$. By a union bound over $W$ and the sampled positions and Markov's inequality on the number of failures in $V(G)$, the probability that any prescribed or sampled vertex fails or that more than $\rho n$ vertices fail is below $1/2$ for a sufficiently large constant $m$. Also choose $m$ with $rm\ge t(m+k_5)$. If $n>2m^2$ the probability of a repeated sample is below $1/4$. Take a successful sample with distinct vertices and adjoin $W$. For smaller $n$ take $S=V(G)$. Thus $s=2m^2+m+k_5$ suffices.

**Extending a colouring.** Assume every subgraph on at most $s+6\cdot8^s$ vertices of $G$ maps to $B$. Some map $f:G[S]\to B$ extends to $G[S\cup U]$ for every set $U$ of at most six vertices, one set at a time. Otherwise, for each of the at most $8^s$ maps choose a set witnessing failure. Their union with $S$ contradicts the assumption.

Let $D$ be the set of vertices with at least $t|S|$ neighbours in $S$, so $S\subseteq D$ and $|V(G)\setminus D|\le\rho n$. The fibre bound applied to $G[S]$ shows that every vertex of $D$ sees two different colours on $S$. Two different colours have at most one common neighbour in $B$. Thus each vertex of $D$ has a unique possible colour in any extension containing it. Existence for singletons and pairs proves that these colours together give a homomorphism $g:G[D]\to B$ extending $f$.

Now $G[D]$ contains $W$, and its minimum degree is at least $(\gamma-\rho)n>tn\ge t|D|$. Apply the fibre bound again, this time to $g$. Each vertex off $D$ has at least $(\gamma-\rho)n$ neighbours in $D$, so we can choose two of them with distinct colours. For any one or two vertices off $D$ take these vertices and their chosen neighbours, at most six vertices in total. An extension of $f$ to this set agrees with $g$ on the chosen neighbours, forcing unique colours for the vertices off $D$ and respecting any edge between them. To check an edge from such a vertex to any vertex of $D$, include the latter with the former and its two chosen neighbours. This uses at most four vertices and forces the same colours. Thus $G\to B$, proving the bounded test and completing the theorem.

## 5. Scope and sources

The two-target argument concerns a **single** $\mathcal I_H$-free target as in GJS. If the target could depend on the input, with just a uniform bound on its order, the two inputs here would not give the same lower bound. The [earlier argument on the ordering of four thresholds](https://itsdavis.com/solved-conjectures/results/fox-wigderson-removal-thresholds/proof/) used the common-target requirement for the ordinary $H$-free homomorphism threshold. For $\mathcal I_H$-freeness we instead need graphs incomparable under homomorphisms.

* L. Gishboliner, Z. Jin and B. Sudakov, [The minimum degree removal lemma thresholds](https://arxiv.org/abs/2301.13789), Theorem 1.4 and Section 6.
* C. Tardif, Multiplicative graphs and semi-lattice endomorphisms in the category of graphs, Journal of Combinatorial Theory B 95 (2005), 338–345. See also [Wrochna's account](https://arxiv.org/pdf/1601.04551#page=1).
* M. Wrochna, [Square-free graphs are multiplicative](https://arxiv.org/abs/1601.04551), Journal of Combinatorial Theory B 122 (2017), 479–507.
* [Polynomial removal thresholds of 3-chromatic graphs are dense in the interval from zero to one third](https://github.com/1337isnot1337/solved-conjectures/blob/00b5929c1a7844d7189f259b502ac804bd10ab28/research/polynomial-removal-thresholds-dense/PROOF.md), Theorem 2 and its proof in Section 4, the product argument in Section 2 and the graph in Remark 2. The bounded test for circular cliques is a mathematical dependency of this proof.

If you use the argument, please cite this version and the bounded test for circular cliques.
