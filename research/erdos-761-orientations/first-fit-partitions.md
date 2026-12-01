# Counting first-fit acyclic partitions in a random orientation

**Partial reduction for Erdős 761.** For a given finite simple graph $G$ and palette size $q$, the following nonnegative sum gives a sufficient condition for $G$ to have an orientation of dichromatic number greater than $q$. It counts partitions after all single-vertex moves to an earlier colour have been exhausted. Whether one can make this sum less than one on a subgraph of every sufficiently high-chromatic graph is open here.

Give each undirected edge a fair independent direction. For an orientation $D$, let $M_q(D)$ count ordered acyclic partitions $(A_1,\ldots,A_q)$ such that no vertex can be moved to an earlier class without creating a directed cycle. Trailing empty classes are allowed. These are precisely the partitions obtainable by first-fit dicolouring using at most $q$ classes, as one sees by presenting the classes consecutively. Starting from any legal $q$-partition, each legal move to an earlier class strictly lowers the sum of the vertex colour indices. Hence $M_q(D)>0$ if and only if $D$ is $q$-dicolourable. First-fit dicolouring is studied in the digrundy literature. [The digrundy number of digraphs](https://www.sciencedirect.com/science/article/pii/S0166218X22001275)

## The exact sum

For a fixed ordered partition, write $e_i=|E(G[A_i])|$ and $A_{>i}=\bigcup_{j>i} A_j$. For an acyclic orientation $D_i$ on $A_i$ and $v\in A_{>i}$, restrict the reachability order of $D_i$ to $N(v)\cap A_i$ to get a poset $P_{i,v}$. Paths defining this order can pass through any vertices of $A_i$. Let $I(P)$ count its order ideals and put $d_i(v)=|N(v)\cap A_i|$. Then

```math
\mathbb E M_q(D)=
\sum_{(A_1,\ldots,A_q)}
\prod_{i=1}^{q}
\left[
2^{-e_i}
\sum_{D_i\ {\rm acyclic}}
\prod_{v\in A_{>i}}
\left(1-\frac{I(P_{i,v})}{2^{d_i(v)}}\right)
\right].
```

Indeed, on adding $v$ to $D_i$, a directed cycle appears exactly when there is a path inside $A_i$ from an out-neighbour of $v$ to an in-neighbour. So the extension is acyclic precisely when the in-neighbours form an order ideal. Each possible in-neighbour set has probability $2^{-d_i(v)}$. Conditional on the internal orientations, the arcs determining these tests are independent across all $(i,v)$. Each cross edge is tested only at its endpoint in the later class against its earlier class. The internal orientations on distinct classes are also independent. This proves the formula. If the sum is below one then at least one orientation has $M_q=0$.

In every counted partition, every $v\in A_{>i}$ has two distinct neighbours in $A_i$ that are endpoints of a nontrivial directed path there. Both are incident to internal edges of $A_i$. In a graph of maximum degree $\Delta$, there are at most $2e_i$ vertices incident to those edges and at most $2\Delta e_i$ incidences from them to later vertices. Thus $|A_{>i}|\le\Delta e_i$. In particular the fixed bipartition used to inflate the [labelled first moment](near-bipartite-orientations.md) contributes zero to this sum whenever its first side has fewer than $|A_2|/\Delta$ internal edges. Bounding the total still requires controlling other partitions.

## Two checks on what is counted

On a single consistently directed cycle of length $\ell\ge3$, $M_2=\ell$. Each counted first class omits a single vertex. The single-vertex recolouring graph of all valid two-colourings is connected. Indeed its states are all the nonempty proper subsets of the cycle vertices. Each can be reduced to a singleton, and any two singleton states are joined via their two-element union. Thus first-fit partitions can still overcount connected components.

On the complete graph $K_n$, every acyclic internal orientation on a class of size $a$ is a total order, with $a+1$ ideals. For $q=2$ the formula reduces to

```math
n!\sum_{a=0}^{n}2^{-\binom a2-\binom{n-a}2}
       \left(1-(a+1)2^{-a}\right)^{n-a},
```

with the empty product interpreted as one. The first-fit expectation is approximately $1.27725$ at $n=11$ and $0.46270$ at $n=12$. This is just a check on the expression. Independently enumerating all orientations and all ordered bipartitions of every labelled simple graph on one through four vertices (75 graphs) gave exact agreement with the order-ideal formula throughout.
