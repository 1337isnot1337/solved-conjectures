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

## A probability bound for sparse balanced cuts

Suppose $G$ is connected on $n$ vertices, has maximum degree at most $\Delta$, and $0<\beta\le1$, $0<\alpha\le1/2$. In the random orientation the probability that there is a first-fit bipartition $(A,B)$ with $|B|\ge\beta n$ and at most $\alpha n$ total monochromatic edges is at most

```math
2^{1+n H_2(\alpha)}
\exp\left(-2\beta n\,2^{-2\Delta\alpha/\beta}\right),
```

where $H_2$ is the binary entropy. The size condition is required only for the later class $B$.

Fix a spanning tree. The colour of its root and the set of monochromatic tree edges determine the entire ordered bipartition. Thus the number of candidate cuts with at most $\alpha n$ monochromatic edges is at most twice the sum of $\binom{n}{j}$ for $0\le j\le\alpha n$, giving the entropy factor above.

For a fixed candidate put $`U=\{u\in A:\deg_{G[A]}(u)>0\}`$ and $r_b=|N(b)\cap U|$. We have $|U|\le2e(A)$ and $\sum_{b\in B}r_b\le 2\Delta\alpha n$. Condition on the internal orientations on both sides. If either is cyclic or some $r_b=0$, this candidate cannot be counted. Otherwise, if all $r_b$ arcs between $b$ and $U$ point the same way, $b$ can join the first class. A path that would obstruct the move must have distinct endpoints incident to edges within $A$. The probability of this all-in or all-out event is $2^{1-r_b}$. The events are independent over $b$, so the conditional probability of first-fit stability is at most

```math
\prod_{b\in B}(1-2^{1-r_b})
\le \exp\left(-2|B|\,2^{-\sum_b r_b/|B|}\right)
\le \exp\left(-2\beta n\,2^{-2\Delta\alpha/\beta}\right).
```

The first inequality uses convexity of $2^{-x}$. A union bound proves the assertion. In particular, for fixed $\beta>0$ and all sufficiently large $\Delta$, take $\alpha=\beta\log_2(\Delta)/(4\Delta)$. Then $H_2(\alpha)=O_\beta((\log\Delta)^2/\Delta)$ and $2^{-2\Delta\alpha/\beta}=\Delta^{-1/2}$. The failure probability is at most $2\exp(-\beta n/\sqrt{\Delta})$. This gives a logarithmic improvement over the deterministic internal-edge bound for these cuts.

The [degree-weight estimate](fractional-threshold.md) can be imposed on the same random orientation with failure probability at most $(22/32)^n$. When $d$ is the average degree, it forces both classes of every acyclic bipartition to have more than $(d/2-5)n/\Delta$ vertices whenever that expression is positive. On graphs of very uneven degree this size estimate can be small, and the argument also leaves open the range of bipartitions with intermediate numbers of monochromatic edges.

## A necessary sparse partition in any critical counterexample at three

Let $G$ be an $s$-vertex-critical graph on $n$ vertices, let $t=\lfloor(s-1)/2\rfloor\ge10$, and suppose **every** orientation admits an acyclic bipartition. Then there is an ordered bipartition $(A,B)$ with at most $5n$ monochromatic edges satisfying the following compatibility condition. For $b\in B$, let $r_b$ count its neighbours in $A$ that lie in a component of $G[A]$ containing another neighbour of $b$. Every $r_b$ is positive. For **every** edge-disjoint family $\mathcal C$ of undirected cycles wholly inside the two classes,

```math
\sum_{C\in\mathcal C}2^{1-|C|}
+\sum_{b\in B}2^{1-r_b}
\le n H_2(5/t)\ln 2+
\ln\left(\frac{2t}{1-(11/16)^n}\right).
```

In particular the right side is $O(n\log s/s+\log s)$. This condition on the whole partition includes no maximum-degree or graph-order factor in the coefficient of $n$.

Every nontrivial cut of $G$ has at least $s-1$ edges. Otherwise properly $(s-1)$-colour each side separately, then randomly permute the colours on one side. The expected number of monochromatic crossing edges is less than one, contradicting $\chi(G)=s$. For a partition of the vertices into $h\ge2$ parts, summing the cut bounds and dividing by two gives at least $th$ edges between the parts. The Nash-Williams–Tutte theorem gives $t$ edge-disjoint spanning trees. [Nash-Williams](https://doi.org/10.1112/jlms/s1-36.1.445)

Each bipartition with at most $5n$ monochromatic edges has at most $5n/t$ such edges on one of these trees. The root and tree encoding above bounds its number of possibilities by $`2t\,2^{n H_2(5/t)}`$. Meanwhile, for any fixed bipartition with $h>5n$ monochromatic edges, the probability of being a dicolouring is at most $(1+2h/n)^n2^{-h}$ by indegree sequences on the monochromatic graph. Summing over at most $2^n$ bipartitions bounds the probability of **any** such dense dicolouring by $(11/16)^n$.

Every orientation has a first-fit bipartition by hypothesis. Therefore some specific bipartition with at most $5n$ monochromatic edges has probability at least $`(1-(11/16)^n)/(2t\,2^{nH_2(5/t)})`$ of being first-fit. Fix it. For every $b$, a cycle that prevents its move into $A$ uses two distinct neighbours in one component of $G[A]$. If $r_b=0$ stability would be impossible. Conditional on internally acyclic orientations, the all-in or all-out events on these $r_b$ useful edges bound the probability of stability by $\exp(-\sum_b2^{1-r_b})$ as above. Independently, internal acyclicity requires every cycle of $\mathcal C$ to avoid its two cyclic orientations. Edge-disjointness bounds that internal probability by $\exp(-\sum_C2^{1-|C|})$. Multiplying, and then taking logarithms against the lower bound on the first-fit probability, proves the inequality. The bipartition was fixed before choosing the cycle packing.

What remains is to use high ordinary chromatic number to contradict simultaneous internal sparsity and the cross-neighbour condition, or to exploit additional dependence among the cycle obstructions. High girth can make each summand for an internal cycle small.
