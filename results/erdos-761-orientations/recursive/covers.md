# The Erdős–Neumann-Lara bound for all set-defined classes

**Class theorem for [Erdős 761](https://www.erdosproblems.com/761).** Write $s=\chi(G)\ge2$ for the ordinary chromatic number of a finite simple graph. Suppose its vertices are distinct $d$-tuples and adjacency is given by any fixed Boolean test of the cross-equalities $x_i=y_j$. For some orientation of $G$, every partition into sets without a directed four-cycle needs at least

```math
\frac{c_d s}{(\ln(2s))^3}
```

sets, where $c_d>0$ is independent of the test and the tuple family. This implies the same lower bound on the maximum dichromatic number over orientations. It applies to all the set-defined classes of [Adenwalla, Braunfeld, Hons, Sylvester and Zamaraev, Definition 1.1](https://arxiv.org/pdf/2607.23754v2#page=4), including arbitrary induced subgraphs, without a fullness assumption. There is no restriction on the number of labels or the degree of a vertex. We give two more general bounds below.

## Fractional local covers

Take a finite collection of bicliques of $G$ with nonnegative weights. Their two sides need not be independent in $G$. Require total weight at least one on each edge and total weight at most $D$ at each vertex. This is the fractional vertex cover parameter for the family of complete bipartite graphs in [Csirmaz, Ligeti and Tardos](https://arxiv.org/pdf/1311.5027#page=2). Assume $D\ge1$. Put

```math
t=\lceil8\log_2(2s)\rceil,\qquad
L(s,b)=\left\lceil e(b+1)((b+1)\ln(2s)+1)\right\rceil .
```

**Theorem 1.** There is an orientation requiring at least $s/L(s,\lceil2D(t-1)\rceil)$ colours to avoid monochromatic directed four-cycles. In particular this is at least $c s/(D^2(\ln(2s))^3)$ for an absolute $c>0$.

We use the two [finite lemmas for integral covers](../biclique-covers.md). Fix a proper $s$-colouring, calling its colours labels. Choose a tournament on the labels in which every two disjoint sets of $t$ labels have an alternating directed four-cycle between them. Orient all edges by this tournament. This choice will also work for Theorem 2 below.

Take any vertex set $X$ avoiding directed four-cycles. Restrict the bicliques to $X$. Each restriction has a side with at most $t-1$ distinct labels, since labels on opposite sides are disjoint and representatives would otherwise realise a forbidden cycle. Mark such a side. For an edge $uv$ in $G[X]$, the total weight of the bicliques covering it is at least one, and each marks one of its two endpoints. In a separate auxiliary orientation direct this edge towards an endpoint marked with weight at least $1/2$.

For a vertex $u$ sum, over the bicliques containing it, their weight times the number of distinct labels on their marked side. This sum is at most $D(t-1)$. Each distinct label on an auxiliary out-neighbour contributes at least $1/2$ to it, as can be seen by picking just one such neighbour per label. Hence at most $\lceil2D(t-1)\rceil$ labels occur on those out-neighbours. By the separating-sets lemma in the cited note, a proper colouring and an auxiliary orientation with at most $b$ such labels at each vertex give an ordinary colouring of $G[X]$ with $L(s,b)$ colours. Partitioning into $q$ sets like $X$ and using disjoint palettes gives $s\le qL(s,b)$. This proves Theorem 1.

## Applying the fractional cover to cross-equalities

Take the exact cross-equality pattern of an ordered adjacent pair. Use only patterns realised by such pairs, at most $2^{d^2}$ patterns. For one pattern let $I$ and $J$ be its sets of participating left and right coordinates. Specify the actual values of these coordinates on both sides, retaining only specifications realising the pattern on $I\times J$. Every specified value occurs on both sides.

On the left take all tuples matching their specification and having no unspecified coordinate equal to any specified value. Do likewise on the right. These conditions retain the original adjacent pair with this specification. A cross pair has exactly the desired pattern if and only if the two sets of unspecified values are disjoint. The criterion is valid with repetitions inside either tuple. It cannot hold for a tuple paired with itself, since a pattern realised by distinct tuples omits at least one diagonal entry.

Split the whole finite value set into red and blue independently by fair coins. Keep the left tuples whose unspecified values are all red and the right tuples whose unspecified values are all blue. The result is a biclique if both sides are nonempty. Give it weight $4^d$ times the probability of this split, summing over all splits and specifications. Every eligible pair is retained with probability at least $2^{-2d}$. For each pattern a vertex belongs to at most one specification as a left tuple, since its left values also determine all participating right values. The same holds on the right. Consequently the load per vertex is at most

```math
D=2^{d^2+1}4^d .
```

Theorem 1 gives the assertion. The fractional step avoids any dependence on the size of the value set that could arise from choosing a finite separating family for those values.

## Bipartite subgraphs of bounded induced matching number

A different extension allows the weighted pieces to be arbitrary bipartite subgraphs. We keep the same edge coverage and vertex load conditions. In each piece the largest induced matching, measured within the piece, is to have size at most $r\ge1$. We can even use images of bipartite graphs under homomorphisms into $G$, measuring the load by counting each piece once at a vertex in its image. In this version measure the induced matching number in the domain of the homomorphism.

**Theorem 2.** With the same tournament orientation the lower bound is $s/L(s,\lceil4DB\rceil)$, where

```math
B=4rt\sum_{i=0}^r\binom{4rt}{i}.
```

For fixed $D,r$ this is at least a positive constant times $s/(\ln(2s))^{2r+3}$. In particular it applies when the edges of each piece form the nonzero entries of a matrix of rank at most $r$ over any field. An induced matching then gives a nonsingular diagonal submatrix.

**Counting lemma.** A bipartite graph with no $K_{t,t}$ and no induced matching larger than $r$ has matching number at most $B$.

Take any matching of size $a\ge 4rt$, restricting to its endpoints. Make an auxiliary simple graph on its $a$ pairs by joining two if there is at least one off-diagonal edge between them. Its independence number is at most $r$. If its degrees are $d_i$, taking vertices earlier than all their neighbours in a random ordering gives an independent set of expected size $\sum_i 1/(1+d_i)\ge a^2/(a+\sum_i d_i)$. Thus the bipartite graph on the matched endpoints has at least $a+\sum_i d_i/2\ge a^2/(2r)$ edges.

Select $4rt$ right vertices on which there are at least $2ta$ incident edges from the matched left vertices, by averaging. At least $a/(4r)$ rows have at least $t$ neighbours there, since otherwise there would be fewer than $at+(a/(4r))4rt=2at$ incidences. On these columns, the row neighbourhoods have VC dimension at most $r$. Shattering $r+1$ columns would provide the singleton traces of an induced matching on them.

For clarity, the number of traces on $p$ points with VC dimension at most $r$ is at most $\sum_{i=0}^r\binom pi$ by the Sauer–Shelah lemma. Deleting one point gives the union of the two trace families according to absence or presence of the point, plus their intersection for the extra multiplicities. The union still has VC dimension at most $r$ and the intersection at most $r-1$, since otherwise the original family would shatter one more point. Induction with the empty family and zero-point cases gives the formula. Each trace of size at least $t$ occurs fewer than $t$ times by the forbidden biclique. This proves $a\le B$. Smaller matchings already meet the bound.

**Proof of Theorem 2.** In each piece restrict to vertices mapping into $X$ and pull back the proper labels. Choose a maximal matching whose endpoint labels are all distinct. On its endpoints there can be no $K_{t,t}$, by the tournament property and the distinct labels. By the counting lemma the matching has at most $B$ edges. Its at most $2B$ labels hit every edge in the piece by maximality, since the endpoint labels on any edge are different.

For each edge of $G[X]$ each covering piece now marks at least one endpoint by these labels. As in Theorem 1 direct it towards an endpoint marked with weight at least $1/2$. The weighted count of marked labels at a given vertex is at most $2DB$, giving at most $4DB$ outgoing labels. The separating-sets argument finishes the proof.

## Limits and attribution

The [original integral local-cover result](../biclique-covers.md) supplies the tournament and separating-sets estimates. Bounded searches on fractional local covers, induced matchings, low-rank nonzero patterns, set-defined graphs and the orientation conjecture supplement the [ordinary problem screen](https://github.com/1337isnot1337/solved-conjectures/issues/69#issuecomment-7652229513). The [Gyárfás–Sumner theorem for set-defined classes](https://github.com/1337isnot1337/solved-conjectures/blob/7d472aa68e2629af6a2fdeb19497c25cd44d4d6e/research/gyarfas-sumner/set-defined/PROOF.md) concerns induced forests and uses a different argument. No earlier proof of these orientation implications was located in this search.

These bounds leave [the unrestricted problem](https://github.com/1337isnot1337/solved-conjectures/issues/69) open. When the girth exceeds four even a fractional biclique cover of load $D$ implies at most $D|V(G)|$ edges, since every nonempty biclique is a star. The same estimate holds on subgraphs by restricting the stars. The directed four-cycle criterion itself imposes no restriction in this regime.

The [finite diagnostic](check_covers.py) checks the split construction on 10,752 ordered tuple pairs, the density and shattering arguments on 4,165 square binary matrices with full diagonal, and the [companion obstruction](README.md) on 38,874 insertion words. The general results use the proofs above.
