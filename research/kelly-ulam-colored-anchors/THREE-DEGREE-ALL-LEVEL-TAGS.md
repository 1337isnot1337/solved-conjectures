# Kelly–Ulam: all deletion levels are degree-tagged with at most three degrees

**Status:** proved exact ordinary-deck invariant, at every deletion size in the stated degree regime. This does not reconstruct the graph or assign original degrees to named surviving vertices. Direct written audit only; no independent review, formal certification, or priority claim.

## 1. Unconditionally recover the omitted induced-graph histogram

Let $G$ have order $n\ge3$, fix $1\le k<n$, and let $F$ be an exact isomorphism type of order $n-k$. For every graph $Q$ of order $k$, the ordinary deck determines the number of sets $S$ with
```math
 |S|=k,\qquad G-S\cong F,\qquad G[S]\cong Q.
```

Here is a general intersection-count version of the usual induced-cover counting principle. Hold fixed any induced motif $Q$ of order strictly below $n$. For $0\le j\le k$, sum
```math
 T_j=\sum_{S:\ G-S\cong F}\ \sum_{\substack{J\subseteq S\\ |J|=j}} N_Q(G-J),
```
where the outer summation is over sets of size $k$, and $N_Q$ counts induced copies by vertex subset. Group the inner $j$-deletions by the exact type $H=G-J$. This gives the observable formula
```math
 T_j=\sum_H m_j(H)\,N_F(H)\,N_Q(H),
```
where $m_j(H)$ is the $j$-deletion multiplicity (successive ordinary deletions yield it), and for $j=0$ the expression is $N_F(G)N_Q(G)$, known by Kelly averaging. Every pair of an occurrence of $F$ and a copy of $Q$ in the parent contributes $\binom{k-r}{j}$, where $r$ is the size of the intersection of the copy's vertex set with the omitted set of the $F$ occurrence. Therefore these data give all intersection-size totals by the triangular binomial transform. In particular the number of pairs where the copy of $Q$ contains all $k$ omitted vertices is $\sum_j(-1)^jT_j$. If $|Q|=k$, this is exactly the claimed joint histogram. This first step is an instance of classical Kocay/induced-cover counting (no novelty claim for it).

Consequently for each $F$ the ordinary deck knows the exact histogram, over all its deletion occurrences, of the **sum of the original degrees of its omitted vertices**: a summand is $|E(G)|-|E(F)|+|E(G[S])|$, and the omitted edge histogram follows above. This is joint information conditional on $F$, not just the pooled frequency of omitted edge counts across all cards.

## 2. The all-level theorem

**Theorem.** In any finite simple graph of order at least three with at most three distinct original degree values, the ordinary vertex deck determines, for every $1\le k<n$ and every exact type $F$ of order $n-k$, the multiset of unordered original degree tuples of the $k$ omitted vertices giving $F$, with occurrence multiplicities. The three degrees need not be consecutive or equally spaced.

Induct on $k$. The $k=1$ case is the edge deficit of each card. Suppose the result at $k-1$ is known, and fix $F$. Use an ordered table of $k$ slots in which every actual deleted set contributes all $k!$ orderings, even if some degree values coincide. For each slot the marginal dropping that slot is known: iterate the tagged $(k-1)$ cards, count their further vertex deletions yielding $F$, and assign the already omitted vertices to the remaining slots in all orders. This counts each required deletion chain once with the proper multiplicity. The ordered table is symmetric. Its sum histogram is the histogram of Section 1 multiplied by $k!$.

Suppose two such symmetric tables agree on these data. Represent their difference as a polynomial in $x_1,\ldots,x_k$, with the original degrees as the exponents. Let $W$ be the single-slot space spanned by the degree monomials and $U$ its coefficient-sum-zero subspace. Zero marginal in every coordinate says the difference lies in $U^{\otimes k}$: take a basis of $U$ plus one vector with coefficient sum one and note that marginalizing coordinate $i$ kills exactly the terms with a $U$ factor there. Equality of sum histograms says the polynomial vanishes when all variables equal $t$.

For three degrees $a<b<c$, the adjacent differences $f(x)=x^b-x^a$ and $g(x)=x^c-x^b$ form a basis of $U$. Symmetry means the table difference is a linear combination of the orbit sums of products with $h$ copies of $g$ and $k-h$ of $f$, one orbit for each $h=0,\ldots,k$. On setting all variables equal, these become
```math
 \binom{k}{h}(t^b-t^a)^{k-h}(t^c-t^b)^h .
```
Their lowest nonzero exponents are $(k-h)a+hb$, strictly increasing in $h$, so they are linearly independent. The table difference must vanish. For two degrees there is only one adjacent difference and its $`k`$th power is nonzero; for one degree the zero-marginal space is zero. This completes the induction. All operations can be done with finite integer or rational linear systems; no numerical interpolation is needed.

The same argument works at a particular deletion level for more degree values whenever distinct allowed **symmetric adjacent-box types** have distinct lower-corner degree sums. If the lower sums collide, one can compute the exact remaining linear kernel by taking the diagonal specializations of the allowed symmetric boxes. This test can be combined with the [interval support theorem](HIGHER-DELETION-TAGS.md), which identifies which boxes can occur before imposing the sum histogram.

## 3. Why the extra histogram helps, and a sharp algebraic limitation

The earlier parity trade on a box can have zero coordinate marginals but its diagonal specialization is nonzero. Thus it cannot survive the omitted-edge histogram constraint on its own. With four consecutive degree values, however, two different symmetric boxes can cancel. For $k=3$ index the three adjacent differences by their lower degree, writing $f_i(x)=x^{a+i+1}-x^{a+i}$ for $i=0,1,2$. Let $B_{002}$ and $B_{011}$ be the symmetric averages of products using those indexed triples. Their diagonal specializations are both $t^{3a+2}(t-1)^3$. Their difference is nonzero as a tensor polynomial, has zero marginals and zero sum histogram, and all its monomials have total degrees in $[3a+2,3a+5]$. Thus at a three-deletion step even a strip of the correct width for omitted edge counts $0,1,2,3$ can have ambiguity for this linear system with four degree levels. This is a local table obstruction, not a pair of realizable equal decks. It does not rule out additional graph-specific constraints.

The output is the degree multiset of the **omitted** vertices per exact surviving type. It does not give a consistent identification of survivors or the cut adjacency matrix, so the theorem is not a reconstruction proof even in the three-degree class.

## Sources and audit

The mixed cover count in Section 1 is classical in substance: compare [Thatte on Kocay and Whitney expansions](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v12i1r63/pdf/) and [Thatte's algebraic formulation](https://arxiv.org/abs/1301.4121). [Bartha and Shuva](https://www.cs.ubbcluj.ro/journal/studia-mathematica/archive/2014-4/04-bartha-shuva-final.pdf) discuss relative degree sequences, including the two-deletion deficit. The contribution here is feeding the exact omitted-edge histogram into the symmetric zero-marginal tensor and using its diagonal specialization to recover all deletion levels with up to three degree values. Priority remains uncertain. The written audit checked coverage at $j=0$, supports at $k=n-1$, repeated tags, the ordered factorial, distinct lowest exponents for unequal gaps, and the normalization of the four-degree cancellation.
