# Quantitative forms of the one-sail question

[Problem and sources](README.md) · [Matching criterion](matchings.md) · [Mixed-field construction](mixed-fields.md)

The universal quantifier over fixed palette sizes in [Sárközy's Problem 1.3](https://real.mtak.hu/162638/1/98.pdf#page=2) makes a difference. One can refute the conjecture using a construction with missing pairs, or with a growing excess of matchings over the linear budget, within the limits below.

Write $m_t(n)$ for the minimum number of [admissible matchings](matchings.md) partitioning a $t$-colored complete graph of order $n$, with the coloring also chosen to minimize this number. On a partial graph the triangle restriction uses just its present edges.

**Theorem.** The following assertions are equivalent. In each, take every fixed positive integer $t$, every fixed $C,A>0$ and every fixed $0\lt\delta\lt1$ as applicable. Orders are sufficiently large depending on the parameters. The system statements concern every Steiner triple system of order $n$ and every $t$-coloring of its blocks.

1. There is a monochromatic sail.
2. There are at least $n^{1-\delta}$ vertex-disjoint sails all in a single color.
3. There are at least $n^{2-\delta}$ monochromatic sails.
4. No $t$-colored graph of order $n$ with at most $Cn^{2-\delta}$ missing pairs admits a partition into at most $Cn$ admissible matchings.
5. The complete graph satisfies $m_t(n)>n\exp((\log\log n)^A)$.

This neither proves nor refutes the five assertions. In particular the [45-color examples](mixed-fields.md) have sublinear packings but their upper bound on packing size is still $n^{1-o(1)}$.

## Filling the missing pairs

Suppose 4 fails along an unbounded sequence. Delete all vertices with more than $n^{1-\delta/2}$ missing neighbors. There are at most $2Cn^{1-\delta/2}$ such vertices. On the remaining $n'=(1-o(1))n$ vertices keep the original matchings by restriction and write $H$ for the graph of missing pairs. Its maximum degree is at most $\Delta=\lfloor n^{1-\delta/2}\rfloor$.

Choose a fixed integer $k>4/\delta$. Label the vertices by distinct length-$`k`$ words on $a=\lceil n^{1/k}\rceil$ symbols. Give each edge of $H$ the fresh color of the first coordinate in which the words differ. In a fixed color $j$ and for a fixed unordered pair of symbols there, greedily split the edges into at most $2\Delta$ matchings. At the time an edge is processed its endpoints together forbid fewer than $2\Delta$ choices.

These matchings are admissible. Between different prefixes of length $j-1$ there are no edges of color $j$, and within each prefix all the endpoints use just two symbols at coordinate $j$. Edges of color $j$ between these endpoints have to cross the resulting bipartition. The fresh colors preserve all the old matchings' admissibility as well. The total additional cost is at most
```math
 2k\binom a2\Delta=O_k(n^{1+2/k-\delta/2})=o(n).
```
Consequently $m_{t+k}(n')=O(n')$ along this sequence, which refutes 1 by the [complete graph criterion](matchings.md). This proves that 1 implies 4.

## Deleting blocks

If 2 fails, take a maximal packing of vertex-disjoint monochromatic sails, permitting different colors. It has fewer than $tn^{1-\delta}$ members, since each color separately contributes fewer than $n^{1-\delta}$. Delete every block incident to their vertices. This kills every monochromatic sail and removes at most $7tn^{1-\delta}(n-1)/2$ blocks. If 3 fails, simply delete one block per monochromatic sail, again leaving no such sail.

In either case the surviving blocks give a graph missing $O_t(n^{2-\delta})$ pairs. Color their pairs by their blocks and use one matching for each choice of opposite point and color. As in the [criterion](matchings.md), a triangle of the matching color through a matched edge on its endpoint set would give a sail entirely in the surviving blocks. Thus these at most $tn$ matchings refute 4. This proves that 4 implies both 2 and 3, each of which immediately implies 1.

## Enlarging a complete graph

We show that failure of 5 implies failure of 1. Suppose along an unbounded sequence we have a complete witness of order $n$ at cost at most $n\exp((\log\log n)^A)$. Use an integer $k>\max(A,1)$, and let $\mathcal P$ consist of the first $k$ primes. For each of them take the largest power $h_p$ of $p$ at most
```math
 a=\left\lfloor\frac{\log\log n}{10k\log\log\log n}\right\rfloor .
```
Take
```math
 L=\prod_{p\in\mathcal P} h_p-1,\qquad
 q=\binom{2L}L,\qquad
 D_p=\binom{2L}{h_p-1}.
```
Since $a/p\lt h_p\le a$, we have $L=\Theta_k(a^k)$, so $\log q=\Theta_k(a^k)$ eventually exceeds $(\log\log n)^A$. Meanwhile $\log D_p\le a\log(2a^k)\le (\log\log n)/3$ for large $n$.

Use $q$ cells of size $n$, indexed by the $L$-sets in $[2L]$. The [mixed-field construction](mixed-fields.md) gives a bounded palette and $O_k(qn)$ admissible matchings for all pairs between cells, as follows.

- Use the same incidence vectors $v_p$ of dimension $D_p$. Their self-products are one and their mutual products are zero or one modulo $p$. If an intersection gives one for every prime, its size differs from $L$ by a multiple of $L+1$, so the sets coincide.
- Keep the three alternating tests in characteristic two. For each odd prime $p$ use the same quadratic form $Q(X)=\tfrac12\sum_i X_i^2$ over $\mathbb F_p$. A zero mutual product gives quadratic coefficient one in the translated test of the squared difference. At least one evaluation at $0,1,2$ is then nonzero. Keep a separate color for every choice of prime, evaluation and nonzero value. Assign every pair to one successful test.
- As there, use spaces of least dimension giving size at least $n$ over the fields of orders four and the odd primes. The dimension bounds above allow all the indicated coordinates. Group by cell-index sum modulo $q$ and vector sum, costing $O_k(qn)$ in total. The same parallelogram identity excludes a triangle on the matching endpoints for every odd $p$, since $4s\ne2s$ for nonzero $s$. The characteristic-two tests are unchanged.

Copy the order-$`n`$ witness inside each cell, using its own palette disjoint from all the new colors. Pool corresponding matchings over the cells. There are no edges of these old colors between different cells, so admissibility is preserved. This costs at most $n\exp((\log\log n)^A)\le qn$ additional matchings. We now have linear cost in order $qn$ with a fixed palette, refuting 1 by the criterion. Conversely 5 implies that $m_t(n)/n$ tends to infinity for each fixed $t$, which gives 1 by the same criterion.

The palette sizes can change in these implications. None of the quantitative strengthenings is inferred for an individual fixed value of $t$ from the one-copy statement at that same $t$.

Written research reduction for [issue 852](https://github.com/1337isnot1337/solved-conjectures/issues/852), 12 December 2026. Cinna Davis and GPT-6.3 Astra. No independent review or Lean verification claimed.
