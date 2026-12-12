# A hypergraph with many sums and controlled incidences

Fix $`h\ge2`$, a bounded step probability density $`f`$ of compact support on $`\mathbb R`$ constant on the cells $`[j/L,(j+1)/L)`$ for some positive integer $`L`$, and a level $`b\gt0`$. Let $`A`$ be either 1 or $`h`$. Fix $`0\lt\eta\lt1/10`$ and suppose $`f^{*h}\ge b`$ on $`[\eta,A-\eta]`$.

**Placement lemma.** For arbitrarily large integers $`M`$ there are a finite simple $`h`$-uniform hypergraph, integer marks $`a_v`$ on its vertices and integers $`g,B\ge1`$ with the following properties. For each edge its sum is the sum of its marks. Partition integer sums into buckets $`[jB,(j+1)B)`$. A bucket is incident to a vertex if it contains the sum of some edge through the vertex.

1. Each used sum has exactly $`g`$ edges. In a bucket the edges are pairwise vertex-disjoint. The only bucket incident to all ends of any edge is its own.
2. For all but $`O_h(\eta M)`$ integers $`m\in[0,AM)`$ the $`h`$ integers $`m-h+1,\ldots,m`$ are all used and in one bucket.
3. We have $`f(a_v/M)\gt0`$ and

```math
 \frac{|V|}{(Mg)^{1/h}}\le
 \left(\frac{h!}{(1-2\eta)b}\right)^{1/h}.
```

The labels will have two levels. The first makes the number of edges at each sum concentrate. An auxiliary label ensures disjointness in the patterns to which we apply [sparse simultaneous differences](joint.md).

## Random placement

Take $`t\ge h+1`$ main labels. For the first digit use the integer-column block of [the preceding lemma](joint.md), with modulus $`Q_0`$ and $`t`$ Vandermonde columns. Each main label $`i`$ has $`m_0\sim Q_0^{1/h}`$ choices $`c`$ of a residue $`y_{i,c}`$. Within any $`h`$ distinct main labels the sums of these residues are injective modulo $`Q_0`$.

Call $`\gamma=(i,c)`$ an auxiliary label. Take the sets $`A_\gamma`$ of [the simultaneous difference lemma](joint.md), of size $`n\sim R^{1/h}`$ over modulus $`R`$, using all $`tm_0`$ auxiliary labels. Put $`Q=Q_0R`$ and $`M=LQ`$. The vertices are the pairs $`(\gamma,x)`$ with $`x\in A_\gamma`$. Take as edges those tuples on $`h`$ distinct main labels whose $`x`$-sum has a unique representation within the specified auxiliary labels modulo $`R`$. We regard each as an unordered set of vertices. As $`Q_0`$ and then $`R`$ are made large for fixed $`t`$,

```math
 |V|=tm_0n\sim tQ^{1/h},\qquad e_0=|E|\sim\binom th Q .
```

Write $`[z]_q`$ for the representative in $`[0,q)`$. Choose the following random data independently.

* One common uniform unit $`U`$ modulo $`Q_0`$.
* A uniform translation $`d_i`$ modulo $`Q_0`$ and a cell index $`j_i`$ sampled with the cell masses of $`f`$ for each main label.
* A uniform translation $`z_\gamma`$ modulo $`R`$ for each auxiliary label.

For $`v=(\gamma,x)`$ with $`\gamma=(i,c)`$, set

```math
 a_v=j_iQ+[U y_{i,c}+d_i]_{Q_0}
          +Q_0[x+z_\gamma]_R .
```

Given the main labels, an edge sum recovers the auxiliary labels modulo $`Q_0`$, then the $`x`$-sum modulo $`R`$ by subtracting the known first digits before dividing by $`Q_0`$. Thus each set of main labels contributes at most one edge to the count $`Z_s`$ at each integer sum $`s`$.

## Counts before deletion

Conditionally on $`U`$, an individual edge has the law of $`h`$ independent marks $`\lfloor MX_i\rfloor`$ with $`X_i`$ of density $`f`$. Contributions to $`Z_s`$ from disjoint sets of main labels are independent. Since at most $`O_h(t^{2h-1})`$ ordered pairs of label sets intersect, we have

```math
 \mathop{\mathrm{Var}}(Z_s\mid U)=O_h(t^{2h-1}),\qquad
 \mathbb E[Z_s\mid U]=\frac{e_0}{M}
 \left(f^{*h}(s/M)+O_{f,h}(1/M)\right).
```

For the mean formula, multiply the probability of sum $`s`$ by $`M`$ and condition on the first $`h-1`$ variables. This gives the expectation of

```math
 f\left(\frac{s-\sum_{i\lt h}\lfloor MX_i\rfloor}{M}\right).
```

Dropping all floors gives the convolution value. The arguments differ by at most $`(h-1)/M`$. A change of value requires proximity to a cell endpoint, costing $`O_{f,h}(1/M)`$ in probability because there are only finitely many jumps and the sum of $`h-1`$ variables has bounded density. This is uniform in $`s`$.

## First deletion, separating auxiliary labels

Fix $`B=\lceil1/\eta\rceil`$. Delete every edge having another edge within less than $`B`$ in sum that shares any auxiliary label with it. Here sharing the label does **not** require using the same vertex.

Fix an original edge, a candidate set of main labels for the other edge and a shared auxiliary label. There are at most $`m_0^{h-1}`$ choices of its remaining auxiliary labels. If the main label sets differ, a translation occurring just once makes the difference modulo $`Q_0`$ uniform, giving probability at most $`2B/Q_0`$ for each choice. If the main label sets agree, the difference of first digits modulo $`Q_0`$ is $`U\Delta`$, with $`\Delta`$ the fixed difference before dilation. Actual shift zero would force identical edges by uniqueness. For a nonzero shift $`\delta`$ of magnitude below $`B`$, the equation $`\Delta=\delta U^{-1}`$ has at most $`|\delta|`$ solutions by the linear congruence bound. This gives total probability per choice at most $`2B^2/\varphi(Q_0)`$. There is no union over the upper digits.

Since $`Q_0/\varphi(Q_0)\le1+\log_2 Q_0`$ (bound the $`i`$-th distinct prime factor below by $`i+1`$), these costs summed over $`m_0^{h-1}`$ choices tend to zero. For fixed $`t,B`$ the expected fraction deleted tends to zero as $`Q_0`$ grows. In each bucket the surviving edges have disjoint auxiliary labels.

## Second deletion, preventing another common bucket

Suppose a bucket other than its own is incident to all vertices of a remaining edge $`e`$. In it there are $`r`$ distinct edges meeting $`e`$, partitioning its vertices into parts $`E_j`$ of sizes $`k_j`$. Necessarily $`2\le r\le h`$, since one edge containing all the vertices would be $`e`$. The other vertices in these edges use groups $`I_j`$ of $`h-k_j`$ auxiliary labels. The groups are pairwise disjoint by the first deletion, and none of their auxiliary labels occurs in $`e`$.

Fix $`e`$, such a partition and such label groups, with **no conditioning on survival**. Also fix the differences from the last edge sum, of magnitudes below $`B`$. Condition on the first-digit data, cell indices, and upper translations for $`e`$. The full marks on $`e`$ and all low digits are known. After subtracting the known portions of the prescribed differences, divisibility by $`Q_0`$ is necessary. Divide by $`Q_0`$ and reduce modulo $`R`$. Up to a fixed vector the remaining requirements are that

```math
 \left(\sum_{\gamma\in I_j} z_\gamma-
       \sum_{\gamma\in I_r} z_\gamma\right)_{j\lt r}
```

belong to a translate of the negative of the simultaneous difference set for $`I_1,\ldots,I_r`$. The displayed vector is uniform modulo $`R`$ in all $`r-1`$ coordinates since the groups are disjoint and nonempty. The probability is $`o(1)`$ by [the difference bound](joint.md). This estimate already accounts for all choices of the high digits of the new vertices.

For fixed $`t,B,Q_0`$ the number of patterns and shifts per edge is bounded independently of $`R`$. Delete each edge with this obstruction in the first surviving graph. The expected fraction lost in this second deletion tends to zero as $`R`$ grows. Neither deletion property can be spoiled by further deletions.

## Keeping a fixed number at each sum

Call $`s`$ central if $`\eta\le s/M\le A-\eta`$. Put

```math
 a=\frac{t^h b}{h!L},\qquad
 g=\lfloor(1-\eta)a\rfloor,\qquad g'=(1-\eta/2)a .
```

For large $`t`$ and subsequently large $`Q_0,R`$, all central conditional means are at least $`g'`$ and $`g\ge(1-3\eta/2)a`$. Before deletion the expected sum of the positive deficits below $`g'`$ over the central sums is $`O_h(Mt^{h-1/2})`$ by Cauchy–Schwarz. Each deletion increases the sum by at most one. A remaining count below $`g`$ costs at least $`\eta a/2`$ in deficit. Thus the expected number of central sums with too few edges can be made at most $`\eta M`$. Indeed divide the expected deficit by $`M\eta a/2`$, first making the fluctuation contribution small with $`t`$, then making the deletion contributions small with $`Q_0`$ and $`R`$ in order.

Fix a realization with at most $`\eta M`$ such failures. Retain $`g`$ edges at each other central sum and no other edges. A missing central sum spoils at most $`h`$ candidate indices. The two ends cost $`O_h(\eta M+1)`$ and the bucket boundaries $`O_h(M/B+1)`$. This proves the asserted coverage property. The size bound follows from $`|V|\sim tQ^{1/h}`$ and the slack between $`1-3\eta/2`$ and $`1-2\eta`$.
