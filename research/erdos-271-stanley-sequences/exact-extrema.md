# Finite formulas for the normalized growth extrema

A counting exponent alone does not certify Type 1 in the stated dichotomy. For a digit automaton with a constant number of live children, its precise normalized term liminf and limsup can be obtained from finitely many ultimately periodic digit strings. No three-freeness assumption is needed in this calculation.

Use the [prefix model](prefix-automata.md) with radix $`b`$, a positive cutoff $`M`$, and exactly $`m`$ live children at every live tail state, where $`1<m<b`$. Write the selected prefixes in $`[M,bM)`$ as $`p_0<\cdots<p_{s-1}`$, assume $`s>0`$, and let $`d=\log_m b`$. Put $`H_i=s/(m-1)+i`$. Starting at $`p_i`$, each infinite path determines two real numbers. Let $`u`$ have as its fractional base-$`b`$ digits the successive digits taken. Let $`v`$ have as its fractional base-$`m`$ digits the successive zero-based ranks of those digits among the allowed children, in increasing order. Include both paths when rank expansions denote the same number.

The subsequential limits of the normalized terms $`a_n/n^d`$ are precisely

```math
\frac{p_i+u}{(H_i+v)^d}.
```

Indeed, each band $`[Mb^k,Mb^{k+1})`$ contains $`s m^k`$ terms. Before the band there are $`s(m^k-1)/(m-1)+O(1)`$ terms. For a continuation of length $`k`$ of $`p_i`$, its value divided by $`b^k`$ is $`p_i`$ plus its truncated digit fraction, while its enumeration index divided by $`m^k`$ is $`H_i`$ plus its truncated rank fraction and $`O(m^{-k})`$. Every infinite path gives a limiting pair, and conversely a subsequence of arbitrary paths of increasing length stabilizes prefix by prefix.

**Finite extremum rule.** Choose any $`K\ge0`$ satisfying

```math
b(m/b)^{K+1}\le \min_{0\le i\lt s} \frac{d p_i}{H_i+1}.
```

For every $`p_i`$ and every allowed prefix of length $`K`$, follow the least possible digit forever and evaluate the displayed ratio. The largest of the resulting values is the limsup. Using the greatest possible digit forever, the smallest resulting value is the liminf. The greedy continuation of a specified prefix is ultimately periodic because the terminal graph is finite. Both $`u`$ and $`v`$ at these extrema are therefore rational, and the formula retains the exact exponent $`d`$.

To prove the rule, consider the least continuation with coordinates $`(u_-,v_-)`$. If a different path first differs at position $`j>K`$, then $`v-v_-\ge m^{-j}`$ since all later rank digits of the least path are zero, and $`0\le u-u_-\le b^{1-j}`$ by the common digit prefix. Consequently

```math
u-u_-\le b(m/b)^{K+1}(v-v_-).
```

There is an identical bound on $`u_+-u`$ versus $`v_+-v`$ relative to the greatest continuation. For two ordered points in one of these comparisons, a numerator increase of at most $`d p_i/(H_i+1)`$ times the rank increase cannot raise the ratio, by $`(1+x)^d\ge1+dx`$ for $`x\ge0`$. The least path therefore maximizes the ratio on its cylinder, and the greatest one minimizes it. Compactness and the finite number of cylinders finish the proof.

For the classical ternary set, $`M=1`$, $`p_0=1`$, $`s=1`$ and the least and greatest path values are $`(0,0)`$ and $`(1/2,1)`$ at the root. The rule at a sufficiently deep level recovers the known extrema $`1`$ and $`1/2`$. Allowing only positive leading digit two followed by arbitrary zero-one ternary digits gives the limits $`2`$ and $`5/6`$ along the two endpoint paths at that root. Their ratio already exceeds two. This proposed language has gaps from the end of one band to the next exceeding the reach of every ordered pair of earlier terms, so it is not a Stanley counterexample.

[Heuberger and Krenn](https://doi.org/10.1007/s00453-019-00631-3) study periodic fluctuations in the summatory asymptotics of regular sequences more generally. The finite rule above uses the equal cardinalities of all continuation cylinders to locate the extrema relevant to this particular quotient.
