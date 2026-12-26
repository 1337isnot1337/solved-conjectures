# More than two classes on the same palette

OpenAI Codex and Cinna Davis, 26 December 2026

We apply the prescribed-palette estimate (1) from *Unequal list lengths and covers on a prescribed palette* to several families on the same set of points.

Let $`2\le q\le k^p`$ for fixed $`p>0`$, $`1\le t\lt q`$, and $`\alpha=t/q`$. Fix rational $`0\lt z_i\lt1`$ for $`1\le i\le q`$ with $`\sum_i z_i=t`$. Each palette point receives exactly $`t`$ distinct labels from $`[q]`$. We seek families $`A_i`$ of $`k`$-sets such that in every labeling some member of some $`A_i`$ has label $`i`$ at all of its points.

For any fixed $`\gamma>0`$, the least possible order of the palette under the simultaneous bounds $`|A_i|z_i^k\le k^{O_{\gamma,p}(1)}`$ is

```math
 k+\frac{q-t}{t}\frac{k^2}{\log k}.
```

The constants are independent of all the biases and of $`q,t`$ in this range. Setup takes $`2^{O_{\gamma,p}(k^\gamma)}`$ bit operations plus polynomial work in $`k`$ and the input length. Retained bits and the bit cost of a query by family and record number are polynomial in $`k`$. Repeats count. The lower bound allows real biases and arbitrary families.

Two cases have familiar interpretations.

* If $`t=1`$ the labels form a coloring. At equal biases the union is a $`k`$-uniform hypergraph of chromatic number greater than $`q`$ with at most $`q^k k^{O_{\gamma,p}(1)}`$ records on $`\Theta_{\gamma,p}(qk^2/\log k)`$ vertices. Conversely an obstruction within this count bound yields families by taking each $`A_i`$ equal to its edge set, so the palette order also applies to ordinary obstructions at this scale.
* If $`t=q-1`$ each point has one omitted label. Put one vertex per record in the indicated part of a complete $`q`$-partite graph. A proper list coloring assigns each palette point used to the unique part using it. Omit that label at that point and make any choice elsewhere. No list in part $`i`$ could be entirely labeled $`i`$, a contradiction. Conversely avoiding all the events gives a proper list coloring by choosing a point with omitted label $`i`$ on each list in part $`i`$. Thus the palette order is $`k+k^2/((q-1)\log k)`$ for these list-size budgets, even at unequal biases.

## Construction

Write $`h=\lceil\log_2 k\rceil`$. In estimate (1) take $`K=n=k`$ and any fixed $`P>p+3`$. Use its constants $`A_0,D`$. Fix an integer $`C\ge\max(A_0,D)`$. Take $`N`$ to be the least power of two at least

```math
 4C\left(k+\frac{1-\alpha}{\alpha}\frac{k^2}{h}\right).
```

For large $`k`$ we have $`N\le k^P`$ and $`\lambda=Ck/N\le\alpha/2`$. Indeed $`\alpha N\ge4C(\alpha k+(1-\alpha)k^2/h)\ge4Ck`$. Set

```math
 s_i=z_i+\lambda(1-z_i/\alpha).
```

These thresholds are convex combinations of $`z_i`$ and $`\alpha`$, sum to $`t`$ and satisfy $`s_iN\ge Ck`$. Apply (1) separately at each density $`s_i`$ on the same $`N`$ points. The actual label densities sum to $`t`$, so at least one threshold is attained. Also

```math
 s_i-z_i=\frac{\lambda}{1-\lambda/\alpha}(1-s_i/\alpha).
```

With $`C'=C/(1-\lambda/\alpha)\in[C,2C]`$, the log of the normalized count is at most

```math
 D\ln k+\frac{k^2}{Ns_i}\left(D(1-s_i)-C'(1-s_i/\alpha)\right)
 \le D\ln k+\frac{2Ck^2}{N}\frac{1-\alpha}{\alpha},
```

by $`\ln(s_i/z_i)\ge(s_i-z_i)/s_i`$. This is $`O_{\gamma,p}(\ln k)`$. A polynomial number of family tables preserves the asserted complexities.

## Necessity

Any obstruction has $`N\ge k`$. Put $`d=(k-1)/2`$. If $`d(1-\alpha)\lt8`$, the claimed order is $`O(k)`$, so suppose otherwise. Enlarge the palette by unused points if needed to have $`N\ge\lceil d/\alpha\rceil`$. Below we obtain a lower bound larger than this cutoff for all large $`k`$ in the present range whenever the enlargement could be necessary.

Prescribe real class sizes

```math
 x_i=z_iN+d(1-z_i/\alpha).
```

They sum to $`tN`$ and lie between $`d`$ and $`N-d(1-\alpha)/\alpha`$. For the rest of the argument $`N`$ denotes this possibly enlarged size. First round the $`x_i`$ down. Fewer than $`q`$ units remain to be assigned. On the indices with $`z_i\ge\alpha/2`$ the sum of $`z_i`$ is at least $`q\alpha/2`$. Give each such index capacity $`\lceil2z_i/\alpha\rceil`$ extra units and distribute the remainder arbitrarily within those capacities. This fits below $`N`$ because each capacity is at most $`3/\alpha`$. The resulting integer sizes $`b_i`$ satisfy

```math
 0\le b_i\le N,\quad \sum_i b_i=tN,\quad b_i\le x_i+4z_i/\alpha .
```

Realize these sizes by giving class 1 the next $`b_1`$ points in a cyclic sequence of the palette, then class 2 the next $`b_2`$, and so on. No class repeats a point, and exactly $`t`$ full cycles are used. Randomly permute the palette. Each class is marginally uniform at its size, regardless of dependence between classes. Put $`S=\sum_{j=0}^{k-1}1/(N-j)`$. By the weighted mean calculation of Section 1 of *Indexed list obstructions on a common palette of optimal order*, a specified list in class $`i`$ has log probability relative to $`z_i^k`$ at most

```math
 \frac{b_i-z_iN-d(1-z_i)}{z_i}S
 \le -\frac{d(1-\alpha)-4}{\alpha}S
```

when its probability is positive. The union bound and $`S\ge k/N`$ force

```math
 \ln\left(\sum_i |A_i|z_i^k\right)\ge
 \frac{d(1-\alpha)-4}{\alpha}\frac{k}{N}.
```

The left side is $`O(\ln k)`$, since the counts have polynomial overhead and $`q\le k^p`$. This gives the claimed lower bound. To justify the enlargement, when $`\lceil d/\alpha\rceil>k`$ we have $`\alpha\lt1/2`$. At $`N=\lceil d/\alpha\rceil`$ the right side would be $`\Omega(k)`$, impossible. When $`\lceil d/\alpha\rceil\le k`$ no enlargement was made.
