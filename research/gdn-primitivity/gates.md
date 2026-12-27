# A stronger upper bound from two shortest paths

27 December 2026 UTC · Written research for [the maximum primitivity question](https://github.com/1337isnot1337/solved-conjectures/issues/1615).

**Theorem.** Let $`A`$ be a primitive entrywise nonnegative matrix of order $`n\ge3`$ with real nonnegative eigenvalues. Write $`\gamma`$ for the least positive integer for which all entries of $`A^\gamma`$ are strictly positive. Put $`N=n-1`$ and $`K=2N-\gamma`$. Then

```math
 N\le 2(K+1)^2+128(K+1).
 \tag{1}
```

Thus $`\gamma\le 2N+33-\sqrt{1024+N/2}`$. This changes the leading term in the guaranteed deficit from $`2N`$ from $`\sqrt N/2`$ to $`\sqrt{N/2}`$. For small orders the [previous bound](https://github.com/1337isnot1337/solved-conjectures/blob/8c45b4b57bae226b8a8109ae5737d00709ab56b4/results/gdn-primitivity/general.md) can be better. Neither bound attains [Newton's proposed maximum](https://doi.org/10.5281/zenodo.24883577) $`\lfloor3N/2\rfloor`$ for generalized doubly nonnegative matrices in all orders. These also require diagonalizability. The theorem here uses no such assumption.

## Two inputs

Use the support digraph, with an arc $`i\to j`$ when $`A_{ij}\gt 0`$. It is strongly connected and has a loop since the spectral radius is positive and the trace is positive. All lengths count arcs. Cycles are simple unless specified otherwise.

We use the [walk theorem and its gap bound](https://github.com/1337isnot1337/solved-conjectures/blob/8c45b4b57bae226b8a8109ae5737d00709ab56b4/results/gdn-primitivity/walks.md). For a nonempty set $`S`$ of vertices, let $`H(S)`$ consist of all finite sums of lengths of closed walks meeting $`S`$, including the empty sum. Write $`H_y=H(\{y\})`$. Its members are precisely the lengths of closed walks based at $`y`$. Call a nonmember in the nonnegative integers a gap. Count the gaps in each maximal consecutive run with the run length rounded up to an even integer. The resulting charge, also when truncated to an initial segment, is at most $`n-|S|`$. A gap $`j`$ forces at least $`(j+1)/2`$ gaps through $`j`$ by pairing $`i`$ with $`j-i`$. Any walk visiting $`S`$ can be lengthened by any member of $`H(S)`$.

Put $`m=\gamma-1`$ and choose vertices $`u,v`$ with no walk of length $`m`$ from $`u`$ to $`v`$. Write $`a_i=\operatorname{dist}(u,i)`$ and $`b_i=\operatorname{dist}(i,v)`$. We use the following facts from the [previous arbitrary-order proof](https://github.com/1337isnot1337/solved-conjectures/blob/8c45b4b57bae226b8a8109ae5737d00709ab56b4/results/gdn-primitivity/general.md).

* $`K\ge1`$, $`N\le4K^2+10K+7`$ and $`|a_i-b_i|\le K`$ for every vertex.
* Every cycle has length at most $`M=2K+2`$.

Set $`L=K+1`$, so $`M=2L`$ and $`m=2N-L`$. Assume for a contradiction that $`N\gt 2L^2+128L`$. Since $`N\le4L^2+2L+1`$, we can assume $`L\ge 63`$.

## Common vertices with unique distance levels

Choose a loop vertex $`z_*`$, a shortest path $`P`$ from $`u`$ to $`z_*`$ and a shortest path $`Q`$ from $`z_*`$ to $`v`$. Write $`A_*=a_{z_*}`$ and $`B_*=b_{z_*}`$. Loop padding gives $`A_*+B_*\ge m+1=2N-K`$. Consequently

```math
 (N-A_*)+(N-B_*)\le K.
 \tag{2}
```

Call a vertex of $`P`$ good if it lies on $`Q`$ and both its $`a`$-level and its $`b`$-level are singletons in the whole graph. At most $`2K`$ vertices of $`P`$ fail this test. In fact there are at most $`N-A_*`$ nonsingleton $`a`$-levels on $`P`$, at most $`N-B_*`$ vertices of $`P`$ outside $`Q`$, and at most $`N-B_*`$ nonsingleton $`b`$-levels on $`Q`$. Thus any interval of $`2K+1`$ consecutive levels between 0 and $`A_*`$ contains a good vertex.

Write $`d_x=a_x+b_x`$. For good $`x`$, let $`W_x`$ follow $`P`$ to $`x`$, then $`Q`$ from $`x`$ to $`v`$. Choose a good $`y`$ with $`a_y\le2K`$, so $`b_y\le3K`$ and $`d_y\le5K`$. For integer $`t\ge 2K`$ write $`U_t=\{i:a_i\le t\}`$ and let $`C_t`$ be the strongly connected component of $`y`$ in the graph induced by $`U_t`$. Write $`E_t`$ for the set of lengths of cycles in $`C_t`$. These sets are nested.

We use two consequences of the singleton levels. If $`p`$ is good and $`a_p\lt a_i,\ b_p\lt b_i`$, every shortest path from $`u`$ to $`i`$ and every shortest path from $`i`$ to $`v`$ passes through $`p`$. This gives a closed walk from $`p`$ through $`i`$ of length $`d_i-d_p`$. Also, a closed walk from $`y`$ avoiding a good vertex $`x`$ with $`a_x\gt a_y`$ stays below $`a_x`$, since along each arc $`a`$ increases by at most one.

## An early change of period

We claim that $`E_{17L}`$ contains two lengths $`g,h`$ such that $`g`$ does not divide $`h`$. Take a cycle through $`y`$ of length $`g`$. It lies in $`U_{17L}`$ by $`a_y\le2K`$ and the cycle bound, and $`g\ge2`$ since $`d_y\le m`$. Suppose all lengths of $`E_{17L}`$ were multiples of $`g`$.

Choose a good $`x`$ with $`13K+2\le a_x\le15K+2`$. Both distances exceed those of $`y`$. The subpaths of $`P,Q`$ give a closed walk from $`y`$ through $`x`$ of length $`D=d_x-d_y\ge20K+4`$. Put $`H'=H(\{x,y\})`$. We will show

```math
 g\mid D,\qquad H_y=g\mathbb Z_{\ge0}\ \cup\ (D+H').
 \tag{3}
```

The closed walk of length $`D`$ lies in $`U_{17L}`$, since on the return leg $`a\le b+K\le b_x+K\le a_x+2K`$. It therefore decomposes into cycles in $`C_{17L}`$. This proves divisibility. Both sets on the right are available by repetition or insertion.

For the converse take any closed walk at $`y`$. If it avoids $`x`$, it is confined to $`U_{17L}`$ and its length is divisible by $`g`$. Otherwise split it at the first and last visits to $`x`$. The first part lies at levels $`a\le a_x`$. The last part stays at $`b\le b_x`$, since to return to the smaller $`b_y`$ from a higher level would require another visit to $`x`$. Thus both parts lie in $`U_{17L}`$. Close the first by the prescribed return path from $`x`$ to $`y`$ and prepend the prescribed outward path to the last. Both closed walks have length divisible by $`g`$. Hence the two parts together have length $`D`$ plus a nonnegative multiple of $`g`$, by shortestness of the prescribed subpaths. The middle part is closed at $`x`$. This proves (3).

In the range $`[0,D)`$ the charge of the gaps of $`H_y`$ is at least $`2D/3`$. Each block of $`g`$ consecutive positions starting at a multiple of $`g`$ contributes $`2\lceil(g-1)/2\rceil`$. At and after $`D`$ the gaps are exactly those of $`H'`$ shifted by $`D`$, since $`g\in H'`$ and $`g\mid D`$. Also $`D`$ is present. The walk $`W_x`$ visits both $`y`$ and $`x`$, so $`m-d_x\ge0`$ is a gap of $`H'`$. Therefore

```math
 N\ge \frac{2D}{3}+\frac{m-d_x+1}{2}
   = N+\frac{D}{6}-\frac{K+d_y}{2}.
```

This is impossible because $`D\gt3(K+d_y)`$. This proves the claim. In particular the greatest common divisor of $`E_{17L}`$ is at most $`M/2=L`$, since $`g\le M`$ and that divisor is a proper divisor of $`g`$.

## Reaching the cycles and using their lengths

Suppose $`17L\le t\le A_*-2K`$. Pick a good $`x`$ in $`t\le a_x\le t+2K`$. Then $`2t-K\le d_x\le2t+5K`$. Every cycle in $`C_t`$ can be reached from $`W_x`$ by inserting a closed walk of length at most $`13L`$. No insertion is needed if the cycle already meets $`W_x`$. Moreover, any cycle in $`C_t`$ missing $`W_x`$ has length at most $`K`$, since it has to miss $`P`$ entirely and there are at most $`N-A_*`$ vertices off $`P`$.

For the insertion it suffices to visit a specified vertex $`i`$ of $`C_t`$. If $`i=y`$ there is nothing to do. Suppose first that $`a_i\gt a_y`$ and $`b_i\gt b_y`$. If $`b_i\le3K`$, the closed walk at $`y`$ through $`i`$ described above has length $`d_i-d_y\le7K`$. Otherwise take a good $`p`$ with

```math
 b_i-3K-1\le a_p\le b_i-K-1.
```

The interval lies between zero and $`t`$, since $`b_i\le a_i+K`$. Thus $`p`$ lies on $`W_x`$, and $`a_p\lt a_i`$ and $`b_p\lt b_i`$. The closed walk from $`p`$ has length $`d_i-d_p\le8K+2`$, since $`d_i\le2b_i+K`$ and $`d_p\ge 2a_p-K`$.

Otherwise $`a_i\lt a_y`$ or $`b_i\lt b_y`$, since the two levels at $`y`$ are singletons. In either case $`a_i\le4K`$ and $`b_i\le3K`$. Take simple paths from $`y`$ to $`i`$ and back inside $`C_t`$. One has length at most $`4K`$. Indeed if $`a_i\lt a_y`$, the path to $`y`$ stays below $`a_y`$ until its end, using at most $`a_y+(N-A_*)`$ steps. If $`b_i\lt b_y`$, the path from $`y`$ stays below $`b_y`$ after its start, using at most $`b_y+(N-B_*)`$ steps.

To bound the other path, choose a good $`p`$ with $`4K+1\le a_p\le6K+1`$. Then $`b_p\ge3K+1`$. A simple path between $`i,y`$ in either direction cannot visit a vertex with $`a\ge a_p+2K+1`$. It would have to pass $`p`$ first on the way up in $`a`$ and later on the way down in $`b`$, since such a vertex has $`b\gt b_p`$. Thus it uses only vertices with $`a\le8K+1`$, and has length at most $`8K+1+(N-A_*)\le9K+1`$. Together the two paths give the desired closed walk at $`y`$, a vertex of $`W_x`$.

We record the costs of using a few such insertions. Suppose a length $`g`$ is already available for repetition on a walk containing $`W_x`$ as a subsequence. To reduce a current greatest common divisor $`b`$ by adjoining a length $`h\in E_t`$, put $`b'=\gcd(b,h)\lt b`$. Any multiple of $`b'`$ can be made divisible by $`b`$ by subtracting at most $`b/b'-1`$ copies of $`h`$, using residues modulo $`b`$. For a chain of strict decreases with ratios $`r_1,\ldots,r_j`$ and product $`R`$, first visit all chosen cycles by insertions, then make the subtractions in reverse order. The cost of the visits and the copies is at most

```math
 13Lj+M\sum_{i=1}^j(r_i-1)\ \le\ M(R-1)+31L .
 \tag{4}
```

In fact $`R-1-\sum_i(r_i-1)\ge2^j-1-j`$ by expanding the product of $`1+(r_i-1)`$, and $`15j+2-2^{j+1}\le31`$ for all $`j\ge0`$. For one decrease, $`13L`$ suffices in place of $`31L`$. If the final divisor is one, every requested length at least the base length plus these cost bounds is possible. Subtract the actual cost of all visits from the requested length first, then use the residue procedure on the remaining difference from the base length. The remainder is nonnegative and divisible by the initial $`g`$, so it can be filled by repetitions. The initial visit for $`g`$ costs at most $`13L`$ separately.

## Where the common divisor becomes one

At $`t=N`$ the component is the full graph and contains a loop. Let $`t`$ be the first integer at least $`17L`$ with $`\gcd E_t=1`$. If $`t=17L`$, take any $`g\in E_t`$ and successively adjoin lengths from $`E_t`$ strictly reducing the divisor until it is one. This is possible by the definition of the greatest common divisor. The preceding construction applies since $`t+2K\le A_*`$. As $`m`$ is missing, (4) gives

```math
 2N-L=m \lt 2t+5K+13L+M(g-1)+31L\le 4L^2+83L,
```

contradicting the assumption on $`N`$.

Thus $`t\gt 17L`$. Write $`q=\gcd E_{t-1}`$, so $`2\le q\le L`$ by the early change of period. Let $`T`$ be the additive monoid generated by $`E_{t-1}`$. Every member of $`H_y`$ through

```math
 R_0=2t-K-1-d_y\ge2t-6L
```

belongs to $`T`$. Indeed a closed walk from $`y`$ visiting $`i`$ with $`a_i\ge t`$ would, by prefixing the path from $`u`$ to $`y`$ and appending the path from $`y`$ to $`v`$, give a walk of length at least $`a_i+b_i\ge2t-K`$. Thus such a visit is impossible in the stated range. All cycles in a decomposition of this closed walk are therefore in $`C_{t-1}`$.

Consequently all nonmultiples of $`q`$ through $`R_0`$ are gaps of $`H_y`$. For even $`q`$ the charge is at least $`R_0`$, since a run containing $`j`$ odd positions has length at least $`2j-1`$. For odd $`q`$ count the gaps without rounding. We obtain

```math
 2t\le
 \begin{cases}
 N+6L & q\text{ even},\\
 qN/(q-1)+6L & q\text{ odd}.
 \end{cases}
 \tag{5}
```

In particular $`t\le3N/4+3L\le A_*-2K`$. Choose $`x`$ as above for this $`t`$. Take $`g=\min E_{t-1}`$. Use a divisor chain starting at $`g`$, reducing to $`q`$ using $`E_{t-1}`$ and then to one using $`E_t`$. Applying (4) twice, we have

```math
 2N-L=m\lt 2t+80L+2L(g/q+q-2).
 \tag{6}
```

Here the overhead is bounded by $`(5+13+31+31)L`$. When $`q=3`$ the final decrease uses just one length, so $`62L`$ replaces $`80L`$.

If $`q`$ is even, (5) and (6) give $`N\lt 87L+2L^2`$, since $`2L/q+q-2\le L`$ on $`2\le q\le L`$. For odd $`q\ge5`$ they give

```math
 N\lt 87L\frac{q-1}{q-2}
    +2L\left(q-1+\frac{2L(q-1)}{q(q-2)}\right)
 \le 116L+2L(L+2).
```

Indeed the expression in parentheses is at most $`L+2`$ at $`L=q`$ and grows with $`L`$ at slope at most one. Both bounds contradict the assumption on $`N`$.

## Divisor three

If $`q=3`$ and $`g\le K`$, use the smaller overhead in (6) and (5) to obtain $`N\lt 4L^2/3+142L`$. This too contradicts our assumption since $`L\ge63`$.

Suppose $`q=3`$ and $`g\gt K`$. Now every cycle of $`C_{t-1}`$ meets $`W_x`$, by the observation about cycles missing this walk. Thus **all** lengths in $`T`$ are available for padding. Visit a cycle of length $`h\in E_t`$ not divisible by three, at cost at most $`13L`$, and repeat it zero, one or two times to obtain a walk of length $`d'`$ with $`3\mid m-d'`$. Then

```math
 2t-K\le d'\le 2t+22L,\qquad
 2N-2t-23L\le j=m-d'\le2N-2t-1 .
```

In particular $`j\gt 0`$ by (5) and our assumption on $`N`$, and $`j\notin T`$.

If $`2t\le N+3L`$, we already have $`2t\le4N/3+16L`$. Otherwise $`j\le R_0`$. Among the multiples of three through $`j`$, at least $`j/6`$ are missing from $`T`$ by pairing $`i`$ with $`j-i`$ within these multiples. All of them are gaps in $`H_y`$. This gives an additional contribution beyond the nonmultiples of three. Thus

```math
 N\ge 2R_0/3+j/6
 \ge t+N/3-47L/6,
 \qquad 2t\le4N/3+16L.
```

Substituting this bound and $`g\le 2L`$ in (6) with the smaller overhead gives $`N\lt 2L^2+122L`$. This is the last contradiction and proves (1).

## Scope

The gap estimate and the cycle bound used here are from the earlier results cited above. The additional ingredients are the decomposition (3) between two common vertices, a bounded visit cost for cycles away from the paths, and the additional count of missing multiples in the divisor-three case. The argument works for arbitrary real entries under the hypotheses, including zero and repeated eigenvalues. It uses no finite enumeration. The maximum and support questions in [Han, Johnson and Paparella, Question 4.2](https://arxiv.org/pdf/1407.7059v3#page=5) remain open in general.
