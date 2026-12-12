# Long rows and columns in the straight-shape mixture

Let $`D`$ be a skew diagram of size $`n`$, let $`r_1^\downarrow\ge r_2^\downarrow\ge\cdots`$ be its row lengths in decreasing order, and let $`V`$ be the [random partition in the skew Schur expansion](MIXTURE.md). Pad all lists with zeroes. Along **any** sequence with $`n\to\infty`$, for each fixed positive integer $`k`$ we have

```math
 0\le \sum_{i=1}^k(V_i-r_i^\downarrow)=o_{\Pr}(n). \tag{1}
```

The notation means that division by $`n`$ gives convergence to zero in probability. The analogous statement holds for the column lengths and $`V'`$. The row lower bound follows immediately from Greene's theorem by taking the $`k`$ longest rows as separate subsequences. The issue is how much more the subsequences can collect by switching rows.

We first select some rows and relax the column conditions that touch them. The relaxation must cost only $`\exp(o(n))`$ in the number of tableaux. This permits exponentially small exceptional sets in the relaxed model. The other rows will stay together as a skew tableau.

## Choosing the row lengths to separate

For clarity write $`r_i=\lambda_i-\mu_i`$ in the original top-to-bottom order. There is an integer $`b=o(n)`$, with $`b\ge n^{2/3}/2`$ for large $`n`$, such that with $`R=\#\{i:r_i>b\}`$,

```math
 bR\log(en/b)=o(n).
```

Indeed let $`J=\lfloor(\log_2 n)/3\rfloor`$, $`b_j=\lfloor n2^{-j}\rfloor`$ and $`R_j=\#\{i:r_i>b_j\}`$. We have $`\sum_{j=1}^J b_jR_j\le2n`$ since each row contributes at most twice its length by geometric summation. For $`\lceil\sqrt J\rceil\le j\le J`$ the sum of $`1/j`$ diverges as $`n`$ grows. Thus a minimizing $`j`$ on that interval has $`j b_jR_j/n\to0`$. Take $`b=b_j`$. In particular $`R^2\log(n+1)=o(n)`$.

Take all maximal runs of consecutive rows of length strictly greater than $`b`$. Select a whole run if it contains at least one row of length at least $`2b`$. Call the selected rows $`X`$ and the remaining diagram $`Y`$, formed by keeping the other rows in order. This is a skew diagram, as both endpoint lists remain weakly decreasing. Any column comparison in $`Y`$ across deleted rows held already in $`D`$, since every column in $`D`$ is an interval. Every row of $`Y`$ has length at most $`2b`$. Each row immediately outside a selected run, if present, has length at most $`b`$.

## Counting the cost of relaxing the columns

In the relaxed model take a uniform tableau of $`Y`$ and one increasing list for each row of $`X`$. Interleave these uniformly, preserving the respective orders. Thus the original order on $`Y`$ is relabelled by its assigned subset of $`[n]`$. Write $`m=|Y|`$. The number of equally likely outcomes is

```math
 U=\frac{n!}{m!\prod_{i\in X}r_i!}\, f^Y.
```

The valid outcomes are exactly the $`f^D`$ tableaux, each once. We show

```math
 U/f^D=\exp(o(n)). \tag{2}
```

For a selected run from row $`p`$ through row $`q`$ put $`L=\mu_q`$ and $`H=\lambda_p`$. Its columns lie in $`(L,H]`$ and $`H-L\ge2b`$. Reserve the cells in columns $`(L,L+b]`$ as an initial part and those in $`(H-b,H]`$ as a final part. These parts are disjoint even when some rows of the run have length less than $`2b`$. Each uses at most $`b`$ cells per row. The intervening cells form a skew diagram by clipping the row intervals to $`(L+b,H-b]`$, deleting empty rows if needed.

Fill the initial parts of all selected runs first, in top-to-bottom row order and from left to right. Fill their final parts last in the same order. Between them, freely interleave a tableau of $`Y`$ and one tableau of the middle of each selected run. All these fillings are valid.

- Inside a run the three parts are in order along rows, and a column stays in a single part.
- Any comparison across the upper boundary of the run is in a column greater than $`H-b`$, since the preceding row has length at most $`b`$ and ends at or beyond $`H`$. Thus the run's entry comes last there.
- Any comparison across the lower boundary is in a column at most $`L+b`$, since the next row starts after an inner length at most $`L`$ and has length at most $`b`$. Thus the run's entry comes first there.

Let $`d_i`$ be the number reserved in row $`i\in X`$ and $`B=\sum_{i\in X}d_i\le2bR`$. For a middle diagram $`E`$ with $`t`$ cells, its row lengths are $`u_i=r_i-d_i`$ in that run. By the unexcited term of [Naruse's hook formula, Theorem 1.2 in Morales–Pak–Panova](https://arxiv.org/pdf/1512.08348#page=2),

```math
 f^E\ \ge\ \frac{t!}{\prod_{c\in E}h_E(c)}
 \ \ge\ \frac{t!}{\prod_i u_i!}\prod_i {u_i+R\choose R}^{-1}.
```

Indeed the outer hook at a cell consists of the row suffix including that cell and at most $`R`$ cells below. The hook product in that row is at most $`(u_i+R)!/R!`$. The product of all the binomial losses over all runs is at most $`(n+R)^{R^2}`$, interpreted as one if $`R=0`$. Interleaving gives

```math
 f^D\ge (n+R)^{-R^2}
       \frac{(n-B)!}{m!\prod_{i\in X}(r_i-d_i)!}\,f^Y.
```

For $`0\le d\le r`$ one has $`r!/(r-d)!\ge(r/e)^d`$ by taking the largest $`d`$ factors and using $`r!\ge(r/e)^r`$. Consequently $`U/f^D\le(n+R)^{R^2}(en/b)^B`$. Our choice of $`b`$ proves (2).

## Controlling subsequences under the relaxation

In the relaxed word, the subsequence of labels belonging to $`Y`$, read in chronological order, gives the row word of an independent uniform $`Y`$ tableau. Relative row order is unchanged by deleting rows. For any fixed $`0\lt\epsilon\lt1`$ put $`u=\lceil\epsilon n\rceil`$. By (1) of the [mixture note](MIXTURE.md), the probability that this subword contains a weakly increasing subsequence of length $`u`$ is at most

```math
 \left(\frac{2e^2 n b}{u^2}\right)^u
```

when $`m\ge u`$, and zero otherwise. Since $`b=o(n)`$, this remains negligible after multiplication by (2). Thus even in the original tableau any $`k`$ such subsequences together take $`o_{\Pr}(n)`$ cells from $`Y`$.

It remains to count the selected letters. In the relaxed model the labels indicating the individual rows of $`X`$ and the single category $`Y`$ are a uniform permutation of a multiset. Consider deterministic subsets $`I_i\subseteq[n]`$ for $`i\in X`$, each a union of at most $`k`$ integer intervals, such that no time belongs to more than $`k`$ of the sets. Count the positions whose letter is $`i\in X`$ and whose time belongs to $`I_i`$. The expectation is

```math
 \sum_{i\in X}r_i\,|I_i|/n\le \sum_{j=1}^k r_j^\downarrow,
```

because the coefficients are at most one and sum to at most $`k`$. For this fixed family the probability of exceeding its expectation by $`\epsilon n`$ is at most $`\exp(-\epsilon^2 n/8)`$. Indeed, distinguish copies temporarily and expose the permutation one position at a time. Two possible next choices have completions coupled by swapping two positions, changing the count by at most two. The conditional-expectation martingale has differences bounded by two, so Azuma's inequality gives the estimate.

There are at most $`(n+1)^{2kR}=\exp(o(n))`$ families, using two endpoints per interval and padding with empty intervals. A union bound and (2) therefore give the simultaneous estimate for the original tableau. For any $`k`$ disjoint weakly increasing subsequences, within each subsequence take the interval from the first to the last use of each selected row that occurs. These intervals are disjoint within that subsequence by monotonicity. Union them by row over the $`k`$ subsequences. This gives a family of the required type covering all selected positions used. Combining with the bound on $`Y`$ proves (1).

Finally apply (1) to the transpose and use the transpose law in the [mixture note](MIXTURE.md). This proves the column assertion without requiring the two row-word constructions to use the same tableau.
