# A permanent estimate for rows with up to three entries

This is the row bound used in the [diagonal dominance theorem](README.md). All terminating decimals stand for exact rationals.

Let $`W`$ have order $`n\ge5`$. Each row may independently be a permutation of either $`(4,0,\ldots)`$ or

```math
 w(a)=(2,1+a,1-a,0,\ldots),\qquad 0\le a\le1.
```

Then $`\mathrm{per}(W)`$ is at most the product of the following factors, one per row.

| Row type | Orders 5 through 9 | Orders at least 10 |
| --- | --- | --- |
| One entry 4 | 4 | 4 |
| $`w(a)`$ | $`2.524(1+0.19a^2)`$ | $`2.535(1+0.19a^2)`$ |

Write $`b=2.524`$, $`c=2.535`$, $`\alpha=0.19`$, $`\beta=0.13`$. The first section alone proves the last column. The proof of the middle column uses the [finite computation](AUDIT.md).

## Entropy estimate in every order

For any nonnegative square matrix, the following factors may be combined in arbitrary rows to upper bound the permanent by their product.

1. For a row with at most two nonzero entries take its Euclidean norm.
2. For $`w(a)`$ take $`c(1+\beta a^2)`$.

Here is a proof by the random order method of [Radhakrishnan](https://repository.ias.ac.in/57644/), with trial weights. See also [Anari and Rezaei](https://arxiv.org/abs/1811.02933). We may assume the permanent is positive. Choose a permutation $`\sigma`$ with probability proportional to its product of entries. Its entropy plus the expected log of that product equals the log permanent.

Independently order the rows uniformly at random and expose their images in this order. Use the entropy chain rule. For a row supported on entries $`w_1,\ldots,w_r\gt0`$ choose positive trial weights $`u_1,\ldots,u_r`$. Given the preceding assignments, compare the conditional law on the available set $`S`$ to the weights $`u`$ normalized on $`S`$. By nonnegativity of relative entropy, the row contribution, including its log entry, is at most the conditional expectation of

```math
 \log\left(\frac{w_j}{u_j}\sum_{k\in S}u_k\right),
```

where $`j`$ is the chosen column. Now fix the whole permutation. Among the $`r`$ rows mapped to this support the current row has uniform relative rank, with the other rows in uniform relative order. This gives a bound depending only on $`j`$.

If $`r=1`$ use the only entry. For $`r=2`$, taking $`u_j=w_j^2`$ gives the log Euclidean norm for either choice. For $`r=3`$, exponentiating six times the order-averaged bound for choice $`j`$ gives

```math
 \frac{w_j^6 (u_1+u_2+u_3)^2}{u_j^4}
 \prod_{k\ne j}(u_j+u_k).
 \tag{1}
```

Indeed the available set is the full triple, a pair, or the singleton with equal probabilities, with either partner equally likely for the pair.

### Scalar bounds for three entries

At the following values of $`a`$, use the indicated trial weights for the three displayed entries of $`w(a)`$. The last column is an upper bound $`B`$ on the row factor. For each of the three choices the expression (1) is at most $`B^6`$ by integer multiplication after clearing denominators. At $`a=1`$ use $`\sqrt 8`$.

| $`a`$ | $`u_1`$ | $`u_2`$ | $`u_3`$ | $`B`$ |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 633398 | 183301 | 183301 | 2.534738 |
| 0.02 | 633337 | 189157 | 177506 | 2.534848 |
| 0.05 | 633017 | 198052 | 168931 | 2.535423 |
| 0.10 | 631877 | 213159 | 154964 | 2.537477 |
| 0.16 | 629513 | 231718 | 138769 | 2.541755 |
| 0.25 | 623961 | 260331 | 115708 | 2.551904 |
| 0.40 | 609558 | 309580 | 80861 | 2.578912 |
| 0.60 | 581225 | 376501 | 42274 | 2.635202 |
| 0.85 | 533779 | 457141 | 9080 | 2.741031 |
| 1 | — | — | — | 2.828430 |

Interpolate linearly between consecutive rows of this table. The matrix row is affine in $`a`$, so multilinearity of the permanent extends the product estimate with the interpolated factor, even if several rows require interpolation. For each segment starting at $`(x,B)`$ with slope $`s`$, substitution gives

```math
 B-sx+\frac{s^2}{4c\beta}\le c .
```

This exactly says its line lies below $`c(1+\beta a^2)`$. The [rational checks](check.py) include all the comparisons in this table. This completes the estimate for $`n\ge10`$.

## Reduction in small orders

A row with a 4 fixes one column and contributes the factor 4, or the permanent is zero. Delete all such rows and their columns. Write $`m\le9`$ for the remaining order, and $`a_i`$ for the parameters on the remaining rows. We must prove the bound

```math
 b^m \prod_{i=1}^m (1+\alpha a_i^2).
 \tag{2}
```

If $`m\le2`$, use the first entropy estimate since

```math
 \|w(a)\|_2^2=6+2a^2\le6(1+\alpha a^2)^2,\qquad \sqrt6\lt b.
 \tag{3}
```

This includes truncated rows. For $`m\ge3`$ restore any entries lost in the deletions at arbitrary free positions of their own row. This can only increase the permanent. Count the three designated positions even when a third entry vanishes. Call the distinguished entry 2 in each row heavy, choosing one designation in case of a tie.

Put $`z=\sum_i a_i^2`$. If $`z\ge0.81`$, use the first section, since

```math
 \prod_i\frac{1+\alpha a_i^2}{1+\beta a_i^2}
 \ge 1+\frac{(\alpha-\beta)z}{1+\alpha}
 \gt(c/b)^9.
```

The first inequality follows by multiplying the individual ratios written as one plus a nonnegative term. We may assume $`z\le0.81`$.

### Columns with fewer than three positions

Suppose a column meets just two rows. Expand along it, using the Euclidean norm bound on the other row of the pair after deleting the column. If the entries are $`x_1,x_2`$ and the Euclidean norms of their respective remainders are $`y_1,y_2`$, the combined factor is

```math
 x_1y_2+x_2y_1\le\prod_{i=1,2}\sqrt{x_i^2+y_i^2}
 \le 6\prod_{i=1,2}(1+\alpha a_i^2).
```

Use the entropy estimate with $`c`$ on all untouched rows. This proves (2) since $`6c^7\lt b^9`$ and $`m\le9`$. With only one position the argument is easier, using just $`\sqrt6`$ from (3), and with none the permanent is zero. Thus we may assume at least three positions per column, hence exactly three by counting.

### Two heavy entries in one column

Let the three rows of the column have entries $`x_i`$ and remainder norms $`y_i`$. Take $`x_1=x_2=2`$. Column expansion as above gives the factor

```math
 (x_1 y_2+x_2 y_1)y_3+y_1 y_2 x_3.
```

Apply Cauchy–Schwarz first against $`(y_3,x_3)`$, then to the first two rows as in the preceding case. Put $`s=a_1^2`$, $`t=a_2^2`$. By (3) and $`y_i^2=2+2a_i^2`$ for $`i=1,2`$, the factor squared divided by $`\prod_{i=1}^3(1+\alpha a_i^2)^2`$ is at most

```math
 6\frac{(6+2s)(6+2t)+(2+2s)(2+2t)}
 {(1+\alpha s)^2(1+\alpha t)^2}\le 6\cdot40.8 .
```

To check the last inequality put $`u=s+t`$, $`v=st`$. The numerator inside the fraction is $`40+16u+8v`$, while the denominator is at least $`(1+\alpha u)^2+2\alpha^2v`$. After moving the terms in $`v`$ to one side, use $`v\le u^2/4`$. The needed quadratic

```math
 40.8(1+\alpha u)^2-40-16u-(8-81.6\alpha^2)u^2/4
```

has positive leading coefficient and negative discriminant. Since $`6\cdot40.8c^{12}\lt b^{18}`$, the product bound (2) follows.

## Three positions and one heavy entry in every column

Permute the columns to put the heavy entries on the diagonal. The other two positions per row and column form a 2-regular bipartite graph. Each cycle splits alternately into two matchings, giving two permutations $`P,Q`$ disjoint from one another and from the identity. The entries of each row at positions $`i,P(i),Q(i)`$ are

```math
 2,\quad 1+x_i,\quad 1-x_i,\qquad |x_i|=a_i.
```

Split into common orbits of $`P,Q`$. This makes a block diagonal matrix, so it suffices to prove (2) for a single orbit of size $`r`$, where $`3\le r\le9`$. The orbit still satisfies $`\sum x_i^2\le0.81`$. Expand the block permanent as

```math
 \sum_{S\subseteq[r]} h_S\prod_{i\in S} x_i .
```

The following finite table bounds

```math
 \frac{1}{b^r}\sqrt{
 \frac{\binom{r}{k}}{r^k}\sum_{|S|=k} h_S^2}
 \le\frac{B_{r,k}}{1000}.
 \tag{4}
```

Each row lists the integers $`B_{r,k}`$ in order from $`k=0`$ to $`k=r`$. The two count columns refer to the [first enumeration](coefficients.cpp) before and after requiring one orbit.

| $`r`$ | Pairs | One orbit | $`B_{r,k}`$ |
| ---: | ---: | ---: | --- |
| 3 | 1 | 1 | 996, 0, 0, 0 |
| 4 | 6 | 6 | 888, 99, 148, 25, 7 |
| 5 | 25 | 25 | 821, 124, 175, 28, 8, 0 |
| 6 | 322 | 321 | 774, 182, 202, 34, 10, 1, 1 |
| 7 | 2317 | 2311 | 736, 199, 217, 35, 12, 2, 1, 0 |
| 8 | 33192 | 33095 | 702, 205, 227, 40, 13, 2, 1, 1, 1 |
| 9 | 347187 | 346457 | 671, 222, 233, 38, 15, 2, 1, 1, 1, 0 |

**Verification of (4).** Conjugate $`P`$ to one permutation per partition of $`r`$ into parts at least two. Conjugation only relabels the variables. For each such $`P`$ enumerate $`Q`$ row by row, excluding already used columns and the two forbidden positions. Keep a pair if repeated applications of $`P,Q`$ from one vertex reach all vertices. Forward reachability suffices because the generators have finite order. To compute the coefficients, enumerate assignments by choosing a column from the three designated positions in each row, again forbidding reuse. For a completed assignment let $`T`$ be the moved rows and $`U`$ those using $`Q`$. For each $`S\subseteq T`$ add

```math
 2^{r-|T|}(-1)^{|S\cap U|}
```

to $`h_S`$. This expands each supported permutation once. The [program](coefficients.cpp) computes the largest sum of squares in each degree. The [driver](check.py) verifies the counts, maxima and (4) by squaring and clearing denominators. A [second implementation](replay.py) uses different representatives and inversion on the sign cube. See [replay details](AUDIT.md).

**Using the table.** Let $`w=(\sum x_i^2)^{1/2}\le0.9`$ on this orbit. By Maclaurin's inequality on the squared coordinates, $`\sum_{|S|=k}\prod_{i\in S}x_i^2\le\binom{r}{k}(w^2/r)^k`$. Cauchy–Schwarz and (4) bound the permanent divided by $`b^r`$ by

```math
 \sum_{k=0}^r B_{r,k} w^k/1000 \le 1+\alpha w^2
 \le\prod_{i\text{ in orbit}}(1+\alpha x_i^2).
```

For the middle inequality at $`r=3`$ use the constant entry. For each other row replace $`w^k`$ by $`0.9^{k-2}w^2`$ for $`k\ge2`$ and subtract $`1+\alpha w^2`$. The resulting quadratic has nonnegative derivative at both ends of $`[0,0.9]`$ and is negative at $`0.9`$ by substitution. This proves (2) after multiplication over the orbits, completing the row estimate.
