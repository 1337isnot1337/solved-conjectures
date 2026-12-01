# A necessary correlation between distant endpoints

This conditional estimate tests an approach to the MacMahon–Andrews conjecture. A model that treats a new endpoint as independent of all sufficiently distant, earlier endpoints can give the wrong leading constant. The conditioning below uses ordinary integers in one dyadic interval, so zero-representation outcomes are measured on the same scale as the representations.

Let the segmented numbers have the regular growth

```math
a_j\sim cj\log j/\log\log j,\qquad c>0.
```

Choose an integer uniformly from $`I=(X,2X]`$, with $`X`$ a positive integer. Let $`D_j`$ be the event that it is the sum of a consecutive block of **at least two** terms ending at $`a_j`$. Let $`U_m`$ be the event that none of the first $`m`$ endpoints represents it this way; set $`U_0=I`$. Use $`p_j=\Pr(D_j)`$ and fix $`0<\delta<1`$. Then

```math
\liminf_{X\to\infty}
\frac{\sum_j\Pr(D_j\mid U_{\lfloor(1-\delta)j\rfloor})}
     {\sum_j p_j}
\ge
\frac{c}{(\log 2)\,[1+2\log(1/(1-\delta))]}.
```

For Andrews's $`c=1`$ and $`\delta=1/10`$ the lower bound exceeds 1.19. Thus even after leaving the most recent tenth of all preceding endpoints *out* of the conditioning, the total conditional hitting probability must asymptotically exceed the unconditional total by at least 19 percent. This is an aggregate statement. No bound of that size is asserted for each individual endpoint.

## Proof

Write $`L(x)=\log\log x/\log x`$. The hypothesis gives $`A(x)\sim xL(x)/c`$. The number $`B=A(2X)-A(X)`$ of segmented numbers in $`I`$ satisfies $`B\sim XL(X)/c`$. By the greedy rule these are precisely the integers that survive *all* the nonsingleton blocks. Let $`J=A(2X)`$ and let $`H`$ be the largest possible block length of sum at most $`2X`$. The minimum sum of $`h`$ terms is the initial sum. Consequently $`H^2\sim 8XL(X)/c`$, either by partial summation or by applying the [existing estimate for the initial block](../../docs/macmahon-andrews-research.md) at $`2X`$.

Each endpoint supplies at most $`H`$ different sums. Define $`r_j=\Pr(D_j\mid U_{j-1})`$. The survival probabilities telescope:

```math
\prod_{j=1}^J(1-r_j)=B/X,\qquad
\max_j r_j\le H/B=o(1).
```

Taking logarithms gives $`\sum r_j\sim\log(X/B)\sim\log\log X`$. Meanwhile the earlier mean-count estimate applied at $`X`$ and $`2X`$ gives

```math
\sum_{j=1}^Jp_j\sim (\log 2/c)\log\log X.
```

In detail, subtract the counts of all blocks with sum at most $`X`$ from the counts at $`2X`$, remove $`B`$ one-term blocks, and divide by $`X`$. At fixed endpoint distinct lengths give distinct sums.

To estimate the effect of leaving out recent endpoints, fix $`M>2/(1-\delta)`$ and $`0<\epsilon<1`$. The endpoints with $`j\le MH`$ contribute only $`O_M(1)`$ to $`\sum r_j`$, as their total number of blocks is at most $`MH^2`$ and every survivor set has size at least $`B`$. The endpoints with $`j\ge\epsilon A(X)`$ also contribute only $`O_\epsilon(1)`$. Indeed each possible block there uses indices greater than $`\epsilon A(X)/2`$ when $`X`$ is large. Its terms have size at least a constant times $`\epsilon X`$ by the regular-growth hypothesis. Only $`O_\epsilon(1)`$ lengths fit, and $`J/B`$ stays bounded. Thus the intermediate endpoints alone carry $`(1+o(1))\log\log X`$ of the immediate conditional probabilities.

For intermediate $`j`$ put $`m=\lfloor(1-\delta)j\rfloor`$. The number of integers removed between $`U_m`$ and $`U_{j-1}`$ is at most

```math
N_j=\sum_{i=m+1}^{j-1}\left(1+\frac{X}{a_{i-H+1}}\right).
```

This counts candidate sums rather than distinct removed integers. For any fixed endpoint, its eligible lengths form an interval; the increments between successive sums are at least $`a_{i-H+1}`$, and $`I`$ has width $`X`$. All indices $`t=i-H+1`$ here lie between a fixed positive multiple of $`H`$ and $`J`$. Uniformly in this range,

```math
\frac{1}{a_t}\le (2+o(1))\frac{L(X)}{ct},
```

since $`\log t\ge(1/2-o(1))\log X`$ and $`\log\log t\le(1+o(1))\log\log X`$. Summing the harmonic bound and using $`j\le\epsilon A(X)`$ gives, uniformly in the intermediate range,

```math
\frac{N_j}{B}\le \delta\epsilon+
 (2+o(1))\log\frac{M-1}{(1-\delta)M-1}+o(1).
```

For the logarithm, the harmonic sum is at most $`\log((j-H)/((1-\delta)j-H))+o(1)`$, maximized at the lower limit $`j=MH`$. Now $`U_{j-1}\subseteq U_m`$ and $`\#U_m\le\#U_{j-1}+N_j`$. Keeping just the hits already in the smaller survivor set proves

```math
\Pr(D_j\mid U_m)\ge \frac{r_j}{1+N_j/B}.
```

Sum over the intermediate endpoints and divide by $`\sum p_j`$. First let $`X`$ tend to infinity, then let $`\epsilon`$ decrease to zero and $`M`$ increase to infinity. This proves the estimate.

## What remains

An upper bound smaller than the displayed certificate for the actual segmented numbers would disprove the proposed value of $`c`$ if derived under that hypothesis. Conversely, a positive bias by itself does not determine the atom density. The exact doubling rule suggests studying which translated sets of prefix differences hit the remote survivors. The proof above gives no upper estimate for those intersections.

## Finite check of the statistic

The [checker](check_endpoints.py) records the first representing endpoint of each integer, verifies that the never-hit integers are exactly the segmented numbers in the interval, and independently checks the telescoping survival product. At lag one tenth, the ratio of summed remote hitting probabilities to the mean count was as follows.

| $X$ | New terms | Mean nonsingleton count | Remote sum / mean |
|---:|---:|---:|---:|
| 1,024 | 311 | 1.129883 | 1.024104 |
| 8,192 | 2,103 | 1.317993 | 1.016714 |
| 65,536 | 14,969 | 1.454147 | 1.006503 |
| 524,288 | 109,199 | 1.553495 | 1.004421 |

The finite values fall below the conditional lower limit. The proof gives no effective onset, and the normalization involves a double logarithm. These measurements verify the statistic and do not contradict the conjecture.
