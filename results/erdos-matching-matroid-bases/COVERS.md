# The Erdős matching bound for covers by several thresholds

[Single threshold and matroids](ENDPOINTS.md) · [Exact checks](check_covers.py) · [Issue 2357](https://github.com/1337isnot1337/solved-conjectures/issues/2357)

Fix $`r\ge2`$, $`q\ge1`$ and $`n\ge(q+1)r-1`$. For a set $`U\subseteq[n]`$ and $`1\le t\le r`$, consider the family of all $`r`$-sets meeting $`U`$ at least $`t`$ times. Give it cost $`\lfloor |U|/t\rfloor`$. Any matching in the family has size at most this cost.

**Theorem.** If a family of $`r`$-sets is covered by any number of these families of total cost at most $`q`$, its size is at most

```math
M(n,r,q)=\max\left\{\binom{(q+1)r-1}r,\ \binom nr-\binom{n-q}r\right\}.
```

The cores $`U`$ can overlap arbitrarily. Both bounds are attainable as individual constructions. In particular the conclusion holds for a union of rank-$`r`$ matroid basis families whose matching numbers sum to at most $`q`$. Apply the [matroid union certificate](PROOF.md#exact-rainbow-optimization-on-basis-families) separately to each matroid with matching target one greater than its matching number.

For example, the triples within either of two disjoint five-element blocks have such a cover of cost two. No single threshold of cost two covers them. It would require at least $`t+2`$ vertices in each block, more in total than $`3t-1`$.

## The stronger additive inequality away from stars

Let

```math
H_t(c)=\sum_{j=t}^r\binom{(c+1)t-1}j
                    \binom{n-(c+1)t+1}{r-j},\qquad 0\le c\le q .
```

This is the maximum size at threshold $`t`$ and cost $`c`$, attained by enlarging the core to $`(c+1)t-1`$ vertices. We will show that for $`t_i\ge2`$ and $`\sum c_i\le q`$,

```math
\sum_i H_{t_i}(c_i)\le\max_{2\le t\le r} H_t(q). \tag{1}
```

Thus even counting overlaps repeatedly is allowed here. Zero costs can be discarded. The [endpoint theorem](ENDPOINTS.md) bounds the right side by $`M(n,r,q)`$.

### Thresholds at least three

For $`t\ge3`$ we claim $`H_t(c)/c`$ is nondecreasing in $`1\le c\le q`$. Compare $`c-1`$ and $`c`$ with $`c\ge2`$. Write $`m=(c+1)t-1`$. Counting by the position of the $`t`$-th element in the increasing order on a set gives

```math
H_t(c)=\sum_{i=t-1}^{m-1} f_i,\qquad
f_i=\binom i{t-1}\binom{n-i-1}{r-t}.
```

The $`ct`$ summands are positive and log-concave. The two binomial factors have nonincreasing successive ratios, and $`n-m\ge(c+1)(r-t)`$. We must show that the last $`t`$ terms contribute at least $`H_t(c)/c`$. If their first term is at most their last, their first is a minimum on that block, and all earlier terms are at most that first term by log-concavity. Otherwise every term on the block is at least $`f_{m-1}`$.

To handle the latter possibility put $`u=1/c\le1/2`$ and $`T_j=\binom mj\binom{n-m}{r-j}`$. Since $`f_{m-1}=tT_t/m`$, it suffices to prove

```math
H_t(c)/T_t\le ct^2/m=t^2/(t+(t-1)u).
```

On the positive support, ratios of consecutive terms satisfy

```math
\frac{T_{t+i+1}}{T_{t+i}}
=\frac{ct-1-i}{t+i+1}
 \frac{r-t-i}{n-m-r+t+i+1}
\le\frac{t-(i+1)u}{t+i+1}.
```

A missing next term contributes zero. Using $`t/(t+1)`$ for the first ratio, $`(t-2u)/(t+2)`$ for the second and $`(t-3u)/(t+3)`$ thereafter, a geometric series gives

```math
\frac{H_t(c)}{T_t}\le1+\frac{t}{t+1}
 \left(1+\frac{2(t-2u)}{5(1+u)}\right),
```

since $`(t+3)/(t+2)\le6/5`$. For $`t=3`$ this is $`(53+23u)/(20(1+u))\le 9/(3+2u)`$ as $`21+5u-46u^2>0`$ on $`[0,1/2]`$. For $`t\ge4`$ replace $`t-2u`$ by $`t`$ to bound the expression by $`t/(1+u)`$. This follows from $`(2t+1)(1+u)\le 3t^2/5+t`$, since $`3t^2/5-2t-3/2>0`$ for $`t\ge4`$. This proves the claim.

### Threshold two

We prove $`H_2(c)+H_2(d)\le H_2(c+d)`$ whenever $`c+d\le q`$, and $`H_2(d)/d\le H_2(q)/q`$ for $`1\le d\le q/2`$. Here $`f_i=i\binom{n-i-1}{r-2}`$ and $`H_2(k)=\sum_{i=1}^{2k} f_i`$.

Fix $`1\le k\le q`$. For $`1\le i\le k`$ we have

```math
f_i\le f_{2k+1-i}. \tag{2}
```

Indeed $`f_{j+1}/f_j=((j+1)/j)(n-j-r+1)/(n-j-1)`$ is nondecreasing in $`n`$. Take the smallest allowed $`n=(k+1)r-1`$ for this comparison. At $`j=k`$ the ratio is at least one. Pairing the ratios at $`j=k-x`$ and $`j=k+x`$ for $`1\le x\lt k`$ gives product

```math
\frac{(k+1)^2-x^2}{k^2-x^2}
\frac{k^2(r-1)^2-x^2}{((k+1)(r-1)-1)^2-x^2}
\ \ge\ 1 .
```

In fact one can increase the last denominator by dropping the subtraction of one. The resulting inequality follows because $`((k+1)^2-y^2)/(k^2-y^2)`$ is increasing for $`0\le y\lt k`$ and $`x/(r-1)\le x`$. Multiplying proves (2).

Take $`k=c+d`$ with $`d\le c`$. Comparing the first $`2d`$ terms to the last $`2d`$ proves superadditivity. For the second assertion set $`k=q`$. The terms up through $`f_{q+1}`$ are nondecreasing by log-concavity and (2) at $`i=q`$. Thus the averages $`H_2(j)/j`$ are nondecreasing through $`j=\lceil q/2\rceil`$. Applying superadditivity to the two halves of $`q`$ proves the assertion.

### Combining the bounds

If every test with threshold two costs at most $`q/2`$, each term in (1) is at most $`c_i/q`$ times its right side, by the two comparisons. Otherwise there is just one threshold-two test costing more than $`q/2`$. Every other cost $`d`$ satisfies $`2d\le q`$, so

```math
n\ge (d+1)r+d-1.
```

The [monotone list bound](PROOF.md#exact-star-range-for-the-matroid-case) with matching target $`d+1`$ gives $`H_t(d)\le H_2(d)`$ for every $`t\ge2`$. Now superadditivity at threshold two proves (1).

## Restoring the stars

Let $`a`$ be the size of the union of the cores with threshold one. The family members meeting that union contribute at most $`\binom nr-\binom{n-a}r`$. On its complement all remaining tests have threshold at least two and their new total cost is at most $`q-a`$. Since $`n-a\ge(q-a+1)r-1`$, (1) and the endpoint theorem apply there. At $`a=q`$ there are simply no remaining sets.

The residual star bound gives the original star bound after addition. For the residual clique consider

```math
J(a)=\binom nr-\binom{n-a}r+\binom{(q+1-a)r-1}r .
```

The sign of $`J(a+1)-J(a)`$ is the sign of

```math
1-\sum_{j=1}^r
\frac{\binom{(q+1-a)r-1-j}{r-1}}{\binom{n-a-1}{r-1}},
\qquad 0\le a\lt q.
```

Each ratio is nonincreasing in $`a`$. Its numerator has a top index no larger than the denominator's, and that index falls by $`r`$ while the denominator's falls by one. Compare the falling-factorial factors until the numerator vanishes. Thus $`J`$ has its maximum at $`0`$ or $`q`$, giving exactly the claimed alternatives.

## Scope and checks

The implication from the cost constraint to matching avoidance has no general converse. On six vertices take the triple $`\{2,3,4\}`$ together with all triples through 1 meeting it. This family is intersecting, but a cost-one cover would need a common point, a triple met twice by every member, or five vertices containing every member. The first and third are impossible. For the second, the three triples $`\{1,i,5\}`$ and the three $`\{1,i,6\}`$ with $`i=2,3,4`$ force 1 and all three choices of $`i`$ into the proposed core. Hence even after shifting, the obstruction used here is stronger than the matching restriction. This example is already shifted.

The [original question and previous work](ENDPOINTS.md#audit-and-scope-14-december-2026) concern all families. Additional searches under unions of threshold families, matching numbers of unions, shifted covers and intermediate Frankl families gave no full solution or identical comparison. This is a partial result with no priority claim. Run `python3 -I -B -O results/erdos-matching-matroid-bases/check_covers.py`. The script tests 621 parameter triples, uses dynamic programming to compare the largest sum at each total cost with the best single non-star threshold, checks (2), the cost ratios and star removal, and checks both examples by enumeration.

OpenAI Codex under Cinna Davis’s direction, 14 December 2026. Author checks and an [internal review by a second Codex worker](https://github.com/1337isnot1337/solved-conjectures/pull/2470#issuecomment-7718646157). No external refereeing. The [Lean formalization](FORMALIZATION.md) covers these theorems.
