# Completing a weighted partial packing by longer rotations

This is the completion lemma for the [all-orders packing theorem](ALL-ORDERS.md). It works with arbitrary graphs on both sides.

Let $`A,B`$ be two sets of the same size $`u`$, with simple graphs of maximum degrees at most $`a,b`$ on them. Let $`W`$ be a matrix from $`A`$ to $`B`$ with entries in $`[0,K]`$, where $`K\ge1`$. For columns $`i,j`$ put

```math
 C_{ij}=\frac1u\sum_{x\in A}W_{xi}W_{xj},
 \qquad e_i=\frac1u\sum_{j\in B}(C_{ij}-1)_+ .
```

**Lemma.** Suppose $`u\to\infty`$, every row and column has mean at least $`0.97`$, every $`e_i\le0.001`$ and

```math
 Kab=o(u),\qquad K^5 a\log^2 u=o(u).
```

Then for sufficiently large $`u`$ there is a bijection using positive entries of $`W`$ and taking every edge on $`A`$ to a nonedge on $`B`$.

## 1. Reserving flow

The [fractional matching criterion](COMPLETION.md) gives an allowed bijection. Choose one, $`f`$, with the fewest conflicts. Identify column $`f(x)`$ with $`x`$. Delete any entry that would conflict with the current assignment of a neighbor, by setting its weight to zero. This deletes at most $`ab`$ entries in each row and column. Write $`V`$ for the resulting matrix. Its row and column means are at least $`0.96`$, and its excesses $`e_i`$ have not increased.

We claim there is a doubly stochastic matrix $`M`$ satisfying

```math
 V_{xi}/(100Ku)\le M_{xi}\le 17V_{xi}/u .
```

Reserve the lower bounds. The residual requirements on each side are between $`0.99`$ and one, with equal totals. We check the cut conditions to fill them with additional capacities $`16V_{xi}/u`$. As in the fractional matching criterion, for any row and column sets of relative sizes $`s,t`$, their total weight in $`V`$ divided by $`u^2`$ is at most $`\sqrt{s(t^2+0.001t)}`$, by squaring the row sums over the chosen columns.

Consider sets for which the cut requires positive flow between them. Their row demand exceeds the demand of the complementary columns, and conversely. In particular $`0.99(1-s)\lt t`$ and $`0.99(1-t)\lt s`$. If $`t\le1/2`$, subtract the upper bound for the complementary rows from the column mass. This gives normalized weight at least

```math
 0.96t-\sqrt{(1-s)(t^2+0.001t)}\ge
 t(0.96-\sqrt{0.501/0.99})\ge0.2t .
```

If $`t>1/2`$, subtract the bound for the complementary columns from the row mass. Since $`1-t\le \min\{1/2,s/0.99\}`$, this gives at least $`0.2s`$. The required flow is at most $`u\min(s,t)`$, so the capacity suffices. This proves the claim by max-flow min-cut.

## 2. Mixing

For any set $`S`$ of relative size $`s\le1/2`$, the normalized weight in $`S\times S`$ is at most $`s\sqrt{s+0.001}`$. Subtract from the mass of its rows. Thus, with $`\phi=1/(500K)`$,

```math
 \sum_{x\in S,y\notin S} M_{xy}\ge\phi |S| .
```

We include the short mixing argument for the directed transition matrix $`P=(I+M)/2`$. For a nonnegative vector $`g`$ supported on at most half the vertices, integrate the last inequality on upper level sets of $`g^2`$. Incoming and outgoing masses agree by double stochasticity, so

```math
 \sum_{x,y}M_{xy}|g_x^2-g_y^2|\ge2\phi\sum_x g_x^2 .
```

Cauchy–Schwarz and $`\sum M_{xy}(g_x+g_y)^2\le4\sum g_x^2`$ give $`\sum M_{xy}(g_x-g_y)^2\ge\phi^2\sum g_x^2`$. For a mean-zero vector $`h`$ subtract a median and apply this to the positive and negative parts. The squared differences of the two parts sum to at most the original squared differences, and subtracting a median cannot decrease the squared norm of a mean-zero vector. Hence the same energy bound holds for $`h`$.

By Jensen's inequality $`\|Mh\|_2\le\|h\|_2`$. Expanding the square gives

```math
 \|Ph\|_2^2\le\|h\|_2^2-\tfrac14\sum M_{xy}(h_x-h_y)^2
 \le(1-\phi^2/4)\|h\|_2^2 .
```

Applying this to an indicator minus its mean shows that for $`\ell=\lceil16\phi^{-2}\log(2u)\rceil`$ and $`r\ge\ell`$ every entry of $`P^r`$ is between $`1/(2u)`$ and $`2/u`$. For every $`r\ge0`$ all **off-diagonal** entries are at most $`17K/u`$. Indeed $`P^r`$ is a convex combination of powers of $`M`$ including the identity, and every positive power of $`M`$ has this entry bound.

## 3. A cycle through a conflict

Start the chain at an endpoint $`x`$ of a conflict. Write $`X_0=x`$ and $`T=3\ell`$. It returns to $`x`$ at time $`T`$ with probability at least $`1/(2u)`$. As the diagonal entry at $`x`$ was deleted, the probability of staying there throughout is $`2^{-T}`$.

For each $`0\le r<s\le T`$ the probability of returning **and** having $`X_r,X_s`$ adjacent in the row graph is at most $`68Ka/u^2`$. To see this, write the probability as the sum over ordered adjacent $`i,j`$ of

```math
 (P^r)_{xi}(P^{s-r})_{ij}(P^{T-s})_{jx}.
```

At least one of these three powers has exponent at least $`\ell`$. If it is the last, bound it by $`2/u`$ and use the off-diagonal bound on the middle term for the at most $`a`$ choices of $`j`$ at each $`i`$. For the first, reverse this argument using column sums. For a long middle power bound it by $`2/u`$. In the other two factors at least one endpoint differs from $`x`$. For $`i\ne x`$ sum the first factor over neighbors of $`j`$ using the off-diagonal bound, then sum the last factor over $`j`$. For $`i=x`$ sum the last factor over neighbors of $`x`$ instead.

Since $`T^2 Ka/u=o(1)`$, a nonconstant closed walk exists whose visited vertices form an independent set in the row graph. Discard holding steps and take a first-return walk at $`x`$. Erase internal repetitions to get a simple directed cycle through $`x`$ of length at least two. Each step uses a positive entry of $`V`$. Give each row on the cycle the current column of its successor. No conflict is possible with a row off the cycle by construction of $`V`$, or with a row on it by independence. This removes the conflict at $`x`$, contradicting minimality. The lemma follows.
