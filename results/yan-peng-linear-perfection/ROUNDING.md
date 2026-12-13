# Counting and sampling the extra colors

[Exact reduction](EXACT.md) · [Cells](CELLS.md) · [Selecting stars](SELECTION.md) · [Spanning lemma](NEAR.md)

Use the partition and notation of [the cell argument](CELLS.md). The small **fixed** upper bound $`\delta`$ on internal pair probabilities will be specified below. The separation $`\beta`$ may be as small as necessary. Set

```math
l=n-t+1,\qquad R=\max(l,0)+s+D,\qquad
Q=\sum_{u,v\in E:\,h(u,v)\le\beta}w_u w_v.
```

The diagonal is included in $`Q`$, and $`Q\le(1-a)s`$ for $`a=1/10`$. Write $`J_0`$ for the sum of products of masses on **ordered** missing tuples from $`r`$ distinct cells (no remainder points), divided by $`B t^{r-2}`$, with $`B=\binom r2`$.

## 1. A strict inequality with no absolute error

For independent draws require that no cell occurs twice, allowing any number of remainder draws. The probability of this is at most

```math
U(n,s)=\sum_{j=0}^r \binom rj(s/t)^j (1-s/t)^{r-j}
                    \frac{(n)_{r-j}}{n^{r-j}} .
```

Indeed the probability at fixed cell mass sum is largest for equal masses. For each term the elementary symmetric polynomial increases weakly on averaging two coordinates, by separating contributions using neither, one or both. Repeatedly averaging a largest and smallest coordinate converges to equality.

For $`n=t+o(t)`$ and $`s=o(t)`$ we have, uniformly,

```math
\frac{t^2}{B}\left(U(n,s)-d_{t-1}\right)
=l+2s+o(|l|+s).
\qquad (1)
```

Here and below errors written this way vanish when their argument is zero. To see (1), extend to real $`n`$ and expand the finite products in $`1/n`$. The first two terms are $`1-B(1-s/t)^2/n`$, since the expected number of pairs drawn from cells is $`B(1-s/t)^2`$. The rest is a fixed sum of powers $`n^{-i}`$, $`i\ge2`$, with polynomial coefficients in $`s/t`$. Its derivatives in $`n,s`$ are $`O_r(t^{-3})`$. The scaled derivatives of the first two terms tend to one and two. Integrate from $`(t-1,0)`$.

Edges with a cell repeated contribute at most $`BD/t^2`$ by the union bound on pairs. Within the no-repeat event, missing tuples counted by $`J_0`$ must be subtracted. Also subtract failures with a pair from $`E`$ counted by $`Q`$. For each pair these have probability at least $`(1-\beta)Q/t^2`$ before excluding cell repeats. Intersections with a repeated cell elsewhere, or with another such pair from $`E`$, cost $`O_r(s/t^3)`$. For disjoint pairs use $`\sum_i W_i^2\le Mt`$ and $`Q\le s`$. For pairs sharing an index use the bounded neighborhood masses, and note that a remainder point cannot be in a cell. There is no overlap with the $`J_0`$ term. Thus $`P>d_{t-1}`$ implies

```math
0< l+2s-(1-\beta)Q+D-J_0+o(|l|+s).
\qquad (2)
```

In particular $`R>0`$, $`R=o(t)`$, and, for all sufficiently large indices,

```math
|l|+J_0\le 10R .
\qquad (3)
```

An additive error even of order $`o(1)`$ in (2) would be problematic when $`n=t-1`$ and $`s+D`$ is extremely small.

## 2. Sampling units

A unit is one cell or one selected remainder point. Its sampled colors are called entries. We keep track of slot labels even if some samples within a cell agree.

* Independently flag each cell with probability $`\alpha>0`$. In a flagged cell take $`r`$ independent entries with probabilities $`w_v/W_i`$. In an unflagged cell take a single entry from its core, with probabilities proportional to mass. The first entry is available in either case.
* Independently of the cells take independent exponential clocks of rates $`w_v`$ at the points of $`E`$. Select a point if its clock is at most $`L`$ and is earliest in $`E\cap N_\beta(v)`$. Then discard it if **any** cell to which it has distance less than $`\sqrt\beta`$ was flagged. Each remaining point constitutes one unit with one entry. Denote their number by $`Z`$.

All pairs of entries from different units have $`h\ge\beta`$. For a point of $`E`$ put $`b=\sum_{u\in E\cap N_\beta(v)}w_u\le1-a`$. Its selection probability before flags is $`w_v(1-e^{-Lb})/b`$. Choose $`L\ge1`$ large enough that on $`0\le b\le1-a`$,

```math
(1-e^{-Lb})/b\ge 2-b+a^2/2 .
```

At zero use the limit. This follows on $`[1/4,1-a]`$ from $`1/b-(2-b)=(1-b)^2/b`$ and on the smaller interval by monotonicity. Each point risks at most one flag. Fix $`\alpha`$ sufficiently small depending only on $`a`$ that, with $`\eta=a^2/4`$,

```math
\mathbb E Z\ge 2s-Q+\eta s.
\qquad (4)
```

For joint upper bounds, any $`j`$ specified points of $`E`$ are selected with probability at most $`L^j`$ times the product of their masses, by the cutoff alone. At any bounded number of specified cell slots the analogous upper bound has a constant depending only on $`r`$, since core masses are bounded below. Consequently if $`Y`$ counts the ordered missing tuples of entries from distinct units divided by $`t^{r-2}`$, then

```math
\mathbb E Y\le K_5 R
\qquad (5)
```

for a constant depending only on $`r`$. For cells alone use (3). With at least one remainder point, fix it and use the single-point failure probability $`1-P=O_r(1/t)`$ before summing its mass. The number of possible slot labels per unit is bounded.

## 3. Two ways to obtain additional entries

Fix a further cutoff $`0\lt\nu<\delta`$, to be chosen **after** the parameters of the spanning lemma for very weak pairs. Split $`D`$ into $`D_+`$ from pairs with $`h\ge\nu`$ and $`D_-`$ from pairs with $`h<\nu`$. Choose the first method if $`D_+\ge D/2`$ and the second otherwise.

**First method.** Count a cell if flagged and its first two entries have $`h\ge\nu`$. Such entries are distinct. Write $`X_+`$ for this count. Since $`h\le\delta`$ within a cell,

```math
\frac{\alpha D_+}{M^2\delta}\le\mathbb E X_+
\le O_r(D/\nu).
\qquad (6)
```

Each such cell can use its first two entries, with no prescribed host edge.

**Second method.** Count ordered host edges among the sampled slots with the first two entries in one cell, called the source, and with $`h<\nu`$ on this pair. Remaining entries may use any units, including the source. Entries of an edge must of course have distinct values. Divide the count by $`t^{r-2}`$ and call it $`X_-`$. There is a constant $`c_0>0`$ depending only on $`r`$ such that

```math
c_0(D_--O_r(s/t))\le\mathbb E X_-\le O_r(D).
\qquad (7)
```

For the upper bound use the joint upper estimates in Section 2. Indeed $`D_-`$ is exactly the weighted count of the indicated edges on the original support divided by $`t^{r-2}`$. For the lower bound discard from that count tuples with two remainder entries at $`h\le\beta`$, or with a remainder entry at $`h<\beta`$ to any point of any cell appearing in the tuple. This costs $`O_r(s/t)`$. For a remainder entry near the source, sum its mass times at most $`M^2`$ for the source pair, using uniqueness of a nearby cell. For another remainder pair or a remainder entry near a nonsource cell slot, use at most $`Ms`$ for that pair and $`Mt`$ for the source pair. The remaining free slots each cost at most $`t`$ before normalization.

For each surviving ordered tuple require all its cells flagged and use successive slot labels within each cell in order of appearance. Require clocks at its remainder entries at most one, all other clocks in their remainder neighborhoods greater than one, and all cells close to any of those entries unflagged. These requests are compatible. Their probability, including the specified cell draws, is at least a positive constant times the product of the masses. Indeed there are boundedly many flag conditions, the excluded clock mass is bounded, and $`1-e^{-w_v}`$ is at least a constant times $`w_v`$. Summation gives (7).

## 4. Uniform estimates at the sampled pairs

We may use (4), (6) and (7) as lower bounds **with an additional error $`o(R)`$** after restricting the random variables to a good event $`\mathcal G`$ of probability $`1-o(1)`$. The upper bounds require no change. We describe the event and prove this stronger assertion to cover arbitrarily small $`R`$.

* On $`\mathcal G`$, $`Z,Y,X_+,X_-=o(t)`$ with deterministic upper bounds of this order.
* For $`\gamma=\beta`$ and $`\gamma=\min(\beta,\nu)`$, every pair of sampled entries having $`h\ge\gamma`$ has at least $`c_1\gamma t^{r-2}`$ ordered completions using first entries of distinct **other cells**. Here $`c_1>0`$ depends only on $`r`$.
* In the second method each source cell accounts for at most $`K_6\nu t^{r-2}`$ counted edges, where $`K_6`$ depends only on $`r`$.

These assertions hold with probability $`1-o(1)`$ uniformly even under the following prescriptions. Fix the flag and sampling data at at most $`2r`$ cells. On the clock side one may require up to $`r`$ specified clocks to be at most $`L`$ or at most one and any other specified clocks to exceed one. Other variables are still independent, with the unforced clock cutoffs having probabilities no greater than before. In particular we can impose the specific sufficient conditions used in (7).

For the first assertion apply Markov's inequality. The same first-moment upper bounds hold up to constant factors and bounded additive terms. Indeed for $`Y`$ any tuple using a fixed entry is bounded using that entry's weighted failure probability $`O_r(1/t)`$ if there is just one fixed slot. Two fixed slots leave at most $`r-2`$ unrestricted slots. For $`X_-`$ a fixed source slot leaves bounded mass for its partner, and if a fixed slot is outside the source use $`\sum_i W_i^2\le Mt`$ for the source pair. The fixed units add boundedly to $`X_+`$ and $`Z`$. These arguments count all forced clocks as possible entries even when they fail their selection tests. For example a common deterministic cutoff of order $`\sqrt{t(1+R)}`$ times a fixed constant suffices with probability tending to one.

For the second assertion expose the two entries being tested. Unprescribed first entries in other cells have point probabilities at least $`\alpha w_v/M`$. The weight of completions lost from excluding $`E`$, boundedly many cells and cell repetitions is $`O_r((s+1)t^{r-3})`$ by the mass bounds. Thus the expectation over the remaining cells is at least $`2c_1\gamma t^{r-2}`$ for a suitable $`c_1`$. For the last assertion expose the source. Completions with a remainder slot are $`o(t^{r-2})`$ on the first event. Ones reusing a cell among the remaining slots or hitting the source or a fixed cell are $`O_r(t^{r-3})`$. For the other completions, every source pair counted has $`h<\nu`$, so the expectation is at most $`O_r(\nu t^{r-2})`$ by the cell sampling upper bound.

Both counts over independent other cells change by at most $`O_r(t^{r-3})`$ on changing one cell. Bounded differences therefore gives failure probability $`\exp(-\Omega(t))`$ at each test, for fixed parameters. To justify summation even for an enormous support, count cell-slot tests by their labels and remainder tests by the event that their clocks meet the cutoff, **without** requiring eventual selection. These clock events are independent of the cell draws, and the expected square of the number meeting the cutoff is $`O_r((s+1)^2)`$ under the prescriptions. Thus the union bound costs only $`O_r(t^2)`$. This proves the assertions.

For (6) and the lower estimate in (7), sum over the prescribed successes used in their proofs. Each loses only a uniform $`o(1)`$ fraction. In (4), the expectation of selected points lost to failure of $`\mathcal G`$ is at most $`o(1)\sum_{v\in E} Lw_v=o(s)`$ by conditioning only on each clock's cutoff. This proves the asserted $`o(R)`$ error. We use these estimates in [selecting the stars and taking an integer count](SELECTION.md).
