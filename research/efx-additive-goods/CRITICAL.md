# Fixed exceptional values, including equality

This note extends the common-value model in the companion paper. Assume that ordinary values are independent uniform random variables on $`[0,1]`$ across agents and goods. Both $`n\ge2`$ and the number $`h`$ of exceptional goods are fixed.

**Theorem.** For every fixed vector of strictly positive exceptional coefficients $`z_a`$, including arbitrary repetitions, a complete EFX and Pareto-optimal allocation exists with probability tending to one. The exceptional goods have common values $`mz_a`$ as before. There is no separation assumption on these coefficients.

The single exceptional good may instead have arbitrary fixed nonnegative coefficients $`z_i`$ to the different agents, with positive maximum. The conclusion here is with high probability. We do not assert eventual success on almost every infinite sample at equality.

## The empirical value of an assignment

Use the notation of the companion proof. With $`s`$ indexing the $`m`$ ordinary goods, put

```math
M_w(x)=\max_i w_i x_i,\qquad
H_m(w)=\frac1m\sum_s M_w(V_{\cdot s}),\qquad
\lambda_m(d)=\min_{w\ge0,\,\sum_i w_i=1}\big(H_m(w)+w\cdot d\big).
```

For every exceptional assignment with loads $`d`$, the population minimizer $`w(d)`$ is unique. Indeed $`H`$ is strictly convex on the simplex. Two distinct weights admit coordinates $`i,j`$ for which the relative weight comparison can be reversed by a choice of two positive values, including when a weight is zero. Make all other values sufficiently small. On a nonempty open box the two weights select different unique winners, which gives strict convexity after integration. Equivalently one can take indices with $`w_i w'_j>w'_i w_j`$ and choose $`x_i,x_j`$ so that $`w_i x_i>w_j x_j`$ and $`w'_i x_i\lt w'_j x_j`$.

For fixed $`d`$, abbreviate this minimizer by $`w`$ and take any empirical minimizer $`w_m`$. Uniform convergence $`H_m\to H`$ follows almost surely from the strong law on finite nets and the common Lipschitz bound. Thus $`w_m\to w`$. At $`w`$, ties have probability zero and the empirical gradient differs from the population gradient by $`O_{\Pr}(m^{-1/2})`$, by bounded variance. Convexity and the population minimum give

```math
0\le H_m(w)+w\cdot d-\lambda_m(d)
\le \|\nabla H_m(w)-\nabla H(w)\|\,\|w_m-w\|
=o_{\Pr}(m^{-1/2}).
```

The central limit theorem gives a centered, nondegenerate normal limit for $`\sqrt m(\lambda_m(d)-\lambda(d))`$. For two assignments with equal population value and distinct population weights the same holds for $`\sqrt m(\lambda_m(d)-\lambda_m(e))`$. Indeed $`M_w-M_{w'}`$ is nonconstant on the cube. It vanishes at the origin and differs from zero on some coordinate axis. The same reasoning gives positive variance for $`M_w`$.

Hence with probability tending to one, simultaneously for all assignments, each empirical value differs from its population value by more than $`m^{-2/3}`$ in absolute value, and tied population optima with different weights have empirical values separated by more than $`m^{-2/3}`$. The use of a lower bound on these differences is justified by the continuous limiting laws. There are only finitely many tests.

## Rounding the ordinary goods

For a fixed assignment $`d`$, allow each ordinary good to be divided fractionally. The largest possible minimum normalized utility is $`\lambda_m(d)`$. This follows from finite minimax applied to the weighted utility, linear in the assignment fractions and in the simplex weight. For a maximizing fractional assignment and minimizing weights, ordinary goods go only to weighted winners, and every positive-weight recipient has total normalized utility $`\lambda_m(d)`$.

When some ties occur, keep the same ordinary utility totals and choose an extreme fractional solution on these winning edges. There are at most $`m+n`$ positive assignment fractions, by the $`m`$ supply equations and $`n`$ utility equations. Thus at most $`n`$ goods are split. Give each such good whole to one of its recipients. The solution still maximizes the empirical weighted sum. Own normalized utilities change by at most $`n/m`$. An agent with zero empirical weight gets no ordinary goods since ordinary values are strictly positive almost surely.

To see the deletion comparisons after rounding we use a uniform estimate. Its uniformity matters for agents who may win a vanishing fraction of the sample.

## Small winning sets

Suppose some agent $`j`$ has positive weight and another agent has weight at least as large. The event $`Q`$ that $`j`$ wins a fresh good is, up to equality, a lower box in the $`n-1`$ coordinates $`V_i/V_j`$ for $`i\ne j`$. Write $`q=\Pr(Q)`$. Given $`V_j=x`$, the winning probability is a product of factors $`\min(1,c_i x)`$ with $`c_i=w_j/w_i`$ for positive competitors. At least one factor is linear throughout $`[0,1]`$. The conditional density of $`V_j`$ given a win is therefore proportional to $`x`$ times a nondecreasing function, giving conditional mean at least $`2/3`$ by comparison to the density $`2x`$. Each other coordinate has mean at most $`1/2`$ conditional on a win, since at each $`x`$ it is uniform up to an upper cutoff. Consequently

```math
\mathbb E[(V_j-V_i)\mathbf1_Q]\ge q/6\qquad(i\ne j).
```

With probability tending to one, simultaneously for all such boxes and all observers, if at least $`m^{1/3}/3`$ sample goods are assigned as wins for $`j`$, then on these goods the sum of $`V_j-V_i`$ is greater than $`2n`$. This permits arbitrary decisions on ties.

Here are details of the uniform estimate. Use grids of marginal quantiles of mesh $`1/m^3`$ in each ratio coordinate, including both endpoints. The ratios have continuous distributions. Every box lies between two grid boxes whose probabilities differ by at most $`(n-1)/m^3`$, by a union bound. For open or closed cutoffs the same sandwich works almost surely on the sample, since no sample coordinate hits a finite grid boundary. A selection of any subset of goods tied for the maximum lies between these same boxes. There are polynomially many grid boxes for fixed $`n`$. Apply Bernstein's inequality to the indicator and to $`V_i`$ times the indicator for each coordinate. With probability tending to one all these empirical averages differ from their expectations by at most

```math
\frac{1}{200}\max\{q_{\rm grid},m^{-2/3}\}.
```

Indeed each variance is at most $`q_{\rm grid}`$ and the tails are at most $`2\exp(-c m^{1/3})`$ for an absolute $`c>0`$. By sandwiching the nonnegative quantities, the uniform error on arbitrary boxes with a selection of ties is at most $`\max\{q,m^{-2/3}\}/100`$ for large $`m`$. The sample count condition then gives $`q\ge m^{-2/3}/4`$. The error on the difference is at most $`2\max\{q,m^{-2/3}\}/100\le 8q/100`$. The remaining positive fraction of $`mq`$ exceeds $`2n`$ as claimed.

## Choice of assignment and fairness

As in the companion paper, first maximize the population value $`\lambda`$, then maximize the number of recipients with $`d_i>\lambda`$, and then the sum of their loads. Finally, among the remaining choices take one maximizing $`\lambda_m(d)`$. Use the rounded allocation above for this choice. These tie-breaks are for existence. No efficiency claim about finding population optima is needed.

For an agent with $`d_i>\lambda`$, the empirical weight is zero for large $`m`$. Every deletion leaves strictly less than $`\lambda`$ in the limit, by the transfer argument in the companion proof. An agent with $`d_i=\lambda`$ and $`\lambda_m(d)<\lambda`$ also has zero weight. Every deletion loses at least the smallest exceptional coefficient and is therefore safe.

For $`d_j\lt\lambda`$, agent $`j`$ receives ordinary goods according to weights converging to $`w(d)`$. As in the companion proof, the value of her full holding to every other observer has limit strictly below $`\lambda`$ if two or more weights are positive in the limit. Indeed only a vanishing fraction of winners can change under converging weights, by the winning-margin argument.

If $`d_j=\lambda`$ and $`\lambda_m(d)>\lambda`$, then $`j`$ has positive empirical weight and gets at least $`m^{1/3}-n`$ ordinary goods on the separation event, since her ordinary utility before rounding is greater than $`m^{1/3}`$. Her empirical weight tends to zero, so there is another agent with at least as much weight. The small winning set estimate shows that every other observer values her ordinary goods more than $`2n`$ below her own evaluation, in unnormalized units. Since her total is at most $`m\lambda_m(d)+n`$, each observer's total of at least $`m\lambda_m(d)-n`$ suffices even before deletion.

One case needs a separate argument. If there is only one positive population weight, say that of $`j`$, an observer with $`d_i>\lambda`$ still strictly prefers her own bundle to $`j`$'s in the limit. For observers with $`d_i=\lambda`$ the strict comparison of ordinary means need not hold. We address this case separately below.

If $`d_i=\lambda`$ in this last case, exchange the entire exceptional holdings of $`i`$ and $`j`$, to get a load vector $`e`$. It is among the choices in the last tie-break, by symmetry, with unique population weight concentrated on $`i`$. Consequently $`j`$'s holding is worth at most

```math
d_j+\frac1m\sum_s V_{is}=\lambda_m(e)+o_{\Pr}(m^{-1/2})
```

to $`i`$. With probability tending to one this is below $`\lambda_m(d)-n/m`$ whenever $`d`$ is selected. Indeed the difference of the empirical values times $`\sqrt m`$ has a continuous limiting law and must be nonnegative when $`d`$ is selected. The probability of a nonnegative difference smaller than the displayed error plus $`n/m`$ tends to zero. This applies to a finite list of pairs, before selection. Thus the comparisons with the sole positive-weight agent are also safe.

## Pareto optimality without divisible goods

Consider a weak improvement on the rounded allocation. Its exceptional assignment, say $`e`$, must also maximize the population value and attain our first two tie-breaks, with exactly the same high recipients and high loads. This follows by the same finite-subsequence argument as in the companion proof, allowing critical agents in addition. For clarity, the initial limiting utilities are $`\max\{d_i,\lambda\}`$. Any improving sequence with a fixed exceptional assignment $`e`$ must have $`\lambda(e)=\lambda`$, since all its limiting lower bounds are at least $`\lambda`$. Its weighted loss at $`w(e)`$ is $`o(1)`$, so all its limiting utilities are $`\max\{e_i,\lambda\}`$. Each original strictly high load must therefore be maintained or increased, and the two population tie-breaks force all these loads to be maintained. This conclusion holds almost surely for all sufficiently large samples by finiteness.

Since the improvement also reaches at least $`\lambda_m(d)-n/m`$ for every agent, it has $`\lambda_m(e)\ge\lambda_m(d)-n/m`$. Our last tie-break and the separation estimate now imply $`w(e)=w(d)`$ with probability tending to one, simultaneously for every possible improvement. All positive population weights recover their loads from the formula $`d_i=\lambda-b_i`$. All strictly high loads were already fixed, and all remaining loads equal $`\lambda`$. Thus the exceptional values are unchanged for each recipient.

The rounded allocation maximizes the empirical weighted sum for its original empirical weights. With the same individual exceptional values, a weak improvement must also maximize that sum. All positive empirical weights then have unchanged utilities. Zero-weight agents can receive no ordinary goods in a maximizing assignment and their exceptional values are unchanged too. This rules out every strict Pareto improvement.

## One heterogeneous exceptional good

Use the maximum-coefficient reference model from the companion paper, restricting the final empirical tie-break to assignments giving the good to a maximizing agent. All such assignments have equal population value by symmetry. For $`n\ge3`$ there are at least two positive population weights, so no interchange with a critical observer is needed in the fairness proof. The reference construction gives actual own utilities identical to the reference utilities, and actual rival evaluations can only fall.

In any true improvement the same limiting argument forces the new holder to value the good at its maximum coefficient. Otherwise she loses a fixed amount from the limiting reference utility. In the strictly high case the original high recipient has to keep it, while in the critical and active cases every initial utility tends to $`\lambda`$. Hence the candidate improvement is in the restricted list and the Pareto proof applies.

For two agents, only a critical good with a unique maximizer needs a further argument. The critical coefficient is $`1/2`$: the zero-weight holder then has exactly the same limiting total value as the other agent, who gets all ordinary goods. Give the good to the maximizer and also give her the first $`\lceil m^{3/4}\rceil`$ ordinary goods. With probability tending to one she values her holding at least as much as the entire ordinary inventory, by the law of large numbers on this prefix and the $`O_{\Pr}(\sqrt m)`$ fluctuation of her total ordinary value. The other agent receives normalized utility approaching $`1/2`$ and values the entire inventory strictly below $`1`$ in the limit. Both agents therefore prefer their own holdings to the opposing holdings. Envy-freeness for two additive agents means each receives at least half her total value. It persists in every Pareto improvement, so we can finish by maximizing total utility subject to retaining the two utilities.

OpenAI Codex developed this extension for Cinna Davis's project. No worst-case existence assertion follows.

The [companion proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/efx-additive-goods/AVERAGE.md) gives the population argument. See also the [transition](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/efx-additive-goods/PHASE.md) and [review record](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/efx-additive-goods/AVERAGE-AUDIT.md).
