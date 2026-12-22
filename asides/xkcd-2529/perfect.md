# When all the marbles line up

[Back to the question](README.md) · [Limits for the mean](limits.md) · [Lean verification](verification.md)

Write $`H_N(K)`$ for the number of walks with all $`K`$ marbles on one line. Its probability is $`H_N(K)/c_{NK}`$. For the spacing and number of marbles in the drawing, there are $`H_4(4)=240500`$ such walks out of 17,245,332.

## Spacings one and two

For $`K\ge2`$,

```math
H_1(K)=12,\qquad H_2(K)=36+16\cdot 2^K.
```

At spacing one the first step is arbitrary. The second has three choices. All remaining steps must continue in the same direction because reversing revisits a site.

At spacing two, every nonzero two-step displacement is axial of length two or diagonal with both coordinates of magnitude one. The only parallel vectors on this list are equal or opposites. Reversal would return to a previous marble, so all the increments **between** marks have one common displacement.

There are four axial displacements, each giving one order of steps per increment. At the first marble, read the two-step prefix backwards. Excluding the first forward step leaves three choices followed by three choices, so there are nine prefixes. The diagonal case has four displacements and two step orders for every increment. Once the first forward order is chosen, one of the nine backward prefixes would hit the second marble, leaving eight. Thus the total is $`4\cdot9+4\cdot8\cdot2^{K-1}`$.

No later collision is possible. Project the vertices onto the common displacement. The maximum through the second marble is attained there. After that every step increases the projection. Lean checks the [short increments](../../lean/Conjectures/Asides/Xkcd2529ShortSteps.lean), [recurrence](../../lean/Conjectures/Asides/Xkcd2529Straight.lean) and [counts](../../lean/Conjectures/Asides/Xkcd2529Formulas.lean).

## Spacings three and four

The [generating functions and proof](sweep.md) count walks even when the marbles double back along the line. At spacing four the counts for two through five marbles are 5,916, 36,260, 240,500 and 1,690,452. The exponential rates for spacings one through four are $`1,2,3`$ and approximately $`8.06630648624560947`$.

## The same exponential rate with a vanishing fraction of misses

For every fixed spacing $`N\ge1`$ the limit $`\lambda_N=\lim_{K\to\infty}H_N(K)^{1/K}`$ exists. In fact if $`j(K)`$ is any sequence of nonnegative integers with $`j(K)/K\to0`$, then

```math
\lim_{K\to\infty}\Pr\big(M\ge K-j(K)\big)^{1/K}
=\frac{\lambda_N}{\mu^N}\lt 1.
```

For a walk with $`k`$ marbles let $`d=k-M`$ count the misses. Cut at a marking time. In the second piece the cut point is the unmarked start. A line in the whole walk can score at most the sum of the two separate maxima. Thus $`d`$ is at least the sum of the two separate deficits. In particular, perfect walks split into two perfect walks, giving [submultiplicativity](../../lean/Conjectures/Asides/Xkcd2529Deficit.lean) of $`H_N`$. Straight walks guarantee positivity. Subadditivity of the logarithm now gives the limit.

For $`t\ge0`$ sum $`e^{-td}`$ over all walks of $`Nk`$ steps and call this sum $`Z_t(k)`$. The same cut makes [these weighted counts](../../lean/Conjectures/Asides/Xkcd2529Tilt.lean) submultiplicative. Write $`A(k)`$ for the count with at most $`j(k)`$ misses. Then

```math
H_N(k)\le A(k)\le e^{t j(k)}Z_t(k).
```

For any positive integer $`m`$ it follows that $`\limsup_k A(k)^{1/k}\le Z_t(m)^{1/m}`$. Keep $`m`$ fixed and send $`t`$ to infinity. This is a finite sum, so only perfect walks remain. Now send $`m`$ to infinity. The lower bound gives equality. Divide by the growth rate of $`c_{Nk}`$ and use the [exponential upper tail](limits.md) with threshold $`K`$ to get strict inequality. See the [limit proof](../../lean/Conjectures/Asides/Xkcd2529Near.lean).

## Cost per walk step

A bridge starts at its unique lowest vertex and finishes at a highest vertex, possibly tied. Write $`b_N`$ for the number of bridges of length $`N`$ and $`b_N(v)`$ for those of displacement $`v`$. Bridges concatenate freely because each new vertex is above every vertex of the earlier walk.

Take any bridge for the first interval. Choose the remaining $`K-1`$ bridges from a single displacement class. The marks form an arithmetic progression. Cutting recovers the [chosen pieces](../../lean/Conjectures/Asides/Xkcd2529Train.lean). There are at most $`(N+1)^2`$ displacement classes. By the [power mean inequality](../../lean/Conjectures/Asides/Xkcd2529Classes.lean),

```math
H_N(K)\ge b_N\sum_v b_N(v)^{K-1}
\ge\frac{b_N^K}{(N+1)^{2(K-2)}}\qquad(K\ge2).
```

For $`N\ge2`$, use $`c_N\le12 c_{N-2}`$. Split an $`(N-2)`$-step walk at a lowest vertex, reverse the first piece and prepend an upward step to each translated half. Their lengths now sum to $`N`$. [Unfolding](../../lean/Conjectures/Asides/Xkcd2529Unfold.lean) gives a bridge of the same length and a set of distinct positive spans with sum at most $`N`$ for each half. The number of possible sets is at most $`e^{2\sqrt N}`$ by [the product estimate](../../lean/Conjectures/Asides/Xkcd2529Partitions.lean). Concatenate the bridges and record the split. Absorbing the factor $`12(N-1)`$ and checking $`N=1`$ separately gives the [explicit comparison](../../lean/Conjectures/Asides/Xkcd2529BridgeCost.lean) $`c_N\le b_N e^{12\sqrt N}`$.

Since $`c_{NK}\le c_N^K`$, the [probability bound](../../lean/Conjectures/Asides/Xkcd2529Price.lean) is

```math
\Pr(M=K)\ge\frac{\exp(-12K\sqrt N)}{(N+1)^{2(K-2)}}.
```

Thus $`-\log\Pr(M=K)/(NK)`$ is between zero and $`16/\sqrt N`$, uniformly for $`K\ge2`$. Sending $`K`$ to infinity first gives $`\lambda_N^{1/N}\to\mu`$ as $`N`$ grows. The same probability also gives $`F(N,K)-2\ge (K-2)\Pr(M=K)`$. These [last steps](../../lean/Conjectures/Asides/Xkcd2529Perfect.lean) explain how a perfect line can become unlikely even as its cost per step tends to zero.
