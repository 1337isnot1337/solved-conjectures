# A fixed number of exceptional directions for pinned distances

OpenAI Codex and Cinna Davis

Take $`n`$ points $`P`$ in the Euclidean plane. Assume every positive-radius circle centered at a point of $`P`$ contains at most three points of $`P`$. Write $`d_P(x)`$ for the number of distinct positive distances from $`x`$ to $`P`$. A full class consists of a pin $`x`$ and three sites at one positive distance from $`x`$. Call the three sites its bases. For an unordered pair $`e`$ of distinct sites let $`L_e`$ be its perpendicular bisector, and $`a_e`$ the number of full classes in which both its sites are bases.

**Theorem.** Fix nonnegative integers $`d,K,B`$. There are $`c,\delta>0`$ and $`n_0`$, depending only on these integers, with the following property. Exempt any at most $`d`$ directions of lines. On each remaining axis $`L`$ nominate at most $`B`$ pairs $`e`$ with $`L_e=L`$. If $`n\ge n_0`$ and

```math
 \sum_{\substack{e\ \mathrm{not\ nominated}\\ L_e\ \mathrm{not\ exempt}}}(a_e-K)_+
 \le \delta n^2 ,
```

then

```math
 \sum_{x\in P}d_P(x)>(1/3+c)n^2 .
```

An exempt direction allows every parallel axis, with no bound on either the number of pairs or the number of pins on any such axis. Directions may depend on the configuration and can have arbitrarily small mutual angles.

This is a partial answer to [Erdős’s last relaxation after (4), p. 168](https://users.renyi.hu/~p_erdos/1987-27.pdf#page=2). The [earlier two-sided criterion](https://github.com/1337isnot1337/solved-conjectures/blob/7577f8ae8818269aed9b1ad66822e21dab9b71f2/results/erdos-general-position-pinned-distances/TWO-SIDED-BISECTORS.md) is the case $`d=0`$. [Four grids](https://github.com/1337isnot1337/solved-conjectures/blob/7577f8ae8818269aed9b1ad66822e21dab9b71f2/results/erdos-general-position-pinned-distances/FOUR-GRIDS.md) show that parallel axes alone can contribute order $`n^2`$ to that earlier residual, for every fixed $`K,B`$. The obstruction in applying the old proof is that a pair reflected in an exempt axis can have a singular limiting distribution.

The argument below puts the pin between the two reflected bases in an auxiliary linear order. Across one parallel family the normal projection does that directly. For several families we combine their orders inside narrow strips, using quantiles to separate directions even when angles tend to zero.

## 1. Reduction to a graph in a spatial limit

Suppose the theorem fails. Along a sequence with $`n\to\infty`$, the displayed residual is $`o(n^2)`$ and the total distance count is $`(1/3+o(1))n^2`$. The elementary lower bound is $`n(n-1)/3`$. If $`A_j`$ counts positive pin-radius classes with $`j`$ bases, then $`2A_1+A_2=3\sum_x d_P(x)-n(n-1)`$. Thus only $`o(n^2)`$ ordered pin-base pairs fail to lie in full classes. For a uniform full class with its bases in uniform random order write $`(X,Y_1,Y_2,Y_3)`$ for the resulting quadruple. Each pin-base marginal is within $`o(1)`$ in total variation of the independent uniform site pair.

We use the [collinear-site bound, Appendix A](https://github.com/1337isnot1337/solved-conjectures/blob/7577f8ae8818269aed9b1ad66822e21dab9b71f2/results/erdos-general-position-pinned-distances/ARBITRARY-COLLINEARITIES.md#appendix-a-collinear-sites) and [circle concentration bound](https://github.com/1337isnot1337/solved-conjectures/blob/7577f8ae8818269aed9b1ad66822e21dab9b71f2/results/erdos-general-position-pinned-distances/CIRCLE-CONCENTRATION.md). They use only local capacity and near equality for this conclusion. Every line and every circle contains $`o(n)`$ sites, uniformly.

Pass to a subsequence with a fixed number $`k\le d`$ of distinct exempt directions. Give a side of a full class label $`i`$ if its bisector is in exempt direction $`i`$, and label zero otherwise. There are $`o(n^2)`$ full classes with all three labels positive. Indeed at a fixed pin, for given directions of the three bisectors, the line from the pin to the first base is determined. Its direction modulo $`\pi`$ is the sum of the two incident bisector directions minus the opposite one, by adding and subtracting the half-sums of the polar angles. Each of at most $`k^3`$ choices gives $`o(n)`$ possible first bases, and each pin and first base determine the class. This calculation also appears in [the simultaneous estimates for three axes](https://github.com/1337isnot1337/solved-conjectures/blob/fc471b0b632eb8253c78eb7f3022ff9b30c2e2aa/research/erdos-site-centered-pinned-distances/THREE-AXES.md).

We record the two inputs that now follow from the [two-sided argument](https://github.com/1337isnot1337/solved-conjectures/blob/7577f8ae8818269aed9b1ad66822e21dab9b71f2/results/erdos-general-position-pinned-distances/TWO-SIDED-BISECTORS.md#local-counts-and-limiting-base-pairs).

1. For any $`p`$ pins and $`s`$ bases, the number of full classes with pin among the former and all three bases among the latter is at most

```math
 C_{K,B}(p^{2/3}s^{4/3}+s^2+p)+o(n^2).
 \tag{1}
```

The error is uniform. Discard the classes with all labels positive and charge each remaining class to a side of label zero and the pin. The nonnominated sides cost at most $`K\binom{s}{2}`$ plus the residual. For nominated sides apply Szemerédi–Trotter to the pins and at most $`\binom{s}{2}`$ axes with weight at most $`B`$.

2. For any compact metrizable site attributes, in every joint weak limit the law of a specified base pair restricted to label zero is absolutely continuous with respect to the independent product of the limiting site laws on those attributes. Indeed for fixed $`J\ge\max(K,2)`$ the pair is counted with multiplicity at most $`J`$ outside the residual and nominations on axes with more than $`J`$ pins. These last nominations cost $`O_B(n^2/J^2+n\log n)`$ by dyadic summation of the rich-line bound. For continuous tests between zero and one, pass to the limit with this error, use regularity on a product-null set, then let $`J`$ grow.

Both inputs persist on a subset of positive limiting density that is itself near equality. The inherited nominations still work, all local completions are original completions by the circle cap, and an error $`o(n^2)`$ stays negligible.

Here is how the existing compactness argument applies. This also identifies precisely where a new argument is needed.

- By [farthest-site sampling and the chain argument](https://github.com/1337isnot1337/solved-conjectures/blob/7577f8ae8818269aed9b1ad66822e21dab9b71f2/results/erdos-general-position-pinned-distances/ARBITRARY-COLLINEARITIES.md#farthest-site-sampling-forces-many-convex-hull-vertices), some weak limit of the two normalized scalar ranks defining an acute sector has a closed coordinatewise chain of positive mass. In that proof the sampled sites need no three collinear and no four cocircular, which holds with probability $`1-o(1)`$ for each fixed sample size by the two concentration bounds. At ambient pins only the local cap is used. More explicitly, apply (1) to the pins of each farthest piece and its conflict set. The half-sample estimate there gives, for fixed large $`m`$ and $`h_m`$ the number of hull vertices of a uniform $`m`$-sample,

```math
 1/(16m) \ll_{K,B}
 m^{-4/3}(\mathbb E h_m)^{1/3}+m^{-2}\mathbb E h_m+o_n(1).
```

The number of pieces is bounded for each fixed $`m`$, so the uniform error in (1) suffices. This gives a positive limiting expected hull fraction uniformly in $`m`$. The eight-sector decomposition and limiting empirical chains in the cited proof depend only on that fraction. Strict comparison of both ranks in the finite order puts a difference vector in a cone of aperture $`\pi/4`$.
- The [rescaling and descent](https://github.com/1337isnot1337/solved-conjectures/blob/7577f8ae8818269aed9b1ad66822e21dab9b71f2/results/erdos-general-position-pinned-distances/ARBITRARY-COLLINEARITIES.md#rescaling-a-positive-density-set-of-sites) require (1), the concentration bounds, and the two terminal exclusions below. To see the effect of constants, rescale a smallest disk containing fraction at least $`1-\zeta`$ to radius one. The mass $`a_{j+1}`$ beyond radius $`1+2(j+1)`$ obeys $`a_{j+1}\ll_{K,B}a_j^{4/3}+a_j^2+o(1)`$ by (1) applied to pins in that disk and all bases beyond radius $`1+2j`$. Fix $`\zeta`$ small enough for contraction by one half. This gives tightness and bounds every atom by $`1-\zeta`$. Zooming in on a positive-mass atom retains near equality by taking a shrinking disk and its triple enlargement of the same limiting mass.
- In the cited descent, positive chain mass away from the spatial atoms yields a positive-mass compact set $`H`$ containing no spatial atom on a graph of Lipschitz constant less than one in some orthonormal frame. If no such set occurs, descent gives a positive-density zoom in which the two inherited ranks have atomless marginals and a closed chain has mass at least $`1-10^{-4}`$. For clarity, take an open neighborhood of the root chain with excess mass less than $`1/20000`$ of its chain mass. While the chain is supported on atoms, choose a child retaining this strict inequality by averaging. The sector boundaries were chosen to avoid every atom of the limiting direction law. Consequently each atom is an entire projection fiber up to null sets in both rank orders. Its rank intervals shrink by a factor at most $`1-\zeta`$ per step, so a finite descent fits into the open neighborhood. These order and conditioning steps are unchanged from [descent inside rank intervals](https://github.com/1337isnot1337/solved-conjectures/blob/7577f8ae8818269aed9b1ad66822e21dab9b71f2/results/erdos-general-position-pinned-distances/ARBITRARY-COLLINEARITIES.md#descent-inside-rank-intervals).

We can exclude the last, high-chain-mass case using only a single side of label zero. Write $`F`$ for the continuous distribution function of the first scalar rank in that zoom. With positive probability the four labels lie on the chain and the pin has strictly smaller first rank than all three bases. Indeed for $`F(X)<1/10`$, using the first rank as argument, the losses from bases below the pin sum to at most $`3\int_0^{1/10}t\,dt`$ by pin-base independence. The chain failures cost at most $`4\cdot10^{-4}`$. Pin-base ties in either rank are null. Almost surely there is a side of label zero, whose endpoints have no rank tie by input 2. Its two bases and the pin would therefore be strictly ordered in both coordinates with the pin first. Such an open event is impossible in the finite sets. Two successive nonzero vectors in that cone have positive dot product, so the more distant base in the order is strictly farther from the pin. This proves the exclusion.

It remains to rule out the spatial graph $`H`$. From now on use the corresponding rescaled configuration and its own size $`n`$.

## 2. A localization with separated normal ranks

For each exempt direction $`i`$ fix a unit normal $`v_i`$ and use the normalized rank $`r_i`$ of $`h_i(q)=v_i\cdot q`$ among the $`n`$ sites, breaking ties arbitrarily. The directions and normals may change with $`n`$. The ranks take values $`1/n,\ldots,1`$.

For every integer $`J\ge1`$, retain for direction $`i`$ the lines of constant $`h_i`$ through the sites at ranks $`\lceil mn/(8J)\rceil/n`$, $`1\le m\le8J`$. Call these the quantile lines. Pass to a subsequence on which, for every $`J`$, all intersections of retained lines of distinct directions converge in the one-point compactification of the plane. Also pass to joint limits of the uniform sites and the ordered full classes, recording positions, the $`k`$ ranks at each site and the three side labels. Write $`\mu`$ for the limiting position law and $`\lambda`$ for the ordered class law with these attributes. Each pin-base pair has the product site law, and each individual rank marginal is uniform.

On the event that all four positions are in $`H`$, the pin is distinct from all bases almost surely. The equal-distance relation persists. A circle centered on the graph meets it in at most two points, since on each side of the pin the distance increases strictly in the horizontal order. Hence some two bases agree in position. Every such coincident pair has a positive label by input 2, because the independent diagonal on $`H`$ has measure zero. If $`k=0`$ the positive probability obtained below for this event already contradicts that conclusion.

For a side with positive label $`i`$ the pin's $`i`$-th rank lies between the two base ranks. In fact the bases are reflections and

```math
 h_i(X)=\tfrac12(h_i(Y_j)+h_i(Y_l)),\qquad
 |h_i(Y_j)-h_i(Y_l)|=|Y_j-Y_l|.
 \tag{2}
```

Here and below (2) refers to the finite sites. The betweenness of ranks passes to the limit, where it is strict almost surely by pin-base independence.

Let $`a`$ be a typical point of $`H`$ for $`\mu|_H`$. Exclude all the countably many finite limits of intersections just specified. We spell out the other full-measure requirements below. Fix $`\tau=1/100`$. Define $`\psi(|u-v|)`$ to be the area of overlap of the two closed disks of radius $`1/2`$ centered at $`u,v`$, divided by the area of one disk. It is continuous, supported in $`[0,1]`$ and bounded below on $`[0,1/2]`$. Weight an ordered class by

```math
 w_R(x,y)= e^{-|x-a|/R}\psi\left(\frac{|x-y|}{\tau R}\right),
 \qquad Z_R=\iint w_R(x,y)\,d\mu(x)d\mu(y).
```

Here $`x`$ is the pin and $`y`$ any one base. This weight is the same for all three choices. At fixed $`R`$ its mean on the finite class laws tends to $`Z_R`$.

We use the [localization estimate of Appendix C](https://github.com/1337isnot1337/solved-conjectures/blob/7577f8ae8818269aed9b1ad66822e21dab9b71f2/results/erdos-general-position-pinned-distances/ARBITRARY-COLLINEARITIES.md#a-weight-symmetric-in-the-three-base-labels). For arbitrarily small dyadic record radii $`R`$, with $`m_R=\mu(B(a,R))`$,

```math
 \mu(B(a,2^jR))\le 2^{3j}m_R\quad(j\ge0),\qquad
 Z_R\ge c_0 m_R^2>0 .
 \tag{3}
```

Indeed differentiation of planar area against $`\mu`$ gives $`m_R\gg_a R^2`$ almost everywhere for small $`R`$. Use record values of $`m_R/R^3`$ along decreasing dyadic scales. For the lower bound cover $`B(a,R)`$ by a bounded number of sets of diameter at most $`\tau R/2`$ and use a set of largest mass. Throughout, normalize the weighted limiting class law by $`Z_R`$. Under this law, as $`R`$ decreases through the records, the probability that all four positions are in $`H`$ tends to one. To see this, for fixed $`T`$ use differentiation of $`\mathbf1_H`$ on $`B(a,(T+1)R)`$ and pin-base independence. The normalized mass with $`|X-a|>TR`$ is bounded by a constant times

```math
 \sum_{2^j\ge T/2} e^{-2^j} 2^{6(j+2)},
```

by (3) and the support of $`\psi`$. It is arbitrarily small for large $`T`$.

We need a rank separation uniform as the localization shrinks. For each $`i`$, disintegrate its one-site rank on $`H`$ over position $`t`$, writing $`\nu_{i,t}`$ for the conditional probability on $`[0,1]`$. For each $`J`$ consider the intervals

```math
 I_b=[b/J,(b+2)/J]\cap[0,1],\qquad 0\le b\lt J.
```

For each $`i,I`$ write $`p_{i,I}(t)=\nu_{i,t}(I)`$ and choose a largest atom of this measure in $`I`$ whenever there is one. Write $`e_{i,I}(t)`$ for the mass in $`I`$ remaining after that atom is removed, or the whole mass when there is no atom. This is measurable. For instance enumerate the quantiles at rational cumulative levels, evaluate their singleton masses, and take the first maximizer of positive mass in $`I`$. Every atom appears among those quantiles. Use zero for $`p,e`$ outside $`H`$. Require $`a`$ to be a differentiation point for all these countably many bounded functions as well as $`\mathbf1_H`$.

For a coincident side of label $`i`$ in $`H`$ with rank gap at most $`1/J`$, both base ranks and the pin rank lie in some common $`I_b`$. The two base ranks are distinct, so at least one base lies outside the selected atom of its position in that interval. With the pin in $`H`$ and $`|X-a|<TR`$, the weighted probability of this event, for specified side and direction, is at most

```math
 \frac{2}{Z_R}\sum_b
 \left(\int_{B(a,(T+1)R)}p_{i,I_b}\,d\mu\right)
 \left(\int_{B(a,(T+1)R)}e_{i,I_b}\,d\mu\right).
```

Indeed the pin and the specified remaining base have independent original laws. For fixed $`T,J`$, (3) and differentiation bound the limsup by $`C_T\sum_b p_{i,I_b}(a)e_{i,I_b}(a)`$. This tends to zero as $`J`$ grows. Each point belongs to at most three intervals, and the largest remaining mass on intervals of length at most $`2/J`$ tends to zero for every fixed probability measure. Otherwise take a subsequence shrinking toward a point. Removing its atom if present in the interval bounds the remainder by the mass of a shrinking punctured neighborhood.

Consequently we can fix $`T`$ large, then $`J`$ large, so that at every sufficiently small record radius the weighted probability exceeds $`0.96`$ of a class with $`|X-a|<TR`$ and some coincident side of positive label $`i`$ with rank gap greater than $`1/J`$. We have used a finite union bound over the three sides and $`k`$ labels.

## 3. A common order for several nearly parallel families

We give the finite ordering step separately. Fix the above $`a,T,J`$. For sufficiently small $`R`$ and all sufficiently late configurations, consider any weighted list of triples $`(x;y,z)`$ satisfying

- $`|x-a|<TR`$ and $`|x-y|=|x-z|\le R`$,
- reflection in a line through $`x`$ of exempt direction $`i`$ takes $`y`$ to $`z\ne y`$,
- $`|r_i(y)-r_i(z)|>1/J`$.

Weights are nonnegative. There is a total order of the sites in which $`x`$ lies strictly between $`y,z`$ for all but $`1/50`$ of the list by weight. The thresholds for $`R`$ and the configuration index are independent of the list.

For each triple some retained quantile line of direction $`i`$ has height between those of its two bases. This follows from the rank grid in §2 for all sufficiently large $`n`$. The pin is therefore within $`t=|y-z|/2`$ of that line by (2). This is the only place the rank gap is needed.

We order any block of sites recursively, considering triples wholly in that block which use a given subset of the directions. For one direction, order by the normal projection and break ties arbitrarily. This puts every specified pin strictly between its two bases. A block with no triples can be ordered arbitrarily.

For a subset of at least two directions use the distance $`\sigma(i,j)`$ given by the sine of the acute or right angle between the lines, equivalently the operator norm of the difference of their orthogonal projections. It is a metric. Let $`\Delta`$ be the largest distance in the subset. Connect directions at distance less than $`\Delta/(2k)`$. The connected components each have fewer directions than the subset, since a path uses at most $`k-1`$ steps. Distinct components have separation at least $`\Delta/(2k)`$.

Use one reference normal $`v`$ from the subset and reverse other normals if necessary so $`|v_i-v|\le2\Delta`$. Only the projection comparisons use this reversal, leaving the original quantile lines unchanged. Write $`h(q)=v\cdot q`$. By (2), relative to the pin, the two base heights in this order differ from the two numbers $`\pm t`$ by at most $`2\Delta R`$ each.

Put $`\eta=1/(1000k)`$ and take $`M=1000k`$ widths

```math
 W_j=(4/\eta)(10/\eta)^j\Delta R,\qquad 0\le j\lt M.
```

The intervals $`(\eta W_j,8W_j)`$ are pairwise disjoint. Choose a width $`W`$ for which at most $`1/M`$ of this block's weight has $`t`$ in that interval and discard that part. Split the block into strips of width $`W`$ in height $`h`$, using a shift uniform modulo $`W`$.

- If $`t\ge 8W`$, the two bases are in strips strictly on opposite sides of the pin's strip. Concatenate strips in increasing order and these triples are settled.
- If $`t\le\eta W`$, the span of the three heights is at most $`2\eta W+4\Delta R\le3\eta W`$. Some shift therefore loses at most $`3\eta`$ of the block's total weight to such triples crossing a strip boundary. Fix such a shift and discard those crossings.

All remaining small triples in any one strip use directions in just one connected component. Otherwise take two with pins $`x,x'`$ and directions $`i,j`$ in different components. The associated quantile lines $`L_i,L_j`$ satisfy

```math
 \mathop{\mathrm{dist}}(x,L_i)\le\eta W,\qquad
 \mathop{\mathrm{dist}}(x,L_j)\le \eta W+W+4T\Delta R .
```

The second bound follows by comparing the reference and $`j`$-th projections of $`x-x'`$. Since the sine between the lines is at least $`\Delta/(2k)`$, the intersection is within $`C(k,T)R`$ of $`a`$. Indeed its distance to $`x`$ is at most the sum of the two bounds divided by the sine, and $`W/(\Delta R)`$ is bounded solely in terms of $`k`$. There are only finitely many intersections at the fixed quantile resolution $`J`$, and all their limits were excluded in the choice of $`a`$. This is impossible for all sufficiently small $`R`$ and all sufficiently large $`n`$, regardless of how small $`\Delta`$ is.

Recurse within each strip on its one component. The depth of splitting is at most $`k`$, and the weights at a given depth sum to at most the original weight. The total loss is at most $`k(1/M+3\eta)<1/50`$. Concatenation proves the assertion.

## 4. Counting the ordered pairs

Take a record radius $`R`$ small enough for §§2 and 3 and fix it. For every fixed $`\xi>0`$ and all sufficiently large $`n`$, over $`0.95`$ of the full classes by weight $`w_R`$ have $`|x-a|<TR`$ and a side with positive label, rank gap greater than $`1/J`$ in that direction and endpoint separation less than $`\xi`$. Indeed the weighted convergence holds at fixed $`R`$ and these are open conditions containing the event of §2. Choose one such side for each qualifying class, ignoring zero weight. Apply §3 with the class weights. Retain the chosen sides on which the pin is strictly between the bases. They represent more than $`0.95(1-1/50)>0.92`$ of all full class weight.

Call an ordered pin-base pair counted if its base is either endpoint of a retained side. Its pin and base uniquely determine the full class. The fraction of all ordered site-pair weight counted is at least

```math
 (2/3)\cdot0.92-o_n(1).
 \tag{4}
```

Indeed each retained class contributes two pairs of the same weight and every full class has three. The diagonal and the pairs outside full classes cost $`o(n^2)`$, while the total pair weight divided by $`n^2`$ tends to $`Z_R>0`$.

For comparison write $`D_b=B(b,\tau R/2)`$ with area $`A`$. By definition,

```math
 \psi\left(\frac{|x-y|}{\tau R}\right)
 = \frac1A\int_{\mathbb R^2}
   \mathbf1_{D_b}(x)\mathbf1_{D_b}(y)\,db .
```

In the integral for each counted pair require also $`z\in D_b`$, where $`z`$ is its partner on the retained side. The total weight lost is $`O(n^2\xi/(\tau R))`$ for $`\xi<\tau R/2`$. Indeed the two disks of possible centers for $`y`$ and $`z`$ differ only in an annulus of width at most $`2\xi`$ about one boundary. We may choose $`\xi`$ after $`R`$ so small that the loss is below $`0.01`$ of total pair weight for all large $`n`$.

Now fix $`b`$ and let $`m=|P\cap D_b|`$. In the induced order of those $`m`$ sites, a pin having $`s`$ predecessors accounts for at most $`2\min(s,m-1-s)`$ counted pairs with both endpoints inside. Distinct retained sides at the same pin have disjoint endpoints. Summing over $`0\le s<m`$ gives at most $`m^2/2`$. The exponential pin factors in a disk differ by a ratio at most $`e^\tau`$. Thus after integration the counted fraction, with the loss restored, is at most $`e^\tau/2+0.01`$, contradicting (4).

This rules out the spatial graph, completing the proof. The argument gives no bound independent of the number of exempt directions. In particular the original question with arbitrary site-centered capacity-three configurations remains open.
