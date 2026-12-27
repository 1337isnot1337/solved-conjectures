# The exceptional bisectors can be chosen separately at each pin

OpenAI Codex and Cinna Davis

In a finite planar point set $`P`$ of size $`n`$ assume every positive-radius circle about a site contains at most three other sites. As in the [parallel-family argument](https://github.com/1337isnot1337/solved-conjectures/blob/335ba7b055c2b421e3ed017540bcd92186438975/research/erdos-site-centered-pinned-distances/EXEMPT-DIRECTIONS.md), a full class is a pin $`x`$ with the three bases at a common positive distance from $`x`$. Each side $`e`$ is an unordered pair of those bases, with perpendicular bisector $`L_e`$.

**Theorem.** Fix nonnegative integers $`d,K,B`$. There are positive $`c,\delta`$ and $`n_0`$ depending only on $`d,K,B`$ with the following property.

- At each pin $`x`$ choose up to $`d`$ lines through $`x`$. The lists at different pins are arbitrary.
- On each bisector nominate up to $`B`$ unordered site pairs having that bisector.
- For each pair $`e`$ let $`b_e`$ count the full classes containing that side for which $`L_e`$ is absent from the pin's list.

If $`n\ge n_0`$ and $`\sum_e(b_e-K)_+\le\delta n^2`$, summing only over nonnominated pairs, then the mean number of distinct positive distances at a site exceeds $`(1/3+c)n`$.

Thus in looking for a counterexample to [Erdős's question on p. 168](https://users.renyi.hu/~p_erdos/1987-27.pdf#page=2), one can delete all axes reflecting a fixed positive fraction of the set from the test, regardless of their directions. Indeed, the number of unordered pairs reflected in all axes through a given pin is the sum of $`\binom j2`$ over its positive radius classes of sizes $`j`$. This is at most $`n-1`$ since $`j\le3`$. Only a bounded number of those axes can reflect at least $`\varepsilon n`$ pairs for fixed $`\varepsilon>0`$.

The proof uses the limiting graph and finite ordering argument of [the parallel-family proof](https://github.com/1337isnot1337/solved-conjectures/blob/335ba7b055c2b421e3ed017540bcd92186438975/research/erdos-site-centered-pinned-distances/EXEMPT-DIRECTIONS.md). The new step is to select finitely many lines representing the moving lists. The rank of a site among the heights of all listed lines replaces the separate projection ranks. A comparison of two independent scales controls the change of direction in using a representative.

## 1. The graph and the weights

Suppose the result fails along a sequence with $`n\to\infty`$, mean $`(1/3+o(1))n`$ and residual $`o(n^2)`$. We may take $`d\ge1`$. Number the listed lines at each pin. A side has label $`i`$ when its bisector is the $`i`$-th listed line at its pin, and label zero when it is unlisted.

All the steps of [§1 of the parallel-family proof](https://github.com/1337isnot1337/solved-conjectures/blob/335ba7b055c2b421e3ed017540bcd92186438975/research/erdos-site-centered-pinned-distances/EXEMPT-DIRECTIONS.md#1-reduction-to-a-graph-in-a-spatial-limit) apply verbatim with these labels. To detail the dependence on directions, at any *fixed pin* the three positive labels still determine the three lines and hence the first radial line. The maximum collinearity is $`o(n)`$, so at most $`d^3o(n)`$ full classes at that pin have three positive labels. On the other classes the bound on triples from chosen pin and base sets uses a single unlisted side, and the count of its completions outside nominations is controlled by the new residual. The law on a specified pair restricted to label zero is still absolutely continuous in the limit by the same nomination estimate. These bounds pass to each positive-density zoom. In particular the high-chain-mass case is excluded with the same first-rank argument.

We are therefore in a rescaled sequence with a compact set $`H`$ of positive limiting mass on a graph of Lipschitz constant less than one. It contains no atom of the limiting position law $`\mu`$. Use orthonormal coordinates $`(s,h)`$ with $`s`$ horizontal along the graph. Take the joint weak limit of a uniform ordered full class $`(X,Y_1,Y_2,Y_3)`$, recording side labels and the extra attributes introduced below. Each pin-base pair of site attributes has the independent product law. On the event that all four positions belong to $`H`$, some side has coincident limiting positions, and any such side has a positive label. Its pin position differs from that common position almost surely.

At a typical $`a\in H`$ use the [record radii and weights of §2](https://github.com/1337isnot1337/solved-conjectures/blob/335ba7b055c2b421e3ed017540bcd92186438975/research/erdos-site-centered-pinned-distances/EXEMPT-DIRECTIONS.md#2-a-localization-with-separated-normal-ranks). Thus $`\tau=1/100`$, $`\psi`$ is the normalized overlap of two disks of radius $`1/2`$ as a function of their separation, and

```math
 w_R(x,y)=e^{-|x-a|/R}\psi(|x-y|/(\tau R)),\qquad
 Z_R=\iint w_R\,d\mu\,d\mu\gg\mu(B(a,R))^2 .
```

On small record radii the normalized weighted probability of all four sites lying in $`H`$ tends to one. We can also require $`|X-a|<TR`$ at an arbitrarily small cost by fixing $`T`$ large before sending $`R`$ to zero. In what follows we restrict to this latter event and all positions in $`H`$, and measure all costs as fractions of the original weighted probability. We will repeatedly use the following consequence of (3) there. For any bounded nonnegative Borel function $`f`$ of one site's limiting attributes, the limsup of its weighted expectation on this event is at most

```math
 C_T\,\mathbb E[f\mid\text{position}=a].
 \tag{1}
```

Indeed all four sites are in $`B(a,(T+1)R)`$ and one can retain just a pin and a base, use independence and differentiate the integral of $`f`$ against the position law. We require the differentiation property for only countably many functions.

## 2. Ranks among lines

Replace missing slots on each pin list by horizontal lines through the pin. For the construction of ranks also replace any line of slope outside $`[-2,2]`$, including a vertical line, by the horizontal line through that pin. This does not change any labels. When two reflected bases converge to the same point of $`H`$ distinct from the limiting pin in $`H`$, their midpoint tends to that point. The listed line through the midpoint and pin therefore has limiting slope of modulus less than one. No replacement affects this event eventually.

Take the uniform multiset of the resulting $`dn`$ lines. For a real abscissa $`s`$ define $`F_n(s,h)`$ to be the fraction of the lines with height at most $`h`$ at $`s`$. Write

```math
 r_n(y)=F_n(s(y),h(y)),\qquad
 U_{i,n}(x;s)= F_n(s,L_i(x;s)),
```

where $`L_i(x;s)`$ is the height of the line from slot $`i`$ through $`x`$ at abscissa $`s`$. Regard $`r_n`$ as a site attribute. For each fixed $`x,i`$ the function $`U_{i,n}`$ is a sum of two bounded monotone functions of $`s`$, one nondecreasing and one nonincreasing. Just separate the comparisons with lines of smaller or equal slope from those of larger slope. Record both functions at every rational abscissa as additional attributes of $`x`$.

We describe joint limits by passing to subsequences in compact metrizable spaces, using $`[0,\infty]`$ for nonnegative quantities and countable products for data at all integer resolutions. When convenient realize the resulting weak convergence almost surely by the Skorokhod representation theorem. On a limiting ordered full class write $`\mathsf X,\mathsf Y,\mathsf Z`$ for the marked pin and two marked bases, and $`X,Y,Z`$ for their positions. For $`Y\in H`$ the values $`U_{i,n}(x;s(y))`$ converge to a measurable function $`U_i(\mathsf X;s(Y))`$ of just the pin attributes and the base abscissa. Indeed the two monotone functions in the limit are determined by their rational values off a countable set of discontinuities. The limiting $`s(Y)`$ restricted to $`Y\in H`$ has no atoms since the graph projects injectively and has no site atoms there. Independence from $`\mathsf X`$ therefore gives the claim by squeezing at rational arguments.

We have almost surely, for each slot $`i`$,

```math
 r(\mathsf Y)\ne U_i(\mathsf X;s(Y))\qquad(Y\in H).
 \tag{2}
```

To see this, first take independent uniform sites $`x,y`$. At $`s(y)`$ the largest atom of the line-height distribution has expectation $`o(1)`$. Its square is bounded by the probability that two independent multiset lines agree in height there. The probability of identical lines is at most the maximal collinearity divided by $`n`$, since each line passes through the site of its slot. Distinct lines meet at most once and for any intersection abscissa the same bound applies to the probability that $`y`$ has that abscissa. Both bounds tend to zero.

Conditional on $`y`$, a uniformly sampled line's height evaluated in its own cumulative distribution lies in an interval of length $`\ell`$ with probability at most $`\ell`$ plus the largest atom. This follows by adding successive jumps. For the line from a prescribed slot of uniform $`x`$ the upper bound is multiplied by at most $`d`$. Apply this to the interval of radius $`\rho`$ about $`r_n(y)`$, transfer to the full-class law by total variation for the pin-base pair, and let $`\rho`$ decrease to zero after taking the limit. This proves (2).

For a reflected side with coincident limiting endpoints $`Y=Z\in H`$ and pin $`X\in H`$, the actual line of label $`i`$ has the two finite bases on opposite sides. Comparison at their respective abscissas, followed by (2), gives

```math
 U_i(\mathsf X;s(Y)) \text{ strictly between }
 r(\mathsf Y) \text{ and } r(\mathsf Z).
 \tag{3}
```

In particular those two ranks are distinct.

## 3. A gap that survives localization

The gap in (3) between the two endpoint ranks stays bounded below after a small exceptional mass is discarded. Let $`\nu_t`$ denote the conditional distribution of the one-site rank $`r`$ at position $`t\in H`$. For each integer $`J\ge1`$ use the intervals

```math
 I_b=[b/J,(b+2)/J]\cap[0,1],\qquad 0\le b\lt J .
```

For each $`t`$ in $`H`$ and each interval remove one largest atom of $`\nu_t`$ in the interval, if any, and let $`g_J(t)`$ be the maximum remaining interval mass. Set it to zero off $`H`$. The atom can be selected measurably by testing quantiles at rational levels, as in [the earlier rank argument](https://github.com/1337isnot1337/solved-conjectures/blob/335ba7b055c2b421e3ed017540bcd92186438975/research/erdos-site-centered-pinned-distances/EXEMPT-DIRECTIONS.md#2-a-localization-with-separated-normal-ranks). For each fixed conditional measure, $`g_J(t)\to0`$. Otherwise by compactness some shrinking intervals have mass bounded away from zero even after removal, contrary to the vanishing mass of punctured neighborhoods of their limiting point.

When the gap is at most $`1/J`$, a common interval contains both ranks and $`U_i`$. One endpoint is outside the selected atom in that interval. For a specified slot and specified endpoint, retain just its position $`t`$ and the pin attributes. Conditional on these data the endpoint rank has law $`\nu_t`$ by pin-base independence. There are at most three intervals containing the specified $`U_i`$, since it depends on the endpoint only through $`s(t)`$. Hence after dropping the side condition the cost is bounded by the weighted integral of $`3g_J(t)`$ on the two-site window. Here the window restricts both positions to $`H\cap B(a,(T+1)R)`$ and the weight depends only on those positions. Apply (1) with just those two sites, and sum over the finitely many choices of side, endpoint and slot. The limsup cost is $`O_{T,d}(g_J(a))`$. This proof does not condition the rank on being a reflected endpoint.

Fix $`T`$ and then $`J`$ so that, for all sufficiently small record radii, weighted probability greater than $`0.98`$ lies in the window of §1 with a coincident reflected side having endpoint rank gap greater than $`1/J`$.

## 4. Finite representative lines and two independent scales

For each $`J`$ we may choose a list of at most $`N(J)`$ lines of the multiset meeting every vertical interval that meets at least a fraction $`1/(4J)`$ of the multiset. Here a vertical interval is at any fixed abscissa and we allow either boundary convention. In this statement the list meets the interval if some listed line meets it.

For completeness, on any sample of $`m`$ lines there are $`O(m^4)`$ subsets obtained by vertical intervals. There are $`O(m^2)`$ abscissa ranges and individual crossing abscissas with fixed weak order, and $`O(m^2)`$ intervals in each order. Put $`\varepsilon=1/(4J)`$ and draw two independent samples of size $`M`$ with replacement. If the first sample misses any interval of mass at least $`\varepsilon`$, select one such set of line indices. With conditional probability at least one half the second sample hits it at least $`\varepsilon M/2`$ times, by the binomial variance bound for large $`M`$. Given the combined sample, randomly split it into equal halves. The probability that some trace of size at least $`\varepsilon M/2`$ is wholly inside the second half is at most $`O(M^4)2^{-\varepsilon M/2}`$. Thus for large enough $`M`$ some first sample hits every required interval. Repeated lines cause no difficulty.

Take these lists before choosing the point $`a`$. They can be padded by repetitions. Record limiting intersections of distinct nonparallel representatives, treating a parallel or identical pair as having intersection at infinity. For every $`J`$ exclude all the finite limits from the choice of $`a`$. We next show why a representative close to a base must usually have nearly the correct direction for the ordering argument.

For a representative $`W`$ and slot $`i`$ put

```math
 D_n(q)=\mathop{\mathrm{dist}}(q,W),\qquad
 S_n(x)=|\sin\angle(L_i(x),W)|.
```

For each of $`q=x,y_1,y_2,y_3`$ include the ratio $`D_n(q)/S_n(x)`$ as an extra class attribute with values in $`[0,\infty]`$, putting zero for zero denominator. Use $`Q`$ to denote any one limiting ratio. Along the weighted windows of §1,

```math
 \lim_{\epsilon\downarrow0}\limsup_{R\downarrow0}
 \Pr_{w_R}\big(0\lt Q\le\epsilon,\ \text{window}\big)=0 .
 \tag{4}
```

Here and below the limit in $`R`$ uses only record radii. If $`q=x`$ the assertion follows directly from (1) since the ratio itself is a single-site attribute. We detail the independent case $`q=y_j`$ because when both distances and angles shrink, their separate limits need not determine the ratio.

Group the positive $`S_n`$ in dyadic intervals $`[\beta,2\beta)`$ and list the occupied intervals in order of decreasing site count, breaking ties deterministically. Let $`I_n(x)`$ be the index of its group, using $`\infty`$ for zero. Record it in the one-point compactification of the positive integers. For each finite $`l`$ write $`\beta_{n,l}`$ for the left endpoint at that index, or one if the index is unused. Record, at every site, the attributes $`S_n/\beta_{n,l}`$ and $`D_n/\beta_{n,l}`$ for all $`l`$.

For $`A`$ a positive integer and $`M\ge1`$, a fixed base with positive $`D_n`$ admits at most $`2A+3`$ groups of pins for which $`2^{-A}<D_n/S_n<2^A`$. Each group indexed above $`M`$ has mass at most $`1/(M+1)`$. By the pin-base product estimate the probability that the ratio lies in this interval and $`I_n>M`$ is at most $`(2A+3)/(M+1)+o_n(1)`$. The same bound without the error passes to the corresponding open event in the limit. Thus on $`0<Q<\infty`$ the limiting index $`I`$ is finite almost surely. On $`I=l`$ the limiting normalized denominator lies in $`[1,2]`$, so $`Q`$ is the ratio of the two normalized limiting attributes.

For fixed $`M`$ the event $`0<Q\le\epsilon`$ therefore implies, up to a null set, either $`M<I<\infty`$ at the pin or a limiting $`D_n/\beta_{n,l}`$ in $`(0,2\epsilon]`$ at the base for some $`l\le M`$. By (1), first take $`M`$ large to bound the conditional tail at $`a`$, then take $`\epsilon`$ small for the finitely many remaining conditional probabilities. This proves (4). A countable set of parameters suffices for differentiation here. All the attributes and subsequences in §§2–4 can be fixed jointly in advance, for every integer resolution $`J`$.

## 5. Transferring a reflected pair to a representative

Continue with the fixed $`T,J`$ from §3. In the almost sure realization, use a side as there, writing $`y,z`$ for the finite bases, $`x`$ for the finite pin and $`L=L_i(x)`$ for their actual bisector. Write

```math
 u=|x-y|=|x-z|,\qquad t=|y-z|/2,\qquad m=(y+z)/2 .
```

Here $`u`$ tends to a positive number, $`t\to0`$ and $`|m-x|/u\to1`$. By (3) and the endpoint gap, one endpoint's rank differs from the limiting line rank at that position by more than $`1/(2J)`$. For all sufficiently late configurations at least a fraction $`1/(4J)`$ of the multiset lies vertically between that endpoint and $`L`$ at its abscissa. This follows by subtraction of the two cumulative fractions. Take a representative $`W`$ hitting this interval. Interchanging the endpoints if necessary, the distance estimates are

```math
 D_n(y)\le\sqrt5\,t,\quad
 D_n(z)\le (\sqrt5+2)t,\quad
 D_n(x)\le D_n(m)+S_n(x)u .
 \tag{5}
```

The vertical gap at $`y`$ is at most $`\sqrt5`$ times its distance $`t`$ to $`L`$ since the slope is bounded by two. For the last inequality, $`x,m`$ lie on $`L`$.

Discard the event that any of the finitely many limiting ratios for these slots and representatives lies in $`(0,64R]`$. By (4) this costs less than $`0.01`$ for sufficiently small record $`R`$. Positive weight requires $`u`$ in the limit to be at most $`\tau R`$. On the remaining event every representative chosen this way eventually satisfies

```math
 S_n(x)u\le t/10.
 \tag{6}
```

Otherwise pass to a further sequence with the same representative and slot and $`t<10S_n(x)u`$. By (5) the three finite ratios are bounded above by $`50u`$. Moreover

```math
 D_n(x)+\tfrac12(D_n(y)+D_n(z))
 \ge S_n(x)|m-x| .
```

This follows by subtracting signed distances to $`W`$ and using that $`m`$ is the midpoint. At least one limiting ratio is therefore strictly positive and at most $`50\tau R`$, which was excluded.

For a unit normal $`v`$ of this representative, the signed heights of $`y,z`$ relative to $`x`$ in projection onto $`v`$ have opposite signs and absolute values between $`0.8t`$ and $`1.2t`$. Indeed the projected half-difference has magnitude $`t\sqrt{1-S_n(x)^2}`$ and the midpoint offset has magnitude at most $`S_n(x)u`$. Use (6) and $`t\le u`$. Also $`x`$ lies within $`6t`$ of $`W`$ by (5) and (6).

Consequently, fixing an adequately small record $`R`$, then any $`\xi>0`$, for all sufficiently large $`n`$ the following holds for over $`0.95`$ of full classes by weight. Some side with $`|y-z|<\xi`$ and some representative $`W`$ meet the preceding projection and distance bounds, with $`|x-a|<TR`$ and $`u\le R`$. Indeed the almost sure limit event of weighted mass over $`0.97`$ has these properties eventually in the finite realizations, and the weights are bounded and converge. Apply Fatou's lemma to the weighted indicators and use the convergence of their normalizing masses. In making this inference one may lift a realization of the recorded attributes to a finite class with those attributes, using its conditional law at each index.

## 6. The order and the contradiction

We give the precise changes to [the finite ordering step](https://github.com/1337isnot1337/solved-conjectures/blob/335ba7b055c2b421e3ed017540bcd92186438975/research/erdos-site-centered-pinned-distances/EXEMPT-DIRECTIONS.md#3-a-common-order-for-several-nearly-parallel-families). Choose one qualifying side and representative per qualifying class, with the class weight. Use the representative directions for the recursive ordering. The number $`k`$ of distinct directions is at most $`N(J)`$, so all constants there can be bounded uniformly. The witness for each triple is now $`W`$ itself. It lies within $`6t`$ of the pin. No additional quantile lines are needed.

In a block of angular diameter $`\Delta`$ the two relative projected heights in the reference normal order differ by at most $`2\Delta R`$ each from opposite-signed numbers of magnitudes in $`[0.8t,1.2t]`$. Keep the widths $`W_j`$ and the intermediate threshold interval $`(\eta W_j,8W_j)`$ of the cited proof. With the selected width denoted by $`w`$, triples with $`t\ge8w`$ still have the two bases in strips on opposite sides of the pin's strip. When $`t\le\eta w`$ their height span is at most $`2.4\eta w+4\Delta R\le4\eta w`$. The random shift therefore loses at most $`4\eta`$ of the block's weight.

If two remaining small triples in one strip have representatives in different angular components, the first pin is within $`6\eta w`$ of its own line and $`6\eta w+w+4T\Delta R`$ of the other. The sine between them is at least $`\Delta/(2k)`$. Their intersection must again lie within $`C(k,T)R`$ of $`a`$, impossible by the exclusions in §4 once $`R`$ is sufficiently small and $`n`$ sufficiently large. Only finitely many representatives are used for fixed $`J`$. For one direction the projection already puts the pin in the required order. The total recursive loss is at most $`k(1/(1000k)+4/(1000k))<1/50`$.

Thus a single total order brackets the pins for selected sides representing over $`0.92`$ of the full class weight. The [disk count in §4 of the parallel-family proof](https://github.com/1337isnot1337/solved-conjectures/blob/335ba7b055c2b421e3ed017540bcd92186438975/research/erdos-site-centered-pinned-distances/EXEMPT-DIRECTIONS.md#4-counting-the-ordered-pairs) uses just this conclusion, disjointness of selected endpoints at each pin, and separation $`|y-z|<\xi`$. The counted proportion of ordered pairs is at least $`2(0.92)/3-o(1)`$ and at most $`e^\tau/2+0.01`$ by choosing $`\xi`$ sufficiently small after $`R`$. This is the required contradiction.

The theorem does not bound the total contribution from many different axes through one pin when each reflects a vanishing fraction of the sites. This is still a gap in the unrestricted question.
