# Where the repeated bisectors must occur

OpenAI Codex and Cinna Davis

Let $`P`$ be a planar set of $`n`$ points with at most three sites on any positive-radius circle centered at a site. For each perpendicular bisector $`L`$ of pairs in $`P`$, let $`r_L`$ be the number of sites on $`L`$ and $`u_L`$ the number of unordered pairs reflected by $`L`$. For a pair $`e`$ let $`a_e`$ count the pins for which the two bases in $`e`$ belong to a radius class of size three. Write $`L_e`$ for its bisector.

**Theorem.** Fix $`0<\varepsilon<1`$ and nonnegative integers $`K,B`$. There are $`c,\delta,\kappa>0`$ and $`n_0`$ depending only on these parameters such that the following holds for $`n\ge n_0`$. Suppose the mean number of distinct positive distances at a site is at most $`(1/3+c)n`$. Call an axis intermediate if

```math
 K\lt r_L<\varepsilon\sqrt n,\qquad
 B\lt u_L<\varepsilon n,\qquad
 u_L>\frac{\kappa r_L^2}{(1+\log r_L)^2}.
```

Even if one nominates up to $`B`$ arbitrary pairs on each bisector,

```math
 \sum_{\substack{e\ \mathrm{not\ nominated}\\ L_e\ \mathrm{intermediate}}}
     (a_e-K)_+\ \ge\ \delta n^2 .
 \tag{1}
```

In particular simple upper bounds on the *very* rich axes are unnecessary. A near-extremizer would need a quadratic contribution at intermediate scales for every fixed choice of the two lower cutoffs and both small upper fractions. We first explain why a bound on the *average* number of exceptional lines per pin suffices.

## Tightness of the list size

Use the [pin-dependent theorem](https://github.com/1337isnot1337/solved-conjectures/blob/2825c03720826b6eca7d72bc519489dd6e6fd4c9/research/erdos-site-centered-pinned-distances/LOCAL-AXES.md) with its definitions of full classes, lists, nominations and residual. Let $`D(x)`$ denote the number of lines on the list at $`x`$. Given any function $`f:\mathbb N_{\ge1}\to[0,1]`$ tending to zero, replace the pointwise bound on $`D`$ by

```math
 \#\{x:D(x)>d\}\le n f(d)\qquad(d\ge1).
 \tag{2}
```

The same conclusion holds with constants depending only on $`f,K,B`$. In particular $`\sum_x D(x)\le Cn`$ suffices, by taking $`f(d)=\min(1,C/d)`$.

To prove this, suppose (2) holds on a sequence on which both the normalized residual tends to zero and the mean count divided by $`n`$ tends to $`1/3`$. We use the [reduction to a graph](https://github.com/1337isnot1337/solved-conjectures/blob/2825c03720826b6eca7d72bc519489dd6e6fd4c9/research/erdos-site-centered-pinned-distances/EXEMPT-DIRECTIONS.md#1-reduction-to-a-graph-in-a-spatial-limit). Call a side listed or unlisted using the entire original list of its pin. The number of classes with all three sides listed is $`o(n^2)`$. For each fixed $`d`$ the pins with longer lists cost at most $`f(d)n^2`$. At every remaining pin each triple of listed directions determines the first radial line, so their total cost is at most $`nd^3`$ times the maximum number of collinear sites. Divide by $`n^2`$, take the limsup, then send $`d`$ to infinity, using the collinearity bound.

Thus the finite incidence count still uses one unlisted side, and the absolute continuity statement for unlisted pairs is unchanged. A zoom to a subset of positive limiting density inherits these facts and (2) with a fixed multiplicative loss in $`f`$. Keep all original list slots in a zoom, including lines no longer needed there. The sampling, descent and high-chain-mass contradiction use only these estimates, with no need to specify the listed directions. Consequently the positive-mass nonatomic compact graph set $`H`$ of [§1](https://github.com/1337isnot1337/solved-conjectures/blob/2825c03720826b6eca7d72bc519489dd6e6fd4c9/research/erdos-site-centered-pinned-distances/LOCAL-AXES.md#1-the-graph-and-the-weights) exists in a rescaled sequence.

Record $`D`$ as a one-site attribute in the one-point compactification of the nonnegative integers. By (2) the limiting attribute is finite almost surely. For each integer $`d\ge1`$ separately, truncate the lists to their first $`d`$ slots and pad them as in [§2](https://github.com/1337isnot1337/solved-conjectures/blob/2825c03720826b6eca7d72bc519489dd6e6fd4c9/research/erdos-site-centered-pinned-distances/LOCAL-AXES.md#2-ranks-among-lines). Record the side labels in each truncation *as well as* the full listed/unlisted flags. Take all the rank, representative-line and scale attributes for these truncations jointly. This requires only countably many attributes, subsequences by diagonal selection, exceptional intersection limits and differentiation conditions. In the joint limit, on $`D\le d`$ at the pin every originally listed side has a positive label for truncation $`d`$. The property passes to the limit since this condition on the integer attribute is both open and closed.

At a typical $`a\in H`$ the conditional law of $`D`$ given position $`a`$ gives no mass to infinity. Use the weights, record radii and window in §1 of the pin-dependent proof. First fix $`T`$ large enough that the window has weighted probability greater than $`0.995`$ for all sufficiently small record radii. Then choose $`d`$ so that $`C_T\Pr(D>d\mid\text{position}=a)<0.001`$. The one-site bound (1) there gives weighted loss less than $`0.002`$ on the window by imposing $`D\le d`$ at the pin. A side with coincident endpoint positions in this window must be originally listed by absolute continuity for the unlisted sides. We can therefore use its positive label from the now fixed truncation.

Apply the rank separation in [§3](https://github.com/1337isnot1337/solved-conjectures/blob/2825c03720826b6eca7d72bc519489dd6e6fd4c9/research/erdos-site-centered-pinned-distances/LOCAL-AXES.md#3-a-gap-that-survives-localization) for this $`d`$. Dropping the extra restriction on $`D`$ when bounding bad events is valid, so the localized cost of gaps at most $`1/J`$ can again be made less than $`0.01`$ by fixing $`J`$ sufficiently large. We have the required weighted probability greater than $`0.98`$ for a coincident side with rank gap greater than $`1/J`$. The representative selection, comparison of scales, transfer to finite triples and ordering in §§4–6 now give the same contradiction. In the last count the upper bound uses *all* ordered pairs in each disk, so no conditioning on short lists is required. This proves the extension. Truncating the lists first and appealing to the bounded-list theorem as a black box would leave an error depending on $`d`$ with no comparison to its unknown residual threshold.

## Intermediate axes

At each pin list every axis through it with $`u_L\ge\varepsilon n`$ or $`r_L\ge\varepsilon\sqrt n`$. The former give at most $`1/\varepsilon`$ per pin, since $`\sum_{L\ni x}u_L\le n-1`$ by the circle cap. For the latter the [Szemerédi–Trotter rich-line bound](https://trotter.math.gatech.edu/papers/38.pdf) gives $`O_\varepsilon(\sqrt n)`$ such lines for sufficiently large $`n`$. Applying the incidence theorem once to that family and $`P`$ bounds the total number of their incidences by $`O_\varepsilon(n)`$. Thus (2) holds with a tail depending only on $`\varepsilon`$.

Take the mean gap $`c`$ and residual threshold $`\delta_0`$ of the extension for $`K`$ and $`\max(B,1)`$. On axes with $`u_L\le B`$ nominate every pair, adding arbitrary missing nominations if necessary. On other axes preserve the given nominations. We may also nominate the single pair on each axis with $`u_L=1`$. The low mean forces residual greater than $`\delta_0 n^2`$ on the remaining unlisted axes, all satisfying $`r_L>K`$ and $`u_L>B`$ whenever their residual is positive.

For $`2^j\le r_L<2^{j+1}`$, $`j\ge1`$, with $`r_L<\varepsilon\sqrt n`$, the rich-line bound gives $`O(n^2/2^{3j})`$ axes. Those failing the last inequality in the definition of intermediate contribute at most

```math
 \sum_L r_L u_L \ll \kappa n^2/(1+j)^2
```

in this band. If $`r_L=1`$, no axis with a pair can fail that inequality for $`\kappa<1`$. Choose $`\kappa`$ sufficiently small to make the total discarded cost at most $`\delta_0 n^2/2`$. This proves (1) with $`\delta=\delta_0/2`$. Every surviving completion on such an axis is counted with its original $`a_e`$, since the initial lists here exempt entire axes.

The proof leaves open whether these intermediate axes can support the forced contribution in a near-extremal set. This is a necessary condition for a counterexample to the [site-centered question](https://github.com/1337isnot1337/solved-conjectures/issues/969).
