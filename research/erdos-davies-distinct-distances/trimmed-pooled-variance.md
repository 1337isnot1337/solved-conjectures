# Trimming a pooled row gives an outlier-resistant two-disk bound

**Partial result** for [Erdős–Davies #657](https://www.erdosproblems.com/657), [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). This is a refinement of the [pooled variance estimate](pooled-branch-variance.md). The relevant scale is the width of a central interval of one row, not the full palette width.

Let $`A,Q_+,Q_-`$ each have $`m`$ distinct points in $`\rho`$-balls around $`w,R_\theta w,R_{-\theta}w`$, respectively, where $`|w|=1`$, $`R_\theta`$ is rotation, $`\theta\in[\pi/4,\pi/2]`$, and $`\rho`$ is smaller than an absolute constant. Put $`Q=Q_+\cup Q_-`$. Suppose every row of squared distances from a pin in $`A`$ to $`Q`$ is distinct within the row, and the pooled palette has size $`2m+E`$. Set $`\epsilon=E/(2m)`$. If some row $`p_0`$ has at least $`2m(1-\eta)`$ labels in an interval of width $`W>0`$, with $`\epsilon+\eta\le1/8`$, then:
1. Every pin in $`A`$ lies within $`CW`$ of $`p_0`$, including pins not near the bulk initially.
2. The entire pin set lies in two disks of radius $`CW\sqrt{\epsilon+\eta+\rho}`$.

Here and below constants are uniform in the site angle and in all point placements in the three balls. In the tight regular-polygon model this applies to any paired bin with angle in the indicated macroscopic window.

## 1. One narrow interval controls the whole pin diameter

Write $`I`$ for the interval and $`d(p,q)=|p-q|^2`$. The palette has at most $`E+2m\eta`$ labels outside $`I`$, since $`p_0`$'s labels are part of it. For any other pin $`p`$, at most $`E+2m\eta`$ of its receivers have squared distance outside $`I`$. The union of the bad receivers for $`p,p_0`$ has at most $`E+4m\eta\le m/2`$ members. Hence there is a witness $`q_+`$ in the plus branch and $`q_-`$ in the minus branch, for each of which both entries are in $`I`$.

For either witness $`q`$,
```math
 \left|(p-p_0)\cdot(p+p_0-2q)\right|
 = |d(p,q)-d(p_0,q)|\le W.
```
The two vectors $`p+p_0-2q_\pm`$ differ by $`O(\rho)`$ from $`2(w-R_{\pm\theta}w)`$. The absolute determinant of the reference vectors is $`8(1-\cos\theta)\sin\theta`$, bounded below by a positive constant, so solving the two inequalities gives $`|p-p_0|\le C_0 W`$.

## 2. Fixed trimming preserves row comparison at the smaller scale

Keep the same receiver set $`Q^*=\{q:d(p_0,q)\in I\}`$ for every row. Each trimmed branch $`Q_\pm^*=Q_\pm\cap Q^*`$ has at least $`m(1-2\eta)`$ points. Since all pins are $`O(W)`$ from $`p_0`$ and their distances to all receivers are bounded by an absolute constant, the entire squared-distance range $`D^*`$ of this trimmed block is $`O(W)`$. Two original rows differ by at most $`E`$ labels in either direction. Passing to $`Q^*`$ deletes at most $`2m\eta`$ labels from each, so two trimmed rows differ by at most $`E+2m\eta`$ in either direction. As $`|Q^*|\ge2m(1-\eta)`$, normalized means and variances of the trimmed rows have oscillations $`O((\epsilon+\eta)W)`$ and $`O((\epsilon+\eta)W^2)`$, respectively. For the variance, center all data first at the minimum trimmed squared label; differences of the raw second moments, and of the squared means, are then both $`O((\epsilon+\eta)(D^*)^2)`$.

## 3. Apply the two-moment argument on the trimmed block

Let $`b_\pm`$ be the trimmed branch centroids, $`\lambda_\pm=|Q_\pm^*|/|Q^*|`$, $`b=\lambda_+b_++\lambda_-b_-`$, and $`a`$ the centroid of $`A`$. The pooled mean is $`|p-b|^2+\text{constant}`$. Expanding around $`a`$, where $`|p-a|=O(W)`$, shows
```math
 |(a-b)\cdot(p-a)|=O((\epsilon+\eta)W + \min(W,\rho)^2).
```
The last bound uses both $`\mathop{\mathrm{diam}}A\le2\rho`$ and Section 1. In particular the right side is $`O((\epsilon+\eta+\rho)W)`$.

For the trimmed branch means and variances $`\mu_\pm,V_\pm`$, the pooled variance is
```math
 \lambda_+ V_++\lambda_- V_-+\lambda_+\lambda_- (\mu_+-\mu_-)^2 .
```
A squared-distance entry centered at its branch mean changes by $`-2(p-p')\cdot(q-b_\pm)`$ between two pins. This is $`O(W\rho)`$, and all centered entries in the trimmed block are $`O(W)`$; hence $`\mathop{\mathrm{osc}} V_\pm=O(W^2\rho)`$. Since both weights are bounded away from zero, $`\mathop{\mathrm{osc}}(\mu_+-\mu_-)^2=O(W^2(\epsilon+\eta+\rho))`$. As in the untrimmed argument the pins then lie in two strips of width $`O(W\sqrt{\epsilon+\eta+\rho})`$, with normal $`b_+-b_-`$.

These strips are uniformly transverse to the first strip, whose normal is $`a-b`$: the reference $`b_+-b_-`$ is tangent to the unit circle at $`w`$, and the reference $`a-b`$ has radial component $`1-\cos\theta`$, regardless of the unequal trimming weights. Errors in these vectors are $`O(\rho)`$. The two intersections are contained in disks of the claimed radius.

## Remaining gap

If almost all labels in one pooled row already lie in a single interval, a few extremely displaced receivers cannot dominate the scale of this argument. The estimate does not output such an interval from near-minimal cardinality alone. In particular a row may have two narrow, widely separated bands, one per branch; one must then compare how the two bands permute and split as the pin moves. The result is conditional and does not settle #657.
