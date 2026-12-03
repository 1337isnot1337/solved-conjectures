# Pooled opposite-branch variance forces two subclusters

**Partial result** for [Erdős–Davies #657](https://www.erdosproblems.com/657), tracked in [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). Under the same hypotheses as the [opposite-branch overlap note](pooled-branch-overlap.md), one can control the shape of each cluster even when arbitrary sharing of labels between the branches is allowed.

**Proposition.** Suppose $`N\ge16`$, the $`N`$ sites of a regular polygon on the unit circle each have $`m\ge3`$ distinct points within distance $`\rho\le1/(10N^2)`$ of their site, and the resulting set has no isosceles triple. Put $`n=Nm`$ and $`\sigma=\Delta-(n-1)`$, where $`\Delta`$ is the number of distinct distances. The points at every site are contained in the union of two disks of radius
```math
 C\rho\sqrt{\sigma/n+\rho}
```
for an absolute constant $`C`$. The centers of these two disks need not be site points. In particular three pins at a common site with all mutual separations at least $`h`$ imply $`\sigma/n\ge c h^2/\rho^2-\rho`$.

## 1. Select one useful paired bin at each site

Fix $`i`$ and take the pooled receiver set $`Q=A_{i+k}\cup A_{i-k}`$, with $`k/N\in[1/8,1/4]`$. Write $`E_k`$ for the excess of the size of the pooled palette over $`2m`$. The disjoint unsigned bins give $`\sum_k E_k\le\sigma`$, as proved in the [overlap note](pooled-branch-overlap.md). There are at least $`N/16`$ offsets in this angular window, so select one with $`\epsilon=E_k/(2m)\le8\sigma/n`$.

Let $`D`$ be the range of the exact squared distances in this bin. Reverse triangle inequality against the reference site chord gives $`D\le C_0\rho`$. For $`p`$ at the fixed site, denote by $`\mu(p)`$ and $`W(p)`$ the mean and variance of its squared distances to $`Q`$. Two rows, each consisting of $`2m`$ different labels, differ by at most $`E_k`$ labels on each side. Thus $`\mathop{\mathrm{osc}}\mu\le\epsilon D`$. To bound the variance, subtract the common palette minimum from all squared distances; the means then lie in $`[0,D]`$ and the second moments range over an interval of length at most $`\epsilon D^2`$. Subtracting the squared means shows $`\mathop{\mathrm{osc}} W\le3\epsilon D^2`$.

## 2. The pooled variance isolates the difference of branch means

For the individual branches use the means $`\mu_\pm(p)`$, variances $`V_\pm(p)`$, and centroids $`b_\pm`$. These are means and variances of *squared* distances. The two samples have equal size, so
```math
 W(p)=\tfrac12(V_+(p)+V_-(p))+\tfrac14(\mu_+(p)-\mu_-(p))^2.
```
For any branch with centroid $`b_\pm`$ and receivers $`q`$, the centered squared-distance entry changes, between pins $`p,p'`$, by exactly $`-2(p-p')\cdot(q-b_\pm)`$. Its magnitude is at most $`8\rho^2`$. The centered entries themselves have absolute value at most $`D`$. Hence $`\mathop{\mathrm{osc}}V_\pm\le16D\rho^2`$, and
```math
 \mathop{\mathrm{osc}}_p (\mu_+(p)-\mu_-(p))^2
 \le 12\epsilon D^2+64 D\rho^2.
```
The difference of branch means is an exact affine function $`\ell(p)`$ with linear part $`-2(b_+-b_-)\cdot p`$. For $`z=\sqrt{\min_p\ell(p)^2}`$, every pin has $`\big||\ell(p)|-z\big|\le C_1\rho\sqrt{\epsilon+\rho}`$, since $`(\sqrt x-\sqrt y)^2\le |x-y|`$ for nonnegative $`x,y`$. The branch centroids lie within $`\rho`$ of the two rotated reference vertices, whose difference is tangent at $`w_i`$ and has length $`2\sin(2\pi k/N)\ge\sqrt2`$. Thus all pins lie in the union of two strips given by $`\ell(p)`$ near $`z`$ or $`-z`$.

## 3. A transverse strip from the pooled mean

Let $`a`$ be the centroid of the pins, and $`b=(b_++b_-)/2`$. Since $`\mu(p)=|p-b|^2+\text{constant}`$, expanding about $`a`$ and subtracting the pin average gives
```math
 |2(a-b)\cdot(p-a)|\le\epsilon D+4\rho^2 .
```
The vector $`a-b`$ differs by at most $`2\rho`$ from $`(1-\cos(2\pi k/N))w_i`$, of length at least $`1-1/\sqrt2`$. It is uniformly transverse to $`b_+-b_-`$. Intersecting the strip from this last estimate with each of the two affine strips in Section 2 gives a parallelogram of diameter at most $`C_2\rho\sqrt{\epsilon+\rho}`$ when $`\epsilon+\rho\le1`$. For larger $`\epsilon+\rho`$, the original site ball suffices. Substitution of the chosen offset bound proves the proposition. The three-pin consequence follows because two of the three must lie in the same disk.

## Limits of the argument

Neither group's mass is controlled by this estimate; one disk may be empty or contain only rare diameter-setting points. The two centers can also merge. The proof requires the separated unsigned bins supplied by the very tight site hypothesis. It does not show that general near-floor configurations have such a site decomposition, or that repeatedly shrinking the two subclusters preserves the palette ledger. Accordingly this does not resolve the conjecture.
