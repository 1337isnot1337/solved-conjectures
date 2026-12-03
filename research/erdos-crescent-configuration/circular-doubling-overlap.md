# Singular circle limits must share short-arc mass with their doubled differences

**Erdős #217, issue #1188. Partial obstruction.** For every atomless circle limit, the angular difference law $`\lambda`$ and its pushforward by angle doubling have a common submeasure of mass at least $`1/2`$. For a singular candidate much more is forced near the exact period group: after quotienting that group, almost all small-angle difference mass must survive doubling, with an absolute loss $`o(s)`$ in an arc of radius $`s`$. This is stronger than requiring the two laws to be singular or nonsingular together.

## Signed formulation of the one-apex constraint

Let $`\mu`$ be the atomless angular law on $`\mathbb T=\mathbb R/\mathbb Z`$, let $`\lambda=\mu*\widetilde\mu`$, and let $`D_2(t)=2t\bmod1`$. Turn the limiting unordered-edge measure of [the one-apex budget](circular-one-apex-budget.md) into a probability $`\Pi(dt,dr)`$ by giving equal weight to both signs of the folded angle and normalizing by its total mass $`1/2`$. Its angle marginal is $`\lambda`$, and its rank marginal has density $`2r\,dr`$ on $`[0,1]`$, since there are $`j`$ edges of rank $`j`$ and each gets the same weight. Set $`w(r)=(2r-1)_+/r`$, with $`w(0)=0`$. If $`\lambda_w`$ denotes the angular marginal of $`w(r)\Pi(dt,dr)`$, then
```math
                            (D_2)_*\lambda_w\le\lambda.       \tag{1}
```
Indeed the base fold in the one-apex budget is exactly the fold of angle doubling, and both signed measures are symmetric; fold domination is therefore equivalent to domination on the signed circle. Also $`\lambda_w\le\lambda`$ and $`\|\lambda_w\|=\int_0^1 2r w(r)\,dr=1/2`$. Thus (1) gives a common submeasure of $`\lambda`$ and $`(D_2)_*\lambda`$ of mass $`1/2`$. In particular mutual singularity of those two laws is impossible.

The same joint measure satisfies $`r\le C(t)`$ almost surely by the [directed matching cap](circular-period-rigidity.md), with $`C(t)`$ the overlap of $`\mu`$ and $`T_t\mu`$; its upper semicontinuity suffices even without densities. Explicitly remove the colors losing more than $`\eta_n n`$ edges in the one-in/one-out reduction, which removes only $`o(n^2)`$ edges. For every sequence of surviving edges with limiting angle and rank, the limiting color transport matches the two rotated submarginals and has mass $`r`$, so $`r\le C(t)`$. The rank and angle joint law is unaffected by these deletions at leading order.

## Pass to the quotient of the period group

If $`\mu`$ is not the uniform circle law, its exact period group is finite. Project angles by $`t\mapsto mt\bmod1`$ where $`m`$ is its order, retaining the rank coordinate of $`\Pi`$. This preserves (1) because the projection commutes with doubling; it also preserves $`r\le C(t)`$ in the new angle because the overlap of an invariant lift equals the quotient overlap. The projected difference law is that of the quotient angular law $`\nu`$, and the quotient has no nonzero exact periods. Below $`\lambda,\Pi,C`$ denote the quotient laws and cap.

For $`0<s<1/2`$, use $`I_s=\{t:\mathop{\mathrm{dist}}(t,0)<s\}`$, $`Q(s)=\lambda(I_s)`$, and $`c(s)=\max_{t\notin I_s}C(t)`$. All ranks $`r>c(s)`$ are supported on $`I_s`$, by the cap. For small $`s`$, $`c(s)>1/2`$ by the prefix bound and atomlessness. Therefore the angular submeasure $`\lambda_{>c,w}`$ obtained from $`w(r)\mathbf 1_{r>c(s)}\Pi`$ is dominated by $`\lambda|_{I_s}`$, and by (1) its double is dominated by $`\lambda`$. Its mass is exactly
```math
               \int_{c(s)}^1 2r w(r)\,dr=2c(s)(1-c(s)).
```
Writing $`\|\sigma_+\|`$ for the total positive variation of a finite signed measure $`\sigma`$, we have proved the local estimate
```math
 \big\|[(D_2)_*(\lambda|_{I_s})-\lambda]_+\big\|
                  \le Q(s)-2c(s)(1-c(s)).                 \tag{2}
```
This estimate weights high ranks by their minimum pin counts rather than treating all colors as equally likely to generate pins.

## A singular survivor has only sublinear local doubling loss

Write $`M(s)`$ and $`m_*(s)`$ for the maximum and minimum mass of an arc of length $`s`$ under $`\nu`$, respectively. For a singular candidate, [the concentration recurrence](circular-bounded-or-full-support.md) shows that a maximizing $`t_s\in[s,1/2]`$ is less than $`2s`$ for small $`s`$, and
```math
 M(s)-m_*(2s)\le 1-c(s)\le 2M(s),\qquad Q(s)\le2M(s).
```
The lower bound is one cut of the overlap at $`t_s`$, using the oscillation of length-$`t_s`$ interval masses. Hence the right side of (2) is at most
```math
        2m_*(2s)+2(1-c(s))^2
        \ \le\ 2m_*(2s)+8M(s)^2.
```
For a singular law, $`m_*(2s)=o(s)`$ by testing a Lebesgue differentiation point of zero density, and $`M(s)=O(s^{3/4})`$ by the full-dimension bound. Thus
```math
                 \big\|[(D_2)_*(\lambda|_{I_s})-\lambda]_+\big\|=o(s).
```
In the same singular branch $`Q(s)/s\to\infty`$, so the fraction of small-angle mass lost is even smaller than an $`o(1)`$ statement alone. For $`s<1/4`$ doubling is one-to-one on $`I_s`$; this says that the enlarged restriction shares all but $`o(s)`$ of its mass with the original law in $`I_{2s}`$, not merely that those supports approach each other.

There is no deduction here that a singular law satisfying the condition must be absolutely continuous. The comparison is local and one-sided, and $`\lambda(I_{2s})/\lambda(I_s)`$ approaches two, not one, on the singular branch. Nor does the obstruction rule out the uniform circle law or resolve the full planar conjecture.
