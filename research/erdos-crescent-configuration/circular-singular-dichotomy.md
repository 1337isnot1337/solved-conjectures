# Circle rank caps forbid mixed laws and smooth difference components of singular laws

**Erdős #217, issue #1188. Partial obstruction.** An atomless weak limit of normalized planar general-position crescents supported on a circle must be either entirely absolutely continuous or entirely singular in angular coordinates. In the singular case its signed difference law must also be singular. In fact the overlap cap must be positive at almost every shift sampled from its own difference law, and approach one at nonperiod shifts. No square-integrability assumption is needed for these tests.

## The prefix test for arbitrary angular measures

Let $`\mu`$ be the limiting atomless angular law, with circumference normalized to one. Write $`T_t\mu`$ for its rotation through $`t\in\mathbb T`$, $`C(t)`$ for the mass of the greatest common submeasure of $`\mu`$ and $`T_t\mu`$, and $`\lambda=\mu*\widetilde\mu`$ for the signed difference law. The [circular directed matching reduction](circular-period-rigidity.md#circular-rank-cap) uses atomlessness alone. Common submeasures are compact under weak convergence and marginal domination passes to the limit, so $`C`$ is upper semicontinuous without the density assumption. It is even. The reduction and original-rank prefix count show
```math
               \lambda(E)\le \big(\sup_{t\in E}C(t)\big)^2
```
for every nonempty symmetric compact set $`E`$: apply the count to open neighborhoods, then shrink them using compactness and upper semicontinuity. For every $`a\in[0,1]`$ it follows that
```math
               \lambda\{t:C(t)\le a\}\le a^2.                 \tag{1}
```
Indeed the sublevel set is Borel and symmetric; exhaust its measure by compact subsets and symmetrize each subset by union with its negative. For $`a=0`$, this shows that $`\lambda`$-almost every shift has positive overlap.

## Lebesgue decomposition gives the dichotomy

Decompose $`\mu=\mu_{\rm ac}+\mu_{\rm s}`$ with respect to angular Lebesgue measure, and let $`\alpha=\|\mu_{\rm ac}\|`$. For Lebesgue-almost every $`t`$, the two singular parts $`\mu_{\rm s}`$ and $`T_t\mu_{\rm s}`$ are mutually singular. To see this, fix a Lebesgue-null carrier $`N`$ of $`\mu_{\rm s}`$ and integrate $`(T_t\mu_{\rm s})(N)`$ over $`t`$; Tonelli gives zero. Absolutely continuous parts cannot provide a common submeasure with singular parts. Consequently $`C(t)\le\alpha`$ for Lebesgue-almost every $`t`$.

The difference law has an absolutely continuous positive submeasure
```math
 \mu_{\rm ac}*\widetilde\mu_{\rm ac}
 +\mu_{\rm ac}*\widetilde\mu_{\rm s}
 +\mu_{\rm s}*\widetilde\mu_{\rm ac}
```
of mass $`2\alpha-\alpha^2`$, since convolution with an absolutely continuous measure preserves absolute continuity. It is supported up to null mass in the sublevel set $`C\le\alpha`$. In combination with (1) this gives $`2\alpha-\alpha^2\le\alpha^2`$, hence $`\alpha=0`$ or $`\alpha=1`$. If $`\alpha=0`$, the set $`C>0`$ is Lebesgue-null but carries all of $`\lambda`$, so $`\lambda`$ is singular as well. The full-circle law is not excluded.

As one explicit singular law that this rules out, form two independent base-four expansions $`U=\sum_{k\ge1}u_k4^{-k}`$ and $`V=\sum_{k\ge1}v_k4^{-k}`$, where each $`u_k`$ is uniform on $`\{0,1\}`$ and each $`v_k`$ uniform on $`\{0,2\}`$. Each law is singular: its first $`n`$ digits give at most $`2^n`$ intervals of length $`4^{-n}`$. The law of $`U+V`$ is uniform because the sums of the digits are independent uniform base-four digits, with no carries. The half-and-half mixture of the laws of $`U`$ and $`-V`$ on the circle is singular and atomless, but two of its four difference terms, with total weight one half, are uniform. Hence it cannot be the limit.

## Singular survivors must have overlaps arbitrarily close to one off the period group

The exact period group $`H=\{t:C(t)=1\}`$ is closed, and is finite unless $`\mu`$ is the uniform circle law (translation invariance under a dense subgroup extends by weak continuity, then averaging gives the uniform law). For atomless $`\mu`$ the difference law has no atoms, because conditional on one variable the probability of any specified difference is zero. Thus $`\lambda(H)=0`$ when $`H`$ is finite. By (1), for every $`0<\varepsilon<1`$,
```math
 \lambda\{t\notin H:C(t)>1-\varepsilon\}
 \ge 2\varepsilon-\varepsilon^2.
```
Therefore a uniform gap in overlap off the exact periods suffices to rule out a candidate, even if its difference law is singular.

For instance take $`B\ge4`$ integral and $`X=\sum_{k\ge1}D_k B^{-k}`$ with independent digits $`D_k\in\{0,1\}`$ and each digit probability in $`[\epsilon,1-\epsilon]`$. The support is contained in an interval of width at most $`1/3`$; a shift represented in $`[-1/2,1/2]`$ therefore has at most one lift that can occur as a real difference. Signed expansions with digits in $`\{-1,0,1\}`$ are unique, since after the first differing digit the maximum possible tail is strictly smaller than its place value. For a nonzero shift admitting such an expansion, a nonzero digit forces one prescribed source digit and one prescribed target digit in every overlap pair. The overlap is at most $`1-\epsilon`$. Other shifts have zero overlap. This calculation also applies to the uniform lift of this law through any covering map $`x\mapsto mx\bmod 1`$, because overlap for an invariant lift equals overlap of its quotient law. In particular sparse equispaced repetitions do not repair a uniform nonperiod gap.

The necessary conditions do not rule out all singular laws. The unresolved case is a singular law whose difference law is concentrated on positive-overlap shifts and has enough mass arbitrarily close to full overlap. Nor does this argument establish square-integrability in the absolutely continuous case or force a general planar limit onto a circle.
