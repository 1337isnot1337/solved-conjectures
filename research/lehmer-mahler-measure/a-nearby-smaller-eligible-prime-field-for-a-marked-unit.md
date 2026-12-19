# A nearby smaller eligible prime field for a marked unit

Let $`\alpha`$ be a nontorsion algebraic integer unit of degree $`d`$, let $`K=\mathbb Q(\alpha)`$, and suppose $`H=\ln M(\alpha)\le1`$. Put $`B=\max(2,\ln(|\mathop{\mathrm{disc}}K|d^d))`$ and $`Q=\ln p`$ for a rational prime $`p`$. The field $`K`$ can have any splitting behavior at $`p`$. Fix $`A\ge1`$. There are effective absolute constants $`c,C>0`$ such that, if $`Q\ge CB`$ is sufficiently large in terms of $`A`$ and

```math
 C\{\exp(-cQ/B)+\exp(-c\sqrt{Q/d})\}\le\delta\le1/2,
```

at least $`c\delta p\exp(-CB)/(dQ)`$ distinct rational primes $`\lambda`$ in $`[(1-\delta)p,(1-\delta/2)p]`$ have a degree-one reduction $`u`$ of $`\alpha`$ with $`\varphi(\mathop{\mathrm{ord}}u)>AQ`$. Constants denoted by $`C`$ may be enlarged separately. In particular one can take $`\delta\to0`$ whenever $`B=o(Q)`$. Mahler’s discriminant inequality gives $`B\ll1+d\ln(2d)+dH`$, so $`d\ln(2d)=o(Q)`$ suffices. The primes $`\lambda`$ range over the entire indicated interval.

## Counting degree-one primes in the interval

Apply Thorner and Zaman’s Theorem 1.1 to the trivial normal extension $`K/K`$. Their requirement $`K\ne\mathbb Q`$ holds because both rational integer units are torsion. The theorem counts prime ideals of $`K`$ of norm at most $`y`$ with main term $`M(y)=\mathop{\mathrm{Li}}(y)-\theta\mathop{\mathrm{Li}}(y^\beta)`$ and relative error

```math
 O\!\left(\exp(-c\ln y/B)+\exp(-c\sqrt{\ln y/d})\right)
 \quad\text{for }y\ge\exp(CB).
```

Here $`\theta=0`$ in the absence of a relevant zero. Otherwise $`\theta=\pm1`$ and $`1/2\lt\beta\lt1`$. Their effective Stark bound (1-4) gives $`1-\beta\gg\exp(-CB)`$. Hence $`M(p)\gg p\exp(-CB)/Q`$, including when $`\theta=1`$. In this case, integrating from $`\beta Q`$ to $`Q`$ gives $`M(p)\le2p(1-p^{\beta-1})/Q`$. For $`p/2\le y\le p`$, concavity of $`1-\exp(-s)`$ gives $`1-y^{\beta-1}\ge(\ln y/Q)(1-p^{\beta-1})`$. It follows that $`M'(y)\gg M(p)/p`$ throughout that interval. For $`\theta=0`$ or $`-1`$ the same derivative bound follows from $`M(p)\ll p/Q`$. Subtracting the counts at the two endpoints and using the lower bound on $`\delta`$ gives at least $`c\delta M(p)`$ prime ideals in the interval. The relative error here allows for the loss in the main term from a real exceptional zero. [Thorner–Zaman, Theorem 1.1 and (1-4)](https://msp.org/ant/2019/13-5/ant-v13-n5-p02-s.pdf).

At most $`d\sqrt p`$ prime ideals of norm at most $`p`$ have residue degree at least two. For a degree-one residue of order $`t`$ with $`\varphi(t)\le AQ`$, the inequality $`\varphi(t)\ge\sqrt{t/2}`$ gives $`t\le 2A^2Q^2`$. Its rational characteristic divides the nonzero integer $`N_{K/\mathbb Q}(\alpha^t-1)`$, whose logarithmic absolute value is at most $`tH+d\ln2`$. Putting $`T=\lceil2A^2Q^2\rceil`$, all these rational primes together number $`O((HT^2+dT)/\ln2)`$. At most $`d`$ prime ideals occur above each one. Since $`Q\ge CB`$, $`d\ll Q`$ and $`\delta\gg\exp(-c\sqrt Q)`$, the removed prime ideals number $`o(\delta p\exp(-CB)/Q)`$ after enlarging the constant in $`Q\ge CB`$ relative to the fixed constant in the lower bound for the main term. Dividing by $`d`$ proves the claimed count of distinct rational primes.

## What descends at the original binary width

Write $`E_t(z)`$ for the negative logarithm of the collision probability of a word of $`t`$ independent fair binary powers of $`z`$. Suppose $`\alpha`$ reduces to $`x\in\mathbb F_p`$ and $`E_m(x)+\Delta\ge E_m(\alpha)`$ for $`m=\lceil\log_2p\rceil`$. In the every-prime inverse theorem for $`\mathop{\mathrm{ord}}_p(x)>\sqrt p`$ and sufficiently small $`h=E_m(x)/m`$, choose any marked nontorsion irreducible factor of the full polynomial $`D`$. One may take $`\Delta=C\min(m,\deg D)\exp(-c\exp(c'/h))`$ by first comparing the native $`D`$ partition with the modular partition and then passing to the factor. If $`d\ln m+(m-1)H\lt Q`$, one can take $`\Delta=0`$. Every signed-word difference that is nonzero at $`\alpha`$ then has nonzero integer norm of absolute value less than $`p`$. [Every-prime selected-polynomial comparison](how-much-an-added-block-reduces-collision-at-a-slow-prime-multiplier.md#paying-for-the-degree-of-the-selected-polynomial). [Exact partition above the norm budget](how-much-of-a-binary-word-survives-all-bounded-period-reductions.md#passing-from-quotient-size-to-original-binary-words).

Let $`c_{\lt p}`$ be the infimum of $`E_{m(\lambda)}(u)/\ln\lambda`$ over smaller eligible prime fields, where $`m(\lambda)=\lceil\log_2\lambda\rceil`$ and eligibility means $`\varphi(\mathop{\mathrm{ord}}u)>A\ln\lambda`$. The selected prime has $`m(\lambda)\le m`$. Reducing a native prefix into its field and appending independent bits to the native word give

```math
 E_m(x)+\Delta\ge E_m(\alpha)\ge E_{m(\lambda)}(u)
               \ge c_{\lt p}\,[Q+\ln(1-\delta)].
```

The same comparison applies to log support under exact native faithfulness at $`p`$. If $`(1-\delta)p>2^{m-1}`$, both original widths equal $`m`$. Under faithfulness, a counterexample at $`p`$ to any width-only lower threshold would then give a smaller eligible counterexample at the same width. Near the lower dyadic boundary the selected prime can have width $`m-1`$. Evaluating both fields at the externally specified width $`m`$ gives an exact comparison under faithfulness. Using it inductively requires a lower bound at that width for the smaller fields. With their natural widths the displayed inequality is the available bound. A varying normalized threshold and the additive comparison loss $`\Delta`$ can exhaust the entire available margin.
