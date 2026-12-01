# Prime-degree polynomial collision families

[Erdős #324 research](README.md) · [Issue #1202](https://github.com/1337isnot1337/solved-conjectures/issues/1202)

Let $`p\geq5`$ be prime, and choose a positive integer $`\lambda`$ for which $`-\lambda`$ generates $`\mathbb F_p^\times`$. For $`f(X)=X^p+\lambda X`$, there is no nonconstant collision identity with four eventually distinct, nonnegative inputs in $`\mathbb Q[t]`$ of degree at most $`p-2`$. Thus $`X^5+2X`$ has no such family of degree at most three, and $`X^7+2X`$ has none of degree at most five. The proof does not require an integral specialization. It leaves individual integer collisions and parametrizations of higher degree open.

## Injectivity in local fields of small degree

Use a finite extension $`K/\mathbb Q_p`$ of degree at most $`p-2`$. Its ramification index $`e`$ and residue degree $`j`$ are both less than $`p-1`$. Normalize the valuation by $`v(p)=1`$. The reduction of $`f`$ is additive on the residue field. A nonzero element of its kernel would have $`(p-1)`$-st power $`-\overline\lambda`$, which is possible only when $`(-\overline\lambda)^{(p^j-1)/(p-1)}=1`$. Since $`-\overline\lambda`$ has order $`p-1`$, this would require $`p-1\mid j`$. Thus $`f`$ preserves distinctness of integral inputs with different residues. For distinct integral inputs of equal residue, the divided difference of $`X^p`$ reduces to $`p`$ times a power of the common residue, which is zero. The divided difference of $`f`$ is then a unit, so the values of $`f`$ differ in this case too.

For $`x,y\in K`$ with $`m=\min(v(x),v(y))\lt0`$ and $`x\ne y`$, it suffices to show that the divided difference of $`X^p`$ has negative valuation. If $`v(x)\ne v(y)`$, it has valuation $`(p-1)m`$. If $`v(x)=v(y)=m`$ and $`z=x/y`$ has residue different from 1, the divided difference again has valuation $`(p-1)m`$, since the reduction of $`(z^p-1)/(z-1)`$ is nonzero. If $`z`$ reduces to 1, then $`v(z-1)\geq1/e\gt1/(p-1)`$. In the binomial expansion of $`(z^p-1)/(z-1)`$, the constant $`p`$ has uniquely smallest valuation. Thus the divided difference at $`x,y`$ has valuation $`1+(p-1)m\lt0`$, since $`m\leq-1/e`$. In each case addition of the unit $`\lambda`$ cannot cancel this term. This proves injectivity on $`K`$.

The derivative $`pX^{p-1}+\lambda`$ is also nonzero throughout $`K`$. A root would have valuation $`-1/(p-1)`$, which is not in the value group. By embedding any number field of degree at most $`p-2`$ in a completion at $`p`$, both conclusions hold in each such number field.

## Zeros of the cross-pair gaps

On the positive tail write the inputs as $`a\lt b\lt c\lt d`$. Strict increase leaves only $`f(a)+f(d)=f(b)+f(c)`$, and strict convexity gives $`b-a\gt d-c`$ on this tail. Consider any complex zero $`\theta`$ of $`b-a`$. Its field over $`\mathbb Q`$ has degree at most $`p-2`$. The identity at $`\theta`$ implies $`f(d(\theta))=f(c(\theta))`$, so injectivity in that field gives $`d(\theta)=c(\theta)`$. The converse also holds. At a shared zero, the multiplicities of $`b-a`$ and $`d-c`$ are equal, because the divided differences of $`f`$ at the two equal-input pairs specialize to the nonvanishing derivatives. Hence $`b-a`$ and $`d-c`$ are proportional. Applying the same argument to $`c-a`$ and $`d-b`$ proves that these gaps are proportional too.

Put $`U=d-c`$, and let $`b-a=\rho U`$, $`c-a=\sigma(d-b)`$ for rational constants $`\rho,\sigma\gt1`$. Then $`(\sigma-1)(c-b)=(\rho-\sigma)U`$. Consequently all four inputs have the form $`x,x+\alpha U,x+\beta U,x+\gamma U`$, with $`0\lt\alpha\lt\beta\lt\gamma`$ rational and $`\alpha\gt\gamma-\beta`$.

## A homogeneous binary form with two distinct linear factors

Define
```math
A(Z)=Z^p+(Z+\gamma)^p-(Z+\alpha)^p-(Z+\beta)^p .
```
It has degree $`p-1`$, because its leading coefficient is $`p(\gamma-\beta-\alpha)\ne0`$. The collision identity says that $`U^{p-1}A(x/U)=-\lambda(\gamma-\beta-\alpha)`$, a nonzero constant. This binary form splits over $`\mathbb C`$. If $`A`$ has at least two distinct roots, its factorization provides two independent linear forms in $`x,U`$ whose product with the other factors is a nonzero constant. Each factor is a polynomial, and therefore each is constant. This forces all four inputs to be constant.

To exclude a single repeated root, write $`g=\alpha`$, $`h=\gamma-\beta`$, and let $`\mu_I,\mu_J`$ be the midpoints of $`I=[0,\alpha]`$ and $`J=[\beta,\gamma]`$. We have
```math
A(Z)=p\left(\int_J(Z+t)^{p-1}\,dt-\int_I(Z+t)^{p-1}\,dt\right).
```
If $`A(Z)=p(h-g)(Z+\mu)^{p-1}`$, matching the coefficient of $`Z^{p-2}`$ gives $`\mu=(h\mu_J-g\mu_I)/(h-g)`$. Matching after replacing $`Z`$ by $`Z-\mu`$ requires the difference of third central moments about $`\mu`$ to vanish. But for $`\Delta=\mu_J-\mu_I`$ this difference equals
```math
\int_J(t-\mu)^3\,dt-\int_I(t-\mu)^3\,dt
=gh(g+h)\Delta\left(\frac{\Delta^2}{(g-h)^2}-\frac14\right)\gt0.
```
Indeed $`\mu_J-\mu=g\Delta/(g-h)`$ and $`\mu_I-\mu=h\Delta/(g-h)`$, and an interval of length $`\ell`$ and mean displacement $`b`$ contributes $`\ell b^3+\ell^3b/4`$. The strict inequality uses $`\Delta\gt(g+h)/2\gt(g-h)/2`$. The third moment appears since $`p\geq5`$, so this proves the required factorization property and finishes the obstruction.

## A single rational pole on an algebraic curve

The argument also applies to rational functions on any smooth, projective, geometrically integral curve over $`\mathbb Q`$ when all their poles are at a single rational point $`P`$, each pole order is at most $`p-2`$, and the functions take distinct nonnegative values somewhere on the real curve away from $`P`$. Relabel at that point. A nonzero cross-pair gap that is not constant has pole order at most $`p-2`$, so each of its affine zeros has residue-field degree at most $`p-2`$. The local injectivity and derivative tests identify both pairs of zero divisors away from $`P`$. The ratios then have divisors supported at $`P`$, so each ratio is constant by degree zero, including when both gaps are already constant. In the factorization of the binary form, each linear factor has no zeros away from $`P`$ because the product is a nonzero constant and every factor is regular there. Each factor's divisor is likewise supported at $`P`$, so every factor is constant. This rules out a nonconstant collision map in the stated setting.
