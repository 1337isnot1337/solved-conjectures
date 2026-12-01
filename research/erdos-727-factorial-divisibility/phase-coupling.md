# A limitation of joint smoothness and carry-phase tests

**Scope.** A construction in the Poisson–Dirichlet model for [Erdős problem 727](README.md). The construction tests which probability laws follow from the available types of statistics. It gives no lower bound on the density of consecutive governors among integers.

The [small-product phase estimate](joint-phases.md) controls marked prime factors whose total normalized logarithm is less than one. Even if we also knew the joint distribution of the largest prime factors, those data would leave room for different joint governor probabilities in the model. This is an ambiguity in the value of the probability. The construction below leaves open whether the same information can prove positivity.

## Statement

Let $`\nu`$ be the law of a ranked Poisson–Dirichlet partition of parameter one, with a sequence of independent uniform $`[0,1]`$ phase marks attached to each part. All phases are independent of the partition. For a part $`u`$ use its marks at levels $`2,\ldots,\lfloor 1/u\rfloor`$. Call the partition successful if every part has a mark at least $`1/2`$ at one of its used levels. This is the one-site governor model of [Ford and Konyagin, Theorem 1 and Section 5](https://doi.org/10.1090/tran/8183).

For every $`k\geq2`$ there are two couplings of $`k`$ copies of $`\nu`$ with the following common data.

- Every proper subfamily has product law.
- The vector of largest parts has product law.
- Joint marked factorial integrals equal those under the product law whenever the test is supported on a total selected mass less than one. Such an integral averages the sum of a bounded measurable test over ordered selections of distinct parts at each site, and reads any finite set of their marks. The selected masses are bounded away from zero.
- If the tests select parts only at sites outside a designated nonempty set of sites, the factorial integrals in the preceding item still agree after multiplication by any bounded function of the largest parts at the designated sites.

The probability of success at all $`k`$ sites is different for the two couplings. The last item includes tests for smoothness at one site together with phase tests at other sites.

## A signed perturbation of the ranked partition law

Write $`x,y,z`$ for the three largest parts in strictly decreasing order, $`S=x+y+z`$, and $`\mathcal T`$ for the ranked remaining partition divided by $`1-S`$. Work in a small product of intervals in the coordinates $`S,y,z`$, around

```math
S_0=\frac{19}{20},\qquad y_0=\frac13,\qquad z_0=\frac14,
\qquad x_0=S_0-y_0-z_0=\frac{11}{30}.
```

Throughout this product we require $`x>y>z>1-S`$, every pair of the three parts to sum to more than $`1/2`$, and $`1/3<x<1/2`$. Choose the intervals around $`y_0,z_0`$ small enough that they contain no other reciprocal of a positive integer.

The joint law on this product is

```math
\frac{dS\,dy\,dz}{xyz}\,\nu_{\rm part}(d\mathcal T),
```

where $`\nu_{\rm part}`$ is the unmarked Poisson–Dirichlet law. In a size-biased order the successive fractions of the remaining mass are independent uniforms, and the ranked normalized remainder is independent of the first three fractions. The density of the first three parts in that order is $`1/((1-x)(1-x-y))`$ in $`dx\,dy\,dz`$. On the region in question these parts, when listed in decreasing order, must be the top three because $`z>1-S`$. Given the ranked partition, the probability of picking those three in that order is $`xyz/((1-x)(1-x-y))`$. Division gives the claimed density, with Jacobian one for the change from $`x`$ to $`S`$. The size-biased representation follows from [Perman, Pitman and Yor, Theorem 1.1](https://doi.org/10.1007/BF01205234).

Take a nonnegative smooth function $`\chi`$ of compact support in the $`S`$ interval with positive integral. Take a smooth function $`\phi`$ of compact support in the $`(y,z)`$ rectangle with $`(\partial_y-\partial_z)\phi(y_0,z_0)\ne0`$. For example, multiply $`y-y_0`$ by a bump positive at $`(y_0,z_0)`$. Define the bounded function $`h`$ by

```math
D=\partial_y\partial_z(\partial_y-\partial_z),\qquad
h=\chi(S)xyz\,D\phi(y,z),
```

extended by zero outside the chosen product. Multiplication by $`h`$ reduces the density above to $`\chi(S)D\phi(y,z)\,dS\,dy\,dz\,\nu_{\rm part}(d\mathcal T)`$.

For fixed $`S,\mathcal T`$, integrating this signed density against any bounded function of at most one of $`x,y,z`$ gives zero. If $`y`$ is fixed, integrate the $`\partial_z`$ derivative. If $`z`$ is fixed, integrate the $`\partial_y`$ derivative. If $`x`$ is fixed, then $`y+z=S-x`$ is fixed, and $`\partial_y-\partial_z`$ is the derivative along this line when using $`y`$ as the free variable. There are no boundary terms because $`\phi`$ has compact support. In particular the integral of $`h`$ is zero, and integrating against any function of the largest part gives zero. The same cancellations hold for tests that also read the phase marks of the selected parts. The independent mark law can be averaged before these integrations.

## A statistic that changes

Write $`A`$ for one-site success. Its conditional probability given the partition is a product of factors

```math
w(u)=1-2^{1-\lfloor1/u\rfloor}.
```

On the support of $`h`$, the factor for $`x`$ is $`1/2`$. The product of tail factors depends only on $`S,\mathcal T`$ and is strictly positive. Indeed the tail parts have size at most $`1-S`$, which can be taken less than $`1/10`$. Each factor is positive, and $`1-w(u)\ll u^2`$ for such $`u`$, so the sum of the deficits converges.

The factor for $`y`$ jumps from $`3/4`$ to $`1/2`$ as $`y`$ passes $`y_0`$ from below. The factor for $`z`$ jumps from $`7/8`$ to $`3/4`$ as $`z`$ passes $`z_0`$. In the product $`w(y)w(z)`$, the terms depending on at most one coordinate cancel after integration against $`D\phi`$. The remaining term has coefficient $`1/32`$ on the rectangle $`y\leq y_0,\ z\leq z_0`$. By two applications of the fundamental theorem of calculus,

```math
\int_{y\leq y_0,\ z\leq z_0}D\phi(y,z)\,dy\,dz
=(\partial_y-\partial_z)\phi(y_0,z_0).
```

After integration over $`S,\mathcal T`$, the resulting expression is this nonzero derivative times a strictly positive constant. Thus $`\mathbb E_\nu[h\mathbf 1_A]\ne0`$.

## Coupling the sites

Starting with $`\nu^{\otimes k}`$, multiply its density by $`1+\varepsilon\prod_{j=1}^k h_j`$, with $`h_j`$ the copy of $`h`$ at site $`j`$. For sufficiently small $`|\varepsilon|`$ the density factor lies between $`1/2`$ and $`3/2`$. It integrates to one because $`\mathbb E_\nu h=0`$. Integrating at an omitted site gives the proper-subfamily law, and integrating against a function of the largest parts gives the same joint law of largest parts by the cancellation in $`x`$.

For the marked factorial integrals, expand the ordered selections according to which positions pick a top-three part and which pick a tail part, separately at each site. Only finitely many tail parts can be selected because the masses read by the test are bounded below. On the support of the perturbation, if every site picks at least two top-three parts, any two sites already contribute more than one to the selected mass. The test then vanishes. Otherwise choose a site picking at most one top-three part and fix all other sites and the normalized tail and $`S`$ of that site. After averaging marks, the test reads at most one of $`x,y,z`$ there. Its contribution integrates to zero. A largest-part restriction at a site where the test selects no parts also integrates to zero by cancellation in $`x`$, irrespective of which parts the test selects elsewhere.

The joint success probability for this coupling is

```math
\nu(A)^k+\varepsilon\bigl(\mathbb E_\nu[h\mathbf 1_A]\bigr)^k.
```

Two different sufficiently small choices of $`\varepsilon`$ give the asserted difference. Both couplings have positive success probability, by their positive density relative to the product law and by the positive product of one-site success probabilities.
