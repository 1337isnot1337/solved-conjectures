# How closely can large representation counts cluster?

**Source update, 29 December 2026.** [The subsequent written proof on main](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/ruzsa-slow-bases/endpoint/solution.md) gives two-sided comparability to $`\log n/(\log\log n)^\alpha`$ for every sufficiently large integer, with one set for each fixed $`0\lt\alpha\le1`$. The case $`\alpha=1`$ is the proposed scale in Problem 2.8. This conclusion does not assert convergence to a constant after normalization. See the published page for verification scope. [Catalogue entry and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/ruzsa-slow-bases/README.md).

**Partial result on [Ruzsa's Problem 2.8](https://github.com/1337isnot1337/solved-conjectures/issues/1533).** Written argument with [checks and scope](AUDIT.md), December 2026. This preliminary argument alone left the pointwise question open.

For a set of positive integers let $`r_A(n)`$ count ordered pairs in $`A^2`$ of sum $`n`$, with a diagonal pair counted once. Write $`g(x)=\log x/\log\log x`$ for large $`x`$. All logarithms are natural.

[Imre Z. Ruzsa, *On a probabilistic method in additive number theory*, Orsay, pp. 77–78, (2.13) and Problem 2.8](https://www.imo.universite-paris-saclay.fr/media/filer_public/9e/65/9e659f35-dad7-4d8c-9e10-ab5b06125011/groupe-de-travail-en-theorie-analytique-et-elementaire-des-nombres_1987-1988.pdf#page=76) asks in particular whether one can have $`r_A(n)\asymp g(n)`$ for **every** sufficiently large integer. [Astronage, Theorem L](https://hexagonmath.org/pdf/2612.00888v1#page=1), gives the upper bound and positivity with a set of size $`O(\sqrt x)`$ up to $`x`$. That size precludes the growing pointwise lower bound by counting all pairs.

## Theorem

There are a single set $`A`$ of positive integers and constants $`c,C>0`$ and $`K>1`$ with the following properties.

1. For every sufficiently large integer $`n`$, we have $`r_A(n)\ge c g(n)`$.
2. For every sufficiently large real $`X`$ and **every interval** $`I\subset[X,2X]`$ of at most $`\exp(c g(X))`$ integers,

```math
\sum_{\substack{n\in I\\r_A(n)>K g(X)}}
r_A(n)\log\frac{r_A(n)}{g(X)}
\le C\log X .
```

3. We have $`\lvert A\cap[1,X]\rvert\asymp\sqrt{X g(X)}`$, and $`\lvert A\cap[X,X+X^{1/32}]\rvert=O(1)`$.

Here and below, interval length counts integers. Constants can be very large. The second assertion holds simultaneously over all starting points, including those chosen after seeing the set.

## Consequences and gap

* At most $`O(\log\log X)`$ targets in each of these intervals can exceed $`K g(X)`$. For any $`t\ge K g(X)`$ the number strictly above $`t`$ is $`O(\log X/(t\log(t/g(X))))`$.
* In **every** interval $`I\subset[X,2X]`$ of length $`H\ge\log\log X`$ one has

```math
\frac1H\sum_{n\in I}r_A(n)\asymp g(X).
```

Indeed the bound for a short interval is $`K H g(X)+O(\log X)`$ for the sum. Partition longer intervals into at most $`1+H/\lfloor\exp(c g(X))\rfloor`$ short ones. The lower bound holds term by term.

* At a single integer the conclusion is only

```math
c\,\frac{\log n}{\log\log n}
\le r_A(n)\ll\frac{\log n}{\log\log\log n}.
```

For the upper bound take $`X=n`$. If $`r_A(n)\ge\log n/\log\log\log n`$, the logarithm in the sum is at least $`\tfrac12\log\log\log n`$ eventually. The loss in this upper bound is unbounded. Even one large count per interval could obstruct the requested upper bound.

## Proof guide

The [construction](PROOF.md) uses sixteen finite-field planes as in [Astronage, `2–6](https://hexagonmath.org/pdf/2612.00888v1#page=3). Extra translates in the second plane produce the growing lower bound. The first plane keeps the set locally sparse. For a short interval of targets, the old set can be enlarged by an entire digit direction without losing the collinearity estimate at depth thirteen.

That last observation gives control for **each outcome** of a random row, although many targets can query the row. The [disjoint witness estimate](WITNESSES.md) uses this distinction to bound the total weight of the exceptions. A union bound on individual targets alone gives no such local conclusion.

The proof also works with $`g`$ replaced throughout the theorem by any eventually nondecreasing $`f`$ with $`1\le f(x)\le\log x`$ and $`f(2x)=O(f(x))`$. Constants can depend on the doubling bound. In particular taking $`f(x)=(\log x)^{1-\epsilon}`$ for fixed $`0<\epsilon<1`$ instead gives a possibly different set with

```math
(\log n)^{1-\epsilon}\ll r_A(n)\ll_\epsilon \frac{\log n}{\log\log n}
```

at all sufficiently large integers. Indeed at $`t=\log n/\log\log n`$ the logarithm $`\log(t/f(n))`$ is eventually at least $`(\epsilon/2)\log\log n`$. This choice falls short on the lower side.

See [the audit](AUDIT.md) for attribution, the scope of the finite tests, and the unresolved quantifier.
