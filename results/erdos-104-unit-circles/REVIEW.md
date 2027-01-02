# Review record for the unit-circle estimates

Both results are partial theorems toward [Erdős 104](https://www.erdosproblems.com/104). No claim here settles the unrestricted question or its stronger version with exponent $`3/2`$. Neither proof depends on a computational search. Neither has been externally refereed. A partial [Lean formalization](FORMALIZATION.md) assumes three published incidence theorems.

## All three sites on the support

An independent internal AI reviewer [examined the written proof](https://github.com/1337isnot1337/solved-conjectures/issues/1355#issuecomment-7632949789) in [research commit 2313750da](https://github.com/1337isnot1337/solved-conjectures/blob/2313750dacab3c5218db9770cb6852f92267a608/research/erdos-104-unit-circles/ALGEBRAIC.md). The reviewer found no blocking error. The mathematical argument is unchanged. The published copy adds a comparison with Makhul's boundary obstruction. Priority was outside the review.

Key checks are the valuation argument for the differential coefficients, the odd order on an off-diagonal component of the isotropic projection, the exclusion of simultaneous tangencies by maximizing over **complex** sites, and the spare sheet when a component of degree four over the center plane is used three times. The reviewer also checked the exponents against the two incidence theorems. In the covering argument, multiplying $`m^3`$ by $`(n/m)^{12/7}`$ gives $`m^{9/7}n^{12/7}`$, which is $`o(n^2)`$ for $`m=o(n^{2/9})`$.

## Only two sites on the support

The [second proof](https://github.com/1337isnot1337/solved-conjectures/blob/152f6e83dfe9026b86e2296f204c709228396838/research/erdos-104-unit-circles/TWO-SITES.md) has an author check only. The following points are particularly important for reproducing that check.

1. The geometric irreducibility in Section 2 concerns **one row after the free site is fixed**. Irreducibility of the total space alone would leave open the possibility that a given lift misses the necessary antipodal directions. The square of that row over the free site has just one component of maximal dimension, by the simple zero with the two center projections equal in one isotropic coordinate.
2. The derivation differentiates the four parameters while keeping the trace coordinates constant. By contrast, orders in (4) are computed on the curve **over** the field of those parameters. At a place with $`p+s=2q`$ the unprimed expression can have a pole. The finite list of primed poles is defined over the algebraic closure of the primed parameter field, so cannot include that unprimed generic value of $`t`$.
3. A plane trace has two different multiplicities to check. The choices of witnesses over a point of it are finite by the circle intersections. The number of parameter pairs giving its equation is bounded by the independent motion argument and removal of the lower-dimensional exceptional set.
4. Substitution of $`s=4`$ in [Sharir–Zahl, Theorem 1.3](https://arxiv.org/pdf/1604.07877#page=14) gives exponents $`1/2`$ and $`7/8+\epsilon`$ on the two incidence counts. Both counts are $`O_D(n^2)`$. Multiplying by $`n`$ and taking the square root gives exponent $`15/8+\epsilon`$. The removed groups cost exponent $`12/7+1/8=103/56`$, which is smaller than $`15/8`$.

### A direct check of the motion equation

Take both supports to be the horizontal axis, $`p=(0,1)`$ and $`p'=(1,1)`$. For $`r=(0,0)`$ the two choices $`q=(\pm\sqrt3/2,1/2)`$ have $`s=(\pm\sqrt3,0)`$ with matching signs. They satisfy all unit equations and $`p+s=2q`$. The two vectors $`p-q`$ are independent. With $`t`$ the horizontal coordinate, $`(r-q)\cdot r_t=\mp\sqrt3/2`$ and $`(r-q)\cdot J(s-q)`$ is nonzero. On the other row $`q'=(1,0)`$ and $`s'=(2,0)`$ make both denominators nonzero. Reflection in the line $`x=1/2`$ exchanges the roles of the two free sites. This checks the location of the poles in an example. The argument for arbitrary supports uses the generic fiber, independently of this example.

See the [source comparison](SOURCES.md) for the search limits and the earlier geometric criteria.
