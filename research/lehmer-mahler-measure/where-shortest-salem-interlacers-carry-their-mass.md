# Where the mass of a shortest Salem interlacer must lie

Let $`\lambda`$ be a Salem number, $`h=\log\lambda`$, $`t=\lambda+\lambda^{-1}`$, and $`p`$ the degree-$`d`$ minimal polynomial of $`t`$. Set $`F=\mathbb Q(t)`$ and $`R=\mathbb Z[t]`$. The smallest positive leading coefficient $`I(p)`$ of an integral strict interlacer is the least trace of a totally positive element of the trace dual $`R^\vee`$. Choose a minimizer $`\eta`$ and give each root $`t_i`$ mass $`\mu_i=\sigma_i(\eta)/I(p)`$ for the corresponding embedding $`\sigma_i`$. These masses sum to one. [Trace dual and exact crossing denominator](interlacers-and-the-exact-cyclic-denominator-of-a-crossing.md).

**Along a hypothetical sequence with $`h\to0`$, every weak limit of these probability measures has a nonatomic part of mass at least $`1/4`$, with positive mass in every relatively open interval of $`[-2,2]`$.** If the phases of all its atoms can simultaneously approach minus one under powering, the lower bound is $`1/2`$. Both constants are optimal consequences of the inequalities from fixed positive integer polynomial multipliers. There are also finite bounds for the mass outside any selected set of conjugates.

## A positive multiplier preserves the arithmetic lower bound

For every $`f\in\mathbb Z[Y]`$ positive at every root of $`p`$, the element $`\eta f(t)`$ is again totally positive in $`R^\vee`$. Hence

```math
                         \sum_i\mu_i f(t_i)\ge1.
```

In particular this holds for the square of any polynomial nonzero at $`t`$. If an interlacer has leading coefficient $`K\le B I(p)`$ instead of being shortest, the same argument with its normalized residues gives a lower bound $`1/B`$. A multiplier violating one for such an interlacer constructs another one of strictly smaller leading coefficient.

Write $`C_j(z+z^{-1})=z^j+z^{-j}`$. The degree tends to infinity along a sequence with $`h\to0`$, by finiteness of monic integer polynomials of bounded degree and bounded measure. Thus a fixed nonzero polynomial $`P\in\mathbb Z[Y]`$ is eventually nonzero at every trace conjugate. For each fixed integer $`k\ge1`$ the following multiplier is strictly positive there:

```math
                     P(Y)^2(2-C_k(Y))(2-C_{2k}(Y)).
```

At a compact place a conjugate of a Salem number cannot be a root of unity, so both last factors are positive. Both are negative at the exterior place. A weak limit $`\mu`$ is supported on $`[-2,2]`$ because the exterior trace tends to two. Passing to this limit in the multiplier inequality is valid for each fixed $`k,P`$ on a common compact interval.

Lift $`\mu`$ to the circle by splitting each interior trace mass equally between the two inverse phases, using a single preimage at each endpoint. Denote by $`\nu`$ this lifted measure multiplied by $`P(z+z^{-1})^2`$, and let $`\nu_{\rm c}`$ be its nonatomic part. Put $`H(z)=(2-z-z^{-1})(2-z^2-z^{-2})`$. The proved inequalities read $`\int H(z^k)d\nu(z)\ge1`$. The Haar mean of $`H`$ is four and $`H(1)=0`$.

For finitely many specified atoms, the powers bringing all their phases into a fixed neighborhood of one have positive lower density. Indeed rotations by their joint phase generate a compact subgroup, and finitely many translates of the neighborhood cover that subgroup, giving bounded gaps between returns. For each nonconstant Fourier term $`z^j`$ of $`H`$, the averages of $`|\widehat\nu_{\rm c}(jk)|^2`$ over $`1\le k\le N`$ tend to zero. To see this, average $`(z/\zeta)^{jk}`$ over $`k`$ and integrate in $`\nu_{\rm c}(z)\nu_{\rm c}(\zeta)`$. The exceptional locus $`z^j=\zeta^j`$ has product measure zero. Thus the return set contains arbitrarily large indices at which all these Fourier coefficients are small. First retain finitely many atoms carrying all but an arbitrarily small atomic tail, then shrink their return neighborhood. This gives

```math
                  4\int_{[-2,2]} P(y)^2\,d\mu_{\rm c}(y)\ge1
                \qquad(0\ne P\in\mathbb Z[Y]).
```

Here $`\mu_{\rm c}`$ is the nonatomic part on the trace interval. Finite-to-one lifting and pushforward preserve atomlessness. Taking $`P=1`$ proves the asserted mass bound.

There is a uniform positive lower bound on $`\mu_{\rm c}(J)`$ for every fixed nonempty relative open interval $`J`$. The closed complement $`K=[-2,2]\setminus J`$ has logarithmic capacity less than one: the arcsine equilibrium measure of the full interval of capacity one is unique and assigns positive mass to $`J`$. For nonempty $`K`$ the Hilbert–Fekete bound thus supplies a nonzero integral polynomial with supremum below one on $`K`$. Taking a power gives $`\sup_K|P|^2\le1/8`$. The inequality just proved implies $`\mu_{\rm c}(J)\ge1/(8\sup_{[-2,2]}|P|^2)`$. The case of empty complement follows from the total mass bound. [Hilbert–Fekete inequality for integer polynomials](https://arxiv.org/abs/math/0101166).

## Rigidity at one quarter

Write $`a=\mu_{\rm c}([-2,2])`$ and $`b_r=\int C_r\,d\mu_{\rm c}`$. The same return argument gives, for every integer $`r\ge1`$,

```math
                    1-4a\ \le\ b_r\ \le\ (4a-1)/2 .
```

For the lower bound use $`(2-C_k)(2-C_{k+r})`$ in the minimizing inequality. The factor $`2-C_k`$ makes the atomic contribution tend to zero along returns to one. The other factor stays bounded on the circle. In the nonatomic contribution one can simultaneously make the Fourier coefficients at $`k,k+r,2k+r`$ tend to zero. The same Cesàro argument works at shifted nonzero arithmetic progressions, since the shift multiplies the integrand by a bounded character. The identity $`C_k C_{k+r}=C_{2k+r}+C_r`$ leaves $`4a+b_r`$. For the upper bound use $`(2-C_k)(2-C_r)`$; now the surviving terms are $`4a-2b_r`$.

At $`a=1/4`$ all nonconstant Fourier coefficients of the symmetric circle lift vanish. Hence the nonatomic trace measure is exactly one quarter of the arcsine measure. Quantitatively, with $`\epsilon=4a-1>0`$ tending to zero, every nonconstant Fourier coefficient of the normalized circle lift of $`\mu_{\rm c}`$ is $`O(\epsilon)`$. The Erdős–Turán inequality at cutoff $`\lceil1/\epsilon\rceil`$ gives arc discrepancy $`O(\epsilon\log(e/\epsilon))`$. This controls the whole nonatomic distribution when its mass is close to the least possible value.

## The parity of the atomic phases

Choose one circle preimage $`z_i`$ for each atom of $`\mu`$. Suppose for each finite collection there are positive integers $`k`$ such that all the corresponding $`z_i^k`$ approach minus one simultaneously. In terms of the closed subgroup generated by the joint phase in each finite torus, this means that its all-minus-one vector belongs to the subgroup. Equivalently every integral multiplicative relation $`\prod_i z_i^{a_i}=1`$ on that finite collection satisfies $`\sum_i a_i\equiv0\pmod2`$, by the character description of closed subgroups of a torus. The parity is independent of the choice of inverse preimage.

Now use the multiplier $`P(Y)^2(2+C_k(Y))`$, positive on all the Salem trace roots for all sufficiently large degrees at fixed $`P,k`$. Its circle factor has Haar mean two and vanishes at minus one. Return sets to any neighborhood of the all-minus-one vector have positive lower density by the same compact group argument. Applying the preceding proof yields $`2\int P^2d\mu_{\rm c}\ge1`$ and hence $`\mu_{\rm c}([-2,2])\ge1/2`$. For interlacers within a fixed factor $`B`$ of shortest, the two nonatomic lower bounds become $`1/(4B)`$ and $`1/(2B)`$, respectively. The local positivity on every interval persists by choosing a correspondingly higher power of the Hilbert–Fekete polynomial.

## What fixed multipliers can detect

Let $`\omega`$ be the arcsine probability measure on $`[-2,2]`$. The model measure $`3\delta_2/4+\omega/4`$ satisfies $`\int f\ge1`$ for every nonzero $`f\in\mathbb Z[Y]`$ nonnegative throughout $`[-2,2]`$ and immediately to the right of two. These tests include any fixed polynomial that can be a positive multiplier along a sequence approaching one: the compact conjugates become dense in the trace interval, and the exterior root approaches two from the right. [Equidistribution of the compact conjugates](compact-fourier-sampling-and-powered-angular-discrepancy-for-salem-numbers.md#the-angular-law-on-grids-and-on-arcs).

To verify the assertion, write $`L(z)=f(z+z^{-1})`$ and let $`c_0=\int f\,d\omega`$. It is a positive integer. If $`f(2)\ge1`$, the claim follows. Otherwise $`f(2)=0`$ and $`c_0`$ is even because all other Laurent coefficients occur in equal opposite-index pairs. Suppose $`c_0=2`$. Fejér–Riesz factorization gives $`L(z)=|\sum_{j=0}^N b_jz^j|^2`$ on the circle, with nonzero outer coefficients. Then $`\sum_j|b_j|^2=2`$ and $`b_N\overline b_0`$ is a nonzero integer. Arithmetic–geometric mean forces $`|b_N|=|b_0|=1`$ with every interior coefficient zero. Hence $`f=2\pm C_N`$. Only $`2-C_N`$ vanishes at two, and it is negative to the right. Thus $`c_0\ge4`$ when $`f(2)=0`$, proving the claim. [Fejér–Riesz factorization, scalar case](https://arxiv.org/abs/0903.3639).

The same outer-coefficient argument gives $`c_0\ge2`$ for every nonconstant nonnegative integral $`f`$ on the interval. As a result $`\delta_{-2}/2+\omega/2`$ passes all the same tests. Its single atomic phase is minus one, so it meets the parity condition. These measures prove sharpness for the fixed multiplier inequalities. Their realization by shortest Salem interlacers is a separate question.

## Finite bounds and an explicit test for descent

Select $`r`$ compact trace labels of a shortest interlacer. If $`8^r h\le1/2`$, Dirichlet approximation gives an integer $`1\le k\le8^r`$ bringing each selected circle angle within one eighth of a turn of zero. Set $`a=C_k-2`$. At the selected places $`|a|\le2-\sqrt2`$ and at the exterior place $`|a|\le2\cosh(1/2)-2<2-\sqrt2`$. At all remaining places $`|a|\le4`$. Therefore the normalized mass $`T`$ outside the selected labels and the exterior satisfies

```math
                T\ge\frac{1-(2-\sqrt2)^2}{16-(2-\sqrt2)^2}.
```

For an arbitrary positive interlacer the same calculation supplies a strictly smaller one, by multiplication of its trace-dual element by $`a(t)^2`$, whenever its normalized tail falls below this threshold.

A second bound applies to any $`r`$ selected trace labels, allowing the exterior among them. Choose $`r<L\le d`$ with $`Lh\le1`$. On the Chebyshev basis $`1,C_1,\ldots,C_{L-1}`$ form the real Gram matrix $`G`$ for the inner product $`\int f g\,d\mu`$ of the shortest interlacer's finite measure. Every nonzero integral coefficient vector has squared length at least one by the square multiplier test. Minkowski's convex body theorem applied to the unit ellipsoid gives $`\det G\ge L^{-L}`$, since the Euclidean unit ball contains the cube of side $`2/\sqrt L`$. Each basis value has absolute value at most $`2\cosh 1<4`$. Hence $`\mathop{\mathrm{tr}}G\le16 L`$. The selected labels contribute a matrix of rank at most $`r`$, and the complementary positive matrix has trace at most $`16 L T`$, with $`T`$ the complementary mass. By the variational characterization of eigenvalue sums, the sum of the smallest $`L-r`$ eigenvalues is at most this complementary trace. Applying arithmetic–geometric mean separately to those eigenvalues and the largest $`r`$ gives

```math
 L^{-L}\le (16L/r)^r\bigl(16 L T/(L-r)\bigr)^{L-r},
 \qquad
 T\ge\frac{1-r/L}{16L}
      \left(\frac{r}{16L^2}\right)^{r/(L-r)} .
```

For instance take $`L=\lceil16r\log(16r)\rceil`$ for $`r\ge1`$. Then $`L\le(16r)^2`$ and $`L-r\ge r\log(16L^2/r)`$, so $`T\ge1/(32eL)`$ provided $`L\le d`$ and $`Lh\le1`$. All these bounds constrain the normalized residues independently of the size of $`I(p)`$. An upper bound on $`I(p)`$ strong enough to prove a Salem gap remains open.

For a concrete descent, take Lehmer's trace polynomial
```math
 p(Y)=Y^5+Y^4-5Y^3-5Y^2+4Y+3
```
and the [trace-one interlacer](removing-cyclotomic-trace-mass-before-the-discriminant-bound.md#two-projections-for-lehmers-polynomial) with numerator $`A(Y)=Y^4-4Y^2-Y+2`$. Write $`v=A(t)/p'(t)`$. The totally positive trace-dual element $`u=v C_{80}(t)^2`$ has trace $`1{,}975{,}849{,}502`$. Multiplication by $`(t-2)^2`$ gives another totally positive interlacer element with trace $`1{,}378{,}973`$. These are exact traces in $`\mathbb Q[Y]/(p)`$, computed by the recurrence $`C_{j+1}=Y C_j-C_{j-1}`$.
