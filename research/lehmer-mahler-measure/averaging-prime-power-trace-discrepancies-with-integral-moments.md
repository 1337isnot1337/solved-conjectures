# Averaging prime-power trace discrepancies with integral moments

Let $`\lambda`$ be a Salem number. Write $`Q_m`$ for the polynomial with roots $`z^m+z^{-m}`$, one per inverse pair of conjugates of $`\lambda`$. Fix a prime power $`q=\ell^s`$ and a different prime $`p`$. For a positive integer $`d`$, integers $`r,h\ge0`$, and $`a_i=dp^{r+i}`$ for $`0\le i\le h`$, define $`D_i(t)`$ as the count through $`t`$ for $`Q_{a_iq/\ell}`$ minus the count for $`Q_{a_i q}`$. Choose nonnegative integer weights $`j_i`$ with $`\sum_i j_i=p^r`$, and put
```math
       \overline D(t)=\sum_{i=0}^h \frac{j_i}{p^r}D_i(t).
```
If $`|\overline D(t)|\le q/4`$ everywhere, then
```math
 \log\lambda>\frac{\mathop{\mathrm{arcosh}}(1+1/4096)}
                        {q\max_{j_i>0}a_i}.
```
The individual discrepancies can all exceed $`q/4`$. The bound is uniform in degree for every fixed choice of dilation indices. It holds also for a nontorsion reciprocal algebraic integer with totally real trace and the house in place of $`\lambda`$ whenever both compared powers at each positive weight have the same parity. The proof for Salem numbers allows every prime power, including two and three.

## Why the average retains integral coefficients

Use $`u=1/z`$ and the series at infinity
```math
            R_a(z)=Q_{aq}(z)/Q_{aq/\ell}(z).
```
The [trace congruence](sign-changes-between-trace-polynomials-of-prime-power-conjugates.md#the-characteristic-polynomials-of-the-powers) gives $`R_a\in1+q u\mathbb Z[[u]]`$ at every index. Apply the same congruence at $`p`$ to the numerator and denominator separately. If $`p^e\mid a`$, then $`R_{pa}/R_a\in1+p^{e+1}u\mathbb Z[[u]]`$. Both comparisons follow by taking the appropriate power of the integral companion matrix before applying the congruence. Monicity permits division of the reversed polynomials in the integer series ring.

For any $`i`$, it follows that $`R_{a_i}/R_{a_0}\in1+qp^{r+1}u\mathbb Z[[u]]`$, since $`p`$ and $`q`$ are coprime. Its $`p^r`$th root with constant coefficient one belongs to $`1+q u\mathbb Z[[u]]`$. For one extraction from $`1+p^j q T`$ with $`j\ge2`$ and integral $`T`$ of zero constant coefficient, set the root equal to $`1+p^{j-1}qY`$. After dividing the binomial expansion by $`p^j q`$, the equation has the form $`Y+\sum_{k=2}^p b_kY^k=T`$ with integers $`b_k`$. Indeed $`k(j-1)-j\ge0`$ for $`k\ge2`$. Solve recursively for the coefficients of $`Y`$ and repeat. Consequently
```math
 W=\prod_i R_{a_i}^{\,j_i/p^r}
   =R_{a_0}\prod_i \left((R_{a_i}/R_{a_0})^{1/p^r}\right)^{j_i}
   \in 1+q u\mathbb Z[[u]] .
```
All roots here denote the branch tending to one at infinity. The normalization of the weights keeps the modulus $`q`$ in the weighted geometric average.

## Transferring the spectral estimate

Put $`b=\lambda^{q\max_{j_i>0}a_i}+\lambda^{-q\max_{j_i>0}a_i}`$. The imaginary part of the boundary value of $`\log W`$ in the upper half-plane is $`\pi\overline D(t)`$ away from the roots. Its Laurent coefficients at orders $`u^k`$ equal $`-\int t^{k-1}\overline D(t)\,dt`$ by linearity in the logarithms. The signed count is nonnegative above two and nonpositive below minus two under the hypotheses on the exterior pairs. It is strictly nonzero on some exterior interval, where one of the largest powered traces has moved outward. Thus $`W\ne1`$. Where the house is attained by a negative real conjugate, the assertion uses the left exterior for pairs of odd powers. All support lies in $`[-b,b]`$, and $`W`$ is locally analytic and nonzero at both endpoints of $`[-2,2]`$ because none of the conjugates is torsion.

These are the inputs to the [single-comparison proof](a-uniform-mahler-house-gap-at-critical-prime-power-trace-discrepancy.md). To check the transfer, let $`m`$ be the order of $`W-1`$ in $`u`$. Its coefficient divisibility gives all the same quantized moments of $`\overline D`$: the first nonzero moment is in $`q\mathbb Z`$, the next is in $`(q/2)\mathbb Z`$, and so is the following moment when $`m\ge2`$. The short-index Chebyshev argument uses only these moments, the bound $`|\overline D|\le q/4`$ and the exterior signs. It gives $`m\ge67`$ whenever $`b\le2+1/2048`$. The proof applies to real-valued counts, also when $`q=2,3`$.

The boundary arguments then put $`H(z)=\sqrt{z^2-4}\,W(z)^{2/q}`$ in the upper half-plane there and throughout the open upper half-plane by the Poisson formula. The measure with Cauchy transform $`(z-H(z))/2`$ is positive, is supported in $`[-b,b]`$, and has infinite support by the square-root branch at $`-2`$. Writing $`W=1+q u^m T`$, one has $`W^{2/q}=1+2u^mT+O(u^{2m})`$. This gives the same integral moment prefix through $`2m-3`$, with first departure from the semicircle at moment $`m-2`$. The Jacobi matrix argument and its finite Rayleigh tests force $`b>2+1/2048`$, which proves the claim.

## Cancellation in an irreducible degree-six example

Take the trace polynomial $`T(x)=x^3-x^2-5x-1`$. It is irreducible by the rational root test, with two roots in $`(-2,2)`$ and a third above two by sign changes at $`-2,-1,0,2,3`$. For the exterior trace root $`t`$, the larger root $`\lambda`$ of $`X^2-tX+1`$ is a degree-six Salem number: the totally real field generated by $`t`$ cannot contain the roots of this quadratic since at a compact embedding they are nonreal.

Take $`q=4`$, $`p=3`$ and $`a_0=3,\ a_1=9`$. The compact roots of $`Q_6,Q_{12},Q_{18},Q_{36}`$, in increasing order and labelled by their exponent, have labels
```math
              6,\ 36,\ 6,\ 36,\ 18,\ 12,\ 18,\ 12 .
```
One certificate takes the consecutive intervals with endpoints $`-2,-44/25,-83/50,-8/5,-53/50,3/100,31/50,97/100,2`$. Exact Sturm counts give the displayed labels. Each individual discrepancy reaches absolute value two. With weights $`1/3`$ and $`2/3`$ their average has absolute value at most $`2/3`$ on the compact interval. The two exterior comparison intervals are disjoint, so the same bound holds there. This example satisfies the averaged test while both individual tests at the indicated exponents fail.

## Several averaging primes

The same construction works on a rectangular array of indices. Take distinct primes $`p_1,\ldots,p_v`$ different from $`\ell`$ and indices $`a=d\prod_{\nu=1}^v p_\nu^{r_\nu+i_\nu}`$ for $`0\le i_\nu\le h_\nu`$. In each coordinate choose nonnegative weights with sum one and denominator dividing $`p_\nu^{r_\nu}`$. Use their products as the weights of the array. The preceding lower bound holds with $`\overline D`$ the resulting average and the maximum over the positive-weight indices.

To verify integrality, average one coordinate at a time by the root extraction just proved. The coordinate still to be averaged, say $`p_j`$, retains its original congruence between adjacent levels modulo $`p_j^{r_j+1}`$. Indeed the exponents used in earlier averages have denominators prime to $`p_j`$. Raising a series congruent to one modulo $`p_j^{r_j+1}`$ to any of those rational powers preserves the congruence: its rational denominator is invertible in the $`p_j`$-adic integers and the root with constant coefficient one is unique there by coefficient recursion. The adjacent ratio after averaging is the corresponding product of these powered ratios, so the next extraction is valid. Each step preserves $`1+q u\mathbb Z[[u]]`$. The boundary and endpoint arguments are linear in the positive weights.

Consequently, in a sequence of Salem numbers tending to one, every fixed average in this construction must eventually exceed $`q/4`$ somewhere in absolute value. Whether every sufficiently small candidate admits a bounded collection of powers and an admissible average that stays below the threshold is open.

## The obstruction to a single product with two congruences

Let $`e_m`$ be finitely supported integers indexed by positive integers, with $`\sum_m e_m=0`$. For a prime $`p`$, the product $`\prod_m Q_m^{e_m}`$ is one modulo $`p`$ for **every** Salem trace input if and only if
```math
                    \sum_{k\ge0}e_{a p^k}=0
                    \qquad(p\nmid a).
```
The congruence is understood after clearing denominators. For sufficiency, Frobenius gives the same reduced polynomial for all indices on one such chain.

For necessity, write $`B`$ for the largest index with nonzero coefficient, choose a sufficiently large $`f`$ that $`B(p^{f/2}+1)<p^f-1`$, and take a primitive element $`z`$ of the multiplicative group of the field of $`p^f`$ elements. The Frobenius orbit of $`z+z^{-1}`$ has size $`f`$. More generally, for $`p`$-free indices $`a,b\le B`$ the orbits of $`z^a+z^{-a}`$ and $`z^b+z^{-b}`$ are disjoint if $`a\ne b`$. Equality of two traces means equality or inversion of their base elements, so an intersection gives $`p^j a\equiv\pm b\bmod(p^f-1)`$. Interchanging the two indices if necessary makes $`0\le j\le f/2`$. The size bound forces ordinary equality with positive sign, and coprimality forces $`j=0`$ and $`a=b`$. Applied with $`a=b=1`$, this also rules out a shorter orbit.

Let $`\overline G`$ be the degree-$`f`$ minimal polynomial of $`z+z^{-1}`$ over the prime field. It occurs as the reduction of a Salem trace polynomial. Put $`U(t)=U_{f-1}(t/2)`$, which is monic integral with $`f-1`$ simple roots strictly between minus two and two. Choose an integral $`S`$ of degree less than $`f`$ lifting $`\overline G-t\overline U`$. For a sufficiently large positive multiple $`H`$ of $`p`$, the polynomial
```math
                         G_H(t)=(t-H)U(t)+S(t)
```
has one root in a small interval around each root of $`U`$, by the opposite signs at the endpoints after division by $`-H`$. Its remaining root is real and tends to positive infinity by the sum of the roots. Its irreducible reduction makes $`G_H`$ irreducible over the rationals. At each compact embedding the quadratic lift has nonreal roots, so it cannot split over the totally real trace field. Its reciprocal lift therefore is an irreducible Salem polynomial. For this input the reductions of $`Q_a`$ for distinct $`p`$-free indices have disjoint root sets. Clearing denominators in the universal congruence and comparing root multiplicities proves necessity.

Suppose now that the same product is one modulo each of two distinct primes. For any prime $`v`$, use a congruence prime different from $`v`$. The valuation $`\mathop{\mathrm{ord}}_v(m)`$ is constant on each chain for that congruence, so $`\sum_m e_m\mathop{\mathrm{ord}}_v(m)=0`$. In particular $`\sum_m e_m\log m=0`$.

For each Salem number $`\lambda`$, the only trace root of $`Q_m`$ above two is $`\lambda^m+\lambda^{-m}`$, strictly increasing with $`m`$. On that exterior axis the cumulative signed count of the roots jumps by $`e_m`$ at each of these positions and starts and ends at zero. If its nonzero values all had the same sign, discrete summation by parts against the strictly increasing values $`\log m`$ would give $`\sum_m e_m\log m\ne0`$. Thus every nontrivial product with both universal congruences has exterior counts of both signs. The averaging result uses the additional prime for root extraction while preserving the original prime-power modulus. The [classification of positive integral weights](positive-integral-moments-at-the-critical-trace-interval.md#what-an-integral-positive-reweighting-can-correct) also excludes any rational sign correction that preserves unit mass and integral moments for the semicircle reference.
