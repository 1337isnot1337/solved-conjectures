# Measuring all real expanding pairs from leading coefficient signs

Let $`P`$ be a monic irreducible nontorsion reciprocal integer polynomial of degree $`2d`$ with totally real trace and $`0<L=\log M(P)\le1`$. Write $`r`$ for its number of real exterior roots, put $`n=d-r`$, and order their absolute logarithms as $`0<h_1\le\cdots\le h_r`$. Then $`L=\sum_jh_j`$. For even $`k`$ let $`Q_k`$ be the trace polynomial of the $`k`$th powers of all inverse pairs, with multiplicities.

For all sufficiently large $`d`$ there is a list of $`O(\log^2 d)`$ even integers, depending only on $`d`$. At each entry $`k`$ read the signs of the top $`8r+1`$ coefficients of $`Q_k(2+X)`$ and count the sign changes, ignoring zeros. Denote this count by $`C(k)`$. For each $`1\le j\le r`$, let $`k_j`$ be the first entry with $`C(k_j)\ge r-j+1`$. Use $`1/k_j=0`$ if there is no such entry. Then uniformly over all the inputs,
```math
 \log(n/r)\sum_{j=1}^{r}\frac{1}{k_j}
       = L\left(1+O\!\left(\frac1{\log(2d)}\right)\right).
```

There is no bound on the number of expanding pairs in this statement. In particular, the gap for polynomials with totally real trace is equivalent, in growing degrees, to a positive lower bound for this expression computed from signs. There is also a lower bound from any one sampled row. With $`T=\log(n/r)`$,
```math
             L\ge (T-\log 100)\,\frac{C(k)}k .
```
For example, if at least a fraction $`\varepsilon`$ of the $`r`$ sign changes already occur among the top coefficients at some sampled $`k\le A rT`$, then $`L\ge\varepsilon/(2A)`$ in all sufficiently large degrees.

## The number of real pairs and the range of powers

The two estimates needed below are
```math
          r^2\ll d L\log(2d),\qquad
          \frac1L\ll\log^3(2d).
```
The second follows from Dobrowolski. For the first, let $`w_i`$ be each root of $`P`$ reflected into the closed unit disk via $`z\mapsto1/\bar z`$ when necessary. For integer $`J\ge2`$ the integral Vandermonde resultant estimate gives
```math
 \sum_i\log^-\!\left(J|1-w_i^2|\right)
 \le\frac{2d\log J}{J-1}+\frac{2(J+1)L}{3}.
```
On a real pair $`|1-w_i^2|=1-e^{-2h_j}\le2h_j`$. Consequently the left side is at least $`2r\log(r/(2JL))`$ by the arithmetic-geometric mean inequality. If $`r/L\ge32`$ use $`J=\lfloor r/(8L)\rfloor`$. The left side is at least $`2r\log4`$, while the last term on the right is at most $`r/8`$. Thus $`r^2\ll dL\log(2+r/L)`$. If $`r/L<32`$ use $`r^2\le1024L^2`$. Dobrowolski allows the logarithm to be bounded by $`O(\log(2d))`$. In particular $`n\sim d`$ and $`T`$ lies between $`(\log d)/3`$ and $`\log d`$ for all sufficiently large $`d`$. Bounds for real roots in terms of Mahler measure have also been studied by Dubickas. [Integral Vandermonde estimate (DA3)](degree-uniform-average-of-cyclic-resultants.md#a-truncated-logarithm-from-an-integral-resultant). [Dobrowolski's lower bound](https://doi.org/10.4064/aa-34-4-391-401). [Dubickas, *On algebraic numbers close to 1*](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/60B9140FFA9F76643562A309A8750D4B/S0004972700032408a.pdf).

Use the even cutoff $`K=2\lceil\sqrt d\,\log^4(2d)/2\rceil`$. Starting with $`k=2`$, take the successive values
```math
     k'=\min\{K,2\lceil(1+1/\log(2d))k/2\rceil\}
```
and stop at $`K`$. Before the last value they grow at least geometrically with ratio $`1+1/\log(2d)`$. This gives the stated list size.

Write $`e^{\pm i\theta_i}`$ for the $`n`$ compact inverse pairs. Uniformly at all even $`2\le k\le K`$,
```math
       \sum_{i=1}^n b_i(k)\ge n,\qquad b_i(k)=2-2\cos(k\theta_i),
```
in all sufficiently large degrees. To prove this, the field degree of a power drops by at most two. Indeed, a conjugate fiber above the power of a real exterior root contains only real exterior roots, all of the same modulus, hence at most the two signed choices. All other fibers have the same size. The $`m\ge d`$ distinct powered conjugates therefore have total positive logarithm $`\ell\le kL`$, and restoring their common multiplicity preserves averages.

Reflect the distinct powers into the closed disk as before, calling the resulting points $`z_i`$. By the integral discriminant and the Fourier expansion of the regularized disk kernel, their first Fourier sum satisfies
```math
 \left|\frac1m\sum_i z_i\right|\ll\sqrt{\frac{\log(2m)+\ell}{m}} .
```
This is the first term of the reflected energy bound. Radially projecting to their arguments changes the average by at most $`2\ell/m`$ because they are units. Since $`K/d\to0`$ both errors tend to zero uniformly throughout the range. The real powered roots make up only $`r/d=o(1)`$ of the full list. Removing them leaves compact mean cosine $`o(1)`$. This proves the displayed lower bound on the sum of the $`b_i(k)`$. [Reflected disk energy from the nonzero discriminant](the-integer-taylor-signs-of-all-salem-powers.md#recovering-small-measures-with-a-growing-number-of-real-pairs).

## Which expanding pairs contribute to the leading signs?

At a fixed even power, the roots of $`Q_k(2+X)`$ are $`-b_i(k)`$ and $`\delta_j=2\cosh(kh_j)-2`$. Write $`L_j`$ for the exponent immediately preceding the $`j`$th sign change of the full coefficient list read from low to high degree, with zeros skipped. Descartes' rule is exact for real-rooted polynomials, so there are exactly $`r`$ such changes and $`C(k)=\#\{j:L_j\ge d-8r\}`$. Define
```math
 \mu(x)=\sum_i\frac{x}{x+b_i(k)},\qquad
 \nu_j=n-\mu(\delta_j),\qquad D_j=n+j-1-L_j .
```

We use the derivative barrier proof of the sign-index bounds, retaining its dependence on the complementary mean. With the $`n`$ negative and first $`j`$ positive roots retained, the logarithmic derivative barrier at $`x=\delta_j e^t`$ bounds $`L_j`$ above by $`\mu(x)+j/(1-e^{-t})`$ for every $`t>0`$. The increase in $`\mu`$ from $`\delta_j`$ to $`x`$ is at most $`t\nu_j`$, since its derivative with respect to log argument is at most the decreasing complementary mean. Taking $`t=\sqrt{j/\nu_j}`$ gives
```math
                  D_j\ge \nu_j-1-2\sqrt{j\nu_j}.
```
For the reverse inequality apply the same barrier to the reciprocal polynomial, whose mean at the corresponding root starts at $`\nu_j`$. Its increase after multiplying the argument by $`e^t`$ is at most $`(e^t-1)\nu_j`$. The reversed sign index is $`d-L_j-\Delta`$ for $`1\le\Delta\le2`$, since consecutive nonzero coefficients flanking a sign change differ by at most two in exponent for such a real-rooted polynomial. The reversed positive root has rank $`s=r-j+1`$. We obtain
```math
                  D_j\le \nu_j+(e^t-1)\nu_j+s/t+2 .
```
For $`\nu_j\le r`$ take $`t=1`$ and get $`D_j\le(e+1)r+2\le6r`$. For $`\nu_j\ge25r`$ the lower bound gives $`D_j>8r`$. Since $`L_j\ge d-8r`$ exactly when $`D_j\le8r-s`$, this shows
```math
 \nu_j\le r\ \Longrightarrow\ L_j\ge d-8r
             \ \Longrightarrow\ \nu_j<25r .
```
[Derivative barrier and sign-index reversal](the-integer-taylor-signs-of-all-salem-powers.md#several-real-expanding-pairs). [Ravichandran, Section 3](https://arxiv.org/abs/1609.04187).

We have $`0<b_i(k)\le4`$ and their sum is at least $`n`$, so
```math
       \frac{n}{\delta_j+4}\le\nu_j\le\frac{4n}{\delta_j}.
```
If $`kh_j\ge T+\log 8`$ then $`\delta_j\ge4n/r`$, so the $`j`$th sign change occurs in the leading coefficients. Conversely such an occurrence implies $`\delta_j+4>n/(25r)`$, and $`\delta_j+4\le4e^{kh_j}`$ gives $`kh_j>T-\log100`$. Summing this last implication over the contributing indices proves the one-row lower bound. The ordered sign indices make occurrence of the $`j`$th change equivalent to $`C(k)\ge r-j+1`$.

## Recovering the measure

At a first sampled occurrence we have $`k_j h_j>T-\log100`$. For large $`d`$ this excludes the initial sample $`k=2`$ since $`h_j\le1`$. The previous sample $`k`$ failed the test, so $`kh_j<T+\log8`$ and the mesh gives
```math
       k_jh_j\le(1+1/\log(2d))(T+\log8)+2h_j=T+O(1).
```
The product $`k_jh_j`$ thus differs from $`T`$ by an absolute constant. Monotonicity of the signs with the power is unnecessary. At indices with no sampled occurrence we have $`Kh_j<T+\log8`$ because $`K`$ itself was tested. Their total mass is at most $`r(T+\log8)/K`$, which is $`O(L/\log(2d))`$ by the two bounds on $`r`$ and $`1/L`$. Summing over all indices proves the formula.

For a Salem number one can use just the coefficient of $`X^{d-1}`$. It equals $`2d-2\cosh(kh_1)-2\sum_i\cos(k\theta_i)`$. The compact sum is $`o(d)`$ on the same range, so the sign turns negative at $`kh_1=\log(2d)+o(1)`$ up to the sampling step. In the several-pair case the upper coefficient signs detect different expansion rates even when some individual logarithms are much smaller than the total measure. A proof that enough such signs occur sufficiently early for every input would imply the gap in the totally real trace case. That lower bound remains open.

## A coefficient-magnitude bound in every reciprocal signature

Let $`F`$ be any monic reciprocal polynomial of degree $`D`$ with $`s\ge1`$ roots strictly outside the unit disk. Thus $`s\le D/2`$. For every integer $`k\ge1`$ form the monic polynomial with roots the $`k`$th powers of the roots of $`F`$, keeping multiplicities, and let $`a_j(k)`$ be its coefficient of degree $`D-j`$. Define $`A_k=\max_{0\le j\le s}|a_j(k)|`$. For every such polynomial, whether or not integral,
```math
       \big|k\log M(F)-\log A_k\big|\le\log\binom Ds .
```

Each elementary symmetric sum of order $`j\le s`$ is bounded by $`\binom Dj M(F)^k`$. For the reverse bound, divide $`\sum_j a_j(k)z^j`$ by the product of the $`D-s`$ factors $`1-\alpha_i^kz`$ with $`|\alpha_i|\le1`$. The coefficient of $`z^s`$ in the quotient has modulus $`M(F)^k`$, since the quotient consists of exactly the exterior factors. The reciprocal of the denominator has coefficient of index $`l`$ bounded in modulus by $`\binom{D-s+l-1}{l}`$, by expansion into geometric series. Summing these bounds for $`0\le l\le s`$ gives $`\binom Ds`$. Consequently $`M(F)^k\le A_k\binom Ds`$ without any separation or restriction on the arguments of the exterior roots. Full-polynomial measure approximations by iterated root squaring are classical. [Graeffe approximation using all coefficients](https://pmc.ncbi.nlm.nih.gov/articles/PMC7115093/).

The powered leading row uses just the original leading coefficients through index $`ks`$ when this is less than $`D`$. Indeed the first $`s`$ Newton sums of the powered polynomial are the original power sums at $`k,2k,\ldots,sk`$, and Newton's identities convert between coefficients and power sums in both directions. When $`ks\ge D`$ all subsequent sums follow from the full polynomial. Thus any two degree-$`D`$ monic reciprocal polynomials with the same first $`ks`$ coefficients after the leading one, and each with precisely $`s`$ exterior roots, satisfy
```math
           |\log M(F)-\log M(G)|\le\frac2k\log\binom Ds .
```
More generally the conclusion holds with any common upper bound $`s\le D/2`$ on their exterior counts. To see this, bound the inverse-series sum only through the actual exterior count and enlarge the coefficient maximum and binomial bound through $`s`$.

For a nontorsion irreducible integral $`F`$, choosing $`k=\lceil s\log^5(2D)\rceil`$ gives relative error $`O(1/\log(2D))`$ for $`(\log A_k)/k`$ by Dobrowolski's lower bound. At most $`\min(D,ks)`$ original coefficients are needed. In particular, if a degree-$`D`$ cyclotomic product shares that prefix, the powered coefficients on the shared row are bounded by $`\binom Ds`$. This forces $`\log M(F)\le (2/k)\log\binom Ds`$. This gives an explicit upper limit, of order $`s^2\log(eD/s)/\log M(F)+s`$, on the length of a prefix that an actual positive-measure polynomial can share with a same-degree cyclotomic product. The earlier single-pair calculation models long agreement with a compact spectrum when integrality of the polynomial is relaxed. [Initial Newton sums of a Salem pair](how-many-initial-newton-sums-can-hide-a-salem-pair.md).

An estimate using all the bounded initial Newton sums gives a stronger restriction on the number of exterior roots and a lower bound for the measure when the logarithmic house is at least a constant times the inverse square root of the degree. [Lower bound from initial power sums and exterior directions](a-mahler-lower-bound-from-initial-power-sums-and-exterior-directions.md).

The exact checks cover the leading-sign implications, the compact and exterior traces on five successive squarings of an irreducible degree-54 reciprocal input, and 72 powered coefficient rows with nonreal exterior roots. [PARI/GP verifier](verify_taylor_signs_of_salem_powers.gp).
