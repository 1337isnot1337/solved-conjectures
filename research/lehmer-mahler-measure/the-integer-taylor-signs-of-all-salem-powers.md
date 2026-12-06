# The integer Taylor coefficients of all powers of a Salem number

Let $`\lambda`$ be a Salem number of degree $`2d`$, put $`h=\log\lambda`$, and write $`Q_k`$ for the minimal polynomial of $`\lambda^k+\lambda^{-k}`$. Define $`J_k`$ as the largest index of a strictly negative coefficient of $`Q_k(2+X)`$, numbering coefficients by ascending exponent. There is an absolute constant such that, simultaneously for every positive integer $`k`$,

```math
 \left|\frac{J_k}{d-1}-\tanh(kh/2)\right|
 \ll \frac{\log(2d)}{\sqrt d}.
```

The coefficients up to and including $`J_k`$ are all negative. Those after $`J_k+1`$ are all positive. The coefficient at $`J_k+1`$ is nonnegative. Thus the inequality locates the signs of integer coefficients throughout the reciprocal factor's trace polynomial.

Fix $`0<\varepsilon<1`$. There exist $`b\ge1`$ and $`c>0`$ depending only on $`\varepsilon`$ with the following property for every sufficiently small $`h`$. Some power of two $`k`$ with $`k\asymp_\varepsilon 1/h`$ gives a run of at least $`(1-\varepsilon)d`$ consecutive coefficients that are strictly positive for $`Q_k(2+X)`$ and strictly negative for $`Q_{2^b k}(2+X)`$. Each difference is a negative multiple of $`2k\ge c/h`$. Every intermediate polynomial $`Q_{2^j k}(2+X)`$, $`0\le j\le b`$, is congruent to the first modulo $`2k`$.

For reciprocal polynomials with totally real trace and several expanding pairs, the sum of all sign-change indices recovers a small log Mahler measure asymptotically after one squaring. This holds even when the number of expanding pairs grows as a fixed power below the square root of the trace degree.

## Locating the sign change

Every power of $`\lambda`$ has degree $`2d`$. Indeed, the only conjugate with the same $`k`$th power as $`\lambda`$ is $`\lambda`$ itself, by its unique exterior modulus. The trace polynomial therefore has degree $`d`$. Let $`e^{\pm i\theta_i}`$, $`1\le i\le d-1`$, be the compact conjugates. With $`u=kh`$, put

```math
 \delta=2\cosh u-2,\qquad b_i=2-2\cos(k\theta_i),\qquad
 G(X)=\prod_{i=1}^{d-1}(X+b_i).
```

Each $`b_i`$ is positive, since a conjugate of a Salem number cannot be a root of unity. We have $`Q_k(2+X)=(X-\delta)G(X)`$. Normalize the coefficients of $`G`$ by putting $`w_j=\delta^j[X^j]G/G(\delta)`$ and extend them by zero outside $`0\le j\le d-1`$. Their generating polynomial is

```math
 \sum_j w_j s^j=\prod_i(1-v_i+v_i s),\qquad v_i=\frac{\delta}{\delta+b_i}.
```

Thus $`w_j`$ is the probability that the sum of independent Bernoulli variables with parameters $`v_i`$ equals $`j`$. If $`a_j=[X^j]Q_k(2+X)`$, then

```math
 \frac{\delta^j a_j}{\delta G(\delta)}=w_{j-1}-w_j .
```

Newton's inequalities give strict log-concavity at every interior index of the positive probability sequence. There is a single mode or two adjacent modes. The first mode is exactly $`J_k`$, including modes at either endpoint. Darroch's theorem for independent Bernoulli sums bounds the distance from any mode to the mean by one. In particular,
```math
 \left|J_k-\sum_{i=1}^{d-1}\frac{\delta}{\delta+2-2\cos(k\theta_i)}\right|\le1 .
```

[Darroch, *On the Distribution of the Number of Successes in Independent Trials*](https://doi.org/10.1214/aoms/1177703287).

The circle mean of the summand as a function of the angle is $`\delta/\sqrt{\delta(\delta+4)}=\tanh(u/2)`$. Its values lie in $`[0,1]`$ and its nontrivial strict superlevel sets are arcs centered at angle zero. Integrating their counting discrepancies over the level bounds the difference between the empirical and circle means by the arc discrepancy of the $`2d-2`$ compact powered conjugates. Both signs of each angle give the same summand.

For $`u\le\log d`$ the discrepancy is $`O(\log(2d)/\sqrt d)`$ by the discriminant estimate for powered conjugates. For $`u>\log d`$ every summand lies between $`\delta/(\delta+4)=\tanh^2(u/2)`$ and one. The width of this interval is at most $`4e^{-u}<4/d`$, and it contains the circle mean. The two ranges prove the asserted uniform estimate. [Discriminant bound for the compact powered conjugates](compact-fourier-sampling-and-powered-angular-discrepancy-for-salem-numbers.md#an-effective-discrepancy-estimate-from-the-discriminant).

## Consequences at small measure

On any sequence with $`h\to0`$ the degrees tend to infinity, by finiteness of monic integral polynomials with bounded degree and bounded Mahler measure. Dobrowolski's lower bound gives $`\log(2d)/\sqrt d=o(h)`$ on such a sequence. Hence the Taylor sign index of the original trace polynomial satisfies
```math
                J_1\sim (d-1)h/2 .
```
In particular, a gap for all Salem numbers is equivalent to a positive lower bound on $`(J_1+1)/d`$. Indeed, a vanishing sequence for this ratio has unbounded degrees and forces $`h\to0`$ by the uniform estimate, and conversely $`h\to0`$ forces the ratio to vanish. [Dobrowolski, *On a question of Lehmer and the number of irreducible factors of a polynomial*](https://doi.org/10.4064/aa-34-4-391-401).

To see the sign reversals, take a fixed $`v>0`$ so small that $`\tanh(v/2)<\varepsilon/5`$. Choose $`b`$ so large that $`\tanh(2^b v/4)>1-\varepsilon/5`$. For $`h<v`$ there is a power of two $`k`$ with $`v/2<kh\le v`$. For sufficiently small $`h`$ the uniform estimate gives
```math
 J_k<(2\varepsilon/5)(d-1),\qquad
 J_{2^b k}>(1-2\varepsilon/5)(d-1).
```
Every index from $`J_k+2`$ through $`J_{2^b k}`$ has the two asserted strict signs. The interval has at least $`(1-\varepsilon)d`$ terms for all sufficiently large $`d`$.

For a power of two $`m`$ the characteristic polynomials of the $`m`$th and $`2m`$th powers of the companion matrix of $`\lambda`$ agree coefficientwise modulo $`2m`$. This follows by applying the integer-matrix trace congruence to each exterior power. For an integral matrix the traces at $`m`$ and $`2m`$ agree modulo $`2m`$ because, after replacing entries by nonnegative representatives, the additional closed walks at $`2m`$ have least period $`2m`$ and occur in cyclic orbits of that size. The characteristic polynomials have the form $`X^d Q_m(X+X^{-1})`$. This substitution is injective over $`\mathbb Z/(2m)`$ by the highest term. Translation by two preserves the congruence, and telescoping gives the claimed modulus $`2k>v/h`$ over all $`b`$ steps. [Trace congruences for powered Salem polynomials](sign-changes-between-trace-polynomials-of-prime-power-conjugates.md#the-characteristic-polynomials-of-the-powers).

The estimates specify what the integral coefficients would have to do along a sequence tending to one. A positive uniform lower bound on the first sign index divided by the degree remains open.

## Several real expanding pairs

Let $`P`$ have $`n\ge1`$ negative roots $`-b_i`$ and $`r\ge1`$ positive roots $`0<\delta_1\le\cdots\le\delta_r`$, counted with multiplicity, and no other roots. Put $`\mu(x)=\sum_i x/(x+b_i)`$. List the nonzero coefficients of $`P`$ in ascending order of exponent. At the $`j`$th change of sign write $`L_j`$ for the exponent of the coefficient immediately before the change. There are exactly $`r`$ such changes, and

```math
 \mu(\delta_j)+j-3-\sqrt{n(r-j+1)}
 \ \le\ L_j\ \le\ \mu(\delta_j)+j+\sqrt{nj}.
```

The estimates hold without any separation between the positive roots. Thus all of the sign indices have errors $`O(\sqrt{nr}+r)`$ even if the roots cluster.

In fact, Descartes' rule is exact for a real-rooted polynomial after ignoring zero coefficients. Apply it to the polynomial and to its reflection at zero and add the two bounds. The sum of the two variations is at most the degree after removing zeros at the origin, and this degree equals the sum of the two root counts. For $`P^{(s)}`$ its coefficient signs are the tail starting at index $`s`$ in $`P`$. Consequently $`L_j`$ is the last $`s`$ for which $`P^{(s)}`$ has at least $`r-j+1`$ positive roots.

Keep only the first $`j`$ positive roots in $`P`$, retaining all its negative roots, and call the resulting polynomial $`B`$. For $`x>\delta_j`$ put $`\Phi_B(x)=B'(x)/B(x)`$. The real-rooted derivative bound gives
```math
 \max\{\text{roots of } B^{(s)}\}\le x-\frac{s}{\Phi_B(x)}
```
when the derivative is nonconstant. Take $`x=\delta_j e^t`$. Since each summand of $`\mu`$ satisfies $`x(d/dx)(x/(x+b_i))\le1/4`$, one has
```math
 x\Phi_B(x)\le \mu(\delta_j)+nt/4+\frac{j}{1-e^{-t}}
       \le \mu(\delta_j)+nt/4+j+j/t.
```
Use $`t=2\sqrt{j/n}`$. At every integer derivative order $`s\ge\mu(\delta_j)+j+\sqrt{nj}`$ the polynomial $`B^{(s)}`$ has no positive root. Restoring one factor increases the number of positive roots of a derivative at the same order by at most one. Indeed the shorter and longer polynomials interlace, and differentiation preserves that interlacing because every real linear combination has only real roots, a property preserved by Rolle's theorem. At and above the degree of the shorter polynomial the assertion follows from the degree of the longer derivative. Restoring all factors gives at most $`r-j`$ positive roots and proves the upper bound. [Ravichandran, *Principal submatrices, restricted invertibility and a quantitative Gauss–Lucas theorem*, §3](https://arxiv.org/abs/1609.04187).

If $`L_j'`$ is the next nonzero index after $`L_j`$, then $`L_j'\le L_j+2`$. Two successive zero coefficients would give a multiple root at zero of a derivative. A multiple root of the derivative of a real-rooted polynomial comes from a root of still higher multiplicity in the polynomial itself, by Rolle's theorem with multiplicities. Iterating would contradict $`P(0)\ne0`$. In the reversed polynomial the corresponding sign index is $`n+r-L_j'`$, the positive root has rank $`r-j+1`$, and the mean at that root is $`n-\mu(\delta_j)`$. The upper bound for the reversed polynomial gives the lower bound asserted above.

For an arithmetic consequence, take any monic irreducible nontorsion reciprocal polynomial with totally real trace of degree $`d`$, so its reciprocal lift has degree $`2d`$. Suppose it has $`r`$ real exterior roots of absolute values $`e^{h_1}\le\cdots\le e^{h_r}`$, and $`n=d-r`$ compact inverse pairs. Form the integral trace polynomial of the squared conjugates, keeping multiplicities, and translate its argument by two. Its positive roots are $`\delta_j=2\cosh(2h_j)-2`$. For fixed $`r`$ and $`\sum_j h_j\le1`$ the estimates above give
```math
 L_j=n\tanh(h_j)+O_r\!\left(\sqrt d\,\log(2d)\right).
```

To justify the angular error here, passing from the original unit to its square collapses each conjugate fiber by the same factor, at most two. The distinct squares have an integral separable minimal polynomial. All their moduli are at most $`e^2`$, and at most $`2r`$ of them are off the circle. Removing the pairs involving these off-circle roots from its discriminant gives $`-\log|\mathop{\mathrm{disc}} C|\ll_r d`$ for the polynomial $`C`$ of the remaining distinct compact nodes. There are at least $`n`$ such nodes. The Fourier discrepancy proof cited above now gives $`O_r(\log(2d)/\sqrt d)`$ arc discrepancy for fixed $`r`$. Restoring their common multiplicity preserves empirical proportions. Integrating the same arc indicators evaluates $`\mu(\delta_j)/n`$ to the stated accuracy.

In particular, on any sequence in this signature range with bounded $`r`$ and $`\log M=\sum_j h_j\to0`$, summing gives
```math
                  \frac{1}{d-r}\sum_{j=1}^r L_j\ \sim\ \log M .
```
Here $`\sum_j\tanh(h_j)\sim\sum_j h_j`$, and Dobrowolski's bound absorbs the total error even when some individual $`h_j`$ are much smaller. Both signs of real exterior roots are covered by squaring. The location of each sign change and the total of their indices use the coefficients of the reciprocal factor itself.

## Recovering small measures with a growing number of real pairs

Fix $`\eta>0`$. The same asymptotic formula holds when $`r\le d^{1/2-\eta}`$. More generally it suffices that
```math
          \frac{r\log(2d)}{\sqrt d}=o(\log M)
```
along the sequence $`\log M\to0`$. We prove this with an angular bound independent of $`r`$ and a refinement of the derivative estimate near the endpoint.

Write $`m`$ for the number of distinct squared conjugates $`\alpha_i`$, so $`d\le m\le2d`$. Let $`s_i=\log|\alpha_i|`$ and $`z_i=e^{-|s_i|}\alpha_i/|\alpha_i|`$. Put $`\ell=\sum_i(s_i)_+\le2\log M`$. For every pair,
```math
 |\alpha_i-\alpha_j|\le
 \max(1,|\alpha_i|)\max(1,|\alpha_j|)\,|1-z_i\overline{z_j}|.
```
If both points are in the disk this follows from $`|1-z\bar w|^2-|z-w|^2=(1-|z|^2)(1-|w|^2)`$. If both are exterior, reflect both in the circle and use the same inequality. In the remaining case there is equality. The discriminant of the squared minimal polynomial thus gives $`-\sum_{i\ne j}\log|1-z_i\overline{z_j}|\le 2(m-1)\ell`$.

With $`\rho=1-1/m`$, sum the Taylor series of $`-\log|1-\rho z_i\overline{z_j}|`$ over all ordered pairs. Bound the diagonal by $`m\log m`$ and use $`|1-\rho w|\ge\sqrt\rho\,|1-w|`$ for $`|w|\le1`$ off the diagonal. Since $`\rho^m\ge1/4`$, the resulting energy bound is
```math
  \sum_{a=1}^m \frac{1}{a}
       \left|\frac{1}{m}\sum_{i=1}^m z_i^a\right|^2
  \ll \frac{\log(2m)+\ell}{m}.
```
Writing $`u_i=\alpha_i/|\alpha_i|`$, the difference between the averages of $`z_i^a`$ and $`u_i^a`$ is at most $`a\sum |s_i|/m=2a\ell/m`$ because the roots are units. Erdős–Turán through $`\lfloor\sqrt m\rfloor`$ and Cauchy–Schwarz give arc discrepancy $`O(\log(2d)/\sqrt d)`$ for the arguments of *all* squared roots when $`\log M\le1`$. Restoring common multiplicities does not change this bound. All real squared roots have argument zero, so their proportion $`r/d`$ is bounded by this discrepancy by shrinking an arc to zero. Removing them and normalizing the compact part therefore preserves the order of the discrepancy as $`d\to\infty`$. Layer integration now gives, with an absolute implied constant,
```math
 \sum_{j=1}^r\mu(\delta_j)
     =n\sum_{j=1}^r\tanh(h_j)+O\!\left(\frac{nr\log(2d)}{\sqrt d}\right).
```

For the refined derivative estimate put $`m_j=\mu(\delta_j)`$. In the upper bound use $`\mu(\delta_j e^t)-m_j\le(e^t-1)m_j\le2t m_j`$ for $`0<t\le1`$. In the upper bound on the reversed polynomial the corresponding increase is at most $`t m_j`$, since its mean starts at $`n-m_j`$ and the derivative with respect to log argument is at most the complementary mean, which decreases. With $`t=\min(1,\sqrt{r/m_j})`$ in both directions, the contribution of the positive roots is at most $`r(1+1/t)`$. Hence
```math
 |L_j-m_j|\ll r+\sqrt{r m_j},\qquad
 \left|\sum_{j=1}^r L_j-\sum_{j=1}^r m_j\right|
           \ll r^2+r\sqrt{\sum_{j=1}^r m_j}.
```

Under the displayed growth condition the sum of the means is asymptotic to $`n\log M`$. The error on the sum of the indices is then $`o(n\log M)`$, proving the claim. Dobrowolski's bound ensures the growth condition whenever $`r\le d^{1/2-\eta}`$ on a sequence of measures tending to one.

The exact checks cover 1,224 rational real-rooted polynomials, including repeated roots, and the Taylor indices and coefficient congruences through the seventh squaring of Lehmer's number. [PARI/GP verifier](verify_taylor_signs_of_salem_powers.gp).
