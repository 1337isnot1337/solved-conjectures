# An integral separation from primitive roots at the mean spacing

Let $`m`$ be the product of the primes at most $`x`$, and put $`n=\varphi(m)`$. For a degree-$`n`$ Salem number $`\lambda`$, match its $`n-2`$ unit-circle conjugates to any $`n-2`$ distinct primitive $`m`$th roots. Measure angular distance in turns along the shorter arc and let $`\sigma`$ be the root-mean-square distance with divisor $`n`$.

* For every fixed $`K`$, if $`n\sigma\le K`$ then $`\log\lambda\ge\log x-O_K(\sqrt{\log x}+\log\log x)`$. Such a match forces $`\lambda\ge x^{1-o(1)}`$.
* For every fixed $`B`$, if $`\lambda\le B`$ then $`n\sigma\ge c\sqrt{\log x}`$ for all sufficiently large $`x`$ depending on $`B`$, with an absolute $`c>0`$. This includes the optimal matching with the best choice of the omitted primitive roots.

The proof uses the nonzero integer resultant with the cyclotomic polynomial. A proof of Lehmer's conjecture through this estimate would also have to force small-measure polynomials into such an approximation, including degrees outside this sequence. Weak equidistribution of conjugates gives no estimate at this scale. [Bilu's equidistribution theorem](https://people.math.harvard.edu/~demarco/Math295/Bilu_equidistribution.pdf).

## A finite resultant inequality

Take any $`m\ge3`$, $`n=\varphi(m)`$, $`\theta=n/m`$, and put
```math
A=(\mathbb Z/m\mathbb Z)^\times,\qquad
\zeta_a=e^{2\pi i a/m},\qquad S_m=\sum_{p\mid m}\frac{\log p}{p-1}.
```
Let $`P`$ be an integer polynomial of degree $`n`$ coprime to $`\Phi_m`$. Match $`n-s`$ roots on the unit circle, counted with multiplicity, to distinct $`\zeta_a`$. Here $`s`$ is fixed, and the other roots are unrestricted. Write $`A'`$ for the matched indices and $`t_a`$ for their matched angles. Set
```math
D_a=m\|t_a-a/m\|_{\mathbb R/\mathbb Z},\qquad R=\max\left(1,\sqrt{\frac1n\sum_{a\in A'}D_a^2}\right).
```
An absolute $`C`$ and a constant $`C_s`$ depending only on $`s`$ give
```math
S_m\le \log M(P)+\log(2R)+C R\sqrt{\theta}+C_s .                    \tag{1}
```
For a primorial, Mertens' estimates give $`S_m=\log x+O(1)`$ and $`\theta\asymp1/\log x`$. If $`n\sigma\le K`$ then $`R\le1+K/\theta`$, giving the first assertion. At a fixed measure ceiling (1) implies $`R\ge c(\log x)^{3/2}`$ by taking $`c`$ sufficiently small. This proves the second assertion.

## Counting nearby primitive residues

For $`1\le j<m`$, put $`\rho_j=|A\cap(A+j)|/n`$. Counting residues avoiding both excluded classes at each prime gives
```math
\rho_j=\prod_{\substack{p\mid m\\p\nmid j}}\frac{p-2}{p-1},
\qquad \rho_j\le\theta\,\frac j{\varphi(j)},\qquad
\sum_{j\le J}\rho_j\le C\theta J\quad(1\le J\lt m).
```
A prime dividing $`m`$ but not $`j`$ contributes at most one to $`\rho_j/\theta`$, and a shared prime contributes $`p/(p-1)`$. Expanding $`j/\varphi(j)=\sum_{d\mid j}\mu^2(d)/\varphi(d)`$ proves the sum bound with the convergent product $`\prod_p(1+1/(p(p-1)))`$.

Write $`z_a=e^{2\pi i t_a}`$ and $`T=\lceil R/\sqrt\theta\rceil`$. We can assume $`T<m/4`$. Otherwise $`R\sqrt\theta\gg n`$ for large $`m`$, which already implies (1) since $`S_m\le\log m`$ and $`\varphi(m)\gg\sqrt m`$. For $`a\in A'`$, compare $`\log|\Phi_m(z_a)|`$ with the sum of the self term $`\log|z_a-\zeta_a|`$ and the derivative $`\log|\Phi_m'(\zeta_a)|`$. The difference is
```math
\sum_{b\in A,\ b\ne a}\log\left|\frac{z_a-\zeta_b}{\zeta_a-\zeta_b}\right|.
```
In a shell where the cyclic distance $`j`$ between $`a,b`$ satisfies $`J/2<j\le J`$, the number $`I`$ of ordered pairs is at most $`Cn\theta J`$. Summed over its pairs, $`D_a^2`$ costs at most $`2JnR^2`$. The triangle inequality bounds each comparison by $`\log(1+CD_a/J)`$. By Jensen and Cauchy–Schwarz, the shell sum is at most
```math
I\log\left(1+\frac C J\sqrt{\frac{2JnR^2}{I}}\right)
\le C n\theta J\log\left(1+\frac{CR}{J\sqrt\theta}\right).
```
The function $`u\log(1+c/\sqrt u)`$ increases for $`u>0`$. Summing over $`J=T,T/2,T/4,\ldots`$ down to the last nonempty shell gives $`O(n\theta T)`$ since $`\sum_{\ell\ge0}(1+\ell)2^{-\ell}<\infty`$.

## A Fourier estimate for distant primitive residues

On the cyclic group let $`K_T(j)=\cot(\pi j/m)`$ if the cyclic distance of $`j`$ from zero exceeds $`T`$, and zero otherwise. Its unnormalized Fourier multiplier satisfies
```math
|\widehat K_T(l)|\le C m\min\left(1,\frac1{T\|l/m\|_{\mathbb R/\mathbb Z}}\right)\quad(l\ne0),\qquad \widehat K_T(0)=0.
```
By oddness this is a sine sum. On $`1\le j\le m/2`$ the cotangent is nonnegative, decreasing, and at most $`Cm/j`$. Abel summation with the geometric-sum bound gives $`Cm/(T\|l/m\|)`$. For the uniform bound, first estimate the terms up to $`1/\|l/m\|`$ using $`|\sin(2\pi l j/m)|\le2\pi j\|l/m\|`$, then apply Abel summation to the tail.

The Fourier coefficient of $`1_A`$ at $`l`$ is the Ramanujan sum $`n\mu(d)/\varphi(d)`$ with $`d=m/\gcd(m,l)`$, by inclusion–exclusion. For $`d>1`$,
```math
\sum_{a=1}^{d-1}\min\left(1,\frac{1}{T\|a/d\|}\right)^2\le C d/T .
```
This follows by summing the reciprocal-square tail on either side of $`d/T`$, including $`d<T`$. Parseval for unnormalized convolution, with a factor $`1/m`$ on the frequency side, gives
```math
\|K_T*1_A\|_2^2\le \frac{Cmn^2}{T}\sum_{d\mid m}\frac{\mu(d)^2d}{\varphi(d)^2}
\le \frac{C m^2 n}{T}.
```
Multiplying the divisor sum by $`\theta`$ gives $`\prod_{p\mid m}(1+1/(p(p-1)))`$, bounded absolutely.

For a far pair put $`w=(z_a-\zeta_a)/(\zeta_a-\zeta_b)`$. Use $`\log|1+w|\le\Re w+|w|^2/2`$. Since $`\Re(1/(1-e^{iu}))=1/2`$, the part arising from $`\Re(z_a/\zeta_a-1)`$ is nonpositive. The other linear part sums to at most
```math
\frac C m\left(\sum_{a\in A'}D_a^2\right)^{1/2}\|K_T*1_A\|_2\le CnR/\sqrt T .
```
The quadratic terms sum to at most $`C\sum_aD_a^2\sum_{j>T}j^{-2}\le CnR^2/T`$. Together with the near shells this bounds the entire derivative comparison by $`Cn(1+R\sqrt\theta)`$.

## The integer resultant supplies the lower bound

Jensen's inequality gives
```math
\sum_{a\in A'}\log|z_a-\zeta_a|\le(n-s)\log(CR/m)+O_s(1)
```
for $`n\ge2s`$. The complete derivative product is the cyclotomic discriminant and has logarithm $`n(\log m-S_m)`$. Removing $`s`$ factors changes this logarithm by at most $`O_s(2^{\omega(m)}\log(2m))=o_s(n)`$. Indeed the cyclotomic Möbius product expresses $`|\Phi'_m(\zeta_a)|`$ as $`m`$ times at most $`2^{\omega(m)}-1`$ factors $`|1-\zeta_a^d|^{\pm1}`$ at proper divisors of $`m`$, with each base between $`1/m`$ and two. Also $`2^{\omega(m)}=m^{o(1)}`$ by the factorial lower bound for the product of distinct primes. [Cyclotomic discriminant formula, Neukirch, Chapter I, Section 10](https://web.math.ucsb.edu/~agboola/teaching/2021/fall/225A/neukirch.pdf).

For each remaining root $`z`$, $`|\Phi_m(z)|\le 2^n\max(1,|z|)^n`$. Their combined logarithms and $`n\log|\mathop{\mathrm{lc}}(P)|`$ cost at most $`n\log M(P)+sn\log2`$. The resultant is a nonzero integer, so
```math
0\le \log|\mathop{\mathrm{Res}}(P,\Phi_m)|=n\log|\mathop{\mathrm{lc}}(P)|+\sum_{P(z)=0}\log|\Phi_m(z)|.
```
Inserting the derivative, self and comparison bounds proves (1), absorbing $`O_s(\log m)/n`$ into $`C_s`$. This integrality argument applies to every splitting group, including the full symmetric action on reciprocal pairs.

## Angular projections in every signature

For primorial $`m`$, now take any degree-$`n`$ integer polynomial $`P`$ with nonzero constant term, coprime to $`\Phi_m`$, and match the angular projections of **all** its roots to $`A`$. Define $`\sigma,R`$ from those angular distances as before. Then
```math
n\sigma\le K\quad\Longrightarrow\quad \log M(P)\gg_K \log\log x,
\qquad
M(P)\le B\quad\Longrightarrow\quad n\sigma\ge c\sqrt{\log x}
```
for sufficiently large $`x`$ depending on the indicated constant. These assertions allow every conjugate to lie off the unit circle. The stronger estimate for Salem numbers above uses their two exceptional roots.

Put $`L=\lceil m/n\rceil`$. Every interval of $`L`$ consecutive residues contains at most $`CL/\log L`$ primitive residues for large $`x`$. Here is a short sieve proof uniform in the position of the interval. Take $`z=\lfloor L^{1/8}\rfloor`$ and $`G=\sum_{r\le z}\mu(r)^2/\varphi(r)`$. Then $`G\gg\log z`$ because $`\varphi(r)\le r`$ and squarefree integers have positive lower density, by the union bound over multiples of squares. Put $`y_r=\mu(r)/(\varphi(r)G)`$, and $`\lambda_d=d\sum_{k\le z/d}\mu(k)y_{dk}`$. Inversion gives $`\lambda_1=1`$ and $`y_r=\sum_{r\mid d,\ d\le z}\lambda_d/d`$. Also $`|\lambda_d|\le d`$: for squarefree $`d`$, the nonzero terms have $`(k,d)=1`$, giving $`|\lambda_d|\le d/\varphi(d)`$, and for other $`d`$ the weight vanishes. Since $`z<x`$, for primitive residues $`a`$ the sum $`\sum_{d\mid a,\ d\le z}\lambda_d`$ equals one. Summing its square over the interval gives the bound
```math
L\sum_{d,e\le z}\frac{\lambda_d\lambda_e}{[d,e]}
       +O\left(\left(\sum_{d\le z}|\lambda_d|\right)^2\right)
 =L\sum_{r\le z}\varphi(r)y_r^2+O(z^4)
 =L/G+O(\sqrt L).
```
Here $`[d,e]`$ denotes the least common multiple. The identity uses $`\sum_{r\mid d,\ r\mid e}\varphi(r)=\gcd(d,e)`$.

For a root of angular argument $`u`$ in radians, let $`t=|\log|\alpha||`$. Evaluating $`\Phi_m`$ at $`e^{t+iu}`$ bounds its absolute value at $`\alpha`$ from above by reciprocity. The total of these $`t`$ over the roots is at most $`2\log M(P)`$ since the leading and constant coefficients are nonzero integers. For $`t\ge1/n`$, the radial derivative is
```math
\partial_t\log|\Phi_m(e^{t+iu})|
 =\frac n2+\frac12\sum_{a\in A}
    \frac{\sinh t}{\cosh t-\cos(u-2\pi a/m)}
 \ll \frac m{\log L}.
```
Indeed for $`1/n\le t\le1`$ the summand is at most $`Ct/(t^2+v^2)`$ at angular distance $`v`$ from the evaluation point in radians. An arc of radius $`2^j t`$ contains at most $`C(2^j mt+L)/\log L`$ primitive residues by the interval bound. The central arc and successive doubled annuli therefore contribute at most $`Cm/\log L`$ in total. For $`t>1`$ the sum is $`O(n)`$.

Replace each root by the point at its angle and radius $`\exp(\min(t,1/n))`$. The total cost in the upper bound for the resultant logarithm from this replacement and the leading coefficient is at most $`C(n+m/\log L)\log M(P)`$. For a clipped point $`z_a`$, now put $`D'_a=m|z_a/\zeta_a-1|`$. Its root-mean-square is at most $`C(R+L)`$ by the triangle inequality. All near-shell estimates apply directly to $`D'_a`$. In the far linear estimate the part involving $`\Re(z_a/\zeta_a-1)`$ is now at most $`Cn\sum_a D'_a/m`$ in absolute value. Dividing by $`n`$, this costs $`C\theta(R+L)`$ and is absorbed by $`C\sqrt\theta(R+L)`$. The remaining linear and quadratic estimates apply as before with the new cutoff $`\lceil C(R+L)/\sqrt\theta\rceil`$, choosing the absolute constant to bound the new RMS. If any clipped point lies exactly at its matched primitive root, its radius must be one, so the original root would coincide as well, contrary to coprimality. The same observation holds for any other primitive root. We obtain
```math
S_m\le C+\log(2+R+L)+C\sqrt\theta(R+L)+C(1+L/\log L)\log M(P).
```
Here $`L\asymp\log x`$. At bounded $`n\sigma`$ the first three terms are $`o(\log x)`$, forcing $`\log M(P)\gg_K\log L`$. At bounded Mahler measure the final term is $`o(\log x)`$, forcing $`R\ge c(\log x)^{3/2}`$ just as before.
