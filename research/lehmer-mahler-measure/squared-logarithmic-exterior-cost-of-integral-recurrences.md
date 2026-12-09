# A squared logarithmic lower bound for the exterior weights of an integral Salem recurrence

Let $`\theta=e^h`$ be a Salem number. Suppose a finite complex measure $`\mu`$ on the unit circle, of total variation $`M`$, satisfies
```math
 f(n)=ae^{nh}+be^{-nh}+\int z^n\,d\mu(z)\in\mathbb Z
 \qquad(n\in\mathbb Z),\qquad a\ne0 .
```
There is an absolute constant $`C`$ such that, writing $`L=\ln(1/h)`$,
```math
 L\ge C(1+M)\quad\Longrightarrow\quad
 \ln(1+|ab|)\ge\frac{L^2}{4096(1+M)} . \tag{1}
```
Thus for bounded compact variation the required exterior product grows faster than every fixed power of $`1/h`$. The measure may include arbitrarily many roots of unity or a continuous component. A uniform Salem gap would still require control of these weights and the compact variation for a representation at each relevant source.

## An integer filter at a specified measure

For an integer $`k\ge2`$, put $`s=2k^2`$ and $`N=(2k)^6`$. There is a nonzero polynomial $`F`$ of degree below $`N`$, with coefficients in $`\{0,1,-1\}`$ and at most $`2s`$ nonzero terms, satisfying
```math
 (T-1)^k\mid F(T),\qquad
 \int |F|\,d|\mu|\le4\sqrt{s}\,M,\qquad
 |F(e^t)|\le \frac{2s}{k!}e^{N|t|}(N|t|)^k\quad(t\in\mathbb R). \tag{2}
```
Choose uniformly an $`s`$-element subset $`A`$ of the sites $`0,\ldots,N-1`$. Center its generating polynomial by subtracting $`(s/N)\sum_{j=0}^{N-1}z^j`$. For $`|z|=1`$ the expected squared modulus equals $`s(N-s)/(N-1)`$ times the mean squared distance of the population values $`1,z,\ldots,z^{N-1}`$ from their mean, by the variance formula for sampling without replacement. It is at most $`2s`$. Consequently at least half the subsets have squared norm at most $`4sM`$ in $`L^2(|\mu|)`$, including all subsets when $`M=0`$.

The $`k`$ power sums of orders $`0,\ldots,k-1`$ take at most $`(2s)^kN^{k(k-1)/2}`$ different joint values. Half the number of subsets is at least $`(N/s)^s/2`$. Writing $`u=\ln(2k)`$, the logarithm of the first bound is at most $`(3k^2-k)u`$ while the logarithm of the second is at least $`8k^2u-\ln2`$. Two different subsets satisfying the norm bound therefore have the same power sums. The difference $`F`$ of their polynomials vanishes at one to order at least $`k`$, by the successive Euler derivatives $`T\,d/dT`$. The centering terms cancel. The triangle and Cauchy–Schwarz inequalities give the integral bound, and Taylor's remainder for each surviving exponential gives the last bound in (2).

## Retaining the expanding mode

The real one-mode estimate for integral moments gives $`L\le48K`$ whenever the nonzero expanding coefficient and the compact variation are both bounded in modulus by $`K\ge1`$ and all nonnegative moments are integers. Indeed its explicit real case gives $`h>1/(2000 C_1\lceil4e^{4\pi K}\rceil^2)`$ with $`C_1=24\cdot2^8\cdot18`$, and $`8\pi+\ln(50000C_1)\lt48`$. The nonnegative moments of a contracting weight are those of its weight times the Poisson probability at the contracting root. [Integer moments with finitely many rotating expanding conjugates](integer-moments-with-finitely-many-rotating-expanding-conjugates.md).

Choose $`k=\lfloor L/[1024(1+M)]\rfloor`$ and take $`C`$ large enough that $`k\ge2`$. The degree $`d`$ of $`\theta`$ exceeds $`(2L)^6`$ for sufficiently large $`L`$ uniformly in $`\theta`$. Indeed $`h`$ is its logarithmic Mahler measure. Dobrowolski's inequality $`h\gg(\ln\ln d/\ln d)^3`$ in large degree implies $`L=O(1+\ln\ln d)`$. Bounded degrees are covered by finiteness of monic integer polynomials of bounded degree and bounded Mahler measure. [Dobrowolski, *On a question of Lehmer and the number of irreducible factors of a polynomial*](https://doi.org/10.4064/aa-34-4-391-401).

In particular $`N\le(2L)^6\lt d`$, so $`F(\theta)\ne0`$. Also $`\ln N=O(\ln L)`$, and (2) gives $`|F(e^{\pm h})|\le e^{-kL/2}`$ once $`L`$ exceeds an absolute threshold.

If $`b\ne0`$, translate the integer sequence by the nearest integer to $`\ln|b/a|/(2h)`$. Its two exterior coefficients now have modulus at most $`e^{h/2}\sqrt{|ab|}`$. If $`b=0`$, a negative shift can put $`|a|`$ below one. The translated measure has the same total variation measure $`|\mu|`$, so the same filter applies. These translations use the bilateral integer hypothesis.

Suppose $`\ln(1+|ab|)\le kL/2`$. Apply $`F(S)`$, where $`S`$ shifts the index by one. The filtered moments are integers, the two exterior coefficients have modulus at most one, and the expanding coefficient is nonzero. The new compact measure has variation at most $`4\sqrt{s}\,M`$. Absorb the contracting coefficient and apply the real one-mode estimate with $`K=1+4\sqrt{s}\,M`$. This gives $`L\le48(1+4\sqrt2\,kM)`$, contradicting the choice of $`k`$ for large $`L`$. Finally $`k\ge L/[2048(1+M)]`$, giving (1).

For an arbitrary real base $`e^h>1`$, the same finite argument applies whenever its algebraic degree is at least $`(2k)^6`$ or the base is transcendental. This is where the proof uses the Salem hypothesis to obtain an unconditional degree bound.

## A fixed number of expanding conjugates

Let $`\alpha`$ be an algebraic unit whose distinct conjugates outside the closed unit disk are exactly $`\beta_1,\ldots,\beta_r`$, with $`1\le r\le R`$ and $`h=\max_j\ln|\beta_j|`$. Suppose that for all nonnegative integers $`n`$,
```math
 \sum_{j=1}^r a_j\beta_j^n+\int z^n\,d\mu(z)\in\mathbb Z,
 \qquad a_j\ne0,\qquad M=\|\mu\|_{\mathrm{TV}},\qquad A=\sum_j|a_j|.
```
There are positive constants $`c_R,C_R'`$ depending only on $`R`$ such that for $`L=\ln(1/h)`$,
```math
 L\ge C_R'(1+M)\quad\Longrightarrow\quad
 \ln(1+A)\ge c_R\,L^2/(1+M). \tag{3}
```
Here $`M`$ includes the variation of the compact measure after absorbing any contracting terms via their Poisson measures. This one-sided hypothesis on the moments avoids the translation used to obtain the product in (1).

Put $`\epsilon=h^{1/(R+1)}`$. Simultaneous Dirichlet approximation to the $`r`$ angles gives an integer $`1\le m\ll_R\epsilon^{-R}`$ for which each principal logarithm $`t_j=\log(\beta_j^m)`$ has modulus $`O_R(\epsilon)`$, since $`mh\ll_R\epsilon`$. Among the groups of equal powered bases choose one of maximal modulus, indexed by $`J`$. At some offset $`0\le b\lt m`$ its aggregated coefficient $`\sum_{j\in J}a_j\beta_j^b`$ is nonzero. Within that group the original bases differ by distinct $`m`$th roots of unity, and the full set of offsets gives their discrete Fourier transform up to a nonzero factor at each offset. All surviving grouped coefficients have total modulus at most $`Ae^{mh}`$. Pass to the progression $`mn+b`$. Twisting and pushing the measure forward under $`z\mapsto z^m`$ gives variation at most $`M`$.

Choose $`k=\lfloor\delta_R L/(1+M)\rfloor`$ for a sufficiently small positive constant $`\delta_R`$. With $`C_R'`$ large we have $`k\ge2`$. Write $`d`$ for the degree of $`\alpha`$. Its logarithmic Mahler measure is at most $`Rh`$, so the same Dobrowolski bound gives $`d/R>(2L)^6`$ for large $`L`$ depending on $`R`$. Every $`\beta_j^m`$ has degree at least $`d/R`$, since any conjugate with the same $`m`$th power has modulus $`|\beta_j|>1`$ and there are at most $`R`$ such conjugates. The integer filter (2) for the pushed measure therefore retains every surviving group. Taylor's estimate in (2) holds for complex $`t`$ by the integral remainder. With $`N=(2k)^6`$ it gives
```math
 |F(\beta_j^m)|\le \exp[-kL/(2(R+1))]
```
once $`L`$ is large in terms of $`R`$. If $`\ln(1+A)\le kL/[4(R+1)]`$, the filtered expanding terms have total amplitude at most one. The filtered compact variation is at most $`4\sqrt2\,kM`$. The largest surviving logarithmic modulus is $`h'=mh`$, and satisfies $`\ln(1/h')\ge L/(R+1)-O_R(1)`$. The rotating-mode estimate for integral moments gives $`\ln(1/h')\ll_R 1+kM`$. Taking $`\delta_R`$ sufficiently small contradicts this inequality for large $`L`$. The floor in $`k`$ then gives (3). [Integer moments with finitely many rotating expanding conjugates](integer-moments-with-finitely-many-rotating-expanding-conjugates.md).
