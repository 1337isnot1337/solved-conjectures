# How interleaved power strides mix all prime-power lifts

Write $`Q=\ln p`$ and $`F(Q)=(\ln(4+Q)/\ln\ln(4+Q))^3`$. There is a set of primes whose complement in each dyad $`[X,2X]`$ has size $`X^{o(1)}`$ with the following property. Fix $`\ell\ge1`$. For every sufficiently large retained prime, every $`x\in\mathbb F_p^\times`$ of order greater than $`\sqrt p`$, every commutative local ring $`A`$ of cardinality $`p^\ell`$ with residue field $`\mathbb F_p`$, and every unit $`\beta`$ of residue $`x`$ generating $`A`$ over the integers, put $`X_N=\sum_{i<N}B_i\beta^i`$ for independent fair bits. There are positive constants $`c_\ell,C_\ell`$ such that, for $`N\ge C_\ell QF(Q)`$,
```math
 \max_{a\in A}\left|p^\ell\Pr(X_N=a)-1\right|
      \le \exp[-c_\ell(\ln Q)^2].                                      \tag{1}
```
Thus every prescribed value occurs as the endpoint of an ordinary binary word. In particular, take $`A=\mathbb Z[\epsilon]/(p,\epsilon)^r`$, where $`r\ge2`$ is fixed, $`\ell=r(r+1)/2`$ and $`\beta=a+\epsilon`$ for any representative $`a`$ of $`x`$. For arbitrary $`G\in\mathbb F_p[Z]`$ of degree below $`r`$, some binary polynomial $`B`$ in these same $`N`$ sites satisfies
```math
        B(a+pz)=p^{r-1}G(z)\pmod {p^r}\qquad(z\in\mathbb Z).          \tag{2}
```
Indeed prescribe its endpoint to be $`\sum_{i<r}g_i p^{r-1-i}\epsilon^i`$, where $`g_i`$ are the coefficients of $`G`$. For $`r=2,G=1`$ this is an ordinary subset whose sum at $`x`$ is zero modulo $`p`$ and whose sum at **every** lift is $`p\bmod p^2`$. [The finite jet ring and Hasse coefficients](one-signed-collision-failing-at-every-lift.md#prescribing-the-leading-difference-on-a-residue-class)

## One stride supplies its own independent blocks

For $`j`$ prime to $`p`$, the element $`\beta^j`$ still generates $`A`$. In the subring $`\mathbb Z[\beta^j]`$ the kernel of reduction to $`\mathbb F_p`$ is nilpotent and every element of nonzero residue is a unit. The equation $`Z^j=\beta^j`$ has a unique root of residue $`x`$ in this subring by successive lifting through the nilpotent ideal: its derivative at that residue is a unit. Uniqueness in $`A`$ identifies this root with $`\beta`$.

Let $`g_j`$ be the infimum of $`\ln2`$ and the native binary atom rates $`I(H(P))`$ over monic irreducible nontorsion unit polynomials $`P`$ of degree at most $`\lfloor Q\rfloor`$ with $`P(x^j)=0\bmod p`$. Here $`H(P)=\ln M(P)`$ and $`I(H)\gg\min(H,1)`$. Suppose $`\varphi(\mathop{\mathrm{ord}}_p(x^j))>Q`$. The evaluation-lattice bound applied to $`\beta^j`$ with slope parameter $`w=\ell`$ supplies a width $`t\ll_\ell Q/g_j`$ such that, for every positive integer $`b`$,
```math
     \sum_{\chi\in\widehat A}
       \left|\mathbb E\chi\!\left(\sum_{v\lt t} B_v\beta^{jv}\right)\right|^{2b}
                 \le (1-e^{-c_\ell b})^{-t}.                          \tag{3}
```
This is the character moment in its proof, prior to estimating the collision probability. [Local-ring filtration and Gaussian bound (3)](precision-two-at-every-high-order-multiplier.md#dispersion-across-consecutive-binary-blocks)

The first $`jt`$ consecutive sites partition into $`j`$ independent lanes $`i+jv`$. Multiplication by $`\beta^i`$ permutes the additive characters. Hölder on these lanes and (3) with $`b=j`$ give $`p^\ell\Pr(X_{jt}=X'_{jt})\le(1-e^{-c_\ell j})^{-t}`$, for an independent copy $`X'`$. At twice that width, Fourier inversion and Cauchy–Schwarz on the nontrivial characters give
```math
 \max_{a\in A}|p^\ell\Pr(X_{2jt}=a)-1|
        \le p^\ell\Pr(X_{jt}=X'_{jt})-1 .                             \tag{4}
```
Any additional independent bits preserve this bound. It remains to find a stride for which $`t`$ decreases by the factor used in interleaving.

## Keeping track of the roots at a common prime ideal

On $`X\le p\le2X`$ write $`Q_0=\ln(2X)`$, $`K=\lceil(\ln Q_0)^2\rceil`$ and consider the primes in $`[K,2K]`$. A stride $`j`$ is bad at $`x`$ if some marked $`P`$ in the definition of $`g_j`$ has $`H(P)<c j/F(Q_0)`$, for a sufficiently small absolute $`c`$. All candidate polynomials for the whole dyad lie in a catalogue of size $`\exp(o(Q_0))`$: the degree is at most $`Q_0`$ and the height at most $`2cK/F(Q_0)=o(1)`$. The Dubickas–Konyagin bound through degree $`D`$ and log measure $`H`$ has logarithm $`O(DH+\sqrt D+\ln(2D))`$ in this range. [Dubickas and Konyagin, inequality (5)](https://matwbn.icm.edu.pl/ksiazki/aa/aa86/aa8643.pdf#page=4)

Take all candidates $`P_0,P_1`$ and strides $`k,j`$. Over the roots $`\gamma`$ of $`P_0(T^k)`$ and $`\rho`$ of $`P_1(T)`$, form the product of $`\gamma^j-\rho`$ **omitting each zero factor**. The empty product is one. Galois invariance and integrality make it a nonzero rational integer. Its logarithmic absolute value is polynomial in $`Q_0`$: there are at most $`2KQ_0^2`$ factors, $`|\gamma|^k\le e^{H(P_0)}`$, $`|\rho|\le e^{H(P_1)}`$ and $`j/k\le2`$. Remove the prime divisors in this dyad for all choices. This costs at most $`\exp(o(Q_0))`$ primes.

At a retained prime, if any stride $`k`$ is bad, choose one such $`P_0`$. Fix a prime in a common splitting field over $`p`$. Some root $`\gamma`$ of $`P_0(T^k)`$ reduces there to $`x`$, since $`P_0(x^k)=0`$ and the polynomial is monic. For every other bad stride $`j`$ choose a marked $`P_1`$ and one of its roots $`\rho`$ reducing at this **same prime** to $`x^j`$. The omitted-prime test gives $`\gamma^j=\rho`$. It applies even when a different pair of conjugates already agrees. The single nontorsion unit $`\gamma`$ now has degree $`d\le2KQ_0`$. By Dobrowolski, $`H(\gamma)\ge c_0/F(Q_0)`$ with absolute $`c_0>0`$. [Dobrowolski's bound](https://doi.org/10.4064/aa-34-4-391-401)

There is an integer $`N_\gamma\le2d^3`$ such that $`\mathbb Q(\gamma^j)=\mathbb Q(\gamma)`$ whenever $`\gcd(j,N_\gamma)=1`$. To see this, choose among all power fields one $`L=\mathbb Q(\gamma^s)`$ of minimal degree. Taking common multiples shows that $`L`$ is contained in every power field. For $`e=[\mathbb Q(\gamma):L]`$, the relative norm of $`\gamma`$ equals $`\gamma^e\zeta`$ with $`\zeta`$ a root of unity in $`\mathbb Q(\gamma)`$. Indeed each conjugate over $`L`$ has the same $`s`$th power. The order $`w`$ of the roots of unity in this number field satisfies $`w\le2d^2`$, since $`\varphi(w)\le d`$. Thus $`\gamma^{ew}\in L`$ and Bézout gives the assertion with $`N_\gamma=ew`$. For primes $`j\nmid N_\gamma`$, equality of the fields gives $`H(\gamma^j)=jH(\gamma)`$. [Power fields and torsion divisors](how-often-a-power-orbit-returns-to-a-slow-binary-multiplier.md)

Taking $`c<c_0`$, only prime divisors of $`N_\gamma`$ can be bad. There are $`O(\ln Q_0/\ln K)`$ of them in the interval, which contains $`\gg K/\ln K`$ primes. If there was no bad stride, every prime in the interval is already available. At a good stride $`g_j\gg j/F(Q_0)`$ and $`t\ll_\ell QF(Q)/j`$. Since $`\mathop{\mathrm{ord}}_p(x^j)>\sqrt p/(2K)`$, the totient exceeds $`Q`$ for large $`p`$. In (4) the error is $`O_\ell(t e^{-c_\ell j})`$ and $`j\ge(\ln Q_0)^2`$. This proves (1).

## A bound using heights at the specified multiplier

The same argument can adapt to a measured height above the Dobrowolski floor. Fix $`0<\tau<1`$, $`\ell`$ and $`B>0`$. There are constants $`C_0,C_1`$ such that the following holds outside at most $`O_{\ell,B,\tau}(X^\tau)`$ primes in each sufficiently large dyad. At a retained prime and high-order $`x`$, let $`h_x`$ be the minimum of 1 and of the logarithmic Mahler measures of marked monic irreducible nontorsion units of degree at most $`C_0 Q\ln(2Q)`$. Uniformly in $`x,A,\beta`$,
```math
 \max_{a\in A}|p^\ell\Pr(X_N=a)-1|\le Q^{-B}
 \quad\text{for}\quad N\ge C_1Q\max\{h_x^{-1},\ln(2Q)\}.              \tag{5}
```
In particular the width is $`O_{\ell,B,\tau}(Q/h_x)`$ for $`h_x\le1/\ln(2Q)`$.

Use instead $`K=\lceil C_2\ln Q_0\rceil`$, with $`C_2`$ sufficiently large in terms of $`\ell,B`$. Include only candidate polynomials of height at most a fixed $`\eta>0`$. The same product count and the catalogue estimate exclude at most $`\exp[O(\eta Q_0+\sqrt{Q_0}+\ln Q_0)]`$ primes, at most $`X^\tau`$ on choosing $`\eta`$ small enough. For each mark declare a stride bad if it has a candidate of height below $`\min(\eta,jh_x/2)`$. The single root $`\gamma`$ constructed from one bad stride has degree at most $`2KQ_0\le C_0Q\ln(2Q)`$ and hence height at least $`h_x`$. Once again only the prime divisors of $`N_\gamma`$ can be bad. Taking $`C_2`$ also larger than the absolute divisor-count constant leaves a good prime in the interval. For this prime $`g_j\gg\min(\eta,jh_x)`$, so $`jt\ll_{\ell,\tau}Q\max\{h_x^{-1},K\}`$. Dobrowolski at the degree cutoff gives $`h_x^{-1}=O(F(Q))`$. In (4), $`t=Q^{1+o(1)}`$ as an upper bound and $`C_2`$ can ensure $`t e^{-c_\ell j}\le Q^{-B}/2`$. This proves (5).
