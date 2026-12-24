# Counting integer cube pairs in a prime-period ideal

Let $`P`$ be the monic minimal polynomial of a nontorsion algebraic unit, $`d=\deg P`$, $`H=\log M(P)`$, $`L=\log(3d)`$. At an odd prime $`p`$ consider the additive group $`G=\mathbb Z[\zeta_p]/P(\zeta_p)\mathbb Z[\zeta_p]`$, of order $`R_p=|\mathop{\mathrm{Res}}(P,\Phi_p)|`$. Put $`m`$ independent binary coordinates at each of the $`p`$ sites. Write $`C_{p,m}`$ for the fraction of ordered pairs of these binary arrays having the same sum in $`G`$, where site $`j`$ contributes its coordinate sum times $`\zeta_p^j`$. This is an ordinary unweighted integer-point count in a cube of dimension $`2mp`$, divided by $`4^{mp}`$.

For every fixed integer $`r\ge2`$ there exist fixed $`m_r\ge1`$ and $`K_r,h_r>0`$ such that uniformly for $`0<H\le h_r`$ as $`d\to\infty`$, a proportion $`1-o(1)`$ of primes in $`[dL^{3r+1},2dL^{3r+1}]`$ satisfy

```math
       0\le \frac{\log(R_p C_{p,m_r})}{p}\le K_r H^r,\qquad
       -\frac{\log C_{p,m_r}}p=H+O_r(H^r).                         \tag{1}
```

One binary coordinate per site suffices for $`r=3`$, and two suffice for $`r=4`$. Each fixed precision in (1) uses an alphabet and a prime window chosen independently of the input polynomial. A positive uniform lower bound for the collision exponent would prove the Lehmer gap. The estimate in (1) determines its value near zero while leaving the possibility of such a sequence open. [One-layer binary estimate](biased-binary-differences-and-the-largest-polynomial-residue-class.md).

## The discrete covariogram of the cube

Let $`\Lambda`$ be the kernel of the map from $`\mathbb Z^{mp}`$ to $`G`$ given by the same sum. For an integer translation $`w`$ the overlap of the binary cube with its translate is $`\prod_i(2-|w_i|)_+`$, where $`u_+=\max(u,0)`$. Thus the numerator of $`C_{p,m}`$ is the sum of these overlaps over $`w\in\Lambda`$. Equivalently, put $`\chi(\zeta_p^j)=e^{2\pi i\theta_j(\chi)}`$ for an additive character of $`G`$, interpreting the argument as its residue class. Character orthogonality gives the exact nonnegative sum

```math
              R_p C_{p,m}
                  =\sum_{\chi\in\widehat G}\prod_{j=0}^{p-1}
                         \cos^{2m}(\pi\theta_j(\chi)).               \tag{2}
```

The trivial character contributes one. Formula (1) bounds the logarithm of the full sum in (2), including all nontrivial characters. The overlap formula uses closed-cube lattice points with their ordinary multiplicities. [Robins, *Fourier Analysis on Polytopes and the Geometry of Numbers*](https://doi.org/10.1090/stml/107).

## An integral comparison law for each order

We construct a bounded symmetric integer random variable $`U`$ of positive variance. Its characteristic function $`\psi(t)=\mathbb E e^{itU}`$ will be strictly positive for all real $`t`$. After standardization to variance one, its moments through degree $`2r-1`$ equal the standard Gaussian moments, its moment of degree $`2r`$ is strictly smaller, and its moment generating function satisfies

```math
                   \mathbb E e^{zU/\sqrt{\mathrm{Var}(U)}}
                         \lt e^{z^2/2}\qquad(z\in\mathbb R\setminus\{0\}).
```

Begin with the half-and-half mixture of the symmetric Gaussian quadrature laws on $`r`$ and $`2r+1`$ nodes for the standard normal law. Both have positive weights and integrate polynomials of degree through $`2r-1`$ exactly. The first rule has a strict deficit on the monomial of degree $`2r`$. Both strictly underestimate $`e^{zx}`$ for $`z\ne0`$. Indeed its Hermite interpolant at the quadrature nodes, taking both values and first derivatives, lies strictly below it away from the nodes by the positive even-order derivative remainder. Integrating the interpolant gives the quadrature value. The same argument on the monomial gives the asserted deficit. [Gaussian quadrature and exactness, NIST DLMF §3.5(v)](https://dlmf.nist.gov/3.5#v).

Round the nodes to a sufficiently fine common rational grid, preserving symmetry and existing equalities. Give the grid sites at distance at most $`r`$ steps from zero a small positive mass each, preserving symmetry. Restore exactly the moments of orders $`0,2,\ldots,2r-2`$ by varying the total masses of $`r`$ distinct absolute nodes of the higher-order rule. The matrix on squared nodes is Vandermonde, so the adjustments tend to zero with the rounding and added masses. These adjusted weights stay positive. The moment deficit persists. The strict moment generating function inequality also persists. Near zero, Taylor's formula uses the exact matching moments and a uniform strictly negative coefficient of degree $`2r`$ in the difference. On every compact interval away from zero use strictness and continuity, and at infinity use the uniform bound on the support. Scale the resulting grid law to integers, and call the integer random variable $`X`$. It has positive probabilities at the consecutive sites from $`-r`$ to $`r`$.

The difference of two independent copies of $`X`$ has nonnegative characteristic function $`\psi_0(t)=|\mathbb E e^{itX}|^2`$. Its standardized law still has all the matching moments and the strict deficit. This follows by squaring the moment generating function of the standardized $`X`$ at $`z/\sqrt2`$. Define

```math
                        \psi(t)=\psi_0(t)+\varepsilon(1-\cos t)^r .
```

The perturbation has Fourier support in $`[-r,r]`$, where the difference law has strictly positive probabilities. For sufficiently small $`\varepsilon>0`$ the Fourier coefficients are therefore nonnegative and still sum to one. The new law is symmetric and $`\psi`$ is strictly positive, including at multiples of $`2\pi`$. All moments through degree $`2r-1`$ are unchanged. The strict deficit and moment generating function inequality persist by the same Taylor, compactness and bounded support argument. This proves the construction.

For this fixed law there is an integer $`m=m_r`$ such that $`\cos^{2m}(t/2)\le\psi(t)`$ for all real $`t`$. Near zero the cosine power has quadratic loss $`mt^2/4`$, so first choose $`m>2\mathrm{Var}(U)`$. On the remainder of one period, $`\psi`$ has a positive minimum and $`|\cos(t/2)|`$ is bounded away from one. Increasing $`m`$ finishes the inequality. Consequently (2) bounds $`C_{p,m}`$ above by the zero-atom probability of $`\sum_j U_j\zeta_p^j`$ in $`G`$ for independent copies $`U_j`$. This comparison directly concerns the uniform integer cube.

## Two binary coordinates for fourth-order accuracy

Take a symmetric integer comparison digit $`U`$ with probabilities at the absolute values $`0,1,2,3,4`$ proportional respectively to $`2275,2824,604,56,1`$, with denominator $`5760`$. Its second, fourth and sixth moments are $`1,3,15`$. Its eighth, tenth, twelfth, fourteenth and sixteenth moments are $`205/2,864,17019/2,94823,2342073/2`$, strictly below their Gaussian counterparts. The ratio of successive even moments is at most $`16`$ by its support, whereas the Gaussian ratio from the sixteenth moment onward is at least $`17`$. Thus its moment generating function has the required strict inequality term by term. Put $`u=1-\cos t`$. The characteristic function satisfies the exact identity

```math
         \mathbb E e^{itU}-\cos^4(t/2)
                    =\frac{u^2(2-u)(30-u)}{720}\ge0 .
```

This digit has $`\psi(\pi)=0`$. The direct bound $`\psi(t)\ge\cos^4(t/2)\ge0`$ suffices for the product comparison in (2). Strict positivity was used above to choose $`m`$ by compactness. The [exact arithmetic check](verify_prime_period_cube_pairs.py) also compares direct word-pair and lattice-overlap counts in quadratic prime-period quotients.

## Matching moments in the stable companion

Write $`V=U/\sqrt{\mathrm{Var}(U)}`$, $`a=e^{-H}`$, $`\delta=\sqrt{1-a^2}`$ and $`s=\delta^2/a^2`$. The normalized real companion matrix of the strictly contracting roots satisfies $`AA^{\mathsf T}=I-\delta^2 vv^{\mathsf T}`$ for a unit $`v`$ and $`|\det A|=a`$. The one-step transition $`Y\mapsto AY+\delta Vv`$, applied to a standard Gaussian, has density divided by the original Gaussian density equal to

```math
       (1+s)^{1/2}e^{-z^2/(2(1+s))}\,\mathbb E e^{zV-sV^2/2},
                         \qquad z=\delta\,v^{\mathsf T}Y_{\rm out}/a^2 .
```

For Gaussian input digit $`Z`$ in place of $`V`$ this expression is identically one. For our digit its supremum is at most $`1+O_r(s^r)`$. To see this, subtract the two expectations and expand in $`z`$ near zero. At $`z^{2j}`$ with $`0\le j<r`$ the coefficient is $`O_r(s^{r-j})`$ by expanding $`e^{-sV^2/2}`$ and using the matched moments. The coefficient at degree $`2r`$ is strictly negative at $`s=0`$, hence bounded above by a negative constant for small $`s`$. The remainder is uniformly $`O_r(|z|^{2r+2})`$ on a fixed neighborhood, including for the Gaussian expectation. Shrink this neighborhood to absorb the remainder in the negative term. Substituting $`z=\sqrt s\,u`$ leaves $`s^r`$ times a bounded-above polynomial in $`u`$. On compact sets away from zero, strictness of the moment generating function inequality gives a ratio less than one for small $`s`$. At infinity the bounded digit support and the Gaussian quadratic decay give the same conclusion uniformly.

After $`n`$ transitions the density is at most $`(1+O_r(s^r))^n`$ times the standard Gaussian density by positivity of the transition. At the center of a component with word-sum probability $`w`$, its own density is $`w a^{-n}`$ times the initial Gaussian maximum. Hence $`w\le\exp(-n(H-O_r(H^r)))`$. Equal residues of integer words modulo $`P`$ give equal companion sums since $`P(A)=0`$, up to the common nonzero digit scaling and reversal of the order of the independent digits. Every single word-sum fiber modulo $`P`$ has the same upper bound. [Stable companion and Gaussian density argument](the-sharp-lehmer-bound-and-signed-polynomial-gcds.md#a-bound-on-the-largest-binary-word-fiber).

## Passing to the finite prime-period quotient

Set $`T=dL^{3r+1}`$, $`\tau=L^{-(3r+1)}`$. Except at a proportion tending to zero of primes in $`[T,2T]`$, one has $`|\log R_p/(p-1)-H|\le\tau`$. For a proof discard the at most $`d/2`$ marked orders of the subset estimate with cutoff $`2T`$. Apply it separately to each sign of the remaining exceptional primes. For their total weight $`N=\sum(p-1)`$ it gives

```math
                    \tau N\ll_r L\sqrt{dN}+dL .
```

Their number is $`O_r(dL^2/(T\tau^2)+dL/(T\tau))=O_r(L^{3r+3})`$. The prime number theorem gives $`\asymp_r dL^{3r}`$ primes in the interval. Dobrowolski's bound gives $`\tau+d\log p/p=o(H^r)`$ there. [Subset estimate (3)](only-unit-circle-conjugates-contribute-a-linear-exceptional-order-count.md#counting-the-low-norms). [Dobrowolski's lower bound](https://doi.org/10.4064/aa-34-4-391-401).

Let $`B\ge1`$ bound the absolute value of the integer comparison digits. Take

```math
       n=\min\left(p,\left\lfloor\frac{\log R_p-d\log(2Bp)}H\right\rfloor\right).
```

At the good primes $`n/p=1-o(H^{r-1})`$ and $`n>0`$. If two length-$`n`$ words have the same value in $`G`$, their difference polynomial $`F`$ satisfies $`F=PU+\Phi_p W`$ over $`\mathbb Z[X]`$. At a root $`\alpha`$ of $`P`$, any nonzero $`F(\alpha)`$ would have absolute norm at least $`R_p`$. But its degree at most $`n-1`$ and its absolute coefficient sum at most $`2Bp`$ bound that norm by $`(2Bp)^d e^{(n-1)H}<R_p`$. Thus coincidences of length-$`n`$ words in $`G`$ are exactly their coincidences modulo $`P`$. Consequently the largest atom for this initial block is at most $`\exp(-n(H-O_r(H^r)))`$. Convolution with the remaining independent digits preserves that upper bound. The character comparison and the trivial lower bound $`C_{p,m}\ge1/R_p`$ now prove (1). The same transfer works for the single binary layer via its own comparison digit.

In fact one prime per polynomial suffices for a gap criterion. The one-sided upper subset estimate holds at every prime in the window, including marked ones. Taking a singleton gives $`\log R_p/p\le H+O_r(L\sqrt{d/p}+dL/p)=H+o(1)`$ for bounded $`H`$. Thus a uniform $`\eta>0`$ and even one prime per input with $`C_{p,m_r}\le e^{-\eta p}`$ would give $`H\ge\eta-o(1)`$. Conversely (1), after decreasing $`h_r`$ if needed, supplies that cube estimate at almost every test prime under a uniform positive Mahler gap. Finite degrees are covered by Northcott's theorem. Equivalently the missing estimate is an exponential upper bound for this unweighted fraction of pairs, uniform in the polynomial. [All-subsets upper estimate](the-median-cyclotomic-resultant-at-the-degree-of-the-input.md#a-bound-uniform-over-subsets-of-orders).
