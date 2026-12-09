# Which degrees support at least one slow binary multiplier?

For an odd prime $`p`$ let $`n=\lceil\log_2p\rceil`$ and let $`S_n(x)`$ consist of the binary subset sums of $`1,x,\ldots,x^{n-1}`$ in $`\mathbb F_p`$. The first relation degree is the least $`j\ge1`$ at which a degree-$`j`$ polynomial with integer coefficients of absolute value at most $`3^j`$ vanishes at $`x`$. Fix $`0<\gamma<1`$. Let $`a_d(\gamma)`$ be the limiting dyadic prime mean of the number of multipliers of order above $`n`$, support at most $`p^\gamma`$, and first relation degree exactly $`d`$.

The fixed-degree census identifies $`a_d(\gamma)`$ with the number of monic irreducible nontorsion unit polynomials $`P`$ of degree $`d`$ for which $`s(P)<\gamma\ln2`$. Here $`s(P)=\lim_{N\to\infty}N^{-1}\ln |S_N(\alpha)|`$ at any complex root $`\alpha`$, using ordinary binary sums in $`\mathbb Q(\alpha)`$. The strict inequality is part of the census. [Fixed-degree identity (1)](counting-low-support-multipliers-of-each-first-relation-degree.md)

Put $`\mathcal D_\gamma=\{d:a_d(\gamma)\ge1\}`$. Then $`\mathcal D_\gamma`$ contains **every positive multiple of each of its members**. This determines its lower Abel density exactly from its finite divisibility tests. For sufficiently large support cutoffs an explicit family of trinomials also gives $`a_d(\gamma)\ge2d-O_\gamma(1)`$ at every large degree.

## Extracting roots without changing degree

Suppose $`d\in\mathcal D_\gamma`$, witnessed by $`\alpha`$, and put $`E=\mathbb Q(\alpha)`$. If either $`\alpha`$ or $`-\alpha`$ is a $`q`$th power in $`E`$ for a prime $`q`$, take such a root $`\eta\in E`$. Then $`\mathbb Q(\eta)=E`$, and $`\eta`$ is a nontorsion algebraic unit since $`\eta^q=\pm\alpha`$ is a nontorsion unit. Its absolute logarithmic height is $`h(\alpha)/q`$. Complementing odd-position digits gives $`s(-u)=s(u)`$. Splitting a length-$`qN`$ word by exponents modulo $`q`$ gives $`|S_{qN}(\eta)|\le |S_N(\eta^q)|^q`$. Consequently $`s(\eta)\le s(\alpha)`$.

Repeat the extraction. Northcott finiteness in the fixed degree and bounded height, together with strict height decrease, gives a final unit $`u`$ of degree $`d`$ with $`s(u)<\gamma\ln2`$. Neither sign is a prime power in $`E`$ in the sense of a $`q`$th power of an element of $`E`$. Capelli's binomial criterion gives irreducibility of $`T^m-u`$ over $`E`$ for every $`m\ge1`$. Its additional obstruction at $`4\mid m`$ would require $`u=-4c^4`$, making $`-u=(2c^2)^2`$. [Capelli's criterion, Theorems 8.1–8.2](https://arxiv.org/pdf/0904.3057#page=27)

For $`z^m=u`$ we therefore have $`[\mathbb Q(z):\mathbb Q]=dm`$. The powers $`1,\ldots,z^{m-1}`$ are independent over $`E`$. The same residue-class decomposition now gives $`|S_{mN}(z)|=|S_N(u)|^m`$. Hence
```math
           s(z)=s(u)<\gamma\ln2,\qquad dm\in\mathcal D_\gamma
                     \quad\text{for every }m\ge1.                        \tag{1}
```

## The lower Abel density

For $`T\ge1`$, let $`A_T`$ be the ordinary density of the union of $`d\mathbb N`$ for $`d\in\mathcal D_\gamma`$, $`d\le T`$. This finite periodic density is given by inclusion–exclusion, with an intersection indexed by $`d_1,\ldots,d_j`$ contributing $`1/\mathrm{lcm}(d_1,\ldots,d_j)`$. The empty list gives zero. Then
```math
 \liminf_{r\uparrow1}(1-r)\sum_{j\ge1}r^{j-1}\mathbf1_{\mathcal D_\gamma}(j)
 =\liminf_{Y\to\infty}\frac{|\mathcal D_\gamma\cap[1,Y]|}{Y}
 =\lim_{Y\to\infty}\frac1{\ln Y}\sum_{j\le Y}\frac{\mathbf1_{\mathcal D_\gamma}(j)}j
 =\lim_{T\to\infty}A_T.                                                  \tag{2}
```
Indeed (1) makes $`\mathcal D_\gamma`$ the union of precisely these sets of multiples. The Davenport–Erdős theorem gives the last two equalities, including existence of the logarithmic density. Every finite periodic subunion also lower-bounds the lower Abel limit by its own density. [Davenport and Erdős, On sequences of positive integers, section 2](https://www.renyi.hu/~p_erdos/1936-04.pdf#page=2)

For the reverse Abel bound, denote the power series on the left by $`U(r)`$ including its factor $`1-r`$. For $`Y\ge2`$ integrate $`U(e^{-t})\,dt/t`$ on $`[1/Y,1]`$. Replacing $`(e^t-1)/t`$ by one costs $`O(1)`$ in the integral since the pointwise error is $`O(t)`$ and $`\sum_{j\ge1}e^{-tj}\le1/t`$. Termwise integration gives $`\sum_{j\ge1}\mathbf1_{\mathcal D_\gamma}(j)(e^{-j/Y}-e^{-j})/j`$. The terms $`j>Y`$ have bounded sum, and replacing $`e^{-j/Y}`$ by one at $`j\le Y`$ costs at most one. Dividing by $`\ln Y`$ proves that the logarithmic average of the Abel means tends to the logarithmic density. Their lower limit is at most that value, proving (2). The formula requires no existence assertion for an ordinary or Abel density.

There is an unconditional upper bound in the low band. Let $`\theta=1.324717957\ldots`$ be the real root of $`T^3-T-1`$, and put
```math
 A_2(h)=\tfrac12\ln\!\left(\frac{\sum_{j\in\mathbb Z}e^{-j^2/2}}
                                      {\sum_{j\in\mathbb Z}e^{-j^2e^{4h}/2}}\right).
```
If $`\gamma\le A_2(\ln\theta)/\ln2=0.40331509\ldots`$, then every occupied degree is even and the upper Abel limit is at most $`1/2`$. Indeed the reflected Gaussian estimate gives $`s(P)\ge A_2(\ln M(P))`$ at fixed $`P`$, by letting the word length tend to infinity. The function $`A_2`$ is increasing, and Smyth's theorem gives $`M(P)\ge\theta`$ for every nonreciprocal nontorsion unit polynomial. Such a polynomial therefore cannot pass the strict support cutoff. A reciprocal irreducible nontorsion unit polynomial of odd degree would have a root in $`\{1,-1\}`$. For the decimal, each theta sum truncated at $`|j|\le10`$ has tail at most $`2e^{-121/2}/(1-e^{-23/2})`$. Conversely $`s(\theta)\le\ln\theta`$ since $`M(T^3-T-1)=\theta`$. For $`\gamma>\log_2\theta=0.40568523\ldots`$, (1) includes all multiples of three, so the occupied odd degrees alone have lower density at least $`1/6`$. [Gaussian estimate](how-many-multipliers-can-have-binary-support-below-the-lehmer-number-threshold.md#finding-one-label-before-preserving-every-endpoint) · [Smyth's nonreciprocal lower bound](https://doi.org/10.1112/blms/3.2.169)

## A cutoff where all large degrees have many multipliers on average

Write $`m(F)=\ln M(F)`$ for logarithmic Mahler measure, using the torus integral for a multivariable polynomial. Then
```math
 \gamma>\gamma_*=\frac{m(1+X+Y)}{\ln2}=0.4660856399\ldots
 \quad\Longrightarrow\quad a_d(\gamma)\ge2d-O_\gamma(1).                                    \tag{3}
```
This holds at every sufficiently large $`d`$. In particular the ordinary and Abel densities of $`\{d:a_d(\gamma)\ge k\}`$ are both one for every fixed $`k`$. [Smyth's measure calculation, Example 5](https://doi.org/10.1017/S0004972700006894)

Consider $`T^d+\varepsilon T^j+\varepsilon'`$ for $`1\le j<d`$, $`\varepsilon,\varepsilon'\in\{1,-1\}`$. Write $`g=\gcd(d,j)`$, $`v=d/g`$, $`u=j/g`$. For $`v>2`$ the coprime trinomial with exponents $`v,u,0`$ is nonreciprocal. By the Ljunggren–Tverberg factorization theorem, absence of a cyclotomic factor in that trinomial gives irreducibility even after composition with $`T^g`$. A unit-circle zero $`z`$ forces the three signed summands to form an equilateral triangle, so $`z^u,z^v\in\mu_6`$ and $`z\in\mu_6`$ by coprimality. The real choices $`\pm1`$ cannot vanish. At a specified primitive third or sixth root, at most one sign pair can vanish: two different sign pairs would force $`z^u`$ real, in which case three signed unit summands cannot sum to zero. Complex conjugation handles the other root of each order. Thus at least two sign choices give distinct irreducible nontorsion unit polynomials for each such middle exponent. [Ljunggren's classification, Lemma 4.1(a,b)](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/0C82118581459F6857846D6BA21018C1/S1461157014000436a.pdf#page=10) · [Tverberg's proof](https://doi.org/10.7146/math.scand.a-10599)

The shortest nonzero integer relation between $`u`$ and $`v`$ has supremum norm $`v`$. Boyd–Lawton convergence thus gives $`m(T^v+\varepsilon T^u+\varepsilon')\to m(1+X+Y)`$ uniformly over the four signs and all reduced pairs as $`v\to\infty`$. Composing with a power leaves Mahler measure unchanged. Since $`s(P)\le m(P)`$ by the power-order lattice bound, the two irreducibles qualify for (3) whenever $`v>V_\gamma`$. For each $`v\le V_\gamma`$ there are at most $`\varphi(v)`$ middle exponents with that reduced denominator, giving $`O_\gamma(1)`$ excluded middles uniformly in $`d`$. Counting the rest proves (3). This argument gives no conclusion at $`\gamma=\gamma_*`$. [Lawton's theorem](https://www.sciencedirect.com/science/article/pii/0022314X8390063X) · [Native support bound](counting-low-support-multipliers-of-each-first-relation-degree.md#why-one-degree-at-a-time-suffices-for-lehmer)
