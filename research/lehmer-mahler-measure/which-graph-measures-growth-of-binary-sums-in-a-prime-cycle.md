# Which graph measures growth of binary sums in a prime cycle?

Start at zero in $`\mathbb F_p`$ and at every step choose one of the maps $`z\mapsto xz`$ and $`z\mapsto xz+1`$, for $`x\ne0`$. The vertices reachable in exactly $`n`$ forward steps in this directed affine Schreier graph are precisely the binary sums $`S_n=\{\sum_{i=0}^{n-1}\epsilon_i x^i:\epsilon_i\in\{0,1\}\}`$. Reading the choices backwards gives the coefficients of the sum. There is also an undirected graph in which a single return probability detects whether $`|S_n|`$ grows exponentially. Its vertices are again the residues. From each vertex it has the $`2n`$ labeled additive steps $`\pm x^i`$ for $`0\le i\lt n`$.

## One return probability at exactly the word length

The bound works for any list $`a_1,\ldots,a_n`$ in a finite abelian group. Let $`Y`$ count its distinct binary sums and let $`b`$ be the maximum number of sites whose binary sums are all distinct. Write $`P`$ for the lazy walk on the additive graph. It holds with probability $`1/2`$ and otherwise chooses a uniformly random signed label. Then

```math
 \frac1Y\ \le\ P^n(0,0)
 \le\left(\frac{1+e^{-1}}2\right)^b,\qquad
 Y\le\sum_{j=0}^b\binom nj.                                          \qquad (1)
```

Exponential binary growth at width $`n`$ is therefore equivalent, up to changing the positive exponent, to an exponentially small return probability after $`n`$ steps. The random walk samples the labels with replacement. Binary words use each site once.

For a character $`\chi`$ put $`u_i=1-\mathop{\mathrm{Re}}\chi(a_i)\in[0,2]`$. The collision probability $`C_q`$ of the independent Bernoulli-$`q`$ sum is the average over characters of $`\prod_i(1-2q(1-q)u_i)`$, by character orthogonality. The corresponding eigenvalue of $`P`$ is $`1-\sum_i u_i/(2n)`$. Take $`q=(1-e^{-1/2})/2`$. The arithmetic-geometric mean inequality and the chord bound for the convex exponential give

```math
 \prod_i(1-u_i/2)
 \le\left(1-\frac{\sum_i u_i}{2n}\right)^n
 \le e^{-\sum_i u_i/2}
 \le\prod_i\bigl(1-2q(1-q)u_i\bigr).                                 \qquad (2)
```

Indeed the chord of $`e^{-u/2}`$ on $`[0,2]`$ is $`1-(1-e^{-1})u/2`$. Averaging proves $`1/Y\le C_{1/2}\le P^n(0,0)\le C_q`$, where the first inequality is Cauchy–Schwarz. On the $`b`$ independent sites the biased sum has collision probability $`(q^2+(1-q)^2)^b`$. Convolution with the remaining independent digits can only decrease the squared $`\ell^2`$ norm. For the binomial bound in (1), choose the lexicographically least word at each binary sum. Every set of positions on which all binary patterns occur in these representatives must be dissociated. Otherwise two equal-sum patterns allow the larger to be replaced by the smaller in a representative. The Sauer–Shelah inequality gives the bound. [Proof by deleting one coordinate](growth-between-consecutive-layers-of-prime-cycle-subset-sums.md)

The sharp upper bound at finite $`n,b`$ is also elementary. At any positive integer time $`t`$ it is

```math
 P^t(0,0)\le 2^{-b}\sum_{j=0}^b\binom bj(1-j/n)^t.                  \qquad (2a)
```

Condition on the sequence of site labels picked by the walk. If it visits $`s`$ distinct labels from a dissociated set of size $`b`$, keep the first visit to each. Those steps sum to the difference of two independent uniform binary sums on the retained labels. Each such binary sum is uniform on $`2^s`$ values, so the difference has maximum atom $`2^{-s}`$. Adding the remaining independent steps cannot increase it. Thus the return probability is at most the mean of $`2^{-s}`$. Independently mark each of the $`b`$ labels with probability one half. Given the visited labels, $`2^{-s}`$ is the chance no visited label was marked. Given that $`j`$ labels were marked, that chance is $`(1-j/n)^t`$. Averaging gives (2a). For $`b`$ coordinate vectors of $`\mathbb F_2^b`$ and $`n-b`$ zero labels the visited coordinates end independently uniform modulo two, giving equality. With $`t=n`$ and fixed $`b`$ the right side tends to $`((1+e^{-1})/2)^b`$.

There is an equivalent count of eigenvalues near zero of the normalized Laplacian of the nonlazy walk. Its eigenvalue is $`\lambda_\chi=n^{-1}\sum_i u_i`$. By (2), the character average of $`e^{-n\lambda_\chi/2}`$ lies between $`1/Y`$ and $`((1+e^{-1})/2)^b`$. At least a fraction $`1/(2Y)`$ of characters therefore have $`\lambda_\chi\le2\log(2Y)/n`$. Conversely, if a fraction $`f`$ have $`\lambda_\chi\le v`$, then

```math
 b\log\!\left(\frac{2}{1+e^{-1}}\right)\le\log(1/f)+nv/2 .
```

Along any sequence with $`n\to\infty`$, subexponential binary support is equivalent to a fraction $`e^{-o(n)}`$ of all characters having eigenvalue $`o(1)`$. All these comparisons hold separately at each multiplier, so they preserve bounds on the number of primes having any exceptional eligible multiplier after adjusting the fixed exponents.

## Base two distinguishes global and small-set expansion

Take an odd prime $`p`$, $`x=2`$ and $`n=\lceil\log_2 p\rceil`$. All residues occur. More quantitatively, the fair sum $`Z`$ is a uniform integer from $`0`$ to $`N-1`$ reduced modulo $`p`$, with $`N=2^n`$. Exactly $`N-p`$ residues have two representatives. Its collision probability is $`(3N-2p)/N^2\le9/(8p)`$, since $`(3v-2)/v^2\le9/8`$ for $`1\le v\le2`$. Its Shannon entropy in nats satisfies $`H(Z)\ge\log p-\log(9/8)`$.

For a set $`A`$ of size $`k`$ write $`U_A`$ for an independent uniform point of $`A`$ and $`b_g(A)=|A\mathbin{\triangle}gA|/(2k)`$ for the boundary fraction under a permutation. With $`\tau_d(z)=z+d`$ the nonlazy additive conductance is $`\Phi(A)=n^{-1}\sum_{i=0}^{n-1} b_{\tau_{2^i}}(A)`$. Adding a fair bit in direction $`d`$ to a law $`\nu`$ increases its entropy by at most $`(\log2)\|\nu-\tau_d\nu\|_{\mathrm{TV}}`$. Indeed the increase is the mutual information about the bit in the output. On the common part of the two output laws the bit stays fair, and on the complementary part at most one bit of information is available. Earlier independent additions contract total variation. It follows that $`H(Z)\le H(U_A+Z)\le\log k+n(\log2)\Phi(A)`$. For the interval of length $`k`$, each boundary fraction is at most $`\min(1,2^i/k)`$. Summing the geometric series up to $`2^i\le k`$ gives, uniformly for $`1\le k\le p/2`$,

```math
 \frac{\log_2(p/k)-\log_2(9/8)}n
 \ \le\ \min_{|A|=k}\Phi(A)
 \ \le\ \frac{\log_2(p/k)+O(1)}n .                                    \qquad (3)
```

The same entropy proof gives $`n(\log2)\Phi(A)\ge H(Z)-\log|A|\ge b\log2-\log|A|`$ for every list, where $`Z`$ is its fair binary sum and $`\Phi`$ uses the list's signed additive steps. Condition on the bits outside a dissociated subset for the last inequality. Conversely, for any integer $`K\ge1`$, use independent uniform digits from $`0`$ to $`2^K-1`$ at every site. Their sum law $`\nu`$ has support of size at most $`Y^K`$ by decomposing each digit into its $`K`$ binary places. Shifting a single digit by one shows $`\|\nu-\tau_{a_i}\nu\|_{\mathrm{TV}}\le2^{-K}`$ for every label. Averaging over labels and then over the level sets of $`\nu`$, as in the level-set identity below, gives a nonempty $`A`$ with $`|A|\le Y^K`$ and $`\Phi(A)\le2^{-K}`$. Consequently at $`n\asymp\log p`$ a uniform positive exponential rate for $`Y`$ is equivalent to the existence of fixed $`\eta,c>0`$ such that every nonempty set of size at most $`p^\eta`$ has additive conductance at least $`c`$. In one direction (1) gives a positive rank fraction. In the other choose $`K`$ with $`2^{-K}\lt c`$, forcing $`Y>p^{\eta/K}`$.

The spectral gap of this additive graph is of order $`1/n`$. For any nonzero frequency $`h`$, start with its least absolute residue and double until its distance from $`0`$ modulo $`p`$ reaches $`p/4`$. Before that time the distance doubles at each step. One of the first $`n`$ terms reaches the threshold, so $`\sum_i(1-\cos(2\pi h2^i/p))\ge1`$. At $`h=1`$ the same sum is $`O(1)`$ by $`1-\cos v\le v^2/2`$ and $`\sum_{i<n}4^i=O(p^2)`$. Thus full reachability coexists with a vanishing global gap and with conductance bounded below on every set of size at most $`p^\theta`$ for fixed $`\theta\lt1`$.

The symmetric affine Schreier graph on the same vertices with moves $`\sigma^{\pm1},\tau^{\pm1}`$, where $`\sigma(z)=2z`$ and $`\tau(z)=z+1`$, has a different small-set profile. Its conductance is $`\Phi_{\mathrm{aff}}(A)=(b_\sigma(A)+b_\tau(A))/2`$, and

```math
 \min_{1\le |A|\le k}\Phi_{\mathrm{aff}}(A)\asymp\frac1{\log(2k)}
 \qquad(1\le k\le p/2).                                                \qquad (4)
```

For the lower bound, one forward binary affine step sends $`U_A`$ to within $`b_\sigma(A)+b_\tau(A)/2`$ in total variation of its initial law. After $`t`$ steps the distance is at most $`t`$ times this quantity by contraction. From any start the noise is uniform on $`2^t`$ consecutive integers reduced modulo $`p`$, so the probability of hitting $`A`$ is at most $`|A|/p+|A|/2^t\le3/4`$ at $`t=\lceil\log_2(4|A|)\rceil`$. For the upper bound take the mean $`\nu`$ of the uniforms on $`2^{-j}\{0,\ldots,2^L-1\}`$ for $`0\le j\lt L`$. Its dilation defect in total variation is at most $`1/L`$ by telescoping. Its translation defect is at most $`L^{-1}\sum_{j<L}2^j/2^L\le1/L`$. For the level sets $`A_t=\{\nu>t\}`$ one has $`\int |A_t|\,dt=1`$ and $`\int |A_t|b_g(A_t)\,dt=\|\nu-g\nu\|_{\mathrm{TV}}`$, integrating over $`t\ge0`$ and assigning zero to empty levels in the integrand. Some nonempty level set has conductance at most $`1/L`$ and size at most $`L2^L`$. Take the largest $`L`$ with $`L2^L\le k`$ for $`k\ge2`$ and a singleton for $`k=1`$. This proves (4).

For every multiplier $`x\in\mathbb F_p^\times`$ the bounded-degree affine action admits a set of small conductance whose size is bounded independently of $`p`$. Put $`\sigma(z)=xz`$ and $`\tau(z)=z+1`$. For an integer $`L\ge2`$ let $`\nu`$ be the law of $`\sum_{i=0}^{L-1}x^iU_i`$, where the digits are independent and uniform on $`\{0,\ldots,L-1\}`$, and let $`\mu=L^{-1}\sum_{j=0}^{L-1}(\sigma^{-j})_*\nu`$. Translating the $`j`$th summand by one shifts its digit $`U_j`$ by one, at total variation cost at most $`1/L`$. Applying $`\sigma`$ to $`\mu`$ cancels all but the two end terms in the difference, also at cost at most $`1/L`$. The support of $`\mu`$ has at most $`L^{L+1}`$ points. The level-set identity above gives a nonempty set of at most that size with $`(b_\sigma+b_\tau)/2\le1/L`$. For the two forward edges $`\sigma,\tau\sigma`$ the same argument gives a set of that size with outgoing conductance at most $`3/(2L)`$, since the defect of $`\tau\sigma`$ is at most the sum of the two defects. Adding the reverse edges preserves this conductance because $`b_{g^{-1}}(A)=b_g(A)`$. For $`p>2L^{L+1}`$ both tests thus have witnesses occupying less than half the field, at every multiplier.
