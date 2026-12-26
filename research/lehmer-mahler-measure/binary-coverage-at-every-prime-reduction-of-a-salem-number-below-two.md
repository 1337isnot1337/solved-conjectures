# Binary coverage at every prime reduction of a Salem number below two

Fix a Salem number $`1\lt\lambda\lt2`$ of degree $`d`$, write $`H=\ln\lambda`$ and let $`u=d-2`$ count the unit-circle conjugates, including both members of each complex pair. At a prime $`p`$ and a root $`x`$ of its minimal polynomial in $`\mathbb F_p`$, write $`S_n(x)`$ for the binary subset sums of $`1,x,\ldots,x^{n-1}`$ and $`L_{p,1}(x)`$ for the first $`n`$ with $`S_n(x)=\mathbb F_p`$. Uniformly over the roots present at each prime,
```math
 1\le\liminf_{p,x}\frac{H L_{p,1}(x)}{\ln p}
 \le\limsup_{p,x}\frac{H L_{p,1}(x)}{\ln p}
 \le \frac{3(d-2)}2+3.                                                  \tag{1}
```
The limits range over all reducing primes tending to infinity and require no order restriction on $`x`$. The degree is fixed as the primes vary. The proof constructs a binary word for every residue using a bounded number of disjoint intervals of powers. Stronger estimates for individual ranges of Salem numbers come from controlling the unit-circle coordinates directly. [Coverage below the square root of two](many-distinct-binary-sums-at-every-prime-reduction-of-a-salem-number-below-the-square-root-of-two.md) · [Width of a bounded-digit walk](when-a-bounded-digit-walk-first-covers-the-prime-field.md)

## Greedy binary words with small values at the unit-circle conjugates

Put $`T(s)=\lambda s-\lfloor\lambda s\rfloor`$ on $`[0,1)`$, $`b(s)=\lfloor\lambda s\rfloor`$, and denote the Lebesgue transfer operator by $`\mathcal L`$. We first prove that $`T`$ has an invariant probability density $`h`$ of bounded variation and that under this law the stationary digits $`b(T^j s)`$ have covariances $`O_\lambda(\rho^j)`$ with the initial digit, for some $`0\lt\rho\lt1`$.

For $`0\le a\le1`$ set $`a_0=a`$, $`b_j(a)=\lfloor\lambda a_{j-1}\rfloor`$ and $`a_j=\lambda a_{j-1}-b_j(a)`$. This endpoint convention includes expansions that terminate. Write $`I_a=\mathbf1_{[0,a)}`$. The two branches of $`T`$ give $`\mathcal L I_a=\lambda^{-1}(b_1(a) I_1+I_{a_1})`$ almost everywhere. Iteration gives
```math
 \mathcal L^n I_a=\sum_{j=1}^{n}b_j(a)\lambda^{-j}\mathcal L^{n-j} I_1
                         +\lambda^{-n}I_{a_n}.                          \tag{2}
```
With $`a=1`$, multiplying by $`s^n`$ and summing gives the generating function
```math
 \sum_{n\ge0}s^n\mathcal L^n I_1=
 \frac{\sum_{j\ge0}(s/\lambda)^j I_{a_j}}
      {1-\sum_{j\ge1}(s/\lambda)^j b_j(1)}.
```
Both series on the right are analytic for $`|s|\lt\lambda`$, the numerator in the supremum norm. The denominator has a simple zero at one since $`\sum b_j(1)\lambda^{-j}=1`$ by telescoping and its derivative there is strictly negative. It has no other zero in $`|s|\le1`$. Equality in the triangle inequality would force $`s^j=1`$ at every nonzero digit, and $`b_1(1)=1`$. Isolated zeros now give a disk of radius greater than one in which this is the only pole. Subtracting $`h/(1-s)`$ and estimating coefficients on a smaller circle of radius greater than one gives $`\mathcal L^n I_1=h+O_\lambda(\rho^n)`$ in supremum norm. Here $`h`$ is a positive constant times $`\sum_{j\ge0}\lambda^{-j}I_{a_j}`$, so is bounded and has bounded variation. Preservation of the integral gives $`\int h=1`$, and applying $`\mathcal L`$ gives invariance.

For general $`a`$, (2) and $`\sum_{j\ge1} b_j(a)\lambda^{-j}=a`$ give $`\|\mathcal L^n I_a-a h\|_\infty=O_\lambda(\rho_1^n)`$, uniformly in $`a`$, by taking $`\max(\rho,\lambda^{-1})\lt\rho_1\lt1`$. Integrating this bound in $`a`$ against the signed measure representing a bounded-variation function by interval indicators and a constant gives $`\mathcal L^n f=h\int f+O_{\lambda,f}(\rho_1^n)`$ in the essential supremum norm. Taking $`f=bh`$ and integrating against $`b`$ proves the covariance estimate.

Let $`s`$ have density $`h`$, and form the binary polynomial
```math
 W_s(Y)=\sum_{j=0}^{n-1} b(T^js)Y^{n-1-j},
 \qquad W_s(\lambda)=\lambda^ns-T^ns .
```
For each unit-circle conjugate $`z`$ the stationary centered digits give $`\mathbb E|W_s(z)-\mathbb E W_s(z)|^2=O_\lambda(n)`$, by summing their absolutely summable covariances along the diagonals. The mean is bounded since $`z\ne1`$ and its geometric sums are bounded. Markov's inequality at the finitely many such places shows that, with probability at least one half, every $`|W_s(z)|`$ is at most $`C_\lambda\sqrt n`$. Each possible value $`v=W_s(\lambda)`$ forces $`s\in[v/\lambda^n,(v+1)/\lambda^n)`$, so has probability at most $`\|h\|_\infty\lambda^{-n}`$. This gives at least $`c_\lambda\lambda^n`$ distinct algebraic values obeying all the neutral-coordinate bounds simultaneously.

The difference of two of these values has magnitude $`O_\lambda(\lambda^n)`$ at the expanding place and $`O_\lambda(1)`$ at the contracting place. Thus a nonzero difference has nonzero integral norm of magnitude at most $`C_\lambda\lambda^n n^{u/2}`$. Equality after reduction at $`x`$ would make this integer divisible by $`p`$, since the kernel of $`\mathbb Z[\lambda]\to\mathbb F_p`$ has index $`p`$ and contains the principal ideal of the difference. With $`Q=\ln p`$ take
```math
 n=\left\lfloor\frac{Q-(u/2)\ln Q}{H}\right\rfloor-C_\lambda' .
```
Choosing the fixed integer $`C_\lambda'`$ sufficiently large makes all the selected values distinct modulo $`p`$ for large $`p`$. At every such reduction,
```math
                       |S_n(x)|/p\ge c_\lambda' Q^{-u/2}.                \tag{3}
```

## Which scalar dilations leave too many residues missing?

For a nonempty $`A\subseteq\mathbb F_p`$ write $`Y=|A|`$ and let $`\nu`$ be uniform on $`A`$. For $`c\ne0`$ let $`C(c)`$ be the collision probability of $`U+cV`$ for independent $`U,V`$ of law $`\nu`$. With the unnormalized character transform of this probability measure, Parseval gives
```math
 \sum_{c\ne0}\big(C(c)-1/p\big)
   =\frac1p\left(\sum_{\xi\ne0}|\widehat\nu(\xi)|^2\right)^2
   =\frac{(p-Y)^2}{pY^2}.
```
For $`Y\lt p`$, if $`|A+cA|\le p-Y`$, Cauchy–Schwarz gives $`C(c)\ge1/(p-Y)`$. Hence the number of such nonzero scalars is at most
```math
                          \left(\frac{p-Y}{Y}\right)^3.                  \tag{4}
```
For all other nonzero $`c`$ and any $`v\ne0`$, $`A+cA+vA=\mathbb F_p`$. Indeed any translate of $`-vA`$ has more points than the complement of $`A+cA`$. When $`Y=p`$, the coverage assertion is immediate.

## Constructing the scalar on disjoint binary positions

Take $`A=S_n(x)`$ from (3) and $`k=3u/2+1`$, an integer. For large $`p`$ put $`m=\lfloor n/\ln n\rfloor`$. Fix an integer $`t\ge1`$ with $`\lambda^t>k+1`$, and put $`V=\{x^{ti}:0\le ti\lt m\}`$, where $`i`$ is an integer. The multisets of $`k`$ possibly repeated elements of this list have distinct sums. To see this, compare two multisets of their indices. At $`\lambda`$ the largest differing term dominates since each lower coefficient has magnitude at most $`k`$ and $`k/(\lambda^t-1)\lt1`$. The resulting nonzero difference has coefficient one-norm at most $`2k`$ and degree less than $`m`$, hence absolute norm at most $`(2k)^d\lambda^m\lt p`$ for large $`p`$. The multisets remain distinct at every reducing root. This also implies all entries of $`V`$ are distinct.

Let $`U_1,\ldots,U_k`$ be independent and uniform on $`V`$. The collision probability of their sum is at most $`k!/|V|^k`$, since each ordered tuple has at most $`k!`$ equivalent ordered tuples. The same upper bound holds after multiplying each $`U_i`$ by an arbitrary nonzero scalar $`a_i`$. Indeed Hölder's inequality bounds the Fourier sum
```math
 \frac1p\sum_{\xi}\prod_{i=1}^k|\widehat{\nu_V}(a_i\xi)|^2
 \le\frac1p\sum_{\xi}|\widehat{\nu_V}(\xi)|^{2k},
```
where $`\nu_V`$ is uniform on $`V`$ and each dilation permutes the frequencies. Thus $`\sum_{i=1}^k a_iV`$ has at least $`|V|^k/k!`$ distinct elements by Cauchy–Schwarz.

Choose starts $`D_i=n+(i-1)(n+m)`$ for $`1\le i\le k`$, take $`a_i=x^{D_i}`$, and put $`D_{k+1}=n+k(n+m)`$. As $`|V|\ge m/t`$ and $`k>3u/2`$, the number of candidate scalars is $`\gg_\lambda (n/\ln n)^k`$, exceeding one plus (4) by (3) and $`Q\asymp_\lambda n`$. Choose a nonzero good scalar $`c=\sum_{i=1}^k x^{D_i+tj_i}`$ with $`0\le tj_i\lt m`$. Copy the same binary word into each of the $`k`$ intervals starting at $`D_i+tj_i`$. These intervals are disjoint, they start after the original $`n`$ positions, and they end before $`D_{k+1}`$. Their binary sums include $`cA`$. A last independent interval of length $`n`$ starting at $`D_{k+1}`$ gives $`x^{D_{k+1}}A`$. By (4) all residues now occur, so
```math
                 L_{p,1}(x)\le(k+2)n+km.
```
Since $`m=o(n)`$, this gives the upper limit in (1).

For the lower limit, all native binary sums lie in the embedding box of radii $`O_\lambda(\lambda^n)`$ at the expanding root, $`O_\lambda(1)`$ at the contracting root and $`O(n)`$ at the neutral roots. Translating a fixed bounded fundamental cell of $`\mathbb Z[\lambda]`$ about each such point bounds their number by $`O_\lambda(\lambda^n n^u)`$ by volume. Every residue has a native preimage at the first covering width, so $`\ln p\le H L_{p,1}(x)+u\ln L_{p,1}(x)+O_\lambda(1)`$. The upper bound just proved gives $`L_{p,1}(x)=O_\lambda(\ln p)`$, yielding the lower limit.
