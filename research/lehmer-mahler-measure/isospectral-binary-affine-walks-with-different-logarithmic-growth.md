# Isospectral binary affine walks with different logarithmic growth

Let $`p`$ be an odd prime. Write $`P_x`$ for the transition matrix of $`z\mapsto xz+B`$, where $`B`$ is a fair bit, and $`D_x`$ for the matrix with digit $`B-B'`$ from two independent bits. Let $`Y_n(x)`$ count the binary endpoints from zero and $`u_n(x)`$ be the probability that two independent walks from zero agree after $`n`$ steps. Thus $`u_n(x)=D_x^n(0,0)`$.

Take a fixed nontorsion algebraic unit $`\alpha`$ with $`0<H=\ln M(\alpha)<\ln2`$. Suppose it has an odd number of positive real conjugates greater than one. Infinitely many primes admit a reduction $`x`$ of $`\alpha`$ for which
```math
 \langle x\rangle=\langle 2\rangle,\qquad
 q=\mathop{\mathrm{ord}}_p(x)=\mathop{\mathrm{ord}}_p(2),\qquad
 \frac{q}{(\ln p)^2}\longrightarrow\infty.                              \tag{1}
```
On every such prime $`P_x`$ is similar over $`\mathbb C`$ to $`P_2`$, and $`D_x`$ is similar to $`D_2`$. At the original width $`n=\lceil\log_2 p\rceil`$, their binary endpoints satisfy
```math
 \begin{aligned}
 Y_n(2)&=p, &u_n(2)&=p^{-1+o(1)},
 \\Y_n(x)&=p^{s(\alpha)/\ln2+o(1)},&
 u_n(x)&=p^{-h_2(\alpha)/\ln2+o(1)},\qquad
       0\lt h_2(\alpha)\le s(\alpha)\le H .
 \end{aligned}                                                           \tag{2}
```
Here $`s(\alpha)`$ and $`h_2(\alpha)`$ are the support and collision rates in $`\mathbb Q(\alpha)`$, defined below. For every Pisot or Salem unit $`1<\alpha<2`$ one has $`s(\alpha)=H=\ln\alpha`$. In particular, the degree-ten Lehmer unit gives support exponent $`0.2342325\ldots`$ alongside exponent one for doubling. With the prescribed scalar two the prime construction gives infinitude and (1). A second construction below, using a fixed power of $`\alpha`$ as the fast multiplier, gives a positive proportion in every large prime dyad and order above $`\sqrt p`$. Its fast support is $`p^{1-o(1)}`$. In the earlier example in *Counting eigenvalues at the edge of the binary affine walk*, the golden ratio and its square had Fibonacci and $`2^n`$ support sizes on a positive-density set at the shorter width $`n=\lfloor\ln p\rfloor`$. The present pairs are compared at $`n=\lceil\log_2p\rceil`$.

## Primes with the same cyclic subgroup

Put $`K=\mathbb Q(\alpha)`$, $`d=[K:\mathbb Q]`$ and $`A=N_{K/\mathbb Q}(\alpha-2)\ne0`$. Start with any finite set of excluded rational primes, enlarged to contain two, the divisors of $`A`$, and the prime divisors of $`[\mathcal O_K:\mathbb Z[\alpha]]`$. For each prime ideal $`\mathfrak l`$ above this set, take the multiplicative order of $`\alpha`$ modulo $`\mathfrak l^{1+v_{\mathfrak l}(\alpha-2)}`$. By Dirichlet's theorem choose arbitrarily large odd primes $`t`$ congruent to one modulo the least common multiple of these orders. Take $`t`$ outside the excluded set. The valuations of $`\alpha^t-2`$ at every excluded prime ideal equal those of $`\alpha-2`$.

Frobenius gives $`N(\alpha^t-2)\equiv A\pmod t`$: reduce in a splitting field modulo a prime above $`t`$ and apply the $`t`$-th power map to the product defining $`A`$. For large odd $`t`$ the two norms have opposite signs. Every positive real conjugate greater than one starts below two because $`M(\alpha)<2`$, and its $`t`$-th power crosses two. The remaining real factors retain their signs, and each complex pair contributes a positive real product. Consequently the positive integer
```math
        R_t=\left|\frac{N(\alpha^t-2)}{A}\right|
                     \equiv -1\pmod t
```
is coprime to the excluded primes. Its prime factors arise as norms of prime ideals with their multiplicities. Some such norm $`p^f`$ differs from one modulo $`t`$ because their product is $`-1\pmod t`$. Also $`p\ne t`$. Raising to the $`t`$-th power permutes $`\mathbb F_{p^f}^\times`$ and its subgroup $`\mathbb F_p^\times`$. The unique $`t`$-th root of two in the larger group therefore belongs to $`\mathbb F_p^\times`$. It is the residue of $`\alpha`$, and outside the excluded index that residue generates the residue field over $`\mathbb F_p`$. Hence $`f=1`$, and $`x^t=2`$ with $`\gcd(t,p-1)=1`$. This proves equality of the cyclic subgroups at a prime outside any prescribed finite set.

The prime-ideal argument with $`\alpha^t-2`$ is Pollack's method for equal multiplicative orders. His number-field criterion uses an auxiliary prime where the two elements generate the same closed local subgroup. The real sign above supplies the required new prime factor for the whole stated class. For Lehmer's unit one can also apply his criterion directly: its polynomial has a simple root $`47\bmod 59`$ lifting to $`2643\bmod 59^2`$. Both two and the root have order $`58\bmod 59`$ and their $`58`$-th powers are respectively $`473,2715\bmod 59^2`$, so both generate the full local unit group topologically. [Pollack, Theorem 1.2 and section 3](https://www.pollack-math.net/SchinzelWojcik.pdf#page=5)

## The common order

The units $`\alpha`$ and $`2`$ of $`\mathcal O_K[1/2]`$ are multiplicatively independent by taking the field norm. The relation lattice
```math
       \Lambda_p=\{(i,j)\in\mathbb Z^2:x^i2^j=1\pmod p\}
```
has index $`q`$. For any nonzero relation the nonzero algebraic integer $`\alpha^i2^{\max(j,0)}-2^{\max(-j,0)}`$ has norm divisible by $`p`$ and at most $`\exp(C_\alpha(1+|i|+|j|))`$ in absolute value. Thus the shortest nonzero relation has length $`\gg_\alpha\ln p`$. Counting the points of a smaller square gives the elementary bound $`q\gg_\alpha(\ln p)^2`$.

For the divergence in (1), if $`q=O((\ln p)^2)`$ on a subsequence, Minkowski's second theorem and this shortest-vector bound give two independent lattice vectors of length $`O(\ln p)`$ there. The corresponding elements $`u,v\in\langle\alpha,2\rangle`$ are multiplicatively independent $`S`$-units of absolute logarithmic heights $`O(\ln p)`$, with $`S`$ fixed and with a constant depending on the subsequence bound and $`\alpha`$. Both reduce to one at the same degree-one prime. Its contribution to the normalized logarithmic gcd of $`u-1,v-1`$ is at least $`(\ln p)/d`$. Corvaja and Zannier prove that for every $`\varepsilon>0`$ all but finitely many multiplicatively independent pairs of $`S`$-units have this gcd at most $`\varepsilon\max(h(u),h(v))`$, including pairs that vary together. Choose $`\varepsilon`$ smaller than the reciprocal of $`d`$ times the height constant. The finite exceptional pairs each have only finitely many common prime divisors. This excludes the subsequence. [Corvaja and Zannier, Proposition 2](https://arxiv.org/pdf/math/0311030#page=7)

## Identical eigenvalues and different endpoints

For $`e_p(h)=\exp(2\pi i h/p)`$, the character of frequency $`h`$ is sent to frequency $`xh`$ with weight $`(1+e_p(h))/2`$ by $`P_x`$, and with weight $`|1+e_p(h)|^2/4`$ by $`D_x`$. Each nonzero orbit $`O`$ is a coset of the common subgroup in (1). As doubling permutes it,
```math
           \prod_{h\in O}(1+e_p(h))
            =\prod_{h\in O}\frac{1-e_p(2h)}{1-e_p(h)}=1.
```
A weighted cyclic shift with nonzero weights is diagonally conjugate to the constant-weight shift with the same product of weights, by successively rescaling the basis. For $`P_x`$ and $`P_2`$ each nonconstant block is therefore similar to $`1/2`$ times a $`q`$-cycle, and for the difference walks it is similar to $`1/4`$ times a $`q`$-cycle. Both pairs fix the constant functions.

More generally, at each fixed odd prime either kernel has the same spectrum at two multipliers precisely when their multiplicative orders agree. Equal orders give the same cosets. Each orbit product is independent of which generator traverses it, and all weights are nonzero. Conversely put $`b=1`$ for the binary matrix and $`b=2`$ for the difference matrix, with $`2^b`$ equiprobable input labels per step. A length-$`j`$ path acts as an affine map with linear coefficient $`x^j`$. When $`x^j\ne1`$ every path fixes exactly one vertex, so the trace of the $`j`$-th power is one. When $`x^j=1`$ the trace is $`pN/2^{bj}`$, where $`N`$ counts paths with zero translation. This differs from one since $`p\nmid2^{bj}`$. The first trace differing from one recovers the order. [Fourier blocks of the forward walk](the-eigenvalue-gap-and-finite-time-norm-of-the-biased-affine-walk.md#an-exact-determinant-test-on-one-fourier-orbit)

Write $`Y_j(\alpha),u_j(\alpha)`$ for the native quantities. Concatenation makes $`\ln Y_j(\alpha)`$ and $`-\ln u_j(\alpha)`$ subadditive. Their limits after division by $`j`$ are $`s(\alpha)`$ and $`h_2(\alpha)`$. For one positive expanding conjugate $`\beta`$, take a fixed stride $`a`$ with $`\beta^a\ge2`$. At those sites all binary sums are distinct by comparison of the largest term with the sum of preceding terms. Independent convolution bounds the collision probability by $`2^{-\lfloor j/a\rfloor}`$. Also $`u_j(\alpha)\ge1/Y_j(\alpha)`$ by Cauchy–Schwarz.

Let $`d_0`$ count the conjugates on the unit circle, with both members of each complex pair counted. In the Minkowski embedding of $`\mathbb Z[\alpha]`$, each embedding coordinate of a binary sum, or a sum with digits in $`\{-1,0,1\}`$, has absolute value at most $`\sum_{i<j}|\sigma\alpha|^i`$. Adding a fixed bounded fundamental cell accounts for all lattice points in this product of intervals and complex disks. Its enlarged volume is $`O_\alpha((1+j)^{d_0}e^{jH})`$ since each complex disk contributes the square of its radius. This proves $`s(\alpha)\le H`$. For real $`1<\alpha<2`$ the largest gap in the ordered real binary support is at most one. Inductively, the old support and its translate by $`\alpha^j`$ have a gap of at most one between their convex hulls since $`\sum_{i<j}\alpha^i\ge\alpha^j-1`$. Together they cover a span of order $`\alpha^j`$ with consecutive gaps at most one. Thus $`s(\alpha)\ge\ln\alpha`$, giving equality for the Pisot and Salem cases.

At $`n=\lceil\log_2p\rceil`$ every nonzero native difference of binary sums has norm at most $`n^d e^{(n-1)H}<p`$ for all sufficiently large $`p`$. The entire binary partition therefore agrees with its reduction. At $`2`$ the words give the consecutive integers from zero through $`2^n-1`$, once each. All residues occur and each has probability at most $`2/2^n\le2/p`$. This proves (2). At the golden ratio $`\phi`$ both exponents are explicit. The support exponent is $`\log_2\phi=0.6942419\ldots`$, and the collision exponent is $`\log_2(4/t_0)=0.6889652\ldots`$, where $`t_0`$ is the largest real root of $`t^3-2t^2-2t+2`$. The latter root is four times the Perron eigenvalue of the five-state native return matrix. [Golden-ratio return matrix](when-two-binary-affine-walks-first-meet-again.md#the-sharp-correction-at-a-hyperbolic-unit)

There is also a quantitative cost for any complex similarity $`S`$ between the respective matrices. Put $`b=1`$ for the binary pair and $`b=2`$ for the difference pair. Then
```math
       \|S\|_{2\to2}\,\|S^{-1}\|_{2\to2}
               \ge p^{b((\ln2)/H-1)-o(1)}.                              \tag{3}
```
Indeed let $`m=\lfloor(\ln p-(d+2)\ln\ln p)/H\rfloor`$. The native box count gives $`o(p)`$ possible endpoints for either walk at $`x`$ even after reduction. The squared Hilbert–Schmidt norm of the centered transition power is $`p\sum_z\mu_m(z)^2-1`$ since each row translates the endpoint law $`\mu_m`$ from zero, so this norm exceeds one eventually. At $`2`$, telescoping $`m`$ Fourier weights bounds their product in modulus at $`h\ne0`$ by $`(p/(2^m|h|_p))^b`$, with $`|h|_p`$ the least absolute residue. Since $`\sum_{j\ge1}j^{-2b}<\infty`$, the centered Hilbert–Schmidt norm is $`O((p/2^m)^b)`$. The uniform averaging projection is the spectral projection of the simple eigenvalue one in both matrices, so centering preserves the intertwining relation. Taking the ratio proves (3).

## A positive proportion at orders above the square root

Let $`\alpha`$ now be any fixed nontorsion algebraic unit with $`0<H<\ln2`$. The parity assumption on real conjugates is unnecessary here. There is a fixed prime $`k`$ such that on a positive proportion of primes in every sufficiently large dyad, each reduction $`x`$ of $`\alpha`$ has order above $`\sqrt p`$, and $`x`$ and $`y=x^k`$ have the same order. Their forward matrices are similar and so are their difference matrices. At $`n=\lceil\log_2p\rceil`$ the quantities at $`x`$ have the native exponents in (2), while
```math
     Y_n(y)\gg p/(\ln p)^2,\qquad
     p^{-1}\le u_n(y)\ll (\ln p)^2/p .                                  \tag{4}
```

Some conjugate $`\beta`$ of $`\alpha`$ has $`|\beta|>1`$. Choose a sufficiently large odd prime $`k`$ unramified in the normal closure $`F`$ of $`K`$ so that $`|\beta|^k>2`$. Since $`k`$ is totally ramified in $`\mathbb Q(\zeta_k)`$, this cyclotomic field meets $`F`$ only in $`\mathbb Q`$. Chebotarev gives a positive proportion in each large dyad of primes splitting completely in $`F`$ and congruent to $`-1\bmod k`$. There $`k\nmid p-1`$, giving the required equality of orders. Each nonzero signed digit polynomial $`G`$ of degree below $`n`$ is nonzero at $`\alpha^k`$: at $`\beta^k`$ its largest differing power dominates the sum of all lower powers, also when $`\beta`$ is complex. The same stride argument gives $`h_2(\alpha)>0`$ for this general source.

For $`X<p\le2X`$ there are at most two relevant widths. At either width each ordered pair of distinct binary words defines a signed difference $`G`$, and its nonzero norm $`N_{K/\mathbb Q}(G(\alpha^k))`$ has logarithm of absolute value at most $`d\ln n+knH=O_{\alpha,k}(\ln X)`$. The number of dyadic prime divisors of this norm is $`O_{\alpha,k}(1)`$. Weight each word pair by $`4^{-n}`$ and sum. The sum over these primes of the maximum, over marked roots, of the off-diagonal collision probability is $`O_{\alpha,k}(1)`$. Thus deleting $`O_{\alpha,k}(X/(\ln X)^2)`$ primes makes that probability at most $`(\ln X)^2/X`$ at every marked root. Restoring the diagonal probability $`2^{-n}`$ and applying Cauchy–Schwarz gives (4).

To impose the order condition put $`Z=\sqrt X/(\ln X)^2`$. Primes where any reduction has order at most $`Z`$ divide $`\prod_{1\le j\le Z}|N(\alpha^j-1)|`$, whose logarithm is $`O_\alpha(Z^2)`$. Removing these costs $`o(X/\ln X)`$ primes. By Ford's divisor-interval estimate the primes $`X<p\le2X`$ with a divisor of $`p-1`$ in $`(Z,\sqrt{2X}]`$ also number $`o(X/\ln X)`$. After both deletions every remaining order exceeds $`\sqrt p`$. The norm test proving (2) holds at every sufficiently large reduction of the fixed source. In particular, if Lehmer's conjecture fails, the support and collision exponents at $`x`$ can be arbitrarily small while their values at $`y`$ tend to one, with both generators of this same high-order subgroup. [Ford, Theorems 1(v) and 6](https://ford126.web.illinois.edu/wwwpapers/hxyz.pdf#page=12) · [Dyadic order argument](when-small-strongly-connected-affine-graphs-lift-to-characteristic-zero.md#the-exact-limit-at-fixed-reductions-and-over-high-order-marks)

## Which spectral moment detects the slow generator?

Delete row and column $`a`$ from the difference matrix $`D_x`$, obtaining $`K_{x,a}`$. Whenever $`x^n\ne1`$, put $`\delta_n(a)=1-\mathop{\mathrm{Tr}}(K_{x,a}^n)`$. The following bounds apply separately at every such width and prime.

```math
 u_n(x)\le\delta_n(0)\le\max_a\delta_n(a)\le n u_n(x),
 \qquad \sum_a\delta_n(a)\le n.                                         \tag{5}
```

Indeed, a word of independent difference digits acts by $`z\mapsto x^n z+T`$ and has the unique closed start $`T/(1-x^n)`$. Its contribution to the punctured trace is its probability if its closed path avoids $`a`$, and zero otherwise. Thus $`\delta_n(a)`$ is a hitting probability on the random closed path. By rotation each of its $`n`$ vertices has the same distribution as the closed start. Since $`T`$ is a difference of independent endpoints of law $`\mu_n`$, Cauchy–Schwarz gives $`\Pr(T=t)=\sum_z\mu_n(z)\mu_n(z-t)\le u_n(x)`$, with equality at zero. The union bound and the starting event give the first three inequalities. The last counts the expected number of distinct vertices visited. [Closed starts of affine words](closed-binary-walks-and-the-spectral-radius-on-small-sets.md)

In particular, at $`n=\lceil\log_2 p\rceil`$ and orders above $`\sqrt p`$, Lehmer's conjecture is equivalent to the existence of an absolute $`c>0`$ for which $`1-\mathop{\mathrm{Tr}}(K_{x,0}^n)\le p^{-c}`$ on a density-one set of primes, uniformly in the generator. One can equally well maximize over the deleted vertex. The factor $`n`$ in (5) is absorbed by decreasing a positive exponent. In (4) the trace defects for the two generators are respectively $`p^{-h_2(\alpha)/\ln2+o(1)}`$ and $`p^{-1+o(1)}`$, so their punctured spectra differ. The sum bound shows why a typical deletion can conceal the slow growth. [Collision and first-return criteria](when-two-binary-affine-walks-first-meet-again.md)

There is also exact recovery from this one punctured spectrum. Write $`K=K_{x,0}`$, $`q=\mathop{\mathrm{ord}}_p(x)`$, $`u_0=1`$, and let $`f_j`$ be the probability of the first positive return of the difference to zero at time $`j`$. In formal power series the zero-entry cofactor of $`I-zD_x`$ gives $`U(z)=\sum_{j\ge0}u_jz^j=\det(I-zK)/\det(I-zD_x)`$. Every difference word of length $`1\le j<q`$ has exactly one closed start, so $`\mathop{\mathrm{Tr}}(D_x^j)=1`$. Taking the formal logarithm of the full determinant therefore gives $`\det(I-zD_x)\equiv1-z\pmod{z^q}`$. Renewal gives $`\sum_{j\ge1}f_jz^j=1-1/U(z)`$. Consequently, at every $`1\le j<q`$,

```math
 u_j=[z^j]\frac{\det(I-zK)}{1-z},\qquad
 f_j=[z^j]\left(1-\frac{1-z}{\det(I-zK)}\right).                        \tag{6}
```

The factor $`n`$ in (5) is sometimes necessary. For $`x=2`$, put $`n=\lceil\log_2 p\rceil`$ and $`N=2^n`$, and assume $`n<q`$. The first $`j<n`$ bits have distinct sums and the full word covers $`N-p`$ residues twice. Hence $`u_j=2^{-j}`$ for $`j<n`$ and $`u_n=(3N-2p)/N^2`$. At degree $`n`$ the logarithms of $`U(z)`$ and $`(1-z/2)^{-1}`$ differ by $`u_n-1/N`$. The logarithmic cofactor identity gives $`\delta_n(0)=n[z^n]\ln U(z)`$, and therefore

```math
 \delta_n(0)=\frac1N+\frac{2n(N-p)}{N^2}.                               \tag{7}
```

For $`3N/5<p<4N/5`$ this is of order $`n u_n`$. Such primes with $`q>n`$ exist for all large $`n`$ by the prime number theorem, since the excluded primes divide $`\prod_{j\le n}(2^j-1)`$ of logarithm $`O(n^2)`$.

For a direct count, weight each transition leaving zero by $`s`$ and denote the resulting matrix by $`D_x(s)`$. If $`x^n\ne1`$ and $`V`$ counts zero visits at times $`0,\ldots,n-1`$ on the unique closed path, then $`\mathop{\mathrm{Tr}}(D_x(s)^n)=\mathbb E[s^V]`$. The coefficient of $`s`$ equals $`nf_n`$ by rotating the unique visit to time zero. This identity and (6) retain the original ordering of the powers. The uniform upper bound on the trace defect in (5) remains open.
