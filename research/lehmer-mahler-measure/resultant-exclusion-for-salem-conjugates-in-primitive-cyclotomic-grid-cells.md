# Resultant exclusion for Salem conjugates in primitive cyclotomic grid cells

Fix $`b>1`$ and an upper bound $`B>1`$. Let $`q=\prod_{y\lt\ell\le y^b}\ell`$ over primes, $`m=\varphi(q)`$, $`A=(\mathbb Z/q\mathbb Z)^\times`$ and $`\zeta=e^{2\pi i/q}`$. Around each $`\zeta^a`$, $`a\in A`$, take its grid cell of angular radius $`\pi/q`$, half open at one end. For a Salem number $`1\lt\beta\le B`$ let $`u=\deg P-2`$ count its unit-circle conjugates, including both members of each conjugate pair, where $`P`$ is its minimal polynomial. If $`u=m`$, then for all sufficiently large $`y`$ it is impossible for every primitive cell to contain one such conjugate.

More precisely, if $`k`$ of the $`m`$ primitive cells are empty and $`e=u-m`$, then

```math
  m\sum_{\ell\mid q}\frac{\ln\ell}{\ell-1}
   \le C_B m+C(2k+e)\tau(q)\ln(2q).                                     \tag{1}
```

Here $`\tau(q)`$ counts the positive divisors of $`q`$. In particular if $`u=m+O(1)`$ then at least $`q^{1-o(1)}`$ primitive cells are empty. This excludes the direct angular model behind [the cyclotomic occupancy example](a-degree-uniform-count-for-binary-sums-at-every-width-of-a-small-salem-number.md#an-irreducible-cyclotomic-obstruction-at-linear-width). Whether all-width Salem occupancy costs only an exponential in the degree remains open here.

## Moving one root in each occupied cell

Choose one conjugate $`z_a=\zeta^a e^{it_a}`$ with $`|t_a|\le\pi/q`$ from each nonempty primitive cell. The set $`A'`$ of chosen indices has size $`m-k`$. There are exactly $`u-m+k=e+k`$ unmatched conjugates on the unit circle, including any further ones in those same cells. For $`a\ne h`$ in $`A`$, the segment from $`2\pi(a-h)/q`$ to $`2\pi(a-h)/q+t_a`$ avoids every multiple of $`2\pi`$. The function $`\ln|2\sin(t/2)|`$ is concave on this interval, with derivative $`\tfrac12\cot(t/2)`$. For the factor at $`a`$ itself use $`|1-e^{it_a}|\le\pi/q`$. Summing the tangent bounds gives

```math
  \ln|\Phi_q(z_a)|\le
  \ln\frac{\pi|\Phi'_q(\zeta^a)|}{q}
  +\frac{t_a}{2}\sum_{h\in A,\ h\ne a}\cot\frac{\pi(a-h)}{q}.          \tag{2}
```

Convolution on $`\mathbb Z/q\mathbb Z`$ with kernel $`K(0)=0`$ and $`K(j)=\cot(\pi j/q)`$ for $`j\ne0`$ has operator norm at most $`q`$ on counting $`\ell^2`$. Its unnormalized multiplier $`v_k=\sum_j K(j)\zeta^{-kj}`$ vanishes at zero by oddness. From $`K(j)(1-\zeta^j)=-i(1+\zeta^j)`$ at nonzero $`j`$ one gets $`v_1=-i(q-2)`$ and $`v_k-v_{k-1}=2i`$ for $`2\le k\le q-1`$, which proves the assertion by Parseval. In (2) the sums are entries of $`K*\mathbf1_A`$. Their absolute sum over $`A'`$ is at most $`\sqrt{|A'|}\,q\sqrt m\le qm`$. The total displacement term is therefore at most $`\pi m/2`$.

## The integer resultant

The cyclotomic discriminant gives

```math
 \sum_{a\in A}\ln\frac{|\Phi'_q(\zeta^a)|}{q}
   =-m\sum_{\ell\mid q}\frac{\ln\ell}{\ell-1}.                         \tag{3}
```

Indeed differentiate the Möbius product $`\Phi_q(T)=\prod_{r\mid q}(T^r-1)^{\mu(q/r)}`$ at the primitive roots and take norms. After differentiating $`T^q-1`$, the remaining factors have absolute norms $`\Phi_{q/r}(1)^{m/\varphi(q/r)}`$ for proper divisors $`r`$, equal to one unless $`q/r`$ is prime. If every primitive cell is matched and $`u=m`$, (2) and (3) already bound the sum of all neutral logs by the right side of (3) plus $`O(m)`$.

Each omitted anchor has $`|\ln(|\Phi'_q(\zeta^a)|/q)|\le\tau(q)\ln(2q)`$, since every remaining Möbius factor $`|\zeta^{ar}-1|`$ lies between $`2\sin(\pi/q)`$ and two. On the unit circle $`\ln^+|\Phi_q|\le C\tau(q)\ln(2q)`$. Indeed on $`|T|=1+1/q`$ all factors $`|T^r-1|`$ lie between $`1/q`$ and $`e^{1}+1`$, and the maximum modulus principle gives the bound inside. Omitting $`k`$ anchors and adding $`k+e`$ unmatched neutral conjugates costs at most the last term in (1). The two real conjugates contribute at most $`m\ln(1+B)+m\ln2`$ by the linear factorization of $`\Phi_q`$. Since $`P`$ is irreducible, monic and nontorsion, the product of $`|\Phi_q|`$ over all its conjugates is the absolute value of a nonzero integer resultant. Its logarithm is nonnegative, proving (1).

Finally $`m\sim q/b`$ and $`\sum_{\ell\mid q}\ln\ell/(\ell-1)\sim(b-1)\ln y`$ by Mertens' theorem and partial summation. Also $`\ln\tau(q)\le(\ln2)(\ln q)/\ln y=o(\ln q)`$ since all prime factors of $`q`$ exceed $`y`$. The stated lower bound for $`k`$ follows when $`e`$ is bounded.
