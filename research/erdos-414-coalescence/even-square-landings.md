# Many even squares receive a single jump of growing length

Write $h(n)=n+\tau(n)$. For a set of real scales $Y$ of logarithmic density one, the number of even $s\in[Y,2Y]$ for which $s^2=h(n)$ for some $n$ is at least

```math
 \frac{Y}{(\log Y)^{\log 2+o(1)}} .
```

The constructed jumps have length $(\log Y)^{2\log 2+o(1)}$. The earlier result counts $\gg Y/\log Y$ roots up to $Y$ of each parity for every sufficiently large $Y$. The present exponent gives more even roots on the stated set of scales. The new construction gives immediate predecessors of the square; they lie above the preceding square. [Earlier square-predecessor theorem](square-predecessors.md) · [Li's annular formulation of the full problem](https://arxiv.org/abs/2606.17926)

## An exact landing identity

Use an auxiliary large parameter $X$ and let $\ell=\log\log X$. Take the positive odd integer $a$ nearest to $\sqrt{2\ell+1}$ and set $k=(a^2-1)/2$, so $k=\ell+O(\sqrt\ell)$. Suppose $u$ is even, the integers $u-a,u+a$ are squarefree and coprime, and their numbers of prime factors sum to $2k$. With $s=2^ku$ and $n=4^k(u^2-a^2)$ we have

```math
 \tau(n)=(2k+1)2^{2k}=4^k a^2=s^2-n.
```

For example $a=3$, $k=4$, $u=82618$ gives $u-3=5\cdot13\cdot31\cdot41$ and $u+3=7\cdot11\cdot29\cdot37$. The resulting jump of length 2304 lands on $1321888^2$.

## Counting the required factorizations

For $\sqrt X\le N\le X$, count even $u\in(N,2N]$ with $(u,a)=1$, both shifts squarefree and $\omega(u-a)+\omega(u+a)=2k$. The two odd shifts are then coprime, since their greatest common divisor divides $2a$. We prove that, outside a set of $N$ of logarithmic measure $o(\log X)$, their count is $\gg N/(\sqrt\ell\log(2\ell))$.

For real $|\theta|\le\pi$ put $g_\theta(v)=\mu^2(v)\mathbf{1}_{(v,a)=1}\exp(i\theta\omega(v))$ and form the normalized sum

```math
 T_N(\theta)=\frac1N\sum_{\substack{N\lt u\le2N\\2\mid u}}
     g_\theta(u-a)g_\theta(u+a).
```

The desired proportion is the integral of $T_N(\theta)e^{-2ik\theta}$ over $[-\pi,\pi]$ divided by $2\pi$. We give details because the shifts depend on $X$ and the required count is an exact integer.

**Small frequencies.** Put $P=\ell^{10}$ and $Z=X^{1/\ell^3}$. At odd primes dividing $a$, exclude $u\equiv0\pmod p$. At odd primes $p\nmid a$, count a root $u\equiv\pm a\pmod p$ towards the exponent when $p\le Z$. For $p\le P$ exclude also the roots modulo $p^2$ of either shift. This models $T_N$ with error $O(P^{-1}+N^{-1/2}+|\theta|\log\ell)$ uniformly in $N$. The square exclusions omitted above $P$ cost $O(\sum_{p>P}p^{-2}+\sqrt N/N)$ by counting the two classes. The mean number of omitted prime factors is $O(\log\ell)$ by summing $O(1/p+1/N)$ over $Z<p\le3N$ and applying Mertens' estimate.

These truncated local factors can be averaged independently, with an additional error $O(e^{-\ell})$. To check this, write each as $1+h_p$ with $|1+h_p|\le1$. Each $h_p$ is a linear combination of a bounded number of root-class indicators modulo $p$ and $p^2$, with bounded coefficients. Expand the product through degree $J=\lceil C\ell\rceil$ in the $h_p$, for a sufficiently large absolute constant $C$. The Chinese remainder theorem, including the even class at 2, gives total normalized error $N^{-1}(C_0 Z)^{J+1}=X^{-1/2+o(1)}$ or smaller. The Taylor remainder for $\prod_p(1+t h_p)$ between $t=0$ and 1 is bounded by the elementary symmetric sum of degree $J+1$ in $|h_p|$, since $|1+t h_p|\le1$ on this interval. Bound $|h_p|$ by twice the indicator of its root classes modulo $p$. Their total mean is $O(\ell)$ by Mertens, so in the independent model this symmetric sum is at most $(C_1\ell)^{J+1}/(J+1)!$. The same residue-class comparison bounds its actual average. These bounds justify the stated truncation error.

The independent expression is $c_{a,P}\prod_p(1+b_p(e^{i\theta}-1))$ over odd $p\le Z$ not dividing $a$, where

```math
 c_{a,P}=\frac12\prod_{p\mid a}(1-1/p)
        \prod_{\substack{2\lt p\le P\\p\nmid a}}(1-2/p^2)
        \gg \frac1{\log(2\ell)}.
```

For $p\le P$ the conditional root probability is $b_p=(2/p-2/p^2)/(1-2/p^2)$, and for $p>P$ it is $2/p$. Thus the corresponding Bernoulli sum has mean $m=2\ell+O(\log\ell)$ and variance $v=2\ell+O(\log\ell)$, using $a\ll\sqrt\ell$ and $\sum b_p^2=O(1)$. Mertens' product estimate gives the lower bound for $c_{a,P}$.

On $|\theta|\le\ell^{-1/3}$ the integral of the model error is $O(\ell^{-2/3}\log\ell+\ell^{-10})=o(c_{a,P}/\sqrt\ell)$. The integral of the independent expression against $e^{-2ik\theta}$, divided by $2\pi$, equals

```math
 \frac{c_{a,P}}{\sqrt{2\pi v}}
 \left(\exp\!\left(-\frac{(2k-m)^2}{2v}\right)+o(1)\right).
```

Indeed on $|\theta|\le(\log\ell)/\sqrt\ell$ expand the logarithm of the product as $im\theta-v\theta^2/2+O(\ell|\theta|^3)$. The remainder is uniformly $o(1)$ there, and the Gaussian bounds its integrated effect by $o(1/\sqrt\ell)$ before multiplication by $c_{a,P}$. On the rest of the small-frequency range the product is $O(e^{-c v\theta^2})$, by taking each Bernoulli factor's modulus squared. The Gaussian main term is bounded below by a fixed positive multiple of $c_{a,P}/\sqrt\ell$, since $|2k-m|=O(\sqrt\ell)$.

**Large frequencies.** We use the non-pretentious case of Tao and Teräväinen's Theorem 3.1 with its shift and modulus bounds. For $\ell^{-1/3}\le|\theta|\le\pi$, their pretentious distance squared, minimized over the characters and archimedean twists in (1.18), satisfies

```math
 \mathcal M(g_\theta;X^2,(\log X)^{1/125})\gg \ell^{1/3}.
```

Here only the values at primes enter. They equal $e^{i\theta}$ outside the primes of $a$. For clarity, the case split following (4.9) in their proof uses primes above $\exp((\log X)^{3/4})$ for nonprincipal characters or large twists, and above $\exp((\log X)^{1/2})$ for principal characters with $(\log X)^{-1/2}\le|t|<2\ell$. It yields $\gg\ell$ in these cases. For the remaining principal twists use primes between $(\log X)^{1/125}$ and $\exp((\log X)^{1/4})$. Each summand before its $1/p$ weight is $1-\cos\theta+O((\log X)^{-1/4})\gg\ell^{-2/3}$. Their reciprocal sum is $\gg\ell$ and all these primes exceed $a$. This proves the displayed bound for the present frequency cutoff. [Tao and Teräväinen, Theorem 3.1 and §4.1](https://arxiv.org/abs/2512.01739)

Take the theorem's parameter $L=\exp(c_0\ell^{1/3})$ with $c_0>0$ sufficiently small. Both multiplicative functions are $g_\theta$, the modulus is 2, and the shifts are $-a,a$. All obey the bound $O(L^c)$ in (3.4). For each such $\theta$, (3.4) and the theorem's exceptional measure bound imply

```math
 \frac1{\log X}\int_{\sqrt X}^X |T_N(\theta)|\,\frac{dN}{N}
 \ll \exp(-c_1\ell^{1/3})
```

for an absolute $c_1>0$. Integrate this inequality over the large frequencies. By Markov's inequality, outside logarithmic measure $o(\log X)$ the entire absolute integral is at most $\ell^{-2}$. In particular it cannot cancel the small-frequency main term on those scales. This proves the asserted lower bound on the count of $u$.

## Returning to the square roots

For each good $N$ take $Y=2^k N$. Distinct $u$ give distinct roots in $[Y,2Y]$. Uniformly for these $N$, $\log\log Y=\ell+O(1)$ and $2^k=\exp((\log2)\ell+O(\sqrt\ell))$. The count and jump size now follow from the landing identity.

To see that the resulting root scales have logarithmic density one globally, use the successive parameter values $X_j=\exp(2^j)$. Before rescaling, the intervals $[\sqrt{X_j},X_j]$ abut. Their logarithms move by $k_j\log2=O(j)$ when passing to $Y$. The gaps this can leave through block $J$ have total length $O(J^2)$ on the logarithmic scale. The exceptions from the correlation estimate contribute $\sum_{j\le J}o(2^j)=o(2^J)$, also valid at intermediate endpoints because a block starts at logarithmic height comparable to $2^J$. This proves the density claim. The construction does not show that a trajectory entering from a previous square interval reaches any of these predecessors.
