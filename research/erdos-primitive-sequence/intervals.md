# How many primitive density peaks fit in a translated interval?

Write $`A(X)=|A\cap[1,X]|`$ for a primitive set of positive integers, so distinct members cannot divide one another. Say $`E\subseteq\mathbb N`$ is a set of peaks with density $`\delta>0`$ if $`A(2^m)\ge\delta 2^m`$ for all $`m\in E`$. The question of [Erdős, 1980, p. 101](https://users.renyi.hu/~p_erdos/1980-03.pdf#page=13) concerns the possible $`E`$. Put

```math
 P_E(H)=\sup_{u\in\mathbb Z_{\ge0}}|E\cap(u,u+H]|,\qquad
 f(H)=\sqrt{\log H}\,\log\log H .
```

Here and below $`H`$ is an integer, the exponents are positive integers, and unmarked logarithms are natural.

**Theorem.** For each fixed $`\delta>0`$, there are $`c_\delta>0`$ and $`H_\delta`$ such that for all primitive $`A`$, sets of peaks $`E`$ with this density and $`H\ge H_\delta`$,

```math
 P_E(H)\le H\exp(-c_\delta f(H)).
 \tag{1}
```

Conversely, for **every** $`a>0`$ there are a single primitive set $`A`$, a constant $`\delta>0`$ and a set of peaks $`E`$ with this density such that

```math
 \lim_{H\to\infty}\frac{\log(H/P_E(H))}{f(H)}
 =\lim_{H\to\infty}\frac{\log(H/|E\cap[1,H]|)}{f(H)}=a.
 \tag{2}
```

This is an order-sharp bound without a spacing hypothesis. It does not optimize the dependence on $`\delta`$. In (2) we select a set of peaks, with no assertion that there are no others. The [short-interval harmonic-sum theorem of Erdős, Sárközy and Szemerédi, pp. 38–39](https://combinatorica.hu/~p_erdos/1970-09.pdf) gives $`P_E(H)\ll_\delta H/\sqrt{\log H}`$ by summing over the dyadic cutoffs. The [counting theorem](counting-test.md) and its critical constant concern growth *from the origin* under a lower bound on gaps. In the construction below $`h_j=2a+o(1)`$ in that theorem, so its series diverges for every shift. The gap hypothesis cannot simply be dropped from that test.

**Corollary.** For any function $`G`$ on the positive integers with values at least one, the following are equivalent.

* There exist a primitive set $`A`$ and a constant $`\delta>0`$ such that there are at least $`G(H)`$ exponents $`1\le m\le H`$ with $`A(2^m)\ge\delta 2^m`$ for all sufficiently large $`H`$.
* $`\liminf_{H\to\infty}\log(H/G(H))/f(H)>0`$.

Necessity follows from (1) with all qualifying exponents. For sufficiency choose $`a`$ strictly between zero and the lower limit and apply (2). Thus one can characterize all eventual lower bounds on the number of peaks even without specifying their locations.

## Proof of the uniform upper bound

We construct a joint distribution on pairs of integers. Its first marginal samples the intervals $`[1,2^m]`$ for a suitable group of peaks, and its second marginal is close to the same law. Each pair is in proper divisibility order. In the terminology of the [transport criterion](transport.md), this will force a small transport deficiency. Only its elementary necessary direction is needed.

### Choosing a scale with controlled concentration

If (1) is false, there are examples with a fixed $`\delta`$ and arbitrarily large lengths for which $`\log(H/P_E(H))=o(f(H))`$. We work along this sequence of examples. Rounding the lengths up to the next power of two costs at most $`\log 2`$ in the numerator. Write

```math
 \rho_s=P_E(2^s)/2^s,\qquad F(s)=-\log_2\rho_s
 \qquad (s=0,1,\ldots,T),
```

where $`T\to\infty`$ and $`F(T)=o(\sqrt T\log T)`$. Each $`E`$ is nonempty, $`F(0)=0`$, and $`F`$ is nondecreasing by splitting intervals in half. Set $`\sigma=2(F(T)+1)/T`$, and take $`t`$ maximizing $`\sigma t-F(t)`$ for $`0\le t\le T`$. The value at $`T`$ exceeds $`\sigma T/2`$, so $`t>T/2`$. Now take an interval of length $`H=2^t`$ realizing the maximum, let $`S`$ be its intersection with $`E`$ and put $`\rho=\rho_t`$, $`M=|S|=\rho H`$. Every interval of $`2^s`$ consecutive integers contains at most

```math
 \rho\,2^s\,2^{\sigma(t-s)}\quad\text{points of }S
 \qquad (0\le s\le t).
 \tag{3}
```

Indeed $`F(t)-F(s)\le\sigma(t-s)`$. Intervals meeting nonpositive integers can be shifted right to start at 1. No control of the position of $`S`$ is necessary.

### Weights on increasing pairs

Let $`v=\lfloor t^{1/3}\rfloor`$. For $`m,n\in S`$, $`d=n-m>0`$, put

```math
 a_{mn}=\frac{2}{\rho v}\sum_{h=t-2v}^{t-v-1}
 \frac{(L-d)_+}{L^2}\,\mathbf 1_{\{d\ge L/t\}},
 \qquad L=2^h.
 \tag{4}
```

Take zero for $`d\le0`$. The following estimates are uniform in the row or column in question.

```math
 \begin{aligned}
 r_m=\sum_n a_{mn}&\le 1+o(1),&
 c_n=\sum_m a_{mn}&\le 1+o(1),
 \\ \sum_m r_m&=(1+o(1))M,&
 a_{mn}&\ll (\rho v d)^{-1}\quad (d>0).
 \end{aligned} \tag{5}
```

To prove the first bounds, partition any interval of length $`D`$ into intervals of length $`B=2^{t-3v}`$ with at most one partial interval. By (3) its count is at most $`(1+o(1))\rho(D+B)`$ since $`\sigma v=o(1)`$. Integrating this bound for the interval of positive distances up to $`D`$ from a point, for $`0\le D\le L`$, gives at most $`(1+o(1))\rho L^2/2`$ for the sum of $`(L-d)_+`$ on its right. On its left the same estimate holds. Here $`B/L\to0`$ uniformly. The pointwise estimate follows by summing $`1/L`$ over powers of two exceeding $`d`$.

For the lower bound on total mass, sum the squared counts of $`S`$ in all sliding intervals of $`L`$ consecutive integers. The counts sum to $`LM`$ and at most $`H+L`$ of them are nonzero. Hence

```math
 \sum_{m,n\in S}(L-|m-n|)_+\ge (LM)^2/(H+L).
```

The contribution of $`|m-n|\lt L/t`$, including the diagonal, is $`O(M L\rho(L/t+B))=o(\rho M L^2)`$ by the interval bound. Since $`L/H=o(1)`$, half the remaining sum gives the required one-sided lower bound after normalizing in (4). This proves (5).

### Random multipliers

Fix $`0<\xi<1/2`$. Choose integers $`w,k`$ by

```math
 w=\left\lfloor\sqrt t\min\left(\log t,
 \sqrt{\frac{\sqrt t\log t}{1+F(T)}}\right)\right\rfloor,
 \qquad k=\lfloor t/(3w)\rfloor.
```

Then

```math
 \frac w{\sqrt t}\to\infty,\quad
 \sigma w=o(\log t),\quad k/w=o(1),\quad
 \frac{k\log w}{1+F(T)}\to\infty.
 \tag{6}
```

Indeed $`(1+F(T))/(\sqrt t\log t)`$ tends to zero, and multiplying it by $`w/\sqrt t`$ gives at most its square root. Also $`w\le\sqrt t\log t`$.

For $`i=1,\ldots,k`$ select one prime $`p_i`$ independently in each band

```math
 t-3v-iw\le\log_2\log_2 p_i\lt t-3v-(i-1)w .
```

Use probabilities $`1/(p_i W_i)`$ with $`W_i`$ the sum of the reciprocal primes in that band. Mertens' estimate gives $`W_i=w\log 2+O(1)`$. Write $`R=\prod_i p_i`$. For each pair with positive weight we have

```math
 \log_2 R\le k 2^{t-3v}=o(d)
```

since $`d\ge2^{t-2v}/t`$. Given $`R`$ select a further prime $`p`$ in

```math
 ((1-\xi)2^d/R,\ 2^d/R]
```

again with probabilities proportional to $`1/p`$. The sum of reciprocal primes here is $`\asymp_\xi 1/d`$ by the prime number theorem for the fixed ratio $`1-\xi`$. All such primes exceed **all** the small bands, uniformly for the pairs in (4). Set $`q=Rp`$. We have $`(1-\xi)2^d\lt q\le 2^d`$.

### Estimating the incoming distributions

For a fixed $`n`$, give each $`m`$ mass $`a_{mn}`$, take $`X`$ uniform on $`[1,2^m]\cap\mathbb N`$, and independently of $`X`$ select the multiplier for this pair. The integer $`Y=qX`$ lies in $`[1,2^n]`$. Its resulting measure has mass $`c_n`$. Its density $`B_n(y)`$ relative to the uniform law on that interval satisfies

```math
 B_n(y)\le (1-\xi)^{-1}\sum_m a_{mn}
 \mathbb E[q\mathbf 1_{\{q\mid y\}}].
```

In fact for a given $`q`$ its relative density is $`2^d`$ on its image and zero elsewhere. Taking the second moment over uniform $`y`$, the probability of joint divisibility by $`q,q'`$ is at most the reciprocal of their least common multiple. Thus

```math
 \mathbb E_y B_n(y)^2
 \le (1-\xi)^{-2}
 \sum_{m,m'} a_{mn}a_{m'n}\mathbb E\gcd(q,q').
 \tag{7}
```

The multipliers in a pair are independent, including when $`m=m'`$. Write $`q'=R'p'`$. The part from $`\gcd(R,R')`$ alone is at most

```math
 c_n^2\prod_i(1+1/W_i)=(1+o(1))c_n^2
```

before the prefactor, by conditioning on $`R`$ and using $`k/w=o(1)`$. It remains to bound the extra contribution when $`p'=p`$.

Fix $`m,R,p`$ from the first multiplier. For any $`R'`$, a coincidence is possible only if

```math
 \log_2(pR')\le d'=n-m'\lt\log_2(pR')-\log_2(1-\xi).
 \tag{8}
```

The interval has length less than one. For the unique possible $`d'`$, the conditional probability of coincidence multiplied by $`p`$ is $`O_\xi(d')`$. This cancels the $`1/d'`$ in (5). We will show that

```math
 \mathbb E_{R'}\left[\gcd(R,R')\,
 \mathbf 1_{\{\text{(8) holds for some }m'\in S\}}\right]
 \ll \rho\,t^{o(1)}.
 \tag{9}
```

It follows that for the fixed first multiplier, summing the excess over $`m'`$ with weights $`a_{m'n}`$ costs $`O_\xi(t^{o(1)}/v)=o(1)`$. Summing over the first multiplier preserves this bound by (5).

### The first different prime

If $`R'=R`$, its contribution in (9) is at most $`\prod_i 1/W_i=o(\rho)`$, by (6) and $`F(t)\le F(T)`$. Otherwise let $`i`$ be the first band with $`p'_i\ne p_i`$. The primes in preceding bands contribute $`\prod_{l\lt i}1/W_l`$ after averaging their matching factors in the gcd. Later bands contribute at most $`\prod_{l>i}(1+1/W_l)\ll1`$. In band $`i`$ the gcd factor is one. We may now omit the mismatch constraint to bound the remaining probability of (8), holding all other primes fixed.

Partition this band into $`w`$ unit intervals $`[s,s+1)`$ in $`\log_2\log_2 p'_i`$. Within one, $`\log_2 p'_i`$ ranges over an interval of length $`2^s`$. Thus the possible $`m'`$ in (8) lie in at most a constant number of intervals of $`2^s`$ consecutive integers. By (3) their count is $`O(\rho\,2^s2^{\sigma(t-s)})`$. For each $`m'`$, the interval for $`\log_2 p'_i`$ has length less than one, so the sum of reciprocal primes in it is $`O(2^{-s})`$ by Chebyshev's bound. Sum over the $`w`$ unit intervals and divide by $`W_i`$. The conditional probability is at most

```math
 O(\rho\,2^{\sigma(3v+iw)}).
```

Combining with the matching factors gives (9), since for an absolute constant $`C`$,

```math
 \sum_{i=1}^k (C/w)^{i-1}2^{\sigma(3v+iw)}
 \ll 2^{\sigma(3v+w)}=t^{o(1)}.
```

Here $`2^{\sigma w}=t^{o(1)}`$ by (6), so the geometric ratio tends to zero.

### Finishing the upper bound

From (7)–(9) and $`\mathbb E_y B_n(y)=c_n`$ we get

```math
 \mathbb E_y |B_n(y)-c_n|\le
 \sqrt{((1-\xi)^{-2}-1)c_n^2+o(1)}
 \ll\sqrt\xi+o(1).
```

The constant on $`\sqrt\xi`$ is absolute. Now take the pair $`(m,n)`$ with probabilities proportional to $`a_{mn}`$. By (5) the sum of the absolute deviations of the row sums from one is $`o(M)`$, and likewise for the columns. Hence the law of $`X`$ differs in total variation by $`o(1)`$ from the equally weighted mixture of uniform laws for $`m\in S`$. The law of $`Y`$ differs from the same mixture by $`O(\sqrt\xi)+o(1)`$.

Let $`D`$ be the set of **proper** multiples of members of $`A`$. It is disjoint from $`A`$. Since $`Y`$ is always a proper multiple of $`X`$,

```math
 \Pr(Y\in D)\ \ge\ \Pr(X\in D)+\Pr(X\in A),\qquad
 \Pr(X\in A)\ge\delta .
```

This is impossible by the two total variation bounds, first choosing $`\xi`$ sufficiently small in terms of $`\delta`$, then taking the examples sufficiently large. This proves (1).

## Sharpness

Fix $`a>0`$ and choose $`0<\eta<a`$. We need a positive proportion of integers for which the number of small prime factors stays in a narrow strip. Write $`\Omega(b;y)=\sum_{p\le y}v_p(b)`$ and $`\Omega(b)=\sum_p v_p(b)`$.

### Narrow strips

Let $`H`$ tend to infinity and put

```math
 T=\log H,\qquad L=\lfloor H e^{-\sqrt T}\rfloor,\qquad
 H\lt n\le H+L,\qquad X=2^n .
```
 There is a constant $`\alpha=\alpha(\eta)>0`$ such that at least $`\alpha X`$ odd integers $`b\in(X/2,X]`$ satisfy

```math
 |\Omega(b;2^d)-\log d|\le\eta\sqrt T\qquad(1\le d\le L).
 \tag{10}
```

First take independent prime valuations $`G_p`$ as in the [simultaneous estimates](prime-factors.md), with $`\Pr(G_p\ge r)=p^{-r}`$ for nonnegative integers $`r`$. Require $`G_2=0`$, of probability $`1/2`$. Consider the partial sums of the centered variables $`G_p-1/(p-1)`$ over odd primes up to $`2^{\exp(t)}`$, $`0\le t\le\log L`$. The means before centering sum to $`t+O(1)`$ and the variances sum to $`t+O(1)`$ uniformly. Partition this time interval into $`K`$ equal parts for a sufficiently large **fixed** $`K`$.

In each part require that the absolute centered increment at its end is at most $`\eta\sqrt T/(4K)`$, and that no partial increment within it has absolute value exceeding $`\eta\sqrt T/4`$. The first event has probability tending to

```math
 \Pr\big(|N|\le\eta/(4\sqrt K)\big)
```

for a standard normal $`N`$. Indeed the variance is $`(\log L)/K+O(1)`$, and the sum of third absolute centered moments is $`O(1+T/K)`$ by the geometric laws and Mertens' estimate, so the Lyapunov central limit theorem applies. The failure probability of the second event is at most $`16/(\eta^2 K)+o(1)`$ by Kolmogorov's inequality. The normal probability is of order $`\eta/\sqrt K`$ for large $`K`$ at fixed $`\eta`$. Choose $`K`$ so that the difference is positive. Independence between the parts gives a positive lower bound depending only on $`\eta`$ for meeting all requirements. The accumulated endpoint errors and the current partial increment together cost at most $`\eta\sqrt T/2`$. Bounded errors in the mean fit in the remaining half for large $`T`$.

For transfer to integers put $`y=2^L`$, $`D=\prod_{p\le y}p^{G_p}`$. Since $`\mathbb E\log D\ll\log y`$, the probability that $`D>X^{1/4}`$ is $`o(1)`$. For each $`D_0\le X^{1/4}`$ supported on these primes, the number of integers in $`(X/2,X]`$ whose factor on these primes is exactly $`D_0`$ is

```math
 (1+o(1))\,\frac{X}{2D_0}\prod_{p\le y}(1-1/p)
 =(1+o(1))\,\frac X2\Pr(D=D_0).
```

The error is uniform. Apply inclusion–exclusion to the remaining factor in $`(X/(2D_0),X/D_0]`$, truncating at $`r=2\lceil50T\rceil`$ and $`r+1`$ for upper and lower bounds. As in [the transfer proof](prime-factors.md#transfer-to-integers), rounding costs $`O((r+2)y^{r+1})=X^{o(1)}`$ and the tail of the main term is $`O((X/D_0)e^{-2T})`$. Both errors are negligible by Mertens' product theorem. Summation over the acceptable vectors proves (10).

### Avoiding all divisors from an earlier group

Here is the interval estimate used to separate the groups. It is a weak form of [Ford's divisor-in-an-interval estimates](https://arxiv.org/abs/math/0401223). We include the short argument to specify all uniformity.

Put $`Z=2^{H+L}`$, $`y=2^L`$. For any $`X\ge Z^2`$, the proportion of integers $`b\le X`$ having **any** divisor in $`(2^{H-1},Z]`$ is

```math
 O(T^{-2}). \tag{11}
```

For the proof put $`\mathcal P=\{p:y\lt p\le Z\}`$ and $`\omega(b)=\sum_{p\in\mathcal P}v_p(b)`$, counting multiplicities. Then

```math
 \Delta=\sum_{p\in\mathcal P}1/p=\log((H+L)/L)+O(1)=\sqrt T+O(1).
```

Uniformly for $`V\ge Z`$ and $`z=1/2`$ or $`5/4`$,

```math
 \sum_{b\le V} z^{\omega(b)}\ll V e^{(z-1)\Delta}.
 \tag{12}
```

In fact for $`z>1`$ expanding over divisors gives the upper factor $`\prod_{p\in\mathcal P}(1+(z-1)/(p-z))`$ by summing the positive differences $`z^k-z^{k-1}`$ on prime powers. For $`z<1`$, put $`g(b)=z^{\omega(b)}`$. Complete multiplicativity and Chebyshev's bound give

```math
 \sum_{b\le V}g(b)\log b
 =\sum_{e\le V}g(e)\sum_{p^k\le V/e}g(p)^k\log p
 \ll V\sum_{e\le V}g(e)/e.
```

The final harmonic sum is at most $`\prod_{p\le V}(1-g(p)/p)^{-1}\ll(\log V)e^{(z-1)\Delta}`$ by Mertens' theorem. Add $`\sum_{b\le V}g(b)\log(V/b)\ll V`$ and divide by $`\log V`$ to prove (12).

By (12) with $`z=5/4`$, the proportion with $`\omega(b)>(5/4)\Delta`$ is exponentially small in $`\Delta`$, since $`1/4-(5/4)\log(5/4)\lt0`$. The expected base-two logarithm of the full factor of $`b`$ on primes at most $`y`$ is $`O(L)`$ by summing $`(\log_2 p)/(p-1)`$. Thus outside a further $`O(T^{-2})`$ proportion that logarithm is at most $`T^2L`$.

For a remaining $`b`$ with a divisor as in (11), removing the small primes from that divisor produces some $`d\mid b`$ supported on $`\mathcal P`$ and satisfying

```math
 2^{H-U}\lt d\le Z,\qquad U=1+T^2 L=o(H).
```

Let $`\mathcal D`$ be all such candidate $`d`$. With $`z=1/2`$ we claim

```math
 \sum_{d\in\mathcal D}\frac{z^{\omega(d)}}{d}\ll \frac U H e^{z\Delta}.
 \tag{13}
```

Insert the weight $`\log_2 d\ge H/2`$ on the left and expand it as $`\sum_{p^k\mid d}\log_2 p`$, $`k\ge1`$. Write $`d=e p^k`$. For fixed $`e`$, the primes contributing with $`k=1`$ lie in a multiplicative interval of ratio at most $`2^{U+L}`$, so the sum of $`(\log_2 p)/p`$ is $`O(U)`$ by Chebyshev's bound on each factor-two interval. For $`k\ge2`$ the sum of $`(\log_2 p)/p^k`$ is absolutely bounded. The sum over all $`e`$ supported on $`\mathcal P`$ is at most $`\prod_{p\in\mathcal P}(1-z/p)^{-1}\ll e^{z\Delta}`$ with the weights $`z^{\omega(e)}/e`$. This proves (13).

Finally, for $`b=dq`$ with $`\omega(b)\le(5/4)\Delta`$, insert the majorant $`2^{5\Delta/4}z^{\omega(d)}z^{\omega(q)}`$. Since $`X/d\ge Z`$, (12) and (13) bound the proportion by

```math
 \ll 2^{5\Delta/4}e^{(z-1)\Delta}\frac U H e^{z\Delta}
 \ll T^2\exp\left(-\left(1-\tfrac54\log2\right)\sqrt T\right).
```

This is $`o(T^{-2})`$, completing the proof of (11).

### Choosing the exponents and integers

Take all sufficiently large powers $`H=8^j`$. In the interval $`(H,H+L]`$ use the exponents

```math
 H+l D_H,\qquad
 D_H=\lceil\exp(a f(H))\rceil,\qquad
 1\le l\le \lfloor L/D_H\rfloor .
 \tag{14}
```

Let $`E`$ be the union of these groups. For every such $`n`$ take a set $`S_n`$ of at least $`\alpha 2^n`$ integers of (10). From each $`S_n`$ remove all multiples of members of $`S_m`$ for earlier $`m\in E`$. For earlier groups of parameters $`H'`$ we have $`n\ge 2(H'+L')`$. Thus (11) bounds the loss divided by $`2^n`$ from the **entire** earlier group by $`O((\log H')^{-2})`$. This is summable over the powers of eight.

Within the same group suppose $`m\lt n`$ and $`b=xq`$ with $`x\in S_m`$, $`b\in S_n`$. Put $`d=n-m`$. Then $`q\le 2^{d+1}`$ and by (10) at $`d\le L`$, $`\Omega(q;2^d)\le 2\eta\sqrt T`$. Taking $`z=1/\sqrt T`$ in the [uniform moment bound (2)](counting-test.md#sufficiency), the loss divided by $`2^n`$ to this $`m`$ is

```math
 \ll d^{-1}\exp(\sqrt T+\eta\sqrt T\log T).
```

Indeed $`d^{1/\sqrt T}\le e^{\sqrt T}`$ and there are at most $`2^m`$ choices for $`x`$. Summing $`1/d`$ costs at most $`(1+\log H)/D_H`$. The total tends to zero since $`\eta<a`$.

Start sufficiently late that all losses together are at most $`\alpha/2`$ at every exponent. The union $`A`$ of the surviving sets is primitive by the removals and the lack of proper divisibility within any one half-open dyadic interval. Its density at every prescribed cutoff is at least $`\alpha/2`$.

### Counting in arbitrary windows

For any large integer $`V`$, take the largest power of eight $`H\le V/2`$, so $`H>V/16`$. Then

```math
 |E\cap[1,V]|\ge\lfloor L/D_H\rfloor
 = V\exp(-(a+o(1))f(V)).
```

Here $`\sqrt{\log H}=o(f(H))`$ and $`f(V)-f(H)=o(1)`$. Conversely all groups with parameter $`H\le V`$ together contain at most

```math
 \sum_{H\le V,\ H=8^j} H e^{-a f(H)}
 \ll V e^{-a f(V)}
```

points since $`f(8H)-f(H)\to0`$. An interval of length $`V`$ meets at most one group with parameter greater than $`V`$, by the separation of the starting positions. Its count from such a group is at most $`1+V e^{-a f(V)}`$. This gives the matching upper estimate on $`P_E(V)`$, proving (2).
