# Deleting a few power sites separates all short signed sums

Fix $`C>0`$ and $`0<\varepsilon<1`$. There are $`\delta,\eta,\kappa>0`$ with the following property outside $`O(X^\varepsilon)`$ primes in each dyad $`X<p\le2X`$. Put $`n=\lceil C\ln p\rceil`$. Consider **every** $`x\in\mathbb F_p^\times`$ of order at least $`n`$ at which the first $`n`$ powers have at most $`p^\delta`$ distinct binary sums. For every dilation $`v\in\mathbb F_p^\times`$ and every integer $`1\le t\le T`$ in the range below, one can delete at most $`C_t`$ sites from $`0\le j<p^{\kappa/t}`$ so that on the remaining sites

```math
  F(x)\ne0\quad\Longrightarrow\quad |vF(x)|_p>p^\eta
  \qquad\text{for every signed sum of at most }t\text{ powers}.          \qquad (1)
```

Here $`|z|_p`$ is the least absolute integer representative. Signs are arbitrary and sites may repeat. Exact zero sums are allowed. The deleted sites can depend on $`p,x,v,t`$, but one deletion works for every word. One may take $`C_t\le\exp(Bt^5\ln(2t))`$ with absolute $`B`$. The same exceptional primes work simultaneously through $`T=\lfloor a(\ln n/\ln\ln n)^{1/5}\rfloor`$ for a sufficiently small absolute $`a>0`$ and all large $`n`$. In particular the entire original window fits in every one of these horizons.

On every translated frequency progression of length at least $`p^{1-\eta/2}`$, the **original** sum of cosines, with all sites retained, has the Gaussian moments through order $`T`$, with uniform additive error tending to zero. We prove this after (1).

## A rational line in the field of a power

Let $`\alpha`$ be an algebraic number with a conjugate $`\beta=\sigma(\alpha)`$ multiplicatively independent of $`\alpha`$ modulo roots of unity. Fix $`w\ne0`$ in $`\mathbb Q(\alpha)`$. There is a set of at most $`C_t`$ integer exponents meeting **every representation** of a nonzero member of $`\mathbb Qw`$ as a signed sum of at most $`t`$ powers of $`\alpha`$. The exponents in this native assertion may be negative and have no width bound.

Indeed, put $`c=\sigma(w)/w`$. Whenever $`F(\alpha)\in\mathbb Qw\setminus\{0\}`$, the labeled terms of $`F(\beta)-cF(\alpha)`$ sum to zero. Partition them into minimal nonempty vanishing blocks. Some block mixes the two bases, since otherwise the pure $`\alpha`$ blocks would sum to $`-cF(\alpha)=0`$. Choose an ordered mixed block of size $`k\le2t`$, divide by one term and move its constant to the other side. This is a nondegenerate unit equation in $`k-1`$ variables. For each ordered choice of bases and signs its coefficients are fixed, and its variables belong to $`\langle\alpha,\beta\rangle^{k-1}`$, of rank at most $`2(k-1)`$. For $`k=2`$ the ratio is prescribed. Otherwise Amoroso–Viada bound the number of ratio tuples by $`(8s)^{4s^4(s+r+1)}`$ for $`s=k-1`$ variables in rank $`r`$. [Amoroso–Viada, Theorem 6.2](https://iris.unito.it/retrieve/handle/2318/1944876/1212223/Duke5.pdf#page=27)

The tuple determines some cross-base ratio $`\alpha^i/\beta^j`$. Independence determines both integers $`i,j`$ from that ratio, and then every other exponent in the block is determined as well. Taking the union of the exponents over these solutions, the at most $`4^k`$ choices of signs and bases, and $`2\le k\le2t`$, gives $`C_t`$ as claimed. Repeated or canceling labeled terms cause no change to the argument.

## Choosing a native root for each slow multiplier

Write $`S_j(y)`$ for the set of binary sums of the first $`j`$ powers of $`y`$. Put $`A=(2X)^\delta`$ and $`m=\lceil\log_2(A+1)\rceil`$. Take $`\delta<C\ln2`$, so $`m\le n`$ for large $`X`$. Two width-$`m`$ words agree at any candidate $`x`$. Their signed difference, after trimming zeros and adjusting its sign, is monic with constant coefficient $`\pm1`$. Over all such words its irreducible factors give at most $`m3^m=X^{\gamma+o(1)}`$ monic unit polynomials, where $`\gamma=\delta\log_2 3`$. At least one factor $`P`$ vanishes at $`x`$. Every label has degree $`d<m`$ and $`H=\ln M(P)\le\frac12\ln m`$ by Jensen's inequality and Parseval for its host polynomial.

Outside $`X^{\gamma+\delta+o(1)}`$ primes, every such marked factor at a slow $`x`$ has $`|S_n(\alpha)|\le2A`$ for its complex root $`\alpha`$. To see this, take one representative per native value at a fixed width $`n`$. For two different representatives their difference $`D`$ has nonzero integral norm at $`\alpha`$, of log absolute value at most $`d\ln n+nH`$. It vanishes modulo only $`(\ln X)^{O(1)}`$ dyadic prime–root pairs, counting at most $`d`$ marked roots per prime. On two uniform independent representatives the extra collision probability, summed over all those pairs, is consequently $`(\ln X)^{O(1)}`$. When $`|S_n(\alpha)|>2A`$ and $`|S_n(x)|\le A`$, Cauchy–Schwarz gives an extra collision probability of at least $`1/A-1/|S_n(\alpha)|>1/(2A)`$. Sum over all labels and the $`O_C(1)`$ possible widths.

For sufficiently small $`\delta/C`$, these surviving labels have a multiplicatively independent conjugate. First, if $`\alpha`$ is a root of unity of order $`r`$, its specialization has order dividing $`r`$, so $`r\ge n`$. There is an absolute $`A_0`$ such that every primitive $`r`$th root has $`\ln |S_\ell(\alpha)|\ge\ell(\ln2)/2`$ for all sufficiently large $`\ell`$ when $`r\ge A_0\ell`$. Apply this at $`\ell=\lfloor n/A_0\rfloor`$ to contradict the surviving size bound. [Uniform cyclotomic estimate, (1) and its finite bound](near-full-binary-entropy-for-prefixes-of-high-order-roots-of-unity.md)

For a nontorsion unit, conjugates have the same positive absolute logarithmic height. A multiplicatively dependent conjugate therefore lies in $`\mu_\infty\alpha`$ or $`\mu_\infty\alpha^{-1}`$. If all conjugates do, choose a common multiple $`L`$ of the finitely many torsion orders. Then $`K=\mathbb Q(\alpha^L)`$ has degree at most two. With $`e=[\mathbb Q(\alpha):K]`$, the relative norm $`y`$ of $`\alpha`$ is $`\alpha^e`$ times a root of unity. Thus $`y`$ is a nontorsion unit in $`K`$ and $`\ln M(y)\le H`$, by the degree formula for height. Such a unit has Mahler measure at least $`(1+\sqrt5)/2`$, by its integral trace and norm $`\pm1`$. Breuillard–Varjú's entropy bound gives $`\ln|S_n(\alpha)|\ge c n\min(H,\ln2)`$ with absolute $`c>0`$: finite-width log support is at least the asymptotic rate times $`n`$, by subadditivity, and binary and signed bits differ by an affine change. This again exceeds $`\ln(2A)`$ for sufficiently small $`\delta/C`$. [Breuillard–Varjú, Theorem 5](https://arxiv.org/pdf/1510.04043#page=3)

## Transferring rational proportionalities

For $`t\le T`$ take $`U=\lceil(2X)^{\kappa/t}\rceil`$ and $`V=\lceil(2X)^\eta\rceil`$. For each label remove the dyadic primes at which a nonzero native relation test becomes zero. Use all tests $`bF(\alpha)-aG(\alpha)`$ for signed words of at most $`t`$ terms each on $`[0,U)`$, with $`|a|,|b|\le V`$. A word may be empty. For a nonzero test divide out the common smallest power of $`\alpha`$, which is a unit. There are at most $`V^2 U^{2t-1}\exp(O(t\ln(2t)))`$ resulting tests: mark a slot with exponent zero, then choose the remaining exponents, assignments to the two word lists, signs and coefficients. The log absolute norm is at most $`d\ln(2tV)+UH`$. Charging its prime divisors and summing over all labels and all $`t`$ costs at most $`X^{\gamma+2\eta+2\kappa+o(1)}`$ primes. Indeed $`U`$ dominates every fixed power of $`\ln X`$ throughout the indicated range. Choose the positive constants so that

```math
 \gamma+\max(\delta,2\eta+2\kappa)<\varepsilon                         \qquad (2)
```

as well as the preceding smallness condition on $`\delta/C`$. Both removals together give the stated exceptional-prime allowance.

Fix $`v`$. If any nonzero $`F(x)`$ has $`|vF(x)|_p\le p^\eta`$, choose such a word $`G`$ as an anchor and let $`b`$ represent $`vG(x)`$. For every other such $`F`$, let $`a`$ represent $`vF(x)`$. Then $`bF(x)=aG(x)`$, and the sieve forces $`F(\alpha)=(a/b)G(\alpha)\ne0`$. All the words belong to one rational line. Delete the bounded set supplied by the native argument, proving (1). If there is no anchor the empty deletion works. The argument uses no count over dilations.

## Moments on a long frequency progression

Write $`e_p(y)=\exp(2\pi i y/p)`$ and $`Z(h)=\sqrt{2/n}\sum_{j<n}\cos(2\pi h x^j/p)`$. Let $`h`$ be uniform on $`h_0+v[0,J)`$, with $`p^{1-\eta/2}\le J\le p`$. In the sum $`Z'`$ omit the sites given by (1) for order $`T`$ and this $`v`$. For $`1\le s\le T`$, each nonconstant character in the expansion of $`(Z')^s`$ has progression average of absolute value at most $`p/(2Jp^\eta)`$ by the geometric sum. The difference from the full-field moment is at most $`(2n)^{s/2}p^{-\eta/2}=o(1)`$ uniformly in $`s`$.

For clarity, the zero terms in this expansion have exactly their native meaning, by the sieve with one empty word. In a minimal signed zero block of size $`b\ge3`$, fix its first exponent and divide by that power. The same unit-equation bound, now in $`b-1`$ copies of the cyclic group $`\langle\alpha\rangle`$, gives at most $`n\exp(O(b^5\ln(2b)))`$ choices including signs. A two-term zero uses one site twice with opposite signs. A partition with a block larger than two has at most $`\lfloor(s-1)/2\rfloor`$ blocks. After normalization its total contribution, summed over all such partitions, is at most $`n^{-1/2}\exp(O(s^5\ln(2s)))`$. Here the number of partitions is at most $`s^s`$, and the sum of the fifth powers of their block sizes is at most $`s^5`$.

For even $`s=2r`$ the pairings on $`m'`$ retained sites contribute between $`(2r-1)!!(m')_r/n^r`$ and $`(2r-1)!!(m'/n)^r`$, where $`(m')_r`$ is the falling factorial. The lower count uses distinct sites for different pairs. Odd orders have no pairings. Choose $`a`$ small enough that $`C_T`$ and all the preceding exponential counting factors are at most $`n^{1/10}`$ for large $`n`$. Since $`m'\ge n-C_T`$, the paired counts differ from the standard Gaussian moments by $`o(1)`$ uniformly in these orders. Finally $`|Z-Z'|\le C_T\sqrt{2/n}`$. The even moment bounds give $`\mathbb E(|Z'|+1)^{s-1}\le\exp(O(T\ln(2T)))=n^{o(1)}`$, using the even order $`s`$ or $`s-1`$. The inequality for the difference of two $`s`$th powers now restores the deleted sites. Thus for $`G`$ a standard real Gaussian,

```math
  \max_{1\le s\le T}\left|\mathbb E_{h\in h_0+v[0,J)}Z(h)^s
                   -\mathbb E G^s\right|=o(1).                          \qquad (3)
```

The error is uniform in all the stated progressions and slow multipliers on the surviving primes. In particular the local spectral distribution converges to the standard Gaussian at each fixed normalized threshold. [Signed zero blocks in the original prime-cycle window](sparse-subsets-in-the-original-prime-cycle-window.md#counting-signed-relations-with-repetitions)
