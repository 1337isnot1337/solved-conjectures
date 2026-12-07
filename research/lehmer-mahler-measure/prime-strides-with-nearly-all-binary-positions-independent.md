# Prime strides with nearly all binary positions independent

Let $`S_m(y)`$ be the set of endpoints of the binary words on $`1,y,\ldots,y^{m-1}`$ in the prime field. A set of positions is dissociated if all its binary words give different endpoints. Put

```math
 F(m)=\left(\frac{\ln(e^e+m)}{\ln\ln(e^e+m)}\right)^3.
```

For every $`0<\epsilon<1`$ set $`m=\lfloor\epsilon\ln p/(4\ln3)\rfloor`$. Outside a set of primes with counting function $`O_\epsilon(X^\epsilon)`$, the statements below hold at every sufficiently large prime, simultaneously for every $`x\in\mathbb F_p^\times`$ with $`\varphi(\mathrm{ord}_p x)\ge m`$. Here $`\varphi`$ is Euler's totient. For every real $`2\le U\le m^2/2`$, omit at most $`O(\ln m/\ln U)`$ primes $`r\in[U,2U]`$. At each remaining stride the following bounds hold for the actual positions $`0,r,\ldots,(m-1)r`$.

- For any fixed $`0<\eta<1`$, if $`U\ge A_\eta F(m)`$, at least $`(1-\eta)m`$ positions are dissociated.
- If $`U\ge A F(m)\ln\ln m`$, all but $`o(2^m)`$ of the binary words have a unique endpoint among the $`2^m`$ words.
- If $`U\ge A F(m)\ln m`$, all $`2^m`$ endpoints are distinct.

The constant $`A`$ is absolute, and the error in the second assertion is uniform. The omitted fraction of prime strides at each displayed threshold tends to zero. In particular, at the first threshold a width of $`O_{\epsilon,\eta}(\ln p\,F(\ln p))`$ in the original powers contains a dissociated set of at least $`(1-\eta)m`$ positions. Its ordinary binary support has size at least $`2^{(1-\eta)m}`$. The length factor $`F(\ln p)`$ still grows with the prime. The logarithmic-width positive exponent required for Lehmer remains open. [Prime-field criterion, Theorem 4](https://arxiv.org/pdf/1810.13363#page=3)

## Simultaneous transfer of word equalities

On a dyadic interval $`X<p\le2X`$ set $`N=\lfloor\epsilon\ln(2X)/(4\ln3)\rfloor`$. Form all nonzero polynomials with coefficients in $`\{-1,0,1\}`$ and degree below $`N`$, removing any initial power of the variable and making the leading coefficient positive. Substitute $`T^r`$ for the variable, for every integer $`1\le r\le N^2`$. The nonconstant hosts are monic with constant term of absolute value one. Collect their distinct monic irreducible factors. There are at most $`N^5 3^N`$ of them, each of degree at most $`N^3`$. All their complex roots have modulus at most two, by dominance of the leading power of the original signed polynomial outside that disk.

Remove the dyadic prime divisors of every resultant of two distinct collected factors. Each resultant is a nonzero integer of absolute value at most $`4^{N^6}`$ by its expression as a product of root differences. This costs at most $`X^{\epsilon/2+o(1)}`$ primes per dyad and thus $`O_\epsilon(X^\epsilon)`$ up to $`X`$. The exclusion is independent of $`x,U,\eta`$.

At a surviving prime, if no collected factor vanishes at $`x`$, every stride through $`N^2`$ has full binary injectivity. Otherwise exactly one collected factor $`P`$ vanishes there. Fix a complex root $`\alpha`$ of $`P`$. For every tested stride $`r`$, the whole partition of length-$`m`$ words by endpoint at $`x^r`$ equals the partition at $`\alpha^r`$. Indeed a nonzero difference vanishing modulo $`p`$ has its trimmed host divisible by the sole marked factor. The converse follows by reduction. Thus a single unit of degree $`d\le N^3`$ controls all these strides, including those where the words are all distinct.

## The exceptional prime strides of a single unit

If $`\alpha`$ has finite order $`b`$, the order of $`x`$ divides $`b`$, so $`d=\varphi(b)\ge m`$. Also $`b\le2d^2`$ by the elementary bound $`\varphi(b)\ge\sqrt{b/2}`$. Omit primes $`r\mid b`$ in $`[U,2U]`$ at cost $`O(\ln m/\ln U)`$. At every remaining stride $`\alpha^r`$ still has degree at least $`m`$, so no nonzero polynomial of degree below $`m`$ can give a collision.

Suppose $`\alpha`$ is nontorsion. For a prime $`r`$ put $`E=\mathbb Q(\alpha^r)`$ and $`e=[\mathbb Q(\alpha):E]\le r`$. If $`e=r`$, then $`r\mid d`$. If $`1<e<r`$, let $`z=N_{\mathbb Q(\alpha)/E}(\alpha)`$, so $`z^r=(\alpha^r)^e`$. Choose integers $`a,b`$ with $`ae+br=1`$. Then $`\gamma=z^a(\alpha^r)^b\in E`$ has $`\gamma^r=\alpha^r`$. Since $`\alpha\notin E`$, the ratio $`\alpha/\gamma`$ is a primitive $`r`$th root of unity in $`\mathbb Q(\alpha)`$. The product of primes of the first type divides $`d`$. For the second type, the compositum of the corresponding cyclotomic fields has degree $`\prod_r(r-1)\le d`$. Together these omit $`O(\ln m/\ln U)`$ primes in the interval. This argument also covers bounded $`U`$ by enlarging the absolute constant. [Degree-preserving prime powers](one-stride-for-independent-binary-choices-in-a-prime-cycle.md#degree-preserving-primes)

On every remaining stride the power preserves the degree, so $`\ln M(\alpha^r)=r\ln M(\alpha)`$. Dobrowolski's theorem and $`d\le N^3`$ give $`\ln M(\alpha)\ge c/F(m)`$ for an absolute $`c>0`$ and sufficiently large primes. The bounded degrees are included by finiteness at bounded measure. [Dobrowolski's degree bound](https://doi.org/10.4064/aa-34-4-391-401)

## Three counts on the same positions

Write $`M=M(\alpha^r)`$. The native binary erasure estimate retains all but a fraction $`O((1+\ln M)/M^2)`$ of the sites in a dissociated set when $`M\ge2`$. Taking $`A_\eta`$ sufficiently large gives the first assertion. The number of primes in $`[U,2U]`$ is comparable to $`U/\ln U`$ for large $`U`$, and $`F(m)/\ln m\to\infty`$. Thus there are surviving strides even at the first scale. [Erasure estimate and its Gaussian bound](certifying-ordinary-binary-growth-by-digit-tests-on-the-original-powers.md#erasing-sites-for-an-arbitrary-digit-alphabet)

For the second assertion let $`C_m`$ be the probability that two independent fair words have the same endpoint. A uniform word has on average $`2^m C_m-1`$ other words with the same endpoint. A particular signed difference of weight $`s`$ occurs with probability $`2^{-m-s}`$. Thus, writing $`\vartheta(v)=\sum_{j\in\mathbb Z}e^{-vj^2}`$, the Gaussian estimate in the preceding reference gives

```math
 2^m C_m-1
 \le \sum_{0\ne G:\,G(\alpha^r)=0} e^{-(\ln2)\|G\|_2^2}
 \le \vartheta((\ln2) M^2)^m-1 .
```

The sum here is over all integral coefficient vectors of length $`m`$. At the second scale choose $`A`$ so $`M^2\ge(\ln m)^2`$. The right hand side tends to zero uniformly, which bounds the proportion of words having any competitor. At the third scale choose $`A`$ so $`M>\sqrt m`$. Every nonzero signed word difference has Mahler measure at most its coefficient Euclidean norm, at most $`\sqrt m`$, by Jensen's inequality and Parseval. A difference vanishing at $`\alpha^r`$ would have measure at least $`M`$. This proves full injectivity and completes the transfer to the finite group.
