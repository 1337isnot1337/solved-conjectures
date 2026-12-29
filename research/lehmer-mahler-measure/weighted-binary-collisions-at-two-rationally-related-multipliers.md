# Weighted binary collisions at two rationally related multipliers

Fix a rational number $`q=a/b\ne0,\pm1`$ in lowest terms. For $`x\in\mathbb F_p^\times`$, let $`\mu_m(x)`$ be the law of $`\sum_{i=0}^{m-1}\epsilon_i x^i`$ for independent fair bits, and $`S_m(x)`$ its support. At a density-one set of primes, **every pair** $`x,qx`$ has a member whose collision entropy is at least $`\min(m\log2,\tfrac12\log p)-O(\log\log p)`$ simultaneously at all logarithmic widths. If $`x`$ has a binary collision within $`o(\log p)`$ positions, the companion $`qx`$ attains the full coefficient $`1`$ of $`\log p`$.

## A finite prime-root inequality

Use natural logarithms. For $`m\ge1`$ define

```math
 C_m(x)=\sum_y\mu_m(x)(y)^2,\qquad E_m(x)=C_m(x)-2^{-m},\qquad
 U_m(x)=\mathbf1_{\{|S_m(x)|<2^m\}}.
```

Thus $`4^mE_m(x)`$ counts ordered pairs of distinct binary words with equal values. Set $`Z_{m,0}=E_m`$, $`Z_{m,1}=U_m`$. For $`X\ge2`$, $`m,n\ge1`$ and $`i,j\in\{0,1\}`$,

```math
 \sum_{\substack{X\lt p\le2X\\p\nmid ab}}\;\sum_{x\in\mathbb F_p^\times}
 Z_{m,i}(x)Z_{n,j}(qx)
 \le 3^{i(m-1)+j(n-1)}
 \frac{(m-1)(n-1)\log(2(|a|+|b|))}{\log X}.                           \tag{1}
```

Trim the zero coefficients at both ends of a nonzero word difference and normalize the leading sign. The result is monic with signed coefficients and constant term $`\pm1`$. There are exactly $`3^{m-1}`$ such polynomials at width $`m`$, including $`1`$: at degree $`u\ge1`$ there are $`2\cdot3^{u-1}`$. Every root is an algebraic unit of modulus strictly less than $`2`$ by leading-term dominance. For normalized polynomials $`F,G`$ of positive degrees $`u,v`$, the integer

```math
 R=\mathop{\mathrm{Res}}_T(F(T),b^vG(aT/b))
   =\prod_{F(z)=0}\prod_{G(w)=0}(az-bw)
```

is nonzero. Otherwise $`q=w/z`$ would be a rational algebraic unit. Counting roots with multiplicity gives $`\log|R|\le uv\log(2(|a|+|b|))`$. At $`p\nmid ab`$ every distinct $`x`$ with $`F(x)=G(qx)=0`$ costs one factor of $`p`$ in $`R`$. Indeed multiplication by $`b^vG(aT/b)`$ on $`\mathbb Z[T]/(F)`$ has determinant $`R`$. Evaluation at the distinct common roots gives independent left null vectors modulo $`p`$ by the Vandermonde determinant. Smith normal form gives the divisibility even at non-squarefree reductions. A constant normalized polynomial has no marked root.

Represent $`E_m`$ by sampling two independent words, putting zero weight on an identical pair, and testing their normalized difference otherwise. Bound $`U_m`$ by the number of normalized polynomials vanishing at the mark. Use independent samples for the two weighted tests. Summing the preceding fixed-polynomial inequality proves (1).

## Uniform widths and a first collision on one side

Fix $`C>0`$, put $`N=\lceil C\log(2X)\rceil`$ and $`\eta=(\log X)^6/X`$. Apart from $`O_{C,q}(X/(\log X)^3)`$ primes in the dyad, for every $`x\ne0`$, $`m,n\le N`$ and $`i,j\in\{0,1\}`$,

```math
 Z_{m,i}(x)Z_{n,j}(qx)\le 3^{i(m-1)+j(n-1)}\eta.                    \tag{2}
```

Divide (1) by its power of three, sum over the four choices and the $`N^2`$ positive widths, and use Markov's inequality. Exclude the finitely many primes dividing $`ab`$. Dyadic summation gives relative density one among primes. Taking separate maxima over $`m,n`$ in the two weighted tests shows that **one member of the pair works at all widths**, with $`C_m\le2^{-m}+\sqrt\eta`$. Cauchy–Schwarz gives $`|S_m|\ge1/C_m`$.

Suppose $`x`$ first has a collision at width $`\ell\le N`$. The mixed and unweighted tests give, for $`n\le N`$,

```math
 C_n(qx)\le 2^{-n}+3^{\ell-1}\eta,\qquad
 |S_n(qx)|=2^n\quad\text{if}\quad 3^{\ell+n-2}\eta<1.                \tag{3}
```

Consequently, if $`\ell=o(\log p)`$, the collision entropy $`-\log C_n(qx)`$ and the log support both equal $`\min(n\log2,\log p)+o(\log p)`$ uniformly in $`n\le C\log p`$. The matching upper bounds use $`C_n\ge\max(2^{-n},1/p)`$ and $`|S_n|\le\min(2^n,p)`$. Every prescribed partition of a completely dissociated prefix in (3) gives an injective Cartesian product of the binary choices in its blocks. Even without a specified first return, (2) ensures that one member of every pair has a completely dissociated prefix of length $`\lfloor(\log X-7\log\log X)/(2\log3)\rfloor`$, for all sufficiently large $`X`$. Take $`C`$ large enough to include that prefix.

## When both tests occur inside one word

Suppose $`x^h=q\pmod p`$ for a positive integer $`h`$. In a word of length $`L`$ at $`x`$, the sites $`0,h+1,2(h+1),\ldots`$ themselves form a word of length $`k=1+\lfloor(L-1)/(h+1)\rfloor`$ at $`qx=x^{h+1}`$. Convolving its law with the independent remaining bits cannot increase its squared $`\ell^2`$ norm. At any prime and mark write $`e=E_L(x)E_k(qx)`$. Then

```math
 (C_L(x)-2^{-L})(C_L(x)-2^{-k})_+\le e,\qquad
 |S_L(x)|\ge
 \frac{2}{2^{-L}+2^{-k}+\sqrt{(2^{-k}-2^{-L})^2+4e}}.               \tag{4}
```

If $`C_L(x)\le2^{-k}`$ the support bound follows directly; otherwise solve the quadratic inequality. At the primes in (2), $`e\le\eta`$ for all $`L\le N`$, giving $`-\log C_L(x)\ge\min(k\log2,\tfrac12\log p)-O(\log\log p)`$. If $`3^{L+k-2}\eta<1`$, either the whole word is dissociated or its decimated positions are dissociated, so those $`k`$ positions always support the full independent binary product. For a specified first collision at $`\ell\le L`$, (3) also yields $`|S_L(x)|\ge(2^{-k}+3^{\ell-1}\eta)^{-1}`$.

The specified hit admits a stronger direct estimate on the entire original word. For a normalized difference $`F`$ of degree $`u<L`$, its resultant with $`bT^h-a`$ is nonzero by the rational-unit argument, and has absolute value at most $`(2^h(|a|+|b|))^u`$. Counting distinct roots and averaging one difference gives

```math
 \sum_{\substack{X\lt p\le2X\\p\nmid ab}}\;\sum_{x^h=q}E_L(x)
 \le \frac{(L-1)(h\log2+\log(|a|+|b|))}{\log X}.                    \tag{5}
```

Summing (5) over $`L\le N`$ and $`1\le h\le J`$ costs $`O_{C,q}((1+J)^2\log X)`$. Outside $`O_{C,q}(X/(\log X)^4)`$ primes every such hit therefore has $`E_L(x)\le(1+J)^2(\log X)^5/X`$. For $`J=X^{o(1)}`$ the collision entropy and log support equal $`\min(L\log2,\log p)+o(\log p)`$, simultaneously at all those marks and widths. Estimate (1) also applies when the rational multiplier has no known power representation.

Replacing the random difference in (5) by the $`3^{L-1}`$ normalized differences gives a full triangular product on **consecutive original sites**, even for growing $`h`$. For $`J\ge1`$ the number of pairs $`(p,x)`$ in the dyad with some $`h\le J`$ satisfying $`x^h=q`$ and some collision of width $`L`$ is at most

```math
 3^{L-1}\frac{L-1}{\log X}
 \left[J\log(|a|+|b|)+\frac{J(J+1)}{2}\log2\right].                  \tag{6}
```

For $`J=X^{o(1)}`$ take $`L=\lfloor(\log X-2\log(1+J)-4\log\log X)/\log3\rfloor`$. Outside $`O_q(X/(\log X)^4)`$ primes every qualifying mark has all $`2^L`$ values distinct. Thus whenever $`t(t+1)/2\le L`$, the successive blocks of lengths $`1,2,\ldots,t`$ contribute exactly $`2^1,2^2,\ldots,2^t`$ choices with an injective tuple sum in the original prime cycle.
