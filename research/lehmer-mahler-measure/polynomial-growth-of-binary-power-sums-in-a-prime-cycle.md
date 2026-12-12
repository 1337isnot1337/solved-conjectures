# Polynomial growth of binary power sums in a prime cycle

Let $`n=\lceil\log_2p\rceil`$, let $`x\in\mathbb F_p^\times`$, and let $`S_j(x)`$ be the subset sums of the first $`j`$ powers starting at $`1`$. Write $`r`$ for the multiplicative order of $`x`$. For every fixed $`C>0`$ and positive integer $`K`$, at every sufficiently large prime,

```math
             |S_n(x)|\le Cn^K\quad\Longrightarrow\quad \varphi(r)\le K. \tag{1}
```

Conversely, each fixed order $`r`$ gives $`|S_n(x)|=\Theta_r(n^{\varphi(r)})`$ whenever the prime field contains such an element. In particular the only multipliers with $`O(n)`$ support along a sequence of increasing primes are eventually $`1`$ and $`-1`$. For fixed $`K`$, the finite orders that can occur with $`O_K(n^K)`$ support are exactly those with $`\varphi(r)\le K`$.

There is an absolute $`c>0`$ for which the following holds at all sufficiently large primes. Write $`Y=|S_n(x)|`$. If $`\log Y\le c n^{1/3}`$, the entire binary collision partition through width $`n`$ agrees with that at a primitive complex $`r`$th root of unity. With $`d=\varphi(r)`$, one has $`d\ll n^{1/3}`$ and

```math
        \log Y=d\log(n/d)+O\!\left(d+\frac{d\log(2d)}{\log\log(3d)}\right). \tag{2}
```

In particular $`\log Y\gg n^{1/3}`$ whenever $`\varphi(r)/n^{1/3}\to\infty`$. The argument uses integer determinants, Newton's identities and elementary prime counts.

## One short collision and its determinant

Put $`s=\log Y`$ and suppose $`s\le c n^{1/3}`$ with $`0<c\le1`$ to be fixed. Take $`m=\lceil\log_2(Y+1)\rceil=O(1+s)`$. For large primes $`m\le n`$. Since $`2^m>Y`$, two binary words of width $`m`$ agree at $`x`$. Subtract them, remove an initial monomial and choose the sign so the result $`P`$ is monic. Its coefficients are $`0,1,-1`$ and its constant term is a unit. Choose a monic irreducible integral factor $`Q`$ with $`Q(x)=0`$ modulo $`p`$. Write $`d=\deg Q\le m`$ and let $`\alpha`$ be a complex root. It is an algebraic unit. All its conjugates have modulus strictly less than two, since at modulus two or greater the leading term of $`P`$ dominates the finite geometric sum of its predecessors.

For these conjugates put $`A=\sum_i\log\max(1,|\alpha_i|)`$ and $`\ell=\lfloor(\log p)/(4\max(1,A))\rfloor`$. The root bound gives $`A\le d\log2`$. For each signed word difference $`G`$ of width $`\ell`$, the determinant of multiplication by $`G`$ on $`\mathbb Z[T]/(Q)`$ is the integer $`\prod_iG(\alpha_i)`$. If $`G(x)=0`$, the multiplication map modulo $`p`$ has zero image in the one-dimensional quotient given by evaluation at $`x`$, so its determinant is divisible by $`p`$. Yet its absolute value is at most $`\ell^d e^{(\ell-1)A}<p`$, since $`d\log n=O(n^{1/3}\log n)=o(\log p)`$. Thus the determinant vanishes and $`Q`$ divides $`G`$. Conversely this divisibility gives $`G(x)=0`$. In particular $`|S_\ell(\alpha)|=|S_\ell(x)|\le Y`$.

## The house of a root of a short signed polynomial

Let $`R`$ be the largest modulus of the conjugates $`\alpha_1,\ldots,\alpha_d`$. The unit constant term gives $`R\ge1`$. If $`R=1`$, all the polynomials $`\prod_i(T-\alpha_i^h)`$ for positive integers $`h`$ are monic integral polynomials with coefficients bounded by $`\binom dj`$ at index $`j`$. Their integrality follows from symmetric polynomials in the roots of $`Q`$. There are only finitely many such polynomials; all powers of $`\alpha`$ belong to their finite union of root sets. Hence $`\alpha`$ is a root of unity.

For $`R>1`$ an elementary quantitative estimate is

```math
 \log R>\frac{\log(1+1/d)}{d\binom{3d+2}{d}}
       \ge \frac{4}{9d(d+1)}\left(\frac4{27}\right)^d .              \tag{3}
```

Indeed, for every integer $`h\ge0`$ with $`hd\log R\le\log(1+1/d)`$, the integer power sums $`s_j=\sum_i\alpha_i^{hj}`$ for $`1\le j\le d`$ obey $`|s_j|\le d+1`$. Given the first $`j-1`$ traces, Newton's identities determine the first $`j-1`$ coefficients of the power polynomial and force $`s_j`$ into one residue class modulo $`j`$. Its number of possible values is at most $`1+(2d+2)/j`$. The first $`d`$ power sums determine the polynomial, so the number of possible power polynomials is at most $`\prod_{j=1}^d(1+(2d+2)/j)=\binom{3d+2}{d}`$. Distinct $`h`$ give distinct houses $`R^h`$. This proves the strict inequality in (3). For the last bound use $`\log(1+1/d)\ge1/(d+1)`$ and $`\binom{3d+2}{d}\le(9/4)\binom{3d}{d}\le(9/4)(27/4)^d`$, the latter inequality following from the binomial theorem.

For a nontorsion root of the signed polynomial $`P`$ above we claim $`\log R\gg m^{-2}`$. When $`d\le\log m`$ it follows from (3), since $`\log(27/4)<2`$. For $`d>\log m`$ choose a prime $`q`$ between $`2m`$ and $`C_1m`$ with $`P(\alpha^q)\ne0`$, where $`C_1`$ is absolute. We justify this choice by counting the degrees of the powers.

For any prime $`q>2m`$ put $`K=\mathbb Q(\alpha)`$, $`K_0=\mathbb Q(\alpha^q)`$ and $`e=[K:K_0]`$. If $`z=N_{K/K_0}(\alpha)`$, then $`z^q=(\alpha^q)^e`$. Since $`e\le d<q`$, choose integers $`u,v`$ with $`eu+qv=1`$. Now $`\gamma=z^u(\alpha^q)^v\in K_0`$ satisfies $`\gamma^q=\alpha^q`$. A nontrivial quotient $`\alpha/\gamma`$ would be a primitive $`q`$th root of unity in a field of degree $`d<q-1`$. Thus $`\alpha=\gamma`$ and $`K=K_0`$. The minimal polynomials of the different $`\alpha^q`$ all have degree $`d`$ and are distinct by their houses $`R^q`$. At most $`(m-1)/d`$ of them can divide $`P`$. The elementary Chebyshev estimates $`\pi(v)\asymp v/\log v`$ supply more than $`m/\log m`$ primes in $`(2m,C_1m]`$ for a sufficiently large absolute $`C_1`$ and large $`m`$. Bounded $`m`$ can be absorbed into the absolute constant by (3).

Reduction in $`\mathbb Z[\alpha]/q\mathbb Z[\alpha]`$ gives $`P(\alpha^q)\equiv P(\alpha)^q=0`$. The nonzero norm is therefore divisible by $`q^d`$. The signed coefficients bound each conjugate value by $`mR^{q(m-1)}`$, so

```math
              q\le mR^{q(m-1)},\qquad \log R\gg m^{-2}.             \tag{4}
```

Now take $`j=\lceil\log2/\log R\rceil`$. At an embedding attaining $`R`$ each power on stride $`j`$ strictly dominates the sum of its predecessors in modulus. Thus $`s\ge\log|S_\ell(\alpha)|\ge\lceil\ell/j\rceil\log2\gg\ell\log R`$, since $`1<R<2`$. If $`A>1`$ then $`\log R\ge A/d`$ and $`\ell\gg n/A`$, giving $`s\gg n/d\ge n/m`$. If $`A\le1`$ then $`\ell\gg n`$, and (4) gives $`s\gg n/m^2`$. As $`m\ll1+s`$, both cases are impossible when $`s\le c n^{1/3}`$ and $`c`$ is sufficiently small. Therefore $`Q=\Phi_u`$ for some $`u`$, with $`d=\varphi(u)`$.

## The exact cyclotomic model

The elementary inequality $`u\le2\varphi(u)^2`$ follows prime power by prime power, since $`\varphi(q^j)^2/q^j=q^{j-2}(q-1)^2`$ is at least one except at $`q^j=2`$, where it is one half. Thus $`u\le2d^2<p`$ since $`d\le m\ll n^{1/3}`$. The polynomial $`T^u-1`$ is separable modulo $`p`$, so its different cyclotomic factors have disjoint reductions and a root of $`\Phi_u`$ has order exactly $`u`$. In particular $`u=r`$. All conjugates of a primitive complex $`r`$th root $`\zeta`$ have modulus one. A nonzero native signed difference at width $`n`$ has norm of absolute value at most $`n^d<p`$. The determinant argument now transfers the entire width-$`n`$ partition in both directions.

There are at least $`(1+\lfloor n/r\rfloor)^d`$ native values, using just the first $`d`$ independent powers of $`\zeta`$ with their $`\lfloor n/r\rfloor`$ available copies each. For an upper bound write $`w=\omega(r)`$ for the number of distinct prime divisors. In a prime-power component $`q^h\parallel r`$ use the basis $`\zeta_{q^h}^{i+jq^{h-1}}`$ with $`0\le i<q^{h-1}`$ and $`0\le j<q-1`$. In the full cycle its missing column for each $`i`$ is the negative sum of the $`q-1`$ columns of that block. Each basis coordinate occurs with sign $`\pm1`$ in precisely two columns. The products of these bases over the prime powers form a basis of the full cyclotomic field. Indeed, by the Chinese remainder theorem the products of local powers run through all $`r`$ powers, and there are $`\prod_{q^h\parallel r}\varphi(q^h)=d`$ basis products spanning them. Each coordinate occurs in $`2^w`$ of the $`r`$ columns. Each residue class of exponents occurs at most $`\lceil n/r\rceil`$ times. Consequently

```math
 (1+\lfloor n/r\rfloor)^d\le Y\le(1+2^{1+w}\lceil n/r\rceil)^d .    \tag{5}
```

This also applies to $`r=1`$ with the empty product. For the $`i`$th smallest prime divisor of $`r`$ one has $`q_i\ge i+1`$, whence $`r/d=\prod_i q_i/(q_i-1)\le w+1`$. Also $`(w+1)!\le r\le2d^2`$ gives $`w\ll1+\log(2d)/\log\log(3d)`$. As $`n/r\gg n^{1/3}`$, taking logarithms in (5) gives (2).

For fixed $`K,C`$, the hypothesis of (1) gives $`d\le m=O_{C,K}(\log n)`$ and $`r\le2d^2=O_{C,K}((\log n)^2)`$. The lower bound in (5) then yields $`d\le(K\log n+\log C)/(\log n-O_{C,K}(\log\log n))=K+o(1)`$. Since $`d`$ is an integer, (1) follows. Conversely, for any fixed $`r`$ and all sufficiently large primes admitting that order, the same width-$`n`$ norm argument and (5) apply directly with $`d=\varphi(r)`$, proving the asserted exponent.
