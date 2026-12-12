# Ordinary binary growth from one short modular relation

For $`x\in\mathbb F_p^\times`$, let $`S_n`$ be the binary subset sums of $`1,x,\ldots,x^{n-1}`$, and put $`Y=|S_n|`$. Suppose that $`F(x)=0`$ for an integer polynomial $`F`$ whose reduction modulo an auxiliary prime $`\ell`$ is one nonzero monomial. For example, representing one half by a short signed word $`U(x)`$ gives $`F=2U-1`$ when $`p`$ is odd.

At $`n=\lceil C\log p\rceil`$ for any fixed $`C>0`$, if $`\deg F\le n`$ and $`\|F\|_1`$ is bounded by a fixed power of $`n`$, then at **every** such prime and multiplier

```math
                     \log Y\gg\frac{\log p}{\log\log p}.                  \tag{1}
```

The constant may depend on the power and on $`C`$. The proof uses the input relation and a binary collision furnished by pigeonholing. It applies at every multiplicative order. A bounded number of terms in a second signed return, or a multiplicative period $`O(n)`$, gives a positive power of $`p`$ when $`\|F\|_1`$ is bounded. At almost every prime a stronger lower bound holds simultaneously for all multipliers where a fixed rational target with nontrivial denominator is represented by a bounded number of signed terms.

## An integer box covering the prime cycle

Let $`u=\deg F`$, and let $`G`$ be any nonzero signed return at $`x`$, trimmed to have constant and leading coefficients $`\pm1`$. Write $`v=\deg G`$, $`N=u+v`$, $`B=\|F\|_1`$, and $`h=\|G\|_1`$, the number of occupied sites. Define

```math
 M_0=2\left\lfloor\frac{B+h}{2}\right\rfloor,\qquad
 M_1=2\left\lfloor\sqrt{\tfrac12(\|F\|_2^2+h)\log(4N)}\right\rfloor,
 \qquad M=\min(M_0,M_1).
```

Then the digits $`0,\ldots,M`$ on the first $`N`$ powers represent every residue, and

```math
          p\le Y^{\,\lceil N/n\rceil\,\lceil\log_2(M+1)\rceil}.          \tag{2}
```

Use as integer vectors of length $`N`$ the coefficients of $`T^iF`$ for $`0\le i<v`$ and $`T^iG`$ for $`0\le i<u`$. All evaluate to zero modulo $`p`$. If $`F\bmod\ell=cT^j`$, its translates supply the middle coordinates $`j,\ldots,j+v-1`$. After removing those coordinates, the first $`j`$ translates of $`G`$ have distinct lowest pivots $`0,\ldots,j-1`$ and do not reach the last coordinates. The remaining translates have distinct highest pivots $`j+v,\ldots,N-1`$ and do not reach the first coordinates. Thus the square matrix is nonsingular modulo $`\ell`$ and spans $`\mathbb R^N`$.

Take an integer vector evaluating to any desired residue and express it in this real basis. Subtract the combination obtained by rounding each multiplier to a nearest integer. Each coordinate of the integer remainder has absolute value at most $`(B+h)/2`$, since it sees each coefficient of $`F`$ and $`G`$ at most once. A common translation puts the coefficients between zero and $`M_0`$, and translation permutes the set of residues.

Alternatively round independently to the two neighboring integers, with mean equal to the original multiplier. In each coordinate the independent centered summands have squared ranges summing to at most $`\|F\|_2^2+h`$. Hoeffding's inequality and a union bound give positive probability that all absolute errors are at most $`\sqrt{(\|F\|_2^2+h)\log(4N)/2}`$. This gives $`M_1`$ by the same integer translation. Finally the binary expansions of the digits use at most $`\lceil\log_2(M+1)\rceil`$ binary words. Each such word is the concatenation of at most $`\lceil N/n\rceil`$ ordinary words of width at most $`n`$. Counting their evaluations proves (2).

If all $`n`$ bits are free then $`Y=2^n`$. Otherwise there is a trimmed return with $`1\le v\le\lfloor\log_2Y\rfloor<n`$. Indeed, $`2^{\lfloor\log_2Y\rfloor+1}>Y`$. For $`u\le n`$ we have $`N<2n`$ and $`h\le v+1`$. Formula (1) follows already from $`M_0`$. It also shows that if $`\log_pY\le\delta`$, then every signed return of degree below $`n`$ must have at least $`2^{1/(2\delta)-1}-B-1`$ occupied sites. With bounded $`B`$, $`M_1=O(\sqrt{n\log n})`$ and (2) gives the more precise lower bound $`(\log2-o(1))\log p/\log\log p`$ for $`\log Y`$. If $`u\le(1-\epsilon)n`$ for fixed $`\epsilon>0`$, this leading constant doubles: either $`v\le\epsilon n`$, when $`N\le n`$, or the earliest collision already gives $`\log Y\ge\epsilon n\log2`$ by taking the shortest return. These are subexponential bounds at logarithmic width. For $`n\ge2`$, half representations $`U(x)=V(x^{-1})=1/2`$ of width $`n`$ give a related determinant. The first $`n-1`$ shifts of $`1-2U(T)`$ and of $`T^{n-1}(1-2V(T^{-1}))`$ reduce modulo two to all the coordinate vectors in width $`2n-2`$. Evaluation at $`x`$ shows that $`p`$ divides this odd determinant.

A monomial certificate also rules out a common monic integer factor of positive degree and constant term $`\pm1`$ for any family of integer relations containing $`F`$. Such a factor would reduce modulo $`\ell`$ to a divisor of a monomial with both its leading and constant terms nonzero. Estimate (2) applies directly to growing coefficient norms and all multiplicative orders.

## Closing up a multiplicative period

Let $`r`$ be the order of $`x`$. More generally suppose integer polynomials $`F_i`$ vanish at $`x`$, and that their reductions together with $`T^r-1`$ have greatest common divisor one over some $`\mathbb F_\ell`$. Write $`B_*=\sum_i\|F_i\|_1`$. Then

```math
             p\le Y^{\,\lceil r/n\rceil\,\lceil\log_2(B_*+1)\rceil}.       \tag{3}
```

In the ring $`\mathbb F_\ell[T]/(T^r-1)`$ the cyclic shifts of the $`F_i`$ span the whole vector space, by Bézout's identity. Choose $`r`$ independent shifts, reducing exponents modulo $`r`$ also in the integer vectors. Their values vanish at $`x`$. In any one coordinate the sum of the absolute coefficients of the chosen shifts is at most $`B_*`$, even when coefficients combine after reduction modulo $`T^r-1`$. Integer rounding and binary expansion now prove (3). A single monomial reduction satisfies the gcd condition automatically, and the original exponents may lie anywhere in the period.

## A simultaneous bound at almost every prime

Fix $`C>0`$, positive integers $`s,A`$, and a reduced rational number $`a/b`$ with $`b>1`$. Choose any real $`\epsilon>0`$. Outside a set of primes of natural density zero, every $`x`$ for which $`U(x)=a/b`$ with $`\deg U\le C\log p`$, at most $`s`$ occupied terms, and coefficients of absolute value at most $`A`$ satisfies

```math
 |S_{\lceil\log_2p\rceil}|
  \ge \frac{p}{(\log p)^{s+1}(\log\log p)^{1+\epsilon}}.                 \tag{4}
```

At the same primes the ordinary prefix with $`\lfloor(\log p-(s+2)\log\log p)/\log3\rfloor`$ bits is completely free at every such $`x`$. Both statements concern the individual hits on a common set of primes.

On $`X<p\le2X`$ there are $`O((\log X)^s)`$ candidate polynomials $`F=bU-a`$, each of bounded coefficient norm and degree $`O(\log X)`$. Its reduction modulo any prime $`\ell\mid b`$ is a nonzero constant. Fix a nonzero signed difference $`G`$ of width $`m=O(\log X)`$, trim off its initial monomial, and form the same square matrix as for (2). Its determinant $`\Delta`$ is nonzero and satisfies

```math
     \log|\Delta|\le v\log\|F\|_2 + \tfrac12 u\log(v+1)
                     =O(\log X\,\log\log X) .
```

This is Hadamard's bound for the rows. For every $`p`$ with $`c_p`$ distinct common nonzero roots of $`F,G`$, the evaluation rows at these roots are independent linear functionals on the $`N`$ coordinates and annihilate the matrix modulo $`p`$. Hence $`p^{c_p}\mid\Delta`$, by the integer Smith normal form. The constant $`G`$ case has no roots. Summing over the dyad charges at most $`O(\log\log X)`$ prime-root pairs for each $`F,G`$.

Take two independent fair binary words of width $`m=\lceil\log_2p\rceil`$ and discard the event that their bit strings agree. There are at most two possible widths on a dyad. Averaging the charge over ordered word pairs, the sum over all candidate hits of the probability of different words with the same value is $`O((\log X)^s\log\log X)`$. Each failure of (4) contributes at least $`1/|S_m|-2^{-m}`$ by Cauchy–Schwarz, with $`2^{-m}\le1/p`$. Consequently the number of exceptional primes in the dyad is $`O(X/(\log X(\log\log X)^\epsilon))`$. For exact freedom at the shorter width, sum the charge over at most $`3^m`$ signed differences at that width instead. This costs $`O(X\log\log X/(\log X)^2)`$ primes. Each exceptional count is $`o(X/\log X)`$, which gives the asserted natural density. [Related weighted determinant for two rationally related multipliers](weighted-binary-collisions-at-two-rationally-related-multipliers.md)

## Testing all short relations on many strides

At $`n=\lceil\log_2p\rceil`$, fix $`A>0`$, $`0<\varepsilon<1`$, and any function $`g(n)\to\infty`$. Put $`t=\varepsilon/4`$. There is a fixed $`\rho=\rho(A,\varepsilon)>0`$ such that outside $`O_{A,\varepsilon,g}(X^\varepsilon)`$ prime–multiplier pairs on $`X\lt p\le2X`$, every $`x`$ of order at least $`n g(n)`$ having at most $`p^t`$ ordinary sums satisfies both of the following conditions.

- Its order exceeds $`p^t`$.
- At every stride $`1\le k\le p^t`$, every integer polynomial $`F`$ of degree at most $`A\log p`$ with $`F(x^k)=0`$ and with a single nonzero term modulo some auxiliary prime has $`\|F\|_1>\rho\log p`$. The auxiliary prime and the position of that term may vary with the relation.

In particular, for every such stride and every $`0\le j\le A\log p`$, representing $`(x^k)^j/2`$ by signed steps from the list $`1,x^k,\ldots,(x^k)^{\lfloor A\log p\rfloor}`$ costs more than $`(\rho\log p-1)/2`$ steps, counting repetitions. Indeed a representation $`U(x^k)=(x^k)^j/2`$ supplies $`F(T)=2U(T)-T^j`$.

The order assertion follows from the [cyclotomic comparison](near-full-binary-entropy-for-prefixes-of-high-order-roots-of-unity.md#transfer-to-prime-cycles) with both exponents equal to $`t`$. For the stride assertion, fix $`0<z<1`$. The generating function for the absolute value of one integer coefficient is $`(1+z)/(1-z)`$. The number of candidate polynomials on the dyad is at most $`X^{\Gamma+o(1)}`$, where

```math
       \Gamma=A\log\frac{1+z}{1-z}+\rho\log(1/z).
```

Choose $`z`$ small in terms of $`A,\varepsilon`$, then $`\rho>0`$ small, so $`\Gamma<\varepsilon/4`$. For each candidate and stride apply the determinant argument above with $`F(T^k)`$. Its reduction is still a single nonzero monomial. Its degree is at most $`k A\log(2X)`$ and its coefficient norm is at most $`\rho\log(2X)`$. Against each nonconstant trimmed signed difference the logarithm of the absolute determinant is $`O_{A,\rho}(k\log X\log\log X)`$ by Hadamard's inequality. Constant signed differences have no roots. The Smith bound therefore charges $`O_{A,\rho}(k\log\log X)`$ prime–multiplier pairs per nonzero difference. Constant candidate polynomials contribute no roots at sufficiently large primes since their absolute values are below $`p`$.

Average over independent binary word pairs at each of the at most two widths. A point having only $`p^t`$ sums or fewer contributes at least $`p^{-t}-2^{-n}\gg X^{-t}`$ in unequal-word collision probability. Summing $`k`$ through $`(2X)^t`$ and then summing the candidates bounds all exceptional pairs for the stride assertion by $`X^{t+2t+\Gamma+o(1)}=O(X^\varepsilon)`$. This argument uses the order assumption only for the first assertion.
