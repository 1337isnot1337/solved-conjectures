# Large primes with increasing valuations in almost every position

**Partial theorem.** Let two matching blocks have positive starts $`x<y`$, length $`k\ge2`$ and difference $`d=y-x`$. For a positive integer $`t`$, call a position $`i`$ exceptional if it has no prime $`p>k`$ with

```math
v_p(y+i)>t\,v_p(x+i),\qquad p\mid y+i.
```

The number of exceptional positions is at most

```math
\pi(k)+\frac{t\log d+(t+1)\log((k-1)!)}{\log y}.
```

For every fixed $`t`$, this gives at most $`\pi(k)+t`$ exceptions for all sufficiently large $`k`$. Each prime furnished at any other position divides both aligned terms and neither term at any other position. Thus the actual rational ratios have multiplicative rank at least $`k-\pi(k)-1`$ for sufficiently large $`k`$. This concerns integer exponents and complements the separate [rank bound modulo squares](independent-primes.md).

## Proof

Put $`g_i=\gcd(x+i,y+i)=\gcd(y+i,d)`$. We use two factorial divisibilities. First,

```math
\prod_{i=0}^{k-1}g_i\mid d(k-1)! .
```

For each prime $`p`$, choose an index $`r`$ of maximum $`v_p(g_r)`$. This maximum is at most $`v_p(d)`$. For $`i\ne r`$ the common divisibility of $`y+i`$ and $`y+r`$ gives $`v_p(g_i)\le v_p(|i-r|)`$. Summing uses $`r!(k-1-r)!\mid(k-1)!`$.

Second, for each prime $`p\le k`$ delete one position of maximum $`v_p(y+i)`$. At most $`\pi(k)`$ positions have been deleted. In every subset of the surviving positions the product of all prime powers with $`p\le k`$ in the corresponding $`y+i`$ divides $`(k-1)!`$, by the same difference argument, applied separately at each prime.

Take the set $`E`$ of surviving exceptional positions. At each prime $`p>k`$ the exponent of $`y+i`$ there is at most $`t v_p(g_i)`$: this is immediate when $`v_p(y+i)\le v_p(x+i)`$, and otherwise is the definition of exceptionality. Therefore

```math
y^{|E|}\le\prod_{i\in E}(y+i)
 \le(k-1)!\left(\prod_{i\in E}g_i\right)^t
 \le d^t((k-1)!)^{t+1}.
```

Taking logarithms proves the explicit bound. Balasubramanian, Shorey and Waldschmidt give $`\log d\gg k(\log k)^2/\log\log k`$ for large $`k`$, so $`\log((k-1)!)/\log y=o(1)`$ uniformly. Also $`d<y`$. For fixed $`t`$, the fraction in the bound is less than $`t+1`$ for sufficiently large $`k`$, and the exception count is integral. Their indexing begins at offset one. A match whose smaller block contains 1 is impossible, so translating both starts by one is harmless. [1989 paper, p. 225, inequality (1.3)](https://doi.org/10.1007/BF01952052)

For each surviving witness $`p>k`$, support matching gives $`p\mid x+i`$ as well. The two length-$`k`$ blocks contain no other multiples of $`p`$. At $`t=1`$ its coordinate in the valuation vector of the ratio is positive and is zero in all other ratio vectors. This proves the rank assertion.

## Consequences for three terms and for comparable starts

For a triple with odd smaller start the three gcds are pairwise coprime and divide $`d`$. If all primes in all three larger terms had $`v_p(y+i)\le3v_p(x+i)`$, their product would be at most $`(g_0g_1g_2)^3\le d^3`$, less than $`y(y+1)(y+2)`$. Thus at least one shared prime has exponent more than three times its exponent in the smaller term. For either starting parity one gets more than twice the smaller exponent: the gcd product divides $`2d`$, so the contrary would imply $`y(y+1)(y+2)\le4d^2`$, impossible for $`y\ge4`$ and readily excluded for $`y\le3`$.

For matching blocks with $`y\le x^A`$ for a fixed real $`A\ge1`$, interchange the roles of the two rows in the factorial argument. The bound then has denominator $`\log x`$ and still has $`d`$ in its numerator. Taking $`t=1`$ in both directions shows that all but at most $`2\pi(k)+O_A(1)`$ positions of a long block must have **two distinct** primes above $`k`$, one with exponent increasing and one with exponent decreasing. Each prime is confined to its own position. No unconditional fixed bound $`A`$ comparing all possible starts is assumed.
