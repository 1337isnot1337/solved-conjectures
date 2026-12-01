# Every ratio in a matching block is multiplicatively independent of the others

Let $`x<y`$ be distinct positive starts, with $`\mathrm{rad}(x+i)=\mathrm{rad}(y+i)`$ for $`0\le i<k`$. Put $`d=y-x`$ and write $`Q_i=(y+i)/(x+i)=A_i/B_i`$ in lowest terms. Then **the $`A_i`$ are pairwise coprime, and the $`B_i`$ are pairwise coprime**. A prime may occur in one numerator and one denominator at different positions. In particular the $`k`$ rational numbers $`Q_i`$ are multiplicatively independent, at every block length. The two blocks also have identical pairwise gcds, including all prime powers.

## A prime can gain exponent only once and lose exponent only once

Suppose a prime $`p`$ changes exponent at some position. It divides $`d`$, since support equality makes it a divisor of both aligned terms. Put $`e=v_p(d)\ge1`$ and $`M=p^{e+1}`$. At any position where the exponent increases, the larger-row term is divisible by $`M`$; at a decrease the smaller-row term is divisible by $`M`$. Conversely an occurrence of a multiple of $`M`$ in either row is a change of the indicated sign, since the other aligned term has valuation exactly $`e`$.

Assume that one row contains two multiples of $`M`$. Then $`k\ge M+1`$. The [prime-power divisibility bound](prime-power-divisibility.md) gives $`M>k/2`$, so these two multiples differ by exactly $`M`$. For $`p=2`$ the same bound gives the stronger $`2^{e+1}>k`$, so assume $`p`$ is odd. Among the two multiples choose $`n`$ of valuation exactly $`e+1`$; their quotients by $`M`$ are consecutive. Orient the difference $`d'`$ from this row to the other, so $`d'`$ is $`d`$ or $`-d`$. Write $`d'=p^e c`$ with $`p\nmid c`$ and $`Q(n)=(n+d')/n`$.

From $`n`$ towards the other multiple all the steps $`m p^e`$ with $`1\le |m|\le(p+1)/2`$ and the appropriate fixed sign stay in the block. Among the $`p-1`$ nonzero residues $`m\bmod p`$, the map $`m\mapsto1+c/m`$ takes every value other than one once. Exactly $`(p-1)/2`$ inputs give a nonzero quadratic nonresidue. The allowed $`(p+1)/2`$ inputs are distinct, so at least one gives such a nonresidue. Fix it and put $`n'=n+mp^e`$.

At $`p`$, the rational number $`Q(n)`$ has valuation $`-1`$, and $`Q(n')`$ is a unit with nonsquare residue $`1+c/m`$. Their quadratic Hilbert symbol is therefore $`-1`$. We verify that it is $`+1`$ at all other places. [Hilbert symbol formulas and product law, Sutherland, Lecture 10](https://math.mit.edu/classes/18.782/2013fa/LectureNotes10.pdf)

- At an odd prime $`q\ne p`$ outside $`d`$, both arguments are units because all changed primes divide $`d`$.
- For an odd $`q\ne p`$ dividing $`d`$, set $`b=v_q(m)`$. If $`b=0`$, then $`v_q(d)>b`$. If $`b>0`$, then $`q^{b+1}\le |m|^2\le(p+1)^2/4\le p^2/2\le k/2`$. The divisibility of $`\mathrm{lcm}(1,\ldots,\lfloor k/2\rfloor)`$ into $`d`$ gives $`v_q(d)>b`$ again. At least one of $`n,n'`$ has valuation at most $`b`$, because their difference has valuation $`b`$. Its aligned ratio is one modulo $`q`$ and hence a local square.
- At two put $`b=v_2(m)`$. For $`p\ge5`$, $`2^{b+3}\le4(p+1)\le p^2<k`$, so $`2^{b+3}\mid d`$ by the first power-of-two bound. For $`p=3`$, we have $`k\ge10`$ and $`b\le1`$, and the [dyadic bound](mixed-symbols.md) $`2^{v_2(d)}>4k/3`$ gives $`16\mid d`$. In either case one of $`n,n'`$ has valuation at most $`b`$, so its ratio is one modulo eight and is a local square.
- At the real place both ratios are positive, including when $`d'=-d`$.

This contradicts the Hilbert product law. Neither row can contain two multiples of $`M`$. Thus each prime has a positive valuation in at most one $`Q_i`$ and a negative valuation in at most one $`Q_i`$, proving both coprimality assertions.

## Independence and equality of the gcds

Suppose a nontrivial integral relation $`\prod_i Q_i^{u_i}=1`$ held. All $`Q_i>1`$, so some exponents must be positive and some negative. Move the negative powers to the other side. The common value of the two positive products is a rational number greater than one, so some prime has positive valuation in it. On each side, that prime must increase at one of its positions. The sides have disjoint sets of positions, contradicting pairwise coprimality of the $`A_i`$. Thus the multiplicative rank is exactly $`k`$. In particular the separation $`d`$ has at least $`k`$ distinct prime factors, since each numerator is greater than one and all its primes divide $`d`$.

For distinct $`i,j`$ and a prime $`p`$, compare the two valuations of $`\gcd(x+i,x+j)`$ and $`\gcd(y+i,y+j)`$. A prime in either gcd divides $`d`$ by support matching. If either gcd has valuation below $`e=v_p(d)`$, that minimum is preserved by translation by $`d`$. Neither gcd can have valuation above $`e`$, by the result on two multiples of $`p^{e+1}`$. Hence the gcds agree at every prime. Gcds on every subset of two or more positions then also agree. Inclusion-exclusion of prime valuations gives, for each nonempty subset $`I`$,

```math
\frac{\mathrm{lcm}_{i\in I}(y+i)}{\mathrm{lcm}_{i\in I}(x+i)}
=\prod_{i\in I}\frac{y+i}{x+i}.
```

For a matching triple, all three ratios must therefore be multiplicatively independent and all three pairwise gcds are preserved. The hypotheses still allow the separation to have arbitrarily many distinct prime divisors. This necessary condition does not establish the existence or impossibility of a triple. [Erdős #850](https://www.erdosproblems.com/850)
