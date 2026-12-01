# Common powers in a block of ratios

**Partial theorem.** For distinct positive integers $`x<y`$, put $`Q_i=(y+i)/(x+i)`$ for $`0\le i<k`$. As $`k`$ tends to infinity, the number of positions where $`Q_i`$ is a rational $`m`$-th power is $`o(k)`$, uniformly in $`x,y`$ and in every integer $`m\ge3`$. This first conclusion holds for arbitrary starts.

If the two blocks have equal radicals term by term, their classes modulo rational $`\ell`$-th powers have rank $`k-o(k)`$ for every odd prime $`\ell`$, with uniform error also in $`\ell`$. The obstruction comes from primes that occur at exactly one offset. For squares the same argument gives rank at least $`2k/3-O(\pi(k)+1)`$. These are necessary conditions on any arbitrarily long matches. They permit the rank to grow with the length.

## Repetitions at a bounded separation

Fix a positive integer $`H`$. There are only finitely many quadruples $`(n,n',h,m)`$ with $`1\le n<n'`$, $`1\le h\le H`$, $`m\ge3`$, for which both $`n'/n`$ and $`(n'+h)/(n+h)`$ are rational $`m`$-th powers.

To prove this, take the unique $`m`$-th-power-free representatives $`a,b`$ of $`n,n+h`$, respectively. The ratio conditions give positive integers $`u,v,u',v'`$ with

```math
n=a u^m,\quad n+h=b v^m,\qquad n'=a (u')^m,\quad n'+h=b(v')^m.
```

The two positive solutions of $`bV^m-aU^m=h`$ have different slopes, since $`n/(n+h)`$ is strictly increasing in $`n`$. We can divide $`a,b`$ by their common divisor, which divides $`h`$, and divide each solution's variables by their own common divisor. This gives two distinct primitive slopes in the binomial inequality with nonzero absolute value at most $`H`$. Bennett, Pink and Rábai's Theorem 1.3 gives only finitely many possible normalized coefficient pairs and exponents. In the degenerate case that $`a/b`$ is a rational $`m`$-th power, the power-free normalization gives $`a=b`$. Then $`h=a(v^m-u^m)`$ directly bounds $`a,m,u,v`$ and the primed variables as well. [Bennett, Pink and Rábai, Theorem 1.3](https://doi.org/10.5486/PMD.2013.5754)

Restoring the common coefficient divisor costs only divisors of $`h`$. For fixed $`a,b,m,h`$ the positive solutions to the nonzero binary form equation are finite. If the form is irreducible this is Thue's theorem. If it is reducible, take two coprime nonconstant homogeneous factors over the integers, grouping all irreducible factors into two groups. The form has distinct roots, and both factor values divide $`h`$ up to a fixed content. For each possible pair of nonzero values the quotient of the first factor to the power of the second degree by the second factor to the power of the first degree is fixed. This is a nonconstant rational function of $`U/V`$, because the two factors are coprime. It allows finitely many slopes, and the nonzero form value fixes the scale on each slope. This proves the finiteness assertion.

Let $`B(H)`$ bound the possible smaller starts $`n`$ in these quadruples, taking zero if there are none. For a fixed $`x,y,m`$, beyond $`x+i>B(H)`$ any two indices with power ratios are more than $`H`$ apart. Hence the count is at most

```math
B(H)+1+\frac{k}{H+1}.
```

First let $`k`$ increase and then let $`H`$ increase. Since the finite exceptional set includes all exponents at once, this proves the uniform assertion. The exponent inside an individual count must be the same at all its positions.

## Independent prime coordinates

Put $`d=y-x`$ and assume the radical matches. Every prime $`p\le k`$ divides $`d`$, and the [prime-power divisibility theorem](prime-power-divisibility.md) gives $`p^{v_p(d)+1}>k/2`$. A nonzero $`p`$-valuation of $`Q_i`$ requires either $`x+i`$ or $`y+i`$ to be divisible by this power. Each of the two intervals contains at most two such multiples. Thus at most $`4\pi(k)`$ positions have a nonzero valuation at **any** prime up to $`k`$.

Fix an odd prime $`\ell`$. Outside the positions just deleted and the $`o(k)`$ positions at which $`Q_i`$ is an $`\ell`$-th power, there is a prime $`p>k`$ with $`v_p(Q_i)`$ nonzero modulo $`\ell`$. This prime divides both terms at $`i`$ and neither block at any other position. The selected prime coordinates therefore give a diagonal matrix with nonzero diagonal over the field of $`\ell`$ elements. This proves the rank bound. For $`\ell=2`$ replace the power count by the [Pell bound](pell-squareclasses.md) of at most $`\lceil k/3\rceil`$ square ratios to get the stated estimate.

A proof of the full conjecture by this route would need an incompatible restriction on these prime coordinates. There is no absolute rank bound for rational numbers with varying prime supports.
