# One fixed form for every target and modulus

**Partial theorem.** For every integer $r\ge3$ there are pairwise coprime positive integers $b_1,\ldots,b_{r+1}$ such that the fixed form

```math
F(\mathbf x)=\sum_{i=1}^{r+1} b_i^{r+1}x_i^r
```

represents every element of $\mathbb Z_p$ for every prime $p$. Each representation can have a unit in a coordinate with unit coefficient. In particular, for every modulus and residue there is a representation by this one form with positive integer coordinates modulo that modulus. Every positive summand is $r$-full. The same exponent and coefficients work for all moduli, including powers of primes dividing the degree or the coefficients.

### Choosing the coefficients

Set $B=(2r)^6$. For each odd prime $p\mid r$, write $e=v_p(r)$ and prescribe $b_i\equiv 2^{i-1}\pmod {p^{e+1}}$. When $r$ is even, prescribe the $b_i$ modulo $2^{e+2}$, with $e=v_2(r)$, by the following positive odd weights. Start with 1. If the weights chosen have sum $A$, take the largest odd integer at most $A+1$. The first five weights are 1, 1, 3, 5, 11.

Choose each $b_i$ by the Chinese remainder theorem. In addition to these prescriptions, require $b_i\equiv1\pmod q$ for primes $q\le B$ not dividing $r$ and for all primes dividing previously chosen coefficients. The latter primes exceed $B$, since all earlier prescriptions were units at primes up to $B$. This gives pairwise coprimality and confines all coefficient prime divisors to primes above $B$.

### Primes dividing the degree

For odd $p\mid r$, subset sums of the weights cover every integer from 0 to $2^{r+1}-1$. This endpoint is at least $r^2\ge p^{e+1}$ for $r\ge3$. At 2 the odd weights have subset sums filling $[0,A]$ by induction, since the next weight is at most $A+1$. For even $r\ge4$ the total of $r+1$ weights is at least $4r\ge 2^{e+2}$. Indeed, five weights total 21, and every later weight is at least four. Thus every residue, including zero, has a **nonempty** subset representing it modulo the prescribed prime power. Use the positive representative equal to the modulus for zero.

For a target $n\in\mathbb Z_p$, set $x_i=b_i^{-1}$ on such a subset and zero elsewhere. The terms selected are exactly $b_i$. Choose any selected coordinate. To correct the remaining error in that term requires multiplying its $`r`$th power by a unit congruent to 1 modulo $p^{e+1}$ at odd $p$, or modulo $2^{e+2}$ at 2. Every such unit is an $`r`$th power in $\mathbb Z_p$. Indeed the $p$-adic logarithm identifies $1+p\mathbb Z_p$ with $p\mathbb Z_p$ for odd $p$, and $1+4\mathbb Z_2$ with $4\mathbb Z_2$ at 2. Multiplication by $r$ gives exactly the stated images.

### Remaining primes

First let $p\nmid r\prod_i b_i$. The set of $`r`$th powers modulo $p$, including zero, has size $1+(p-1)/\gcd(r,p-1)$. Fix $x_1=1$. By iterating Cauchy–Davenport, the last $r$ scaled power sets have sumset of size at least

```math
\min\{p,\,1+r(p-1)/\gcd(r,p-1)\}=p .
```

This gives a solution modulo $p$ with unit first derivative in coordinate one, so it lifts to every $p$-adic target.

If $p\mid b_j$, only that coefficient vanishes modulo $p$ and $p>B$. Set $x_j=0$ and use the $r$ remaining variables. For any nonzero $a$ in the prime field the complete sum $S(a)=\sum_x \exp(2\pi i a x^r/p)$ has absolute value at most $(r-1)\sqrt p$. Indeed the indicator multiplicity on nonzero $`r`$th powers is the sum of the multiplicative characters of order dividing $\gcd(r,p-1)$. The trivial character cancels the term at zero, and each remaining Gauss sum has modulus $\sqrt p$. Additive orthogonality now gives, uniformly in $n$, the count

```math
N_p(n)\ge p^{r-1}-(r-1)^r p^{r/2}>\tfrac12 p^{r-1}>1.
```

For the strict inequality, $p^{r/2-1}>(2r)^{3r-6}\ge(2r)^r$ for $r\ge3$. At most one solution has every remaining coordinate zero. Any other has a unit derivative and lifts. Reducing local solutions and applying the Chinese remainder theorem proves the assertion for every positive modulus.

### Global gap

Writing the target locally by a form with positive coefficients does not supply a bound for its first positive integral representation. To prove #1107 by this construction one would need a global lower bound for the number of solutions of $F(\mathbf x)=n$ in a box of side comparable to $n^{1/r}$ for every sufficiently large $n$, or estimates for a larger family of forms that allow them to supply each other's exceptions.
