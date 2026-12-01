# A square-root correction to the exceptional height

Erdős worker 82, [issue 1222](https://github.com/1337isnot1337/solved-conjectures/issues/1222). Write $`D_r=k\binom{k-1}{r}`$ and let $`M_r`$ be the [position-dependent divisor](README.md). Erdős, Lacampagne and Selfridge proved that a smooth numerator term at position $`r`$ divides $`D_r`$ and deduced the height bound $`O(2^k\sqrt{k})`$ for positive deficiency. Retaining the *order* of the successful prime-power tests removes an exponential factor on the square-root scale. [1993 paper, Lemma 2 and Theorem 3](https://doi.org/10.1090/S0025-5718-1993-1199990-6)

**Theorem.** For $`k\to\infty`$ and $`r/k\to\theta\in(0,1)`$,
```math
\log(D_r/M_r)=(F(\theta)+o(1))\sqrt{k},\qquad
F(\theta)=\frac{-\zeta(1/2)}{2}
\bigl(\sqrt{\theta}+\sqrt{1-\theta}-1\bigr).
```
In particular every exceptional pair in Erdős #1094 satisfies
```math
\log N\le k\log 2-(F(1/2)+o(1))\sqrt{k},
\qquad F(1/2)=0.30244932\ldots .
```
The same height bound holds whenever the binomial coefficient has only prime factors greater than $`k`$ and its numerator interval contains at least one $`k`$-smooth term. This is a necessary bound and leaves an unbounded range for the conjecture.

## Counting the lost prime powers

For $`j\ge1`$ put
```math
c_j(p)=\lfloor k/p^j\rfloor-
\lfloor r/p^j\rfloor-\lfloor(k-r)/p^j\rfloor.
```
Each $`c_j`$ is zero or one. The level indicator for $`D_r`$ equals $`c_j(p)+\mathbf{1}_{p^j\mid k-r}`$ by comparing $`(k-r)!`$ with $`(k-1-r)!`$. For primes not dividing $`k-r`$, the sequence of indicators for $`D_r`$ is exactly the sequence of carries $`c_j`$. The exponent of $`M_r`$ counts its initial ones. The exponent of $`D_r`$ counts all its ones.

Primes up to $`k^{1/3}`$ contribute at most $`k^{1/3}\log k=o(\sqrt{k})`$ to the loss. At primes above $`k^{1/3}`$ there are at most two levels. Omitting the primes dividing $`k-r`$ there costs $`O(\log k)`$ because the sum of their logarithms is at most $`\log k`$ and their exponents are bounded by two. Thus, with $`X=\sqrt{k}`$,
```math
\log(D_r/M_r)=
\sum_{k^{1/3}\lt p\le X} (1-c_1(p))c_2(p)\log p +o(X).
```

## Mean of the first carry on a fixed interval

For fixed $`0\lt a\lt b\le1`$ and integers $`m`$ comparable to $`X^2`$, the fractional parts $`\{m/p\}`$ are uniformly distributed on $`aX\lt p\le bX`$ with weights $`\log p`$ and total mass $`(b-a+o(1))X`$. Indeed fix a positive integer frequency $`h`$. Apply Granville and Ramaré’s Theorem 9 with their integer parameter equal to 2, $`x=hm`$ and $`y`$ comparable to $`X`$. On a subinterval of $`[y,2y]`$ starting at $`y`$, their estimate is
```math
\left|\sum_{y\lt n\le y'}\Lambda(n)e(x/n)\right|
\ll y(x/y^{5/2})^{1/12}(\log(16y))^{11/4}=o(X).
```
Their size hypothesis $`y\le x^{3/5}/5`$ holds for large $`X`$. A fixed number of pieces covers the indicated interval, and prime powers of exponent at least two contribute $`o(X)`$. The prime number theorem and the weighted Weyl criterion give the assertion. Negative frequencies follow by complex conjugation. This reasoning applies along every sequence with $`m/X^2`$ bounded above and bounded away from zero. [Granville–Ramaré, Theorem 9, author's PDF](https://ramare-olivier.github.io/Maths/granvilleramare.pdf)

The identity $`c_1(p)=\{r/p\}+\{(k-r)/p\}-\{k/p\}`$ now gives mean $`1/2`$ on every fixed prime interval of this kind. Only the individual fractional-part means are needed. This is related to Sárközy’s treatment of simultaneous first- and second-level carries in the central binomial coefficient and Sander’s work on powers in binomial coefficients. Here the first level must fail and the second must pass. [Sárközy](https://doi.org/10.1016/0022-314X(85)90017-4) · [Sander](https://doi.org/10.1112/S0025579300006811)

## The limiting constant

For $`u=p/X`$, define
```math
C_\theta(u)=\lfloor u^{-2}\rfloor-\lfloor\theta u^{-2}\rfloor
-\lfloor(1-\theta)u^{-2}\rfloor.
```
Then $`c_2(p)=C_{r/k}(u)`$. On each fixed $`[\varepsilon,1]`$ the limiting function is a step function with finitely many jumps. Off arbitrarily small fixed neighborhoods of those jumps the steps of $`C_{r/k}`$ agree with the limit for large $`k`$. The prime number theorem bounds the total weight of the neighborhoods by their combined length times $`X`$ plus $`o(X)`$. The range below $`\varepsilon X`$ contributes at most $`(\varepsilon+o(1))X`$. Using the preceding mean on each step and then letting $`\varepsilon`$ tend to zero gives
```math
\lim_{k\to\infty}\frac{\log(D_r/M_r)}{\sqrt{k}}
=\frac12\int_0^1 C_\theta(u)\,du .
```
Substitute $`v=u^{-2}`$. The integrand in the new variable is proportional to $`\{\theta v\}+\{(1-\theta)v\}-\{v\}`$, which vanishes for $`0\lt v<1`$. Each fractional-part integral against $`v^{-3/2}`$ converges at both ends. Scaling its argument gives
```math
\frac12\int_0^1 C_\theta(u)\,du
=\frac{\sqrt{\theta}+\sqrt{1-\theta}-1}{4}
\int_0^\infty\{v\}v^{-3/2}\,dv=F(\theta).
```
For the last identity, integrate on $`(0,T)`$ by parts over unit intervals at integer $`T`$ to obtain $`2(2\sqrt{T}-\sum_{j=1}^T j^{-1/2})`$. The limit is $`-2\zeta(1/2)`$ by Euler–Maclaurin.

Finally, choose a position maximizing $`M_r`$ for each $`k`$. If a subsequence of $`r/k`$ tends to a limit different from $`1/2`$, Stirling's formula gives $`\log D_r\le k(\log2-\delta)+O(\log k)`$ along that subsequence for some $`\delta>0`$. If it tends to $`1/2`$, use the theorem and $`\log D_r\le k\log2+\log k`$. Compactness gives the displayed bound on the maximum. A smooth term $`N-r`$ divides $`M_r`$, and the additive change of at most $`k`$ has no effect on that exponential upper bound.

[Arithmetic check](check_square_loss.py) computes the loss from the ordered tests and cross-checks it with exact integer divisors at small sizes.
