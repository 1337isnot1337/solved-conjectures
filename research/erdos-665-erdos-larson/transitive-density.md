# Point-transitive projective-plane orders have natural density zero

Let $V(n)=n^2+n+1$. The set of integers $n$ for which **some** projective plane of order $n$ has a collineation group transitive on its points has natural density zero.

Consequently, for each fixed $C$, the point counts $v$ for which a design of minimum block size at least $\sqrt v-C$ embeds in a point-transitive plane of order within a fixed distance of $\sqrt v$ form a set of density zero. Indeed, any fixed-width neighborhood of a density-zero set of orders still has density zero, and each integer part of $\sqrt v$ accounts for $O(\sqrt v)$ point counts. If the full Erdős–Larson conjecture is true, the [bounded-intersection equivalence](README.md) then requires a positive lower density of orders supporting the specified point sets for which **no** point-transitive plane exists. If the forward wait to such point-set orders is at most $D$, the lower density of these orders without transitivity is at least $1/(D+1)$.

The [earlier fixed-subplane sieve](transitive-orders.md) gave an upper density of $3/8$. Here normal subgroups replace the subplane size bound. The arithmetic step counts a possible congruence between two prime factors of the *same* quadratic value, including primes exceeding the length of the order interval.

## What a transitive group forces

Assume a point-transitive plane exists at order $n$. Gill's Corollary 1.2 supplies an odd-order transitive subgroup $G$, which is solvable by the odd-order theorem. Put $F=F(G)$, the Fitting subgroup. We use the standard self-centralizing property $C_G(F)\le F$ of finite solvable groups. Thus each prime $\ell\mid V(n)$ divides $|G|$ and, if it does not divide $|F|$, must divide $`|\mathop{\mathrm{Aut}}(F)|`$ by the conjugation action. [Gill, Corollary 1.2](https://arxiv.org/abs/0903.3302)

Every Sylow subgroup $R$ of the nilpotent group $F$ is characteristic in $F$ and normal in $G$. Camina and Praeger show that a normal subgroup acts faithfully on each point orbit in this setting. The orbits of $R$ have equal sizes dividing $V(n)$, since $G$ is transitive and $R$ normal. If $R$ is a nontrivial $r$-group then $r\mid V(n)$. If $r$ divides $V(n)$ only once, $R$ acts faithfully on an orbit of size $r$, so $|R|=r$ by the $r$-part of $r!$. More generally if $r^a$ exactly divides $V(n)$, then $|R|\le(r^a)!$. An abelian normal subgroup acts semiregularly, since any stabilizer in an abelian group fixes its entire orbit. [Camina and Praeger, Theorem 1](https://doi.org/10.1112/blms/25.4.309) · [statement for point-transitive planes, Theorem 1](https://arxiv.org/abs/math/0606247)

Call an odd prime $\ell\mid V(n)$ obstructed when some prime $p$ divides $n$ exactly once and has even multiplicative order modulo $\ell$. Lander's Theorem A(ii) gives a fixed point for every collineation of order $\ell$. Therefore $\ell$ does not divide $|F|$. Otherwise the center of the Sylow $\ell$-subgroup of $F$ would be abelian normal and would contain a semiregular element of order $\ell$. [Lander's fixed-point theorem](https://doi.org/10.1112/jlms/s2-24.2.193)

For fixed $B$, consider integers such that every exact prime power $r^a\parallel V(n)$ with $a\ge2$ satisfies $r^a\le B$. For these integers the automorphism groups of all Sylow factors of $F$ whose order is not prime have order bounded solely in terms of $B$, for example by $(B!)!$. Automorphisms preserve each Sylow factor, so $`\mathop{\mathrm{Aut}}(F)`$ is the direct product of their automorphism groups. We conclude that if a transitive plane exists then for **every** obstructed prime $\ell>(B!)!$ one necessarily has
```math
r\mid V(n),\qquad r\equiv1\pmod\ell
```
for some prime $r$. In fact a remaining Sylow factor is cyclic of prime order $r$, with automorphism group of order $r-1$.

The upper density excluded by the prime-power restriction tends to zero as $B\to\infty$. For primes $r>R>3$, the polynomial has at most two roots modulo $r^2$, by its discriminant $-3$. Since $r^2\le V(n)$ implies $r\le X+1$ at $n\le X$, the union of these square-divisibility events has size $O(X/R+\pi(X+1))$. For the finitely many primes $r\le R$ the density of $r^a\mid V(n)$ tends to zero as $a\to\infty$. The root count is at most two also at higher powers of $r\ne3$, and nine never divides $V(n)$. First take $R$ large, then $B$ large.

## A prime factor in a growing intermediate range

For $n\le X$ use the interval of primes
```math
L=(\log X)^3<\ell\le T=\exp((\log\log X)^2).
```
All but $o(X)$ integers $n\le X$ have an obstructed prime in this interval. To prove it, fix a finite set of primes $p\equiv1\pmod4$. The proportion of integers divisible exactly once by none of these primes tends to zero as the finite set increases. This follows by the Chinese remainder theorem and divergence of the reciprocal prime sum in that progression.

For each fixed $p$ restrict to one of the nonzero multiples of $p$ modulo $p^2$. Take primes $\ell$ in the displayed interval with $\ell\equiv1\pmod3$ and Legendre symbol $(\ell/p)=-1$. Reciprocity gives $(p/\ell)=-1$, so $p$ has even order. The number of roots of $V$ modulo $\ell$ is two. On the fixed progression, the mean number of these prime divisors of $V(n)$ is $\mu+o(1)$, with $\mu=\sum 2/\ell\to\infty$ by the prime number theorem in fixed progressions and partial summation. In fact $\log\log T-\log\log L\to\infty$. For distinct primes the simultaneous root count is four by CRT. The variance is therefore $O(\mu)+o(1)$: the aggregate rounding error in the second moment is $O_p(T^2/X)$, and the error in the first moment times $\mu$ is $o(1)$. Chebyshev excludes a proportion tending to zero in each fixed progression. Then let the finite set of possible $p$ increase.

## Counting links between prime divisors

All but $o(X)$ integers $n\le X$ have **no** pair of primes $\ell,r$ with $L<\ell\le T$, $\ell$ dividing $V(n)$ exactly once, $r\mid V(n)$, and $r\equiv1\pmod\ell$. Put $Y=\sqrt{\log\log X}$.

For $r\le XY$, fixing $(\ell,r)$ permits at most $4(X/(\ell r)+1)$ integers by CRT. The sum of the main terms is
```math
\ll X\sum_{\ell>L}\frac1\ell
\sum_{1\le j\le XY/\ell}\frac1{j\ell+1}
\ll X\frac{\log X}{L}=o(X).
```
For the rounding errors, each prime $r\le XY$ has at most $\log(XY)/\log L$ prime factors of $r-1$ exceeding $L$. Hence their total contribution is $O(\pi(XY)\log(XY)/\log L)=O(XY/\log\log X)=o(X)$.

For $r>XY$, write $V(n)=r\ell t$ where $t\le2X/(Y\ell)$ and $(t,\ell)=1$. Drop the primality of the complementary factor $r$. Its congruence gives
```math
V(n)\equiv0\pmod t,\qquad V(n)\equiv\ell t\pmod{\ell^2}.
```
The second congruence has at most two solutions modulo $\ell^2$ because the roots modulo $\ell>3$ are simple. Writing $\rho(t)$ for the number of roots of $V$ modulo $t$, CRT bounds the count for each $(\ell,t)$ by $2\rho(t)(X/(t\ell^2)+1)$.

We have $\sum_{t\le Z}\rho(t)\ll Z$ and $\sum_{t\le Z}\rho(t)/t\ll1+\log Z$. Indeed $\rho(t)\le\sum_{d\mid t}\chi_{-3}(d)$ by checking prime powers, where $\chi_{-3}$ is the nontrivial character modulo three. At a split prime the divisor sum at exponent $a$ is $a+1$ and there are two roots. At an inert prime there are no roots. At three there is one root modulo three and none modulo nine. Summing the divisor sum over $t\le Z$ gives $\sum_{m\le Z}\sum_{d\le Z/m}\chi_{-3}(d)\le Z$, since each inner sum is zero or one. Partial summation gives the second estimate.

The total for the complementary range is thus
```math
\ll X(1+\log X)\sum_{\ell>L}\ell^{-2}
+\frac X Y\sum_{L<\ell\le T}\ell^{-1}=o(X).
```
For the last term the prime reciprocal sum is $O(1+\log\log T)=O(1+\log\log\log X)=o(Y)$. This completes the count.

## Conclusion and remaining scope

Fix $B$. Except on the set excluded by its prime-power restriction and a further $o(X)$ integers, an obstructed $\ell>L$ exists and has no prime $r$ as forced by transitivity. Indeed $L>(B!)!$ eventually, and the prime-power restriction ensures $\ell$ divides $V(n)$ exactly once. Letting $B$ tend to infinity proves the zero-density theorem.

For a finite arithmetic check, among the 9,350 integers $2\le n\le 10{,}000$ with squarefree $V(n)$, the criterion that an obstructed prime has no linked prime $r$ excludes 6,848. Of these, 4,098 pass the ordinary Bruck–Ryser condition. These checks concern transitivity.

This argument leaves planes whose collineation group is intransitive on points available to the full conjecture. Even the existence of a single non-prime-power plane is open. A zero-density result for all plane orders, or for all orders supporting the required bounded-intersection sets, would disprove the full conjecture; the normal-subgroup step here needs transitivity.
