# What the congruence cover loses

The [inverse-cover lemma](inverse-cover.md) is a necessary condition. One cannot rule out individual exceptional bases by showing that its covers would be impossible for every real base. Even for each fixed integer base $b\ge2$, where Romanoff's theorem gives positive lower density, such covers exist with no missed exponents.

### Elementary construction

For $i\ge2$ choose an odd prime divisor $p_i$ of $b^{2^{i-1}}+1$. For even $b$ the number is odd and greater than one. For odd $b$ the even exponent gives a number congruent to two modulo eight and greater than two, so an odd prime divisor exists. The order of $b$ modulo $p_i$ is exactly $2^i$. In fact its $2^{i-1}$-st power is minus one and the order divides $2^i$. Consequently the primes are distinct and $p_i\ge2^i+1$.

Let $d_m$ be their product from $i=2$ through $m$. All powers of $b$ belong to at most $2^m$ residues modulo $d_m$. For each $s>0$, the cost $2^m d_m^{-s}$ tends to zero since $\log d_m$ grows at least quadratically in $m$. At cutoff $K\ge d_m^4$ the squarefree modulus is admissible for the inverse lemma. These covers restrict every exponent. The reciprocal sum of their prime factors stays bounded since the primes grow at least geometrically.

### The same obstruction with many small prime factors

In fact one can choose $d$ with $d/\varphi(d)$ unbounded. Take $d$ to be the product of all primes up to $z$ that do not divide $b$. Write $L_z$ for the least common multiple of their predecessors $p-1$. The orbit of $b$ modulo $d$ has size at most $L_z$. We claim that $\log L_z=o(z)$.

For fixed $0<\eta<1$, prime powers at most $\eta z$ contribute $O(\eta z)$ to the logarithm, by Chebyshev's bound on the logarithm of the least common multiple of the first integers. Prime powers with exponent at least two contribute a further $O(\sqrt z\log^2 z)$, even when we count all such powers through $z$. A prime factor $q>\eta z$ of some $p-1$ must satisfy $p=a q+1$ for a positive integer $a\le1/\eta$. For each fixed even $a$ the elementary two-linear-form upper-bound sieve gives $O_a(z/\log^2 z)$ primes $q\le z$ for which $aq+1$ is also prime. For odd $a$ a prime $q>2$ makes $aq+1$ even and greater than two. Thus these large prime factors contribute $O_\eta(z/\log z)$. Divide by $z$, take the limit superior, then send $\eta$ to zero. This proves the claim. The sieve input is the classical upper bound for two admissible linear forms; it also underlies the prime-pair bound in [Ding, Section 2](https://arxiv.org/pdf/2503.22700v5#page=6).

The prime number theorem gives $\log d\sim z$. Hence $L_z=d^{o(1)}$. All powers of $b$ are in a single orbit of that size, supplying an arbitrarily cheap cover for every fixed $s>0$. Mertens' theorem gives $d/\varphi(d)\to\infty$. Both properties are therefore compatible with positive prime-sumset density at an individual base. The [sufficient counterexample mechanism](several-classes.md) would additionally require an orbit or covering set of size $o(d/\varphi(d))$.

A fixed sparse residue dictionary can be cheap because of an individual large modulus. The prime-pair sieve weights that modulus by its reciprocal and averages over all moduli. This distinction motivates retaining its full quadratic form when treating individual bases.
