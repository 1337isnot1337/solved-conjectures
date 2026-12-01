# Small primes on bounded-factor paths

**Partial theorem.** Fix integers $C\ge1$ and $P\ge2$. In any sequence of $N$ integers $x_i\ge2$ with $\sigma(x_i)\mid x_{i+1}$ and $\Omega(x_i)\le C$, the number of terms divisible by some prime at most $P$ is $o_{C,P}(N)$, uniformly over the sequences. Here $\Omega$ counts prime factors with multiplicity. Consequently, if an actual divisor-sum orbit has eventually bounded $\Omega$, then its exponential growth rate is 1 and almost all its times start arbitrarily prescribed fixed lengths of consecutive odd squares with all prime factors greater than $P$. The density conclusions are uniform over long intervals of iteration times in the bounded tail.

## Following all occurrences of small primes

Call a term marked when it has a prime divisor at most $P$. Write $F_C(N)$ for the maximum number of marked terms on any such path of length at most $N$, allowing the empty path. Then $F_0(N)=0$. Fix a block length $T\ge1$. Set $U_0=P^C$ and $U_{j+1}=\max(P,2^CU_j)^C$, and put $B=U_T$.

Consider any block of at most $T$ consecutive terms all exceeding $B$. If it contains a marked term, start at the first one, say $x_i$. Form $u_0$ by taking the full prime powers of $x_i$ at all primes at most $P$. Having constructed $u_j$, form $u_{j+1}$ from the full prime powers of $x_{i+j+1}$ at all primes that either divide $\sigma(u_j)$ or are at most $P$. Each $u_j$ is coprime to its complementary factor in $x_{i+j}$, so $\sigma(u_j)\mid x_{i+j+1}$. The construction retains every prime power needed for $\sigma(u_j)\mid u_{j+1}$ and captures every marked index in the original block.

We have $2\le u_j\le U_j$ by induction. Indeed $u_{j+1}$ is a product of at most $C$ primes counted with multiplicity, each at most $\max(P,\sigma(u_j))$, and $\sigma(u_j)\le 2^C u_j$. Thus $u_j$ is a proper divisor of $x_{i+j}>B$, so $\Omega(u_j)\le C-1$. The block contains at most $F_{C-1}(T)$ marked terms.

Every path is strictly increasing, so at most $B$ initial terms can be at most $B$. Partition the rest into blocks of length $T$ with a possible shorter last block. This gives
```math
F_C(N)\le B+(N/T+1)F_{C-1}(T).
```
First let $N$ tend to infinity with $T$ fixed, then let $T$ tend to infinity. Induction from $F_0=0$ yields $F_C(N)/N\to0$ for every $C$.

## Actual orbit growth and consecutive squares

For any fixed $R$, there are at most $(R+1)F_C(N)+R$ indices in a block of length $N$ for which the next $R+1$ terms, including the current one, are unavailable or contain a marked term. Otherwise these $R+1$ terms are odd. Each of the first $R$ has odd divisor sum and is therefore an odd square, since the divisors of an odd nonsquare pair off. All their prime factors exceed $P$.

On unmarked terms, the Euler product bounds $\sigma(x_i)/x_i$ by $(1-1/P)^{-C}$, while on all terms it is at most $2^C$. Along an actual orbit the logarithms of these ratios telescope. Thus over $N$ consecutive steps with $\Omega(x_i)\le C$ at each input, the upper limit as $N\to\infty$ of the mean log ratio is at most $-C\log(1-1/P)$, uniformly over those blocks. Letting $P\to\infty$ gives
```math
\log(x_{i+N}/x_i)=o_C(N).
```
In particular $x_j^{1/j}\to1$ on every eventually bounded-factor orbit.

A related conjecture recorded in OEIS A008848 says that 1 is the only square whose divisor sum and second iterate are both squares. The result here implies that if an orbit has eventually bounded $\Omega$, it would provide infinitely many counterexamples to that square-chain conjecture, with arbitrarily large least prime factors. The density argument assumes neither this conjecture nor any estimate on how often square values of $\sigma$ occur among all integers. [OEIS A008848, comments](https://oeis.org/A008848)

More generally, consider the hypothesis that for some fixed length $R$ and threshold $P$ there are no $R$ consecutive odd squares with all prime factors greater than $P$ on any actual orbit. The conjecture just cited would imply this with $R=3$. Under the weaker hypothesis, for each $C$ there is an $H_C$ such that every $H_C$ consecutive terms on every orbit include a term with $\Omega>C$. Otherwise the counting theorem would produce the forbidden square block. The [growth argument](eight-prime-factors.md) then gives, for each fixed $d\ge2$, a constant $c_d>0$ with $\sigma^j(n)\ge c_d(j+1)^d$ simultaneously for all $n\ge2$ and $j\ge0$. Thus failure of uniform superpolynomial growth would require arbitrarily long, arbitrarily rough square chains.

These are constraints on an individual orbit. The meeting of two prescribed orbits remains open. [Van Wijngaarden's conjecture](README.md)
