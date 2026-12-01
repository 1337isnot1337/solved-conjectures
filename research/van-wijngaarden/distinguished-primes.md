# Keeping the identities of distinguished primes

Fix a finite set $E$ of primes. Record every individual valuation $v_p(n)$ for $p\in E$, together with the full multiset of positive exponents at the remaining primes. A test on these data can have arbitrary range and use arbitrarily large exponents.

**Partial theorem.** Suppose there exist squarefree $a,b$ coprime to the primes in $E$, with $\sigma(a)=\sigma(b)$ and $\omega(a)=\omega(b)+1$, where $b>1$ and $\omega$ counts distinct prime factors. Every divisor-sum orbit invariant determined by the specified data is constant. In particular this holds for **any two distinguished primes**: the three disjoint triples
```math
(2,3,11),\qquad (5,7,47),\qquad (13,17,251)
```
have $(p+1)(q+1)=r+1$ within each triple. Any set of at most two primes misses a triple, so one can take $a=pq$ and $b=r$. The proof below first treats a triple and then the general squarefree hypothesis.

## For a triple outside the distinguished set

Say a prime is ordinary if it lies outside $E$. Let $F$ be an invariant with the stated dependence, and write $c$ for its common value at ordinary primes. By choosing ordinary primes in any auxiliary input $m$ to avoid $p,q,r$, the equality $\sigma(mpq)=\sigma(mr)$ shows that in *any* context two additional ordinary exponent-one primes give the same value as one. Therefore, if an integer already has an ordinary prime to exact exponent one, adjoining any number of fresh ordinary primes preserves $F$.

Let $D$ be an even integer with an ordinary prime to exact exponent one. There is an ordinary prime $P=Dt-1$ with $t>1$ squarefree and coprime to $D$ and every prime of $E$. In the [squarefree shifted-prime argument](prime-signatures.md), at each $q\in E$ outside $D$ one may additionally prescribe a residue of $t$ different from 0 and $D^{-1}$ modulo $q$. These primes are odd since $D$ is even. This preserves a reduced prime progression and the same positive-density sieve for squarefreeness. Thus $F(D)=F(Dt)=F(P)=c$.

Now take any integer with an ordinary exact prime factor $p^j$. Keep the complementary factor $m$ fixed. As in the [simple-root construction](prime-signatures.md), replace $p$ by another ordinary prime so that the divisor sum acquires an ordinary prime to exact exponent one, coprime to $\sigma(m)$. When $j=1$ this successor is even by choosing the replacement prime odd, hence the preceding paragraph gives it value $c$. This proves $F=c$ on every input with an ordinary prime to exact exponent one. For any $j\ge2$ the successor already belongs to this last class, so $F=c$ whenever the input has any ordinary prime factor.

## The case of a longer squarefree equality

In the general hypothesis put $b_0=\omega(b)$. The equality after multiplication by a coprime auxiliary input makes additional ordinary exponent-one primes redundant as soon as at least $b_0$ of them occur. Hence the shifted-prime argument still gives $F(D)=c$ for every even $D$ with at least $b_0$ distinct ordinary primes of exact exponent one.

The replacement of $p^j$ above can force $b_0$ such primes simultaneously. Take distinct primes $q_i\notin E$ congruent to 1 modulo $j+1$, each greater than $j+1$ and coprime to $\sigma(m)$. Prescribe the nonroot lifts at all $q_i^2$ by the Chinese remainder theorem and apply Dirichlet once. For $j=1$ the even successor with these $b_0$ primes has value $c$. For other $j$ the successor has an ordinary prime of exponent one and thus also has value $c$.

## Orbits leave any fixed finite prime support

It remains to handle inputs supported entirely on $E$. There are only finitely many $n$ for which both $n$ and $\sigma(n)$ have all their prime factors in $E$. Indeed if $p^j$ exactly divides such an $n$, then $p\in E$ and $\sigma(p^j)$ is supported on $E$. For each $q\in E$ different from $p$, the lifting-the-exponent formula gives
```math
v_q(\sigma(p^j))\le C_{p,q}+v_q(j+1)
```
with a constant independent of $j$. For odd $q$, use the multiplicative order of $p$ modulo $q$ and lift from that order when it divides $j+1$. For $q=2$ and odd $p$, lift instead from $p^2-1$ when $j+1$ is even; for odd $j+1$ the divisor sum is odd. The prime $p$ itself never divides $\sigma(p^j)$. Thus $p^j\le\sigma(p^j)\le C_{p,E}(j+1)$, which bounds $j$. There are finitely many choices of $p$ and of all its exponents. A strictly increasing orbit cannot stay forever in this finite list. It reaches an input with an ordinary prime factor and therefore has value $c$ throughout.

For $`E=\{2,5\}`$ the classical pair also admits a short illustration. The forward edges $2\to3$, $13\to14$ and $5\to6$ connect if the prime cycle $3\mapsto13\mapsto7\mapsto3$ is allowed between edges: it takes 3 to 13 and 14 to 6. The relabelling preserves both distinguished primes. The original problem permits only divisor-sum iteration, and the meeting of 2 and 5 there remains [open](README.md).
