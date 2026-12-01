# The entire multiset of prime exponents cannot distinguish components

Write $s(n)$ for the multiset of positive exponents of the distinct primes dividing $n$. For example $s(12)$ consists of 2 and 1. There are no limits on the exponents or the number of entries.

**Partial theorem.** For any set of possible values and any function $f$ on nonempty exponent multisets, if $f(s(n))=f(s(\sigma(n)))$ for every $n\ge2$, then $f$ is constant. Equivalently, adjoining arbitrary finite permutations of the primes to the undirected divisor-sum graph connects every integer at least 2 to every other. In particular the full isomorphism type of the divisor lattice, even with arbitrary postprocessing, cannot classify distinct components. Each prime relabelling preserves that lattice and the exponent multiset determines it.

## Absorbing extra primes of exponent one

Write $e$ for the one-entry multiset consisting of 1, and use addition for multiset union. For any multiset $T$, including the empty one, choose $m$ of signature $T$ coprime to 66. The two integers $6m$ and $11m$ have the same divisor sum because $\sigma(6)=\sigma(11)=12$. Thus
```math
f(T+2e)=f(T+e).
```
It follows by repetition that $f(T+je)=f(T+e)$ for every $j\ge1$.

For every fixed positive even integer $D$, there are arbitrarily large primes $p=Dt-1$ such that $t$ is squarefree and coprime to $D$. To verify this, restrict to $`t\equiv1\pmod{\mathop{\mathrm{rad}}(D)}`$, giving a reduced progression for $p$. For primes $q\nmid D$ up to a fixed $z$, sieve out $q^2\mid t$. By the prime number theorem in fixed progressions the surviving relative density within the chosen progression is the product of $1-1/\varphi(q^2)$ over those $q$. Its limit is positive. For $z\lt q\le X^{1/4}$, counting $p\le X$ with $p\equiv-1\pmod {Dq^2}$ by Brun–Titchmarsh costs $O_D((X/\log X)\sum_{q>z}1/(q(q-1)))$. For larger $q$ count integers $t$ directly, at a cost $O_D(X^{3/4}+\sqrt X)$. First fix $z$ sufficiently large and then let $X$ increase. This gives the stated primes with $t>1$. [Related squarefree shifted-prime theorem, Clary and Fabrykowski](https://dml.cz/manakin/handle/10338.dmlcz/127940)

For a nonempty multiset $T$, choose an even integer $D$ with that signature by assigning one exponent to 2. For a prime just constructed, $s(p+1)=T+je$ for some $j\ge1$. Hence
```math
f(T+e)=f(s(p+1))=f(s(p))=f(e).
```
Every signature containing 1 now has the same value.

## Reaching a term with an exponent one

Fix any nonempty signature and single out an exponent $a$ in it. Choose $m$ realizing the other entries. Take a prime $q>a+1$ with $q\equiv1\pmod{a+1}$ and $q\nmid\sigma(m)$. Choose an element of multiplicative order $a+1$ modulo $q$. It is a simple root of $z^{a+1}-1$ distinct from 1. Exactly one of its $q$ lifts modulo $q^2$ remains a root modulo $q^2$, by the binomial expansion and the nonzero derivative. By Dirichlet's theorem choose a prime $p\nmid m$ in one of the other lifts. Then
```math
v_q(\sigma(p^a))=v_q((p^{a+1}-1)/(p-1))=1.
```
The integer $mp^a$ has the prescribed signature, and its divisor sum has a prime of exact exponent one since $q\nmid\sigma(m)$. Invariance therefore gives $f(s(mp^a))=f(e)$ as required.

The freedom to replace a prime by another prime with the same exponent was used twice. Whether the original orbits meet with their prime factors fixed is [open](README.md).
