# A factor-count dichotomy on every individual orbit

**Partial theorem.** Fix an integer $C\ge1$. There are positive constants $a_C,b_C$ such that every sufficiently large start $n$ has, within its first $b_C\sqrt{\log n}$ iterations (including the start), a value $v$ satisfying at least one of
```math
\Omega(v)>C,\qquad
p^2\mid v\ \text{ for some prime }p>\exp\!\big(a_C(\log n)^{2^{-C}}\big).
```
In particular, any actual forward orbit on which $\Omega$ is bounded must encounter squares of arbitrarily large primes infinitely often. This holds for each prescribed start, without an assumption that its component has a recognizable description.

## Increasing the number of large prime factors

Fix a threshold $z\ge2$ and put
```math
D=z^C,\qquad T(z)=\lfloor\log_2 D\rfloor+1,\qquad W(z)=D^{T(z)+1}.
```
Suppose a start has at least $r\ge1$ distinct prime factors exceeding $W(z)$. Within $T(z)$ steps there is a value satisfying at least one of the following conditions. It has $\Omega>C$, it contains the square of a prime exceeding $z$, or it has at least $r+1$ distinct primes exceeding $z$.

To prove this, assume that all three conclusions fail through those steps. At the start there are exactly $r$ primes above $z$, each with exponent one. While the $r$ current primes $q_i$ are greater than $D$, write the current integer as $s\prod_i q_i$ with $s$ supported on primes at most $z$. The next value is $\sigma(s)\prod_i(q_i+1)$. Its part supported on primes at most $z$ is at most $z^C=D$. Each $q_i+1>D$ must therefore contribute at least one larger prime. All these primes are distinct and occur exactly once by the square exclusion, and there are at most $r$ of them. Thus $\sigma(s)$ is supported on primes at most $z$, and each $q_i+1=a_i q'_i$ where $2\le a_i\le D$, since $q_i$ is odd. The new large primes satisfy $q'_i>q_i/D$, and the new small-prime part is $\sigma(s)\prod_i a_i\ge2s$. The initial bound $W(z)$ keeps all descendants above $D$ for $T(z)$ steps. But $2^{T(z)}>D$, which contradicts the bound on the small-prime part.

## Choosing a threshold for a specified start

Given $y\ge2$, set $z_0=y$ and $z_{i+1}=W(z_i)$ for $0\le i<C$. If $n>z_C^C$ and $\Omega(n)\le C$, at least one prime divisor exceeds $z_C$. Apply the preceding argument at thresholds $z_{C-1},z_{C-2},\ldots,z_0$ in that order, each time starting at a value where the number of large prime factors has increased. If neither event in the theorem occurs with threshold $y$, this produces $C+1$ distinct factors. Hence at least one event occurs by step $\sum_{i=0}^{C-1}T(z_i)$.

For fixed $C$, $\log W(z)\ll_C(\log z)^2$ and $T(z)\ll_C\log z$ for $z\ge2$. Induction gives $\log z_C\ll_C(\log y)^{2^C}$ and the time sum is $O_C((\log y)^{2^{C-1}})$ for large $y$. Choose $y=\exp(a_C(\log n)^{2^{-C}})$ with $a_C$ sufficiently small. This ensures $z_C^C<n$ and gives the stated time. On an orbit with bounded factor count, apply the theorem at arbitrarily late terms, which tend to infinity by strict increase.

The alternatives need not be exclusive. This bounds the prime factorizations a putative separate orbit can maintain. Whether a specified pair meets remains open. [Van Wijngaarden's conjecture](README.md)
