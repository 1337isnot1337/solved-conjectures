# A second obstruction from simultaneous cyclotomic prime values

A finite multiplicative separator for [problem 412](README.md) would also give infinitely many explicit constructions of admissible pairs of irreducible polynomials that take simultaneous prime values only finitely often. Here the second polynomial comes directly from the exact quadratic-character identity. The [linear-forms argument](shifted-prime-pairs.md) already gives the conditional exclusion assuming only Dickson's conjecture for pairs.

Choose an essential prime $q>5$ in the [local reduction](characteristic-two.md). One may delete inessential primes from the correction modulus before applying the finite certificate. The [character theorem](local-prime-characters.md) gives completely multiplicative signs $F,J$ with $F(\sigma(n))=J(n)$ and $F(p)=1$ for all but finitely many primes outside the class $-1$ modulo $q$. Infinitely many primes $s\equiv-1\pmod q$ have $F(s)=-1$, since a sign supported on finitely many primes would be continuous at every positive integer, contrary to the reduction.

For every prime $p$ and odd prime $\ell$ we have $F(\Phi_\ell(p))=J(p)^{\ell-1}=1$. Also $F(p^2+1)=F(\sigma(p^3))/F(\sigma(p))=1$. The latter at 2 and 3 gives $F(5)=F(10)=1$, hence $F(2)=1$.

Fix such an $s>3$. If some odd prime $\ell\mid s-1$ is different from 1 modulo $q$, put $D=\Phi_\ell$ and $c=1$. Here $\ell\ne q$ because $s-1\equiv-2\pmod q$. In the remaining case $4\mid s-1$: otherwise the product of the odd factors would give $s-1\equiv2\pmod q$, impossible. In this case put $D(x)=x^2+1$ and $c=2$.

The finite field modulo $s$ has a root of unity of order $\ell$ or 4, respectively. This is a simple root of $D$ because $s$ does not divide that order. Lift it to a residue modulo $s^2$ where $s\parallel D(u)$. By the Chinese remainder theorem take a positive odd $u$ in this residue with $u\equiv1\pmod q$ in the first case and $u\equiv2\pmod q$ in the second. Put $B=2s^2q$ and consider

```math
P(t)=u+Bt,\qquad Q(t)=D(P(t))/(cs).
```

Both polynomials have integer coefficients, positive leading coefficients, and are irreducible over the rationals by affine substitution. They are admissible. At 2 the cofactor is odd, since $D(P)$ is odd in the first case and $P^2+1\equiv2\pmod8$ in the second. At $s$ it is a unit by the lift. At $q$ its residue is $-\ell$ or $-5/2$, respectively, neither 0 nor $-1$. The first polynomial is a unit at each of these primes. At any other prime prescribe $P\equiv-1$ in the first case, where $D(-1)=1$, and $P\equiv1$ in the second, where $D(1)=2$. These choices also verify primitivity.

If both values were prime for arbitrarily large positive $t$, their sizes would grow and $F(Q(t))=1$ since $Q(t)$ avoids the class $-1$ modulo $q$ and the finite exceptions. But $F(D(P(t)))=1$ for prime $P(t)$, whereas its factorization $csQ(t)$ has sign $-1$. Thus each such $s$ gives a failure of the simultaneous-prime conclusion of Hypothesis H. This is an implication from a hypothetical separator. [Schinzel and Sierpiński, *Sur certaines hypothèses concernant les nombres premiers*, 1958](https://pldml.icm.edu.pl/pldml/element/bwmeta1.element.bwnjournal-article-aav4i3p185bwm)
