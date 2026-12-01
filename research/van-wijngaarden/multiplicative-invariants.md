# Multiplicative orbit invariants

**Theorem.** Let $F$ on the positive integers take values in a cancellative commutative monoid with identity. Suppose $F(1)=1$, and $F(ab)=F(a)F(b)$ whenever $a$ and $b$ are coprime. If $F(n)=F(\sigma(n))$ for all sufficiently large $n$, then $F(n)=1$ for every $n$.

This rules out nonzero complex multiplicative functions with values in the multiplicative group of nonzero complex numbers, except for the constant 1. In additive notation it rules out nonconstant arithmetic functions additive on coprime inputs, including those with values in finite abelian groups. No continuity hypothesis is needed.

## Forcing the missing prime-power relations

Fix a prime $\ell$ and two positive exponents $u,v$. We construct arbitrarily large coprime prime powers $A,B$ such that

```math
\sigma(A)=\ell^u U,\qquad \sigma(B)=\ell^v V,
\qquad \gcd(U,V)=\gcd(UV,\ell)=1.
```

Choose a prime $r\equiv1\pmod{\ell^{u+1}}$ and set $A=r^{\ell^u-1}$. Its divisor sum is congruent to $\ell^u$ modulo $\ell^{u+1}$, giving the required $U$. Now take a different prime $s$ congruent to 1 modulo $\ell^{v+1}$ and modulo every prime dividing $U$. Put $B=s^{\ell^v-1}$. Its divisor sum is congruent to $\ell^v$ modulo each of those moduli. This gives the required valuation at $\ell$ and coprimality with $U$. Dirichlet's theorem supplies arbitrarily large primes in both progressions.

Use the assumed invariance at $A,B,AB$. As $A$ and $B$ are coprime,

```math
F(\sigma(A)\sigma(B))=F(\sigma(AB))=F(AB)
                     =F(\sigma(A))F(\sigma(B)).
```

Splitting off the pairwise coprime factors $\ell,U,V$ on both sides and cancelling $F(U)F(V)$ gives $F(\ell^{u+v})=F(\ell^u)F(\ell^v)$. The construction works for every prime and all positive exponents. It follows that $F$ is completely multiplicative.

## Removing finite exceptions and descending on primes

Fix $n$ and choose any sufficiently large $t$ coprime to $n$. Apply invariance at $nt$ and $t$, then use complete multiplicativity and $\sigma(nt)=\sigma(n)\sigma(t)$ to get

```math
F(n)F(t)=F(\sigma(n))F(\sigma(t))=F(\sigma(n))F(t).
```

Cancellation gives invariance at $n$. The edges from 2 to 3 to 4 now give $F(2)=F(4)=F(2)^2$, so $F(2)=1$. For an odd prime $p$, $F(p)=F(p+1)$, and every prime divisor of the even integer $p+1$ is smaller than $p$. Induction gives $F(p)=1$ for every prime and complete multiplicativity proves the theorem.

The indicator of a component need not satisfy the coprime product rule. Indicators taking values 0 and 1 also lack cancellation under multiplication. The theorem supplies an obstruction to one proposed way of distinguishing components. It leaves the original [all-pairs conjecture](README.md) open.
