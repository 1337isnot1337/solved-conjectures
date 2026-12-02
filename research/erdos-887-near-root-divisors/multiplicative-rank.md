# Multiplicative rank of the prime-level patterns

**Unconditional.** Fix $C>0$ and $k\ge6$. For all sufficiently large $n$, any choice of $k$ divisors in $(\sqrt n,\sqrt n+Cn^{1/4})$ requires
```math
\omega(n)\ge\left\lceil\frac{1+k+\binom k2}{2}\right\rceil.
```
If $n$ is squarefree the lower bound is $1+k+\binom k2$. In particular, six upper divisors require at least eleven distinct primes, or at least twenty-two for squarefree $n$. The stronger statement concerns the span of the prime-level sign patterns, including their pairwise products.

## Multiplicatively independent functions on the surface

Fix the $k$ offsets $`H=\{h_1,\ldots,h_k\}`$ in increasing order. Use the same affine simultaneous-square surface as in the [six-offset argument](six-offset-curves.md), with one extra square-root variable for every offset beyond six. Write $s=A/2$, $n=(s^2-B)/4$, and
```math
d_i=(s+h_i+z_i)/2,\qquad e_i=(s+h_i-z_i)/2.
```
These are functions on the surface, with $d_i e_i=n$ and $d_i+e_i=s+h_i$. The surface is geometrically integral, since the distinct linear polynomials $h_i^2+Ah_i+B$ have independent square classes in the rational function field of $A,B$. The square-root cover is finite over the $(A,B)$-plane and the defining monic equations give a free module over that plane, so the generic irreducibility excludes extra components.

For each $i<j$ freeze the two transfer differences $\alpha_{ij}=g-h$ and $\beta_{ij}=b-a$ in the [four-cell coordinates](prime-factor-rank.md). These are positive integers with product $h_j-h_i$, so there are finitely many possible assignments. Define functions on the surface by
```math
m_\varnothing=n,\qquad
m_i=d_i/e_i,\qquad
m_{ij}=\frac{\alpha_{ij}^{,2}}{\beta_{ij}^{,2}},
\frac{n(d_j-d_i)^2}{(d_i d_j-n)^2}.
```
At the integer witnesses, $m_{ij}=gh/(ab)$. Indeed, $d_j-d_i=g\beta_{ij}$, $e_i-e_j=h\beta_{ij}$, $d_j-e_i=b\alpha_{ij}$ and $d_i-e_j=a\alpha_{ij}$. Taking the ratio of the two products gives the expression above. All these functions are nonzero and finite where $n\ne 0$. For the pair functions this follows from the identity
```math
(d_j-d_i)(d_i d_j-n)=(h_j-h_i)d_i d_j.
```

For every sign vector $`\sigma\in\{-1,1\}^k`$, the equations $n=0$ and $z_i=\sigma_i(s+h_i)$ describe a line. At the generic point of this line, the cover of the $(A,B)$-plane is étale because every $s+h_i$ is nonzero there. The divisor $n=0$ is simple in the plane. Its inverse image therefore has order one on this line. On the line with $\sigma_i=+1$, $d_i$ has order zero and $e_i$ has order one. For $\sigma_i=-1$ the roles reverse. It follows that $m_i$ has order $-\sigma_i$.

For $\sigma_i=\sigma_j=+1$, the difference $d_j-d_i$ and the product difference $d_i d_j-n$ both have order zero. If both signs are negative, the first difference has order one by $d_j-d_i=n(e_i-e_j)/(e_i e_j)$, and $d_i d_j-n$ has order one as well. If the signs differ, $d_j-d_i$ has order zero and the last displayed transfer identity gives order one for $d_i d_j-n$. Thus the orders of the functions on the line indexed by $\sigma$ are
```math
1,\qquad -\sigma_i,\qquad \sigma_i\sigma_j .
```
As functions of $\sigma$, these are distinct signed characters of the Boolean cube and are linearly independent by character orthogonality. In particular the $1+k+\binom k2$ functions $m_F$ are multiplicatively independent modulo constants. If a monomial in them is constant on the surface, its order on every line is zero, forcing every exponent to vanish.

## Full span of the middle patterns

For a factorization witness, a prime level with signs $\tau_i=+1$ if it belongs to $d_i$ and $-1$ otherwise contributes the base prime to $m_\varnothing$, with exponent $\tau_i$ to $m_i$, and with exponent $\tau_i\tau_j$ to $m_{ij}$. This is the four-cell product description. Let $D$ be the least common multiple of the positive gaps $h_j-h_i$. For each prime discard the first and last $v_p(D)$ levels, counting the union if these ranges meet. The product of the discarded levels is at most $D^2$. The remaining levels for any one prime use at most two sign patterns, since at most one factor pair can split that prime away from the discarded ends.

Let $E$ be the set of sign patterns occurring among the remaining levels. Suppose the vectors
```math
v(\tau)=(1,(\tau_i)_i,(\tau_i\tau_j)_{i\lt j}),\qquad \tau\in E
```
do not span the full space. For each deficient set $E$ choose a fixed nonzero integer vector $(c_F)_F$ orthogonal to those vectors. In the product $\prod_F m_F^{c_F}$ the contribution of every remaining level is one. Only the discarded levels can contribute. Their product is bounded by $D^2$, so for this $E$ the possible values of the monomial lie in a fixed finite set of rational numbers. All the offset sets, transfer assignments and deficient sets $E$ form finite lists for fixed $C,k$.

By multiplicative independence, each such monomial level set is a proper algebraic subset of the simultaneous-square surface. Its Zariski closure has dimension at most one. Every curve on the larger surface has finitely many integral points with $n>0$. Indeed, forgetting all but six root variables is a finite morphism to a six-offset surface. It takes any curve to a curve, preserves integrality and the reconstructed $n$, and the six-offset finiteness theorem applies. Thus for sufficiently large $n$ no deficient set $E$ can occur.

Full span requires at least $1+k+\binom k2$ distinct patterns. Each prime accounts for at most two, or at most one when $n$ is squarefree. This proves the bounds. More generally, the number of primes plus the number of primes with two remaining patterns must be at least $1+k+\binom k2$.

The argument also works after discarding any additional factors of bounded product, because that merely enlarges the finite set of possible monomial values. The proof gives no quantitative upper bound for the threshold from Siegel's theorem, and integers with many prime factors still remain in the full conjecture.
