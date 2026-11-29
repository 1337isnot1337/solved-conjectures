# Variance of an interval sum of a divisibility function

Let $D,M$ be positive integers. Suppose $h$ on $\mathbb Z/D\mathbb Z$ depends only on the greatest common divisor with $D$. If $U$ is uniform modulo $D$, then

```math
\mathrm{Var}\left(\sum_{i=1}^M h(U+i)\right)
\ll M\log\log(3M)\mathrm{Var}(h(U)).
```

The implied constant is absolute and independent of $D$. Thus even when $D$ is the least common multiple of the integers up to $M$, the estimate applies to a function of all capped valuations at once. For nonnegative $h\le1$, the variance on the right is at most $\mathbb E h$.

## Proof

Use normalized Fourier coefficients on the cyclic group. Invariance under multiplying the argument by any unit implies equal Fourier coefficients at all characters of the same exact order $q\mid D$. Indeed units modulo $D$ map onto the units modulo $q$. By Parseval it suffices to show, for each $q\ge2$, that

```math
\frac1{\varphi(q)}\sum_{1\le a\le q,\ (a,q)=1}
\left|\sum_{k=1}^M e^{2\pi iak/q}\right|^2\ll M\log\log(3M).
```

When $q\le M^2$, complete periods contribute zero at every primitive character. The remaining sum has length $r=M\bmod q$. Orthogonality over all characters gives an upper bound $qr$ for the numerator. Use $r\le M$ and the classical bound $q/\varphi(q)\ll\log\log(3q)$.

When $q>M^2$, write $N(t)$ for the number of positive integers up to $t$ coprime to $q$. Inclusion–exclusion gives $N(t)\le t\varphi(q)/q+2^{\omega(q)}$. Since $2^{\omega(q)}\ll q^{1/4}$ and $q/\varphi(q)\ll q^{1/8}$, we have $N(t)\ll t\varphi(q)/q$ for every $t\ge q/M>\sqrt q$. The geometric progression at a frequency $1\le a\le q/2$ has magnitude at most $\min(M,q/(2a))$. The terms $a\le q/M$ give $O(M\varphi(q))$ to the numerator. The dyadic interval from $2^j q/M$ to $2^{j+1}q/M$ contributes $O(2^{-j}M\varphi(q))$. Reflecting at $q/2$ and summing proves the bound.
