# One more coordinate in the cubic construction

**Theorem.** For every prime power $`q`$, the maximum size of a partial ovoid of $`W(3,q)`$ satisfies

```math
 \mu(q)\ge q^{4/3}/64+1 .
```

The [cubic construction](https://github.com/1337isnot1337/solved-conjectures/blob/d9bfa94a892b6a25e1305f8974ef303328e5a551/research/tallini-partial-ovoids/cubic-lift.md) already gives the stronger bound $`q^{5/3}+1`$ on cubes and $`q^{3/2}+q+1`$ on squares. In a nonsquare field of order $`p^h`$, with $`h\ge3`$ odd, the construction gave $`p^{h+2d}+1`$ for $`d=\lfloor(h+3)/6\rfloor`$. The only way $`2d<h/3`$ can occur is $`h=6d+1`$. Here we fill a further prime-field coordinate in the unused part of the power basis.

## Two projections

Use the notation of “Without a subfield” in the cubic construction. In particular $`k=\mathbb F_{p^d}`$, $`K=\mathbb F_{p^h}`$, with generators $`\theta,\xi`$ over $`\mathbb F_p`$, and $`w=2d-1`$. We prove the extension whenever $`h\ge 3w+2=6d-1`$. Write $`T`$ and $`T_0`$ for the traces to the prime field from $`K`$ and $`k`$, respectively. Recall the maps

```math
 X(a)=\sum_{i=0}^2\xi^{iw}A_i(\xi),\qquad
 T(\xi^{iw+j}Y(b))=T_0(\theta^j b_i)
      \quad (0\le i<3,\ 0\le j<w),
```

where $`a,b\in k^3`$, $`A_i(\theta)=a_i`$ and $`\deg A_i<d`$. Extend the third block by two positions, setting

```math
 T(\xi^{3w+r}Y(b))=T_0(\theta^{w+r}b_2),\qquad r=0,1 .
```

Set $`T(\xi^j Y(b))=0`$ for $`3w+2\le j<h`$. The extended block does not affect the original product, since the powers used there have exponents at most $`3w-1`$. The first projection $`Z:K\to k`$ is given by

```math
 T_0(\theta^j Z(z))=T(\xi^j z)\quad (0\le j<d)
```

and satisfies $`Z(X(a)Y(b))=a\cdot b`$. Put $`Z_1(z)=T(\xi^d z)`$. The map $`(Z,Z_1):K\to k\times\mathbb F_p`$ is onto since $`1,\xi,\ldots,\xi^d`$ are linearly independent and the trace pairings are perfect.

Let $`F`$ be the monic degree-$`d`$ minimal polynomial of $`\theta`$ and set $`U=\xi^{2w}F(\xi)`$. Choose $`V\in K`$ with $`T(\xi^j V)=1`$ at $`j=3w+1`$ and zero at the other $`0\le j<h`$. We have

```math
\begin{aligned}
 (Z,Z_1)(X(a)V)&=(0,0),
 \\ (Z,Z_1)(U Y(b))&=(0,0),
 \\ (Z,Z_1)(UV)&=(0,1).
\end{aligned}
```

Indeed, for $`0\le j\le d`$ the polynomial giving $`\xi^j X(a)`$ has degree at most $`2w+2d-1=3w`$. The polynomial giving $`\xi^j U`$ is supported in degrees $`2w`$ to $`3w+1`$, reaching the last degree only for $`j=d`$, with coefficient one. This proves the first and third identities. For the second, the extended block evaluates every monomial of degree at most $`2d=w+1`$. Thus $`T(\xi^j UY(b))=T_0(\theta^j F(\theta)b_2)=0`$ for all $`0\le j\le d`$.

## Product of the families

Use the $`p^{3d}`$ affine points $`(a,b,c)`$ from the cubic norm family over $`k`$, after taking trace-dual coordinates in the two middle positions. Take also the [prime-field affine family](https://github.com/1337isnot1337/solved-conjectures/blob/555fcde9793f54d4903abe708f7f5a0ebd2a428a/results/tallini-partial-ovoids/ovoid-digits.md) of triples $`(u,v,r)`$ of size at least $`p^{3/2}/64`$. Use every choice of

```math
 x=X(a)+uU,\qquad y=Y(b)+vV,\qquad Z(z)=c,\qquad Z_1(z)=r .
```

If the first labels $`(a,b,c)`$ differ, $`Z`$ sends the pairing to their nonzero alternating pairing. If the first labels agree, $`Z_1`$ sends the pairing to $`r'-r+uv'-vu'`$, nonzero for distinct prime-field labels. The two terms involving only $`X(a),Y(b)`$ cancel in this case. If both labels agree, distinct last coordinates still have nonzero difference. Thus the count of distinct affine points is at least

```math
 p^{3d}\frac{p^{3/2}}{64}p^{h-d-1}=\frac{p^{h+2d+1/2}}{64}.
```

This suffices when $`h=6d+1`$. For $`h=1`$ the prime-field family itself suffices. In every case add the point at infinity. The construction is a lower bound and [the density problem](https://github.com/1337isnot1337/solved-conjectures/issues/3100) remains open here.
