# Large partial ovoids from a cubic norm

Let $`\mu(q)`$ denote the maximum size of a partial ovoid of $`W(3,q)`$. In the affine chart with representatives $`(1,x,y,z)`$ we need

```math
 D(P,P')=z'-z+xy'-yx'\ne0
```

for every distinct pair. The point $`(0,0,0,1)`$ may be added to any such family.

**Theorem.** For prime powers $`s`$ and primes $`p`$ the following bounds hold.

```math
\begin{aligned}
 \mu(s^3)&\ge s^5+1,
 \\ \mu(s^2)&\ge s^3+s^2+1,
 \\ \mu(p^h)&\ge p^{h+2d}+1
       &&(d\ge1,\ h\ge 6d-3).
\end{aligned}
```

In particular $`\mu(q)\ge q^{9/7}/64`$ for every prime power $`q`$. The cube bound gives exponent $`5/3`$. These are partial results on [Question 10.3](https://arxiv.org/pdf/1601.04133v3#page=27). They leave open whether $`\mu(q)/q^2`$ is bounded away from zero in odd order.

## Cube orders

Write $`K=\mathbb F_{s^3}`$, $`k=\mathbb F_s`$, and use the relative trace and norm $`T,N:K\to k`$. Take

```math
 (x,y,z)=(a,-a^{s+s^2},z),\qquad
 a\in K,\qquad T(z)=N(a).
```

The trace is onto, including in characteristic three. Indeed the nonzero linearized polynomial $`X+X^s+X^{s^2}`$ has degree below $`|K|`$, and the image is a nonzero $`k`$-subspace of $`k`$. Thus each $`a`$ gives $`s^2`$ points.

For parameters $`a,b`$, expand the three factors of $`N(b-a)`$ to get

```math
 T(D(P_a,P_b))
   =N(b)-N(a)-T(ab^{s+s^2})+T(ba^{s+s^2})
   =N(b-a).
```

This is nonzero when $`a\ne b`$. At a fixed $`a`$, distinct points pair to the nonzero difference of their last coordinates.

The underlying norm identity is the twisted tensor construction in dimension eight. In that construction the eight coordinates are the products obtained by choosing one coordinate in each of $`(1,a),(1,a^s),(1,a^{s^2})`$. The product of the three alternating pairings is $`N(b-a)`$. The eight-dimensional partial ovoid of size $`s^3+1`$ is classical. See [Ceria, De Beule, Pavese and Smaldore, Table 1, with references 2 and 3](https://arxiv.org/pdf/2203.04553#page=2). Our use of the identity fills each trace fibre in symplectic three-space over the larger field.

## Transferring an alternating pairing

We give the general step to cover squares and fields that need not contain $`k`$. Let $`k,K`$ be finite fields of the same characteristic with $`|K|=Q`$ and $`|k|=s`$. Suppose we have additive maps

```math
 X,Y:k^m\longrightarrow K,\qquad Z:K\longrightarrow k
```

such that $`Z`$ is onto and $`Z(X(a)Y(b))=a\cdot b`$. In $`W(2m+1,s)`$ write the affine pairing as

```math
 c'-c+a\cdot b'-b\cdot a'.
```

Any partial ovoid of size $`M\ge1`$ there gives a partial ovoid of size

```math
 1+(M-1)Q/s
```

in $`W(3,Q)`$. Move one chosen point to $`(0,0,0,1)`$ by extending a representative to a symplectic basis. The other points all have nonzero first coordinate and can be normalized to $`(1,a,b,c)`$. Replace each by the $`Q/s`$ triples $`(X(a),Y(b),z)`$ with $`Z(z)=c`$. Applying $`Z`$ to the pairing across two different original points gives their nonzero pairing. Inside each fibre the last-coordinate differences suffice. Adding the point at infinity gives the formula.

If $`K/k`$ is a degree-$`m`$ field extension, take $`Z`$ to be the trace and use two trace-dual bases for $`X,Y`$. The trace pairing is perfect, since the trace polynomial is nonzero of degree less than $`Q`$ and multiplication by a nonzero element is bijective. For $`m=2`$ take $`M=s^2+s+1`$ from [Ceria et al., Theorem 3.7](https://arxiv.org/pdf/2203.04553#page=8). This proves the square bound. For $`m=3`$ the cube calculation above gives the required smaller-field family directly. Indeed, on $`k\oplus \mathbb F_{s^3}\oplus \mathbb F_{s^3}\oplus k`$, pair the middle coordinates by the trace form and take $`(1,a,-a^{s+s^2},N(a))`$ and the point at infinity.

## Without a subfield

Take $`k=\mathbb F_{p^d}`$ and $`K=\mathbb F_{p^h}`$. For any positive integer $`m`$ we can build the three additive maps as soon as

```math
 h\ge m(2d-1).
```

Choose generators $`\theta`$ of $`k`$ and $`\xi`$ of $`K`$ over $`\mathbb F_p`$. Represent an element $`a`$ of $`k`$ by the unique polynomial $`A`$ of degree below $`d`$ with $`A(\theta)=a`$. Put $`w=2d-1`$. With indices starting at zero, set

```math
 X(a)=\sum_{i=0}^{m-1}\xi^{iw} A_i(\xi)
```

for $`a=(a_0,\ldots,a_{m-1})`$. Define $`Z`$ by the first $`d`$ power-basis coordinates of the trace pairing, in the following sense. For $`z\in K`$ prescribe $`Z(z)\in k`$ by

```math
 \mathop{\mathrm{Tr}}_{k/\mathbb F_p}(\lambda Z(z))
   =\mathop{\mathrm{Tr}}_{K/\mathbb F_p}(\Lambda(\xi)z)
       \qquad (\lambda\in k),
```

where $`\Lambda(\theta)=\lambda`$ with $`\deg\Lambda\lt d`$. Both trace pairings are perfect and $`\lambda\mapsto\Lambda(\xi)`$ is injective. Thus this defines an onto linear map over $`\mathbb F_p`$.

For $`b\in k^m`$ prescribe $`Y(b)`$ by its trace pairing in $`K`$ with the basis $`1,\xi,\ldots,\xi^{h-1}`$. For $`0\le i\lt m,\ 0\le j\lt w`$ prescribe

```math
 \mathop{\mathrm{Tr}}_{K/\mathbb F_p}(\xi^{iw+j}Y(b))
     =\mathop{\mathrm{Tr}}_{k/\mathbb F_p}(\theta^j b_i)
```

and prescribe zero on the remaining basis elements. These prescriptions use disjoint intervals of exponents, all below $`h`$, so $`Y`$ is well-defined and linear over the prime field. The polynomial $`\Lambda A_i`$ has degree at most $`2d-2=w-1`$. Consequently

```math
\begin{aligned}
 \mathop{\mathrm{Tr}}_{k/\mathbb F_p}(\lambda Z(X(a)Y(b)))
   &=\mathop{\mathrm{Tr}}_{K/\mathbb F_p}(\Lambda(\xi)X(a)Y(b))
   \\ &=\sum_i\mathop{\mathrm{Tr}}_{k/\mathbb F_p}(\Lambda(\theta)A_i(\theta)b_i)
   \\ &=\mathop{\mathrm{Tr}}_{k/\mathbb F_p}(\lambda(a\cdot b)).
\end{aligned}
```

Varying $`\lambda`$ proves the required product identity. Take $`m=3`$ and $`M=p^{3d}+1`$ from the cubic norm family. The transferred size is $`1+p^{h+2d}`$.

## Uniform consequence

For $`h\ge3`$ odd take $`d=\lfloor(h+3)/6\rfloor`$. Then $`6d-3\le h\le 6d+1\le 7d`$, so $`p^{h+2d}\ge(p^h)^{9/7}`$. For even $`h`$ use the square bound. For $`h=1`$ the [dyadic construction](https://github.com/1337isnot1337/solved-conjectures/blob/555fcde9793f54d4903abe708f7f5a0ebd2a428a/results/tallini-partial-ovoids/ovoid-digits.md) gives $`p^{3/2}/64`$. This proves the stated uniform estimate.
