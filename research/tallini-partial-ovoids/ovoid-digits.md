# A dyadic construction of partial ovoids in symplectic three-space

An alternating test on triples of labels led to a question about finite geometry. The result here is a bound on the number of labels. It does not give an area bound for the Heilbronn triangle problem.

Let $`W(3,q)`$ be the symplectic generalized quadrangle on the points of projective three-space over $`\mathbb F_q`$. Its lines are the totally isotropic projective lines for a nondegenerate alternating form. A partial ovoid is a set containing at most one point of each of these lines. Equivalently, no two distinct points of the set are orthogonal.

**Theorem.** For every prime $`p`$, there is a partial ovoid in the affine chart of $`W(3,p)`$ of size at least

```math
 s(p)=\max\{2p,p^{3/2}/64\}.
```

For $`q=p^h`$, there is one of size at least

```math
 \big(p\,s(p)\big)^{\lfloor h/2\rfloor}s(p)^{h\bmod 2}
 \ \ge\ q^{1+1/28}.
```

These are lower bounds only. Table 1 in Ceria, De Beule, Pavese and Smaldore, https://arxiv.org/pdf/2203.04553#page=2 , gives a lower bound of $`2q+1`$ for the largest partial ovoid for odd nonsquares and in characteristic three. Their construction for odd squares of characteristic greater than three already gives order $`q^{3/2}`$. Ovoids exist in even characteristic.

## The integer construction

Use representatives $`(1,x,y,z)`$ in the affine chart and let

```math
 D(P,P')=z'-z+xy'-yx'.
```

This is the pairing for a nondegenerate alternating form. For each $`M=2^k`$ we construct $`M^3`$ integer triples with $`0\le x,y\lt M`$, $`|z|\le 4M^2/3`$ and every distinct pair having nonzero $`D`$.

Start with $`(0,0,0)`$ at $`M=1`$. For a triple $`(u,v,w)`$ at $`M/2`$ choose three independent bits $`a,b,c`$. Set $`e=0`$ if $`a=b=0`$ and $`e=1`$ otherwise. Put

```math
 x=a+2u,\qquad y=b+2v,\qquad
 z=e+2c+2(bu-av)+4w.
```

If two choices have different $`(a,b)`$, their pairing is odd. Indeed the four triples $`(a,b,e)`$ over $`\mathbb F_2`$ are pairwise nonorthogonal. The origin pairs to 1 with each other triple, and two distinct nonzero horizontal vectors have determinant 1.

If $`(a,b)`$ agrees, direct expansion gives

```math
 D(P,P')=2(c'-c)+4D((u,v,w),(u',v',w')).
```

The correction $`2(bu-av)`$ cancels both cross terms. Unequal third bits give a nonzero value modulo four. With equal bits the induction hypothesis applies to distinct children. Thus every pair of distinct choices gives nonzero pairing, which also proves injectivity.

The horizontal coordinate bounds follow immediately. For the largest absolute third coordinate $`B_k`$ we have $`B_0=0`$ and

```math
 B_k\le 4B_{k-1}+2^k+1,
 \qquad \frac{B_k}{4^k}\le\sum_{j=1}^k(2^{-j}+4^{-j})\le\frac43.
```

In particular $`|D(P,P')|\lt 4M^2`$, as the two products in the horizontal determinant lie in $`[0,M^2)`$. For $`p\ge5`$ take the largest dyadic $`M\le\sqrt p/2`$, so $`M\gt\sqrt p/4`$. Reduction modulo $`p`$ preserves all nonzero pairings and gives the second bound in $`s(p)`$.

For the other bound take the two families $`(0,t,-t)`$ and $`(1,t,1)`$ for all $`t\in\mathbb F_p`$. Within each family the pairings of distinct triples are nonzero differences up to sign. From the first family to the second the pairing is 1. This also handles the two smaller primes.

The exponent in the integer box above is best possible for those coordinate ranges. For fixed $`x`$ the values $`z+xy`$ must be distinct and there are only $`O(M^2)`$ possibilities. This observation imposes no such bound on arbitrary partial ovoids over a field.

## Passing to every extension degree

Fix an affine partial ovoid $`S`$ over $`\mathbb F_p`$ of size at least $`s(p)`$. In $`\mathbb F_p[T]`$ we construct triples at level $`h`$ with

```math
 \deg x,\deg y\le\lfloor(h-1)/2\rfloor,\qquad
 \deg z\le h-1,
```

where the zero polynomial has degree $`-\infty`$. Use the single zero triple at level zero and $`S`$ at level one. For $`h\ge2`$, choose $`(a,b,e)\in S`$, $`c\in\mathbb F_p`$ and a triple $`(u,v,w)`$ of level $`h-2`$. Set

```math
 x=a+Tu,\qquad y=b+Tv,\qquad
 z=e+Tc+T(bu-av)+T^2 w.
```

These degrees satisfy the bounds, including at level two. The constant coefficient of the pairing detects distinct initial triples in $`S`$. For identical initial triples,

```math
 D(P,P')=T(c'-c)+T^2D((u,v,w),(u',v',w')).
```

Thus the pairing of two distinct choices is a nonzero polynomial, by the coefficient of $`T`$ or by induction. It has degree at most $`h-1`$, so evaluation at any element of degree $`h`$ over $`\mathbb F_p`$ preserves nonvanishing. The cardinality is exactly $`(p|S|)^{\lfloor h/2\rfloor}|S|^{h\bmod 2}`$.

Finally $`s(p)\ge(2p)^{6/7}(p^{3/2}/64)^{1/7}=p^{1+1/14}`$. Each two-degree step contributes at least $`p^{2+1/14}`$ and an extra degree contributes at least $`p^{1+1/14}`$, proving the stated uniform bound.

## An alternating test

On three labels in the partial ovoid, the function

```math
 \Omega(P_1,P_2,P_3)=D(P_1,P_2)D(P_2,P_3)D(P_3,P_1)
```

is alternating and vanishes precisely when two labels coincide. It uses at most the ten quadratic monomials of the four homogeneous coordinates per argument, since each occurs in exactly two bilinear pairings. In particular its zero probability on three independent uniform labels in the prime construction is at most $`3/s(p)`$. The two-coordinate test of https://rstation.ai/problems/general/papers/19/v1 uses a different function and achieves a smaller zero probability of order $`p^{-2}`$. A better determinant encoding or a stronger set of labels is still needed to improve the triangle bound by this route.
