# The range of the transfer between symplectic spaces

The [cubic construction](https://github.com/1337isnot1337/solved-conjectures/blob/d9bfa94a892b6a25e1305f8974ef303328e5a551/research/tallini-partial-ovoids/cubic-lift.md) uses additive maps that preserve every pairing of the two middle coordinate blocks after projection. We determine exactly when such maps exist. This explains why a larger lower bound for partial ovoids may require preserving fewer pairings.

Let $`k=\mathbb F_{p^d}`$ and $`K=\mathbb F_{p^h}`$, put $`g=\gcd(d,h)`$ and fix a positive integer $`m`$. There exist additive maps

```math
 X,Y:k^m\to K,\qquad Z:K\to k,\qquad
 Z\big(X(a)Y(b)\big)=\sum_{i=1}^m a_i b_i
 \quad(a,b\in k^m)
```

if and only if

```math
 h\ge m(2d-g).
```

For sufficiency, use “Without a subfield” in the cubic construction with $`\mathbb F_{p^g}`$ as the common ground field. The two extension degrees over this field are $`d/g`$ and $`h/g`$. The same power bases and trace pairings require $`h/g\ge m(2d/g-1)`$. The maps obtained this way are linear over the common field, hence additive.

For necessity assume only additivity, that is, linearity over $`\mathbb F_p`$. The identity implies that $`X,Y`$ are injective and $`Z`$ is onto. Extend scalars from $`\mathbb F_p`$ to an algebraic closure $`E`$. The algebras of $`k`$ and $`K`$ now become $`E^d`$ and $`E^h`$ with coordinatewise products. The splitting maps on original field elements are

```math
 u\longmapsto (u,u^p,\ldots,u^{p^{n-1}}),\qquad n=d\ \text{or}\ h.
```

Indeed these are the evaluations at the distinct conjugates of a generator, and the matrix on a power basis is Vandermonde. The product identity continues to hold by bilinearity.

Write $`Z`$ in these coordinates as a $`d\times h`$ matrix $`(z_{ji})`$, numbering from zero. Raising the equality $`Z(u)^{p^j}=\sum_i z_{ji}u^{p^i}`$ for $`u\in K`$ to the $`p`$th power and using uniqueness on the power basis gives

```math
 z_{j+1,i+1}=z_{ji}^p
```

with indices modulo $`d,h`$. Take one nonzero entry. Its simultaneous shifts meet every column in some row from $`0`$ to $`g-1`$. In fact, once the column is fixed the allowed shifts differ by multiples of $`h`$ and the resulting rows run through a whole residue class modulo $`g`$.

Consequently some linear combination of the first $`g`$ rows over $`E`$ has all $`h`$ entries nonzero. Each column merely excludes a proper hyperplane of coefficients, and $`E`$ is infinite. Denote the corresponding linear functional on $`E^d`$ by $`L`$. The bilinear form $`(x,y)\mapsto L(Z(xy))`$ on $`E^h`$ has a diagonal matrix with no zero diagonal entry. Restricting both inputs to the respective images of $`X,Y`$ costs at most $`2(h-md)`$ in rank, by deleting that many rows and columns in adapted bases. But the restricted form is $`L(a\cdot b)`$, of rank at most $`mg`$ since only the first $`g`$ coordinates of $`E^d`$ contribute. Thus $`2md-h\le mg`$, as required.

In particular, when $`h`$ and $`d`$ are coprime the threshold $`6d-3`$ in the cubic construction is sharp for these three maps. This argument gives no upper bound on the size of a partial ovoid. The [extra coordinate](https://github.com/1337isnot1337/solved-conjectures/blob/10664a85de25a8ad95be84ff51c11ccebe6c8a63/research/tallini-partial-ovoids/extra-coordinate.md) uses a further test only for pairs that agree on their first labels.
