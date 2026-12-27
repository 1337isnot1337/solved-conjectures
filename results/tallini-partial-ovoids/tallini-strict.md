# Strictness in Tallini's partial ovoid bound

C. P. Anil Kumar and S. K. Prajapati ask in Conjecture 10.4 of https://arxiv.org/pdf/1601.04133v3#page=27 whether equality in Tallini's bound is impossible for odd prime powers $`q\ge5`$. We prove this and give the consequence for their Conjecture 10.5.

**Theorem.** Let $`V`$ be a four-dimensional vector space over $`\mathbb F_q`$ with a nondegenerate alternating form $`B`$. If $`q`$ is odd and $`q\ge5`$, every set $`O`$ of pairwise nonorthogonal projective points satisfies

```math
 |O|\le q^2-q .
```

Such a set is a partial ovoid of the symplectic generalized quadrangle $`W(3,q)`$. A line below is an ordinary projective line unless specified otherwise. A trisecant meets the set under discussion in exactly three points.

The first step follows the counting method of Theorem 4.9 of https://arxiv.org/pdf/1601.04133v3#page=10 . Tallini's earlier bound is also given in dual language as Theorem 15 in https://www.math.bas.bg/serdica/2008/2008-689-714.pdf#page=18 . The extra step is to use both families of plane sections determined by a trisecant. Their projections must avoid each other in a set of just $`q-1`$ field elements.

## A plane count

Let $`K`$ consist of $`q+1`$ points of a projective plane of odd order $`q`$ over the field, with at most three on a line. Suppose $`z\notin K`$ and each line through $`z`$ meets $`K`$ exactly once. Then $`K`$ has at least $`\lceil q/3\rceil`$ trisecants.

Indeed, in a set of $`q+2`$ points at most two of the points can lie on no line containing three or more points of the set. This is the internal nucleus lemma of Bichara and Korchmáros. To see it directly, take three such points. They are noncollinear, so make them the coordinate points. The remaining $`q-1`$ points have all coordinates nonzero. For each ordered pair of coordinate indices the ratios on these remaining points run through $`\mathbb F_q^\times`$ exactly once, or two points would be collinear with the third coordinate point. But the product of all nonzero field elements is $`-1`$ by inversion. Multiplying the ratios of the first coordinate to the second and the second to the third gives a product of $`1`$ for the ratios of the first to the third, a contradiction.

Apply this to $`K\cup\{z\}`$. The point $`z`$ is one of the points on no such line. At least $`q`$ points of $`K`$ therefore lie on trisecants of $`K`$, proving the count.

## Equality would give a trisecant

Take a maximum set $`O`$ and suppose

```math
 n=|O|\ge q^2-q+1.
```

For a projective point $`z`$ outside $`O`$, write $`a_z=|O\cap z^\perp|`$. We have $`1\le a_z\le q+1`$. The lower bound follows by maximality. For the upper bound, each line of the plane $`z^\perp`$ through $`z`$ is totally isotropic and contains at most one member of $`O`$.

If a projective line $`L`$ contains $`k\ge2`$ members of $`O`$, its underlying two-dimensional space is nondegenerate. Its polar line $`L^\perp`$ is disjoint from $`O`$. Each member of $`O`$ off $`L`$ is perpendicular to exactly one point of $`L^\perp`$, since its restriction as a linear functional on the underlying space of $`L^\perp`$ is nonzero. Thus

```math
 n+qk=\sum_{z\in L^\perp} a_z\le(q+1)^2.
```

This gives $`k\le3`$. For $`k=3`$ equality holds, $`n=q^2-q+1`$ and $`a_z=q+1`$ throughout $`L^\perp`$.

There must be a trisecant. Otherwise $`a_z\le q`$ for every outside point by the plane count. Counting first single members of $`O`$ in the planes, then ordered pairs of different members, gives

```math
 \sum_{z\notin O} a_z=nq(q+1),\qquad
 \sum_{z\notin O}a_z(a_z-1)=n(n-1)(q+1).
```

Indeed each member's polar plane contains no other member, and any two such planes meet in a line disjoint from $`O`$. Consequently

```math
 0\le\sum_{z\notin O}a_z(q-a_z)
 = n(q+1)\big(q(q-1)-(n-1)\big)\le0 .
```

This forces $`n=q^2-q+1`$ and $`a_z=q`$ at every outside point. The first count would then give $`n(q+1)=q^3+1`$ outside points, whereas there are $`q^3+2q`$. This proves the assertion.

## The array from a trisecant

Fix a trisecant and split the vector space as $`V=U\oplus W`$, where $`U`$ underlies the trisecant and $`W=U^\perp`$. Both summands are nondegenerate. Put

```math
 T=O\cap\mathbb P(U),\qquad
 X=\mathbb P(U)\setminus T,\qquad
 Y=\mathbb P(W),\qquad
 r=|X|=q-2,\quad s=|Y|=q+1.
```

Choose a nonzero representative for each direction in $`X,Y`$ and use the letters $`x,y`$ for these representatives as well.

For $`y\in Y`$ the plane $`y^\perp=\mathbb P(U\oplus\langle y\rangle)`$ contains $`q+1`$ points of $`O`$. Each line through $`y`$ contains exactly one. Three of the lines already contain the points of $`T`$. Thus for each $`x\in X`$ the line through $`x,y`$ contains a unique point of $`O`$, distinct from $`x,y`$. These $`rs`$ points exhaust $`O\setminus T`$.

Call the $`s`$ points for fixed $`x`$ a row. They have representatives

```math
 x+v,\qquad v\in R_x\subset W,
```

where $`R_x`$ consists of one nonzero vector in each direction of $`W`$. The row is the whole plane section in $`x^\perp`$, with one point on each line there through $`x`$. It has at least $`t=\lceil q/3\rceil`$ trisecants by the plane count. These are affine trisecants of $`R_x`$, since its line at infinity $`\mathbb P(W)`$ is disjoint from $`O`$.

For fixed $`y`$ the column has the $`r`$ representatives

```math
 u+y,\qquad u\in C_y\subset U,
```

with one nonzero vector in each direction of $`X`$. In this affine plane the line at infinity $`\mathbb P(U)`$ contains $`T`$. The column together with $`T`$ has at least $`t`$ trisecants by the plane count at $`y`$. One is the line at infinity. Each other trisecant is either a triple of affine points in a direction of $`X`$, or a pair of affine points in a direction of $`T`$ together with the point at infinity in that direction. A triple in a direction of $`T`$ would give four points on a line.

## Counting equal projections

For each $`(x,y)\in X\times Y`$ make two lists, retaining repetitions and omitting zeros,

```math
 \big(B(v,y):v\in R_x\big),\qquad
 \big(-B(x,u):u\in C_y\big).
```

Their lengths are $`q`$ and $`q-3`$, since in each case exactly the entry in the specified direction was zero. They have disjoint supports. A common value would give $`B(x+v,u+y)=0`$ for two points of $`O`$. They are distinct because the omitted zeros remove the common array point.

Let $`P_{xy}`$ count unordered pairs of entries with the same value and $`J_{xy}`$ unordered triples with the same value, over both lists. The fibres are lines parallel to $`y`$ in the row and to $`x`$ in the column. Hence multiplicities are at most three. Since $`\binom m2\ge m-1+\binom m3`$ for $`0\le m\le3`$, the $`q-1`$ available nonzero values give

```math
 P_{xy}\ge 2q-3-(q-1)+J_{xy}=q-2+J_{xy}.
```

Over all $`y`$ each row contributes exactly $`\binom s2`$ pairs because every pair determines one direction. It contributes at least $`t`$ triples. The omitted zero fibre never contains two points.

Over all $`x`$ a column contributes $`\binom r2-b_y`$ pairs, where $`b_y`$ counts pairs in directions of $`T`$. It contributes at least $`t-1-b_y`$ triples, by the classification above. Summation therefore yields

```math
 r\binom s2+s\binom r2-\sum_y b_y
 \ \ge\ rs(q-2)+rt+s(t-1)-\sum_y b_y .
```

Cancel the missing pairs and substitute $`r=q-2`$, $`s=q+1`$. This requires

```math
 rt+s(t-1)\le rs/2 .
```

But for $`t=q/3`$ the left side minus the right is $`q(q-5)/6`$. It is positive for $`q\gt5`$, and at $`q=5`$ the ceiling increases the left side strictly. This proves the theorem.

## The non-commuting structure

In the notation of Conjecture 10.5 at https://arxiv.org/pdf/1601.04133v3#page=27 , $`M`$ consists of triples $`(x,y,z)`$ over the field with $`y\ne0`$. Two commute when $`xy'-x'y=z-z'`$. Their maximum pairwise non-commuting size is $`\omega(M)`$.

Use coordinates $`(1,x,y,z)`$ for which the alternating pairing on these representatives is $`z'-z+xy'-yx'`$. Adjoining the point $`(0,0,0,1)`$ to any pairwise non-commuting set gives a partial ovoid. This is the inequality of Theorem D(4) of the paper. Thus for odd $`q\ge5`$,

```math
 \omega(M)\le q(q-1)-1 .
```

For even $`q`$, the paper's Theorem D(3) gives equality with $`q(q-1)`$. Indeed for fixed $`y`$ the values $`z-xy`$ must be distinct, giving the upper bound. In characteristic two choose $`c`$ so $`t^2+t+c`$ has no root, possible since $`t\mapsto t^2+t`$ is two-to-one onto its image. Set $`z=x^2+xy+cy^2`$ for every allowed $`x,y`$. The pairing is the same anisotropic quadratic form on the difference of the two horizontal vectors. This proves equality.

A polynomial agreeing with $`\omega(M)`$ at all sufficiently large prime powers would equal $`q(q-1)`$ identically by the even orders, contradicting the odd orders. This proves both assertions of Conjecture 10.5. The exact maximum for general odd $`q`$ and the question about a quasi-polynomial remain open in this argument.
