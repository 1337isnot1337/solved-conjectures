# A gap of order at least $`q^{3/2}`$ for symplectic partial ovoids

**Theorem.** For every odd prime power $`q\ge10^6`$, a set of pairwise nonorthogonal points of $`W(3,q)`$ has size at most

```math
 q^2+1-\frac29 q^{3/2}.
```

This is a partial result on [Anil Kumar and Prajapati, Question 10.3](https://arxiv.org/pdf/1601.04133v3#page=27), tracked in [issue 3100](https://github.com/1337isnot1337/solved-conjectures/issues/3100). The estimate allows the limiting density to be one. It also gives the same upper bound for partial spreads of the dual parabolic quadric $`Q(4,q)`$.

The [earlier bound](https://github.com/1337isnot1337/solved-conjectures/blob/555fcde9793f54d4903abe708f7f5a0ebd2a428a/results/tallini-partial-ovoids/global-gap.md) uses the deficit moments, a projection argument and two matched pencils. Here an exact count of unordered pairs of polar lines replaces the projection argument. The [conic theorem for simple points](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/tallini-partial-ovoids/simple-points.md) allows collinear triples in a plane section.

## Pairs of polar lines

Let $`O`$ be the set of $`n=q^2+1-b`$ chosen points. Each lies on $`q+1`$ totally isotropic lines, none shared by two chosen points. There are $`(q^2+1)(q+1)`$ such lines by counting incidences with all $`(q^2+1)(q+1)`$ points of projective three-space, so $`b\ge0`$.

There are $`q^2`$ nonisotropic lines through each point. They come in disjoint pairs $`\{L,L^\perp\}`$ under polarity on the set of all nonisotropic lines. Indeed the alternating form restricts nondegenerately to such a line, and its perpendicular is another nonisotropic line, skew to it. At most one of the two lines meets $`O`$.

Write $`k_L=|L\cap O|`$. Give a line of multiplicity $`k\ge3`$ weight $`w(k)=\binom{k-1}{2}`$ and put $`w(0)=w(1)=w(2)=0`$. If $`E`$ counts the polar pairs missing $`O`$ on both lines, then

```math
 E+\sum_L w(k_L)=\binom b2 .
```

In fact, for a pair with $`k`$ chosen points in total, $`1-k+\binom k2`$ is one if $`k=0`$ and the weight otherwise. The number of pairs is $`q^2(q^2+1)/2`$, by point-line incidence counting. The sum of $`k`$ over pairs is $`nq^2`$, while the sum of $`\binom k2`$ is $`\binom n2`$, since any two chosen points span exactly one nonisotropic line. Substitution proves the identity.

## Polar sections

Suppose $`b\lt 2q^{3/2}/9`$. For each point $`z`$ outside $`O`$ put

```math
 S_z=(O\cap z^\perp)\cup\{z\},\qquad
 m_z=|S_z|-1,\qquad
 D_z=q+1-m_z,\qquad
 h_z=\sum_{L\subset z^\perp}w(k_L).
```

All lines of this plane through $`z`$ are totally isotropic, so $`D_z\ge0`$ and $`z`$ is simple in $`S_z`$. At most $`3h_z`$ points are nonsimple since $`k\le3w(k)`$ for $`k\ge3`$. A line of positive weight is contained in the polar planes of precisely the $`q+1`$ points of its polar line, all outside $`O`$. Thus

```math
 \sum_z h_z\le(q+1)\binom b2 .
```

As in the earlier bound, $`\sum_z m_z=nq(q+1)`$ and $`\sum_z m_z(m_z-1)=n(n-1)(q+1)`$. For the first identity count the other points in the polar plane of each chosen point. For the second use the polar line of the span of each ordered pair of distinct chosen points. Expanding over the $`q(q^2+1)+b`$ outside points gives

```math
 \sum_z D_z=(q+1)^2 b,\qquad
 \sum_z D_z^2=(q+1)b(2q+b).
```

Call $`z`$ good if $`3h_z+8D_z^2+D_z\le12q/25`$. The sum of the left sides over all outside points is at most

```math
 (q+1)\left(\frac{19}2 b^2+(17q+1)b\right)
 \le q^4(1+1/q)\left(\frac{38}{81}+\frac{2(17+1/q)}{9\sqrt q}\right)
 \lt\frac{237}{500}q^4.
```

Since there are at least $`q^3`$ outside points, more than $`q^3/100`$ are good. For each of them $`D_z\le\sqrt q/4`$ and the number of simple points in $`S_z`$ is at least

```math
 q+2-D_z-3h_z\ge 13q/25+8D_z^2 .
```

The plane theorem puts $`S_z`$ on a nonsingular conic $`C_z`$ of its polar plane. At most $`\sqrt q/4`$ of the conic points are omitted.

## Two pencils

For each good $`z`$ and each $`p\in S_z\setminus\{z\}`$ record the totally isotropic line $`zp`$. The number of records is greater than $`(q^3/100)(q+1-\sqrt q/4)`$, greater than $`n(q+1)`$, the number of such lines meeting $`O`$. Two records use the same line $`\ell`$. They have distinct centres $`z,w`$ and the same point $`p\in O`$. This line cuts the two conics in $`\{z,p\}`$ and $`\{w,p\}`$, respectively.

As in the earlier proof, the alternating form gives a perfect pairing between $`z^\perp/\langle w\rangle`$ and $`w^\perp/\langle z\rangle`$. Perpendicularity matches the pencil at $`w`$ in $`z^\perp`$ projectively to the pencil at $`z`$ in $`w^\perp`$, fixing $`\ell`$. Points on matched lines are perpendicular across the two lines. Use a common pencil coordinate with $`\ell`$ at infinity. Each centre of projection is outside the conic being projected. In coordinates with that centre at $`(1,0,0)`$, a conic has equation

```math
 aT^2+L(X,Y)T+Q(X,Y)=0,\qquad a\ne0 .
```

The binary quadratic $`L^2-4aQ`$ is nonsingular and takes a nonzero square value at infinity. Thus the two tests for a secant are that monic squarefree quadratics $`f,g`$ in the finite pencil coordinate take nonzero square values.

For clarity we make the common-secant estimate explicit. With $`\chi`$ the quadratic character extended by zero, each sum of $`\chi(f)`$ or $`\chi(g)`$ is $`-1`$. Indeed completing the square gives the equation $`y^2=x^2-c`$ with $`c\ne0`$, which has $`q-1`$ solutions by factoring. If $`f\ne g`$ then $`fg`$ has a root of odd multiplicity, including when the two quadratics share one root. The plane curve $`y^2=f(x)g(x)`$ is therefore absolutely irreducible. Its projective closure has degree four and just one point at infinity. The [Aubry–Perret bound, equation (1.2)](https://aiezzi.it/documents/art4.pdf#page=1) gives $`\sum_x\chi(f(x)g(x))\ge-6\sqrt q`$. If $`f=g`$, the sum is nonnegative.

Expand $`(1+\chi(f))(1+\chi(g))/4`$, sum and discard at most four roots. At least

```math
 \frac{q-2-6\sqrt q}{4}-4 > \sqrt q/2
```

finite parameters pass both tests. Each omitted conic point spoils at most one parameter. Hence some matched pair contains points of the two sections on the respective lines. Neither point is a section centre, since the parameter is finite. The lines meet the common line of the two planes at different points, so these are distinct members of $`O`$. They are perpendicular, a contradiction.
