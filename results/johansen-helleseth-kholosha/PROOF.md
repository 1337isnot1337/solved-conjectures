# The Gold sum and a change of Frobenius generator

## Result

Let $`E=\mathbb F_q`$ have characteristic two, $`L=\mathbb F_{q^m}`$, and write $`\tau=\mathop{\mathrm{Tr}}_{L/E}`$. For every generator $`\sigma`$ of $`\mathop{\mathrm{Gal}}(L/E)`$, form the multiset

```math
\left[\big(\tau(x\sigma(x)),\tau(1/x)\big):x\in L^\times\right].
```

**Theorem.** This multiset is independent of the generator. In fact one can keep the norm of $`x`$ as a third coordinate.

**Johansen–Helleseth–Kholosha conjecture.** For positive integers $`n,k`$ let $`d=\gcd(n,k)`$. Then

```math
G_n(k)=\sum_{x\in\mathbb F_{2^n}^{\times}}
 (-1)^{\mathop{\mathrm{Tr}}_{\mathbb F_{2^n}/\mathbb F_2}(x^{2^k+1}+1/x)}
 =G_n(d).
```

Indeed, take $`q=2^d`$, $`m=n/d`$. Raising to $`2^k`$ and raising to $`q`$ both generate the relative Galois group. Add the two coordinates and take the absolute trace from $`E`$. This proves [Liu, Harrison and Luo, Conjecture 2](https://arxiv.org/pdf/1309.5674v3#page=3). See the [source and scope notes](AUDIT.md) for the original attribution and the distinction from the second sum.

Here is the mechanism. The two traces appear at opposite ends of a single polynomial attached to a cycle. A generator of the Galois group specifies how Frobenius rotates that cycle. On a curve determined by the polynomial, rotation becomes tensoring by a line bundle. We change the rotation by solving an equation in the connected Picard group. Two details are essential. A generating rotation forces the spaces of sections to have the right dimensions, and tensoring by a **square** preserves the zero diagonal of the recurrence even in characteristic two.

## 1. The polynomial of a cycle

The theorem is immediate for $`m=1,2`$. Assume $`m\ge3`$. Let $`K`$ be an algebraic closure of $`E`$ and let $`F`$ raise coefficients to the $`q`$-th power. For $`b_i\in K^\times`$ indexed periodically modulo $`m`$, put

```math
A_i(t)=\begin{pmatrix}t&b_{i-1}\\1&0\end{pmatrix},
\quad H=A_{m-1}\cdots A_0,
\quad P=\mathop{\mathrm{tr}} H,\qquad B=\det H=\prod_i b_i.
```

The polynomial $`P`$ is monic of degree $`m`$. Its coefficient of $`t^{m-2j}`$ is the sum over matchings of $`j`$ edges of the labelled cycle, with the edge $`(i,i+1)`$ weighted by $`b_i`$. All other coefficients vanish. To see this, expand the trace as closed paths through the two matrix indices. Remaining in the first index costs $`t`$. A step out of it at time $`i`$ must return at time $`i+1`$ and the two steps cost $`b_i`$. This also counts both perfect matchings for even $`m`$.

We will prove the following statement without a smoothness assumption on the affine spectral curve.

**Rotation lemma.** Fix such a parity polynomial $`P\in E[t]`$ and $`B\in E^\times`$. For each unit $`r`$ modulo $`m`$, the number of labelled sequences with these invariants and

```math
b_i^q=b_{i+r}\qquad(i\in\mathbb Z)
```

is the same. Periods properly dividing $`m`$ are allowed.

### Deduction of the theorem

Write $`\sigma=F^s`$ on $`L`$, with $`s`$ a unit modulo $`m`$, and let $`r=s^{-1}`$ modulo $`m`$. Set $`x_i=\sigma^i(x)`$ and $`b_i=x_i x_{i+1}`$. These sequences satisfy the rotation condition. Conversely it forces $`b_i=\sigma^i(b_0)`$ with $`b_0\in L^\times`$. Its invariants lie in $`E`$ since they are cyclically invariant. The norm $`N=\prod_i x_i`$ is the unique square root of $`B`$. The coefficient of $`t^{m-2}`$ is $`\tau(x\sigma(x))`$.

For odd $`m`$, every such $`b`$ has a unique lift $`x`$. Indeed the kernel of $`x\mapsto x\sigma(x)`$ is fixed by $`\sigma^2`$, hence is in $`E`$ and has square one. Each matching leaving a single vertex uncovered is determined by that vertex. Consequently

```math
[t]P=N\sum_i x_i^{-1}=N\tau(1/x).
```

For even $`m`$, the kernel consists of the $`q+1`$ norm-one elements of $`\mathbb F_{q^2}^\times`$. The image is exactly the condition

```math
\prod_{i\ \mathrm{even}} b_i=\prod_{i\ \mathrm{odd}} b_i,
\qquad\text{equivalently}\qquad P(0)=0.
```

Indeed this condition is necessary, and it says that the norm of $`b_0`$ down to $`\mathbb F_{q^2}`$ lies in $`E^\times`$. By surjectivity of that norm it has index $`q+1`$. For any lift put $`U=\sum_{i\ \mathrm{even}}1/x_i`$, so the odd sum is $`U^q`$. A matching leaving two vertices uncovered exists exactly for opposite parities, and is then unique. Thus

```math
[t^2]P=N U U^q.
```

Over all lifts, $`U`$ is multiplied by all the norm-one scalars. If its norm is zero it stays zero. Otherwise it runs once through the whole norm fibre. Either way the multiset of $`U+U^q=\tau(1/x)`$ is determined by $`P,B`$ alone. Applying the rotation lemma separately to each $`P,B`$ proves the theorem.

## 2. The curve and its two ends

Fix $`P,B`$ as in the lemma and work over $`K`$. Let $`C`$ be the curve with affine ring

```math
R=K[t,z]/(z^2+P(t)z+B).
```

This is a domain. A root over $`K(t)`$ would be integral over $`K[t]`$ and therefore a polynomial. The two roots have nonzero constant product, forcing both to be constant, which contradicts their sum $`P`$. The function $`z`$ is a unit on this affine chart.

Use the other chart $`u=1/t`$, $`w=u^m z`$ with equation

```math
w^2+u^mP(1/u)w+B u^{2m}=0 .
```

These monic quadratic charts give a finite map to the projective line, so $`C`$ is projective. The curve is geometrically integral and defined over $`E`$. Both points over infinity are smooth, with parameter $`u`$, since the derivative in $`w`$ there is one. Call them $`A`$ for $`w=1`$ and $`D`$ for $`w=0`$. Write $`T=A-D`$. At $`A`$, $`z`$ has leading term $`t^m`$. At $`D`$, $`z`$ has leading term $`B t^{-m}`$, by the product of the two roots. Hence

```math
\mathop{\mathrm{div}}(z)=-mT .
```

We retain the affine curve as it stands, including any singular points. On its function field use the $`K`$-derivation

```math
\partial t=t,\qquad \partial z=mz.
```

It respects the equation because $`tP'=mP`$ and the characteristic is two. It preserves $`R`$. At both ends it induces $`u\,d/du`$ on Laurent series, since $`\partial u=u`$, $`\partial w=0`$ and the chart equation is separable there.

### Fractional ideals and twists

Use rank-one torsion-free coherent sheaves $`\mathcal L`$ on $`C`$ with Euler characteristic one. Regard each as a fractional ideal in the function field, with stalk the ordinary local ring at each end. Such a presentation is obtained by choosing a rational basis and adjusting the two orders by weak approximation at the two smooth points. Conversely a fractional $`R`$-ideal $`I`$ together with these stalks determines the sheaf. Indeed it already agrees with the ordinary structure sheaf away from finitely many affine points and one glues there. Isomorphisms of fractional ideals are multiplication by a rational function, as seen at the generic point.

Say the class is **graded** if some such presentation has $`\partial I\subset I`$. This is an existence condition. A different rational basis need not preserve the derivation. For the classes used below we will exhibit the required basis after twisting by $`iT`$.

Consider classes satisfying

```math
F\mathcal L\simeq\mathcal L(rT).
\tag{1}
```

Here $`F`$ is coefficient conjugation, applying $`a\mapsto a^q`$ to the scalars and fixing $`t,z`$. In particular this is the action of Frobenius on geometric points of the Picard scheme when applied to line bundles.

## 3. Why the generating shift forces the section dimensions

For integers $`i,j`$ write

```math
V_{i,j}=H^0(C,\mathcal L(iT-jA))
=\{f\in I:v_A(f)\ge -i+j,\ v_D(f)\ge i\}.
```

For a class satisfying (1), its dimension is unchanged under $`i\mapsto i+r`$ by conjugation, and under $`i\mapsto i+m`$ by multiplication by $`z`$. Thus it depends only on $`j`$, say $`d_j`$. We claim

```math
d_j=\max(1-j,0).
\tag{2}
```

Requiring one extra order at a smooth point drops dimension by at most one. If $`d_j=d_{j+1}\gt0`$, then for every $`i`$

```math
V_{i,j}=V_{i,j+1}\subseteq V_{i-1,j}.
```

The inclusion is equality by dimension. This gives a nonzero rational function of arbitrarily high order at $`D`$, which is impossible. So the dimension drops by one whenever it is positive. For sufficiently negative $`j`$ we have $`d_j=1-j`$ by taking $`i=0`$, using the Euler characteristic and Serre vanishing for the ample point $`A`$ on this integral projective curve. Each point twist changes the Euler characteristic by one via the quotient at the smooth point. This proves (2).

## 4. Recovering the recurrence in both directions

**From a graded class to a sequence.** Choose a graded presentation. By (2) there is a unique $`f_i\in V_{i,0}`$ with leading term $`t^i`$ at $`A`$, since $`V_{i,1}=0`$. Its order at $`D`$ is exactly $`i`$ since $`V_{i+1,1}=0`$. It follows that $`f_{i+m}=z f_i`$. The derivation preserves $`V_{i,0}`$ and acts on the leading coefficient by multiplication by $`i`$, so $`\partial f_i=i f_i`$.

The three functions $`f_{i-1},f_i,f_{i+1}`$ have distinct orders at $`A`$ and form a basis of the three-dimensional space $`V_{i-1,-2}`$. This space contains $`t f_i`$. Comparing leading terms at $`A`$ and orders at $`D`$ forces the first equality below, with $`b_{i-1}\ne0`$.

```math
t f_i=f_{i+1}+c_i f_i+b_{i-1}f_{i-1},
\qquad
c_i=0.
```

Indeed applying $`\partial`$ to the equality gives the second conclusion, since the middle eigenvalue differs from the other two by one. The coefficients are periodic by $`f_{i+m}=z f_i`$. The resulting period matrix has eigenvalue $`z`$ on the column $`(f_0,f_{-1})^{\mathsf t}`$. Its characteristic polynomial must be the quadratic minimal polynomial of $`z`$, giving exactly $`P,B`$.

This construction is independent of presentation. An isomorphism between presentations multiplies every $`f_i`$ by the same rational function of order zero at both ends, followed by the same scalar normalization at $`A`$. Replacing $`\mathcal L`$ by $`\mathcal L(rT)`$ amounts to using the functions $`f_{i+r}/f_r`$, which are normalized at the ends and still homogeneous. Hence (1) gives $`b_i^q=b_{i+r}`$.

**From a sequence to a class.** Conversely take a sequence with the prescribed invariants and rotation. Choose $`f_0=1`$ and

```math
f_{-1}=\frac{H_{21}}{z+H_{22}}
       =\frac{z+H_{11}}{H_{12}}.
```

This is the eigenvector equation. The entries $`H_{11},H_{21},H_{12},H_{22}`$ have degrees $`m,m-1,m-1,m-2`$ with leading coefficients $`1,1,b_{-1},b_{-1}`$ respectively, by multiplying the matrices. Every entry contains only powers of its degree parity. The two expressions show that $`f_{-1}`$ has leading term $`t^{-1}`$ at $`A`$ and $`b_{-1}^{-1}t`$ at $`D`$, and $`\partial f_{-1}=-f_{-1}`$.

Extend in both directions by $`f_{i+1}=t f_i+b_{i-1}f_{i-1}`$. The eigenvector equation and periodicity give $`f_{i+m}=z f_i`$. Iterating forward at $`A`$ gives leading term $`t^i`$, and iterating backward at $`D`$ gives order $`i`$. The period relation extends both assertions to every integer $`i`$. The recurrence gives $`\partial f_i=i f_i`$.

Set $`I=K[t]f_0+K[t]f_{-1}`$. This is the $`K`$-span of all $`f_i`$ by the recurrence, and hence a fractional $`R`$-ideal by the period relation. It is stable under $`\partial`$. Use the ordinary stalks at the ends. In any nonzero finite linear combination the largest index determines the order at $`A`$ and the smallest the order at $`D`$. Thus $`V_{i,j}`$ has basis $`f_i,\ldots,f_{i-j}`$ for $`j\le0`$ and is zero for $`j\gt0`$. As in Section 3 this gives Euler characteristic one. The shifted sequence uses $`f_{i+r}/f_r`$ and ideal $`I/f_r`$, giving the class $`\mathcal L(rT)`$ by multiplication by $`f_r`$. Coefficient conjugation therefore gives (1).

The constructions are inverse. In the first direction every element of $`I`$ belongs to some $`V_{i,j}`$ with $`j\le0`$, whose displayed basis follows there as well from (2) and the orders. Thus the reconstructed sequence recovers the whole fractional ideal after a common scaling by $`1/f_0`$. In the other direction the normalized functions recover the original recurrence. There is no division by orbit size.

## 5. Changing the shift

Let $`r,r'`$ be units modulo $`m`$. Choose $`a\in\mathbb Z`$ such that $`2a\equiv r'-r\pmod m`$. This is possible also for even $`m`$, since then both units are odd.

There is a line bundle $`M`$ of degree zero on $`C`$ such that

```math
F M\otimes M^{-1}\simeq\mathcal O_C(aT).
\tag{3}
```

Here are the Picard group details, in particular for a singular $`C`$. By [Kleiman, Theorem 5.4](https://arxiv.org/pdf/math/0504020#page=37) the identity component of the Picard scheme of a geometrically integral projective curve exists and is of finite type. The class of $`T`$ lies in this component by varying $`A`$ over the connected smooth locus with $`D`$ fixed. On the geometric points of this connected group the homomorphism $`M\mapsto FM\otimes M^{-1}`$ is surjective by Lang's argument. Indeed the kernel consists of rational points over the finite field and is finite. The image has full dimension and is constructible, so contains a nonempty open subset of the irreducible group. A subgroup containing such a subset is the entire group, by intersecting translates. One may work with the reduced identity component over the perfect base field. This proves (3).

Tensor by $`M^{\otimes 2}`$. This preserves rank, torsion-freeness and Euler characteristic, the last by the degree-zero twist formula for a rank-one sheaf. Equivalently, present the line bundle by a divisor away from the singularities, where the formula follows one point at a time. Such a divisor exists by trivializing the line bundle over the semilocal ring of the finitely many singular points.

Crucially it preserves the graded condition. Present $`M`$ by an invertible fractional ideal $`J`$ with ordinary stalks at the ends. The new fractional ideal $`I J^2`$ equals the sum of the modules $`I h^2`$ for $`h\in J`$. This can be checked locally, where one of the generators of $`J`$ generates the whole invertible ideal. Because $`\partial(h^2)=0`$, the new ideal is stable under $`\partial`$. The inverse twist has the same property.

By (1), (3) and the principality of $`mT`$, the new class satisfies (1) with $`r'`$ in place of $`r`$. Tensoring by the inverse is the reverse map. Section 4 gives a bijection of the labelled sequences, proving the rotation lemma and the theorem.
