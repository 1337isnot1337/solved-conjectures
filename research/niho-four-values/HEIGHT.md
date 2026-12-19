# A uniform restriction on rational exponents

Use the [projective reduction](README.md) for the four-valued Niho problem. Put $`n=q+1`$, $`q=2^m`$, $`r=1-2s`$ and $`e=(r+1)/(r-1)`$ modulo $`n`$. The parameter $`t=2^j`$ satisfies $`2j\mid m`$. We may assume $`t\ge4`$ by the prior classification for $`t=2`$.

**Theorem.** Let $`1\le a\lt b`$ be coprime integers prime to $`n`$, and suppose that one of $`e,-e,e^{-1},-e^{-1}`$ is $`b/a`$ modulo $`n`$. Put $`D=a+b`$. Then $`D\ge t+1`$. Either $`a=1`$ and $`b`$ is a power of two, or, writing $`\Delta=3(D-3)`$,

```math
 (t-2)(q-1)
 \le q+(\Delta-1)(\Delta-2)\sqrt q+5\Delta^{13/3}.
```

In particular every exception to the conjecture must satisfy

```math
 q(t-3)\le 9[3(D-3)]^{13/3}
```

for **every** such representation. Indeed under the reverse strict inequality the last two terms of the first bound sum to less than $`8q(t-3)/9`$, using $`\sqrt{t-3}\le t-3`$. This would imply $`q\le9(t-2)/(t-3)\le18`$, incompatible with the reverse inequality since $`4\le t\le D-1`$.

Thus the classification holds eventually for each fixed rational exponent in either ruling, with a uniform range for exponents varying with the field. It also applies to fixed rational Niho parameters via $`e=(s-1)/s`$. The excluded parameters $`s=0,1`$ give linear powers and $`s=1/2`$ gives $`r=0`$. In particular, if the reduced positive ratio up to sign and inversion is not a power of two, only boundedly many fields can give a four-valued spectrum with $`t\ge4`$.

## A small-degree obstruction

Choose the even representative $`0\lt R\lt q`$ of $`\pm r`$. Put $`L=2^{\nu_2(R)}`$. The [parity test](SIEVE.md) on the mask $`L-1`$ counts pairs of odd integers $`A,B`$ with

```math
 0\lt A\lt L,\qquad |B|\lt q/L,\qquad
 (R/L)A+B\equiv0\pmod n .
```

In fact the low bits give every signed odd integer of absolute value less than $`L`$ once and the high bits, after division by $`L`$, do the same up to $`q/L`$. We orient the low sum positively. The last expression is even of absolute value below $`2n`$, so it vanishes as an integer. Thus the number of positive odd integers below $`\min(L,q/R)`$ is even. It includes one, so

```math
 4\mid R,\qquad R\lt q/3.
```

The same statements hold for the even representative of $`\pm r^{-1}`$, by complementing the masks.

## The curve and its monodromy

Swapping the two rulings and inverting the coordinate on either preserves plane sections. Parameterize the graph on the Segre quadric by

```math
 P(u)=[1:u^a:u^b:u^D],\qquad u\in U,\qquad
 U=\{u\in\mathbb F_{q^2}^\times:u^n=1\}.
```

No three points are collinear. Indeed a line containing three is on the quadric, hence in a ruling, and both projections are injective. Every three points therefore determine a unique plane with exactly $`t+1`$ points of the graph. Over the algebraic closure the monomials are independent and a nonzero plane equation has degree at most $`D`$ on the parameter line. This gives $`D\ge t+1`$. If $`D=5`$, the pair $`(1,4)`$ gives the claimed form. For $`(2,3)`$, $`r`$ is one of $`\pm5,\pm 5^{-1}`$, contradicting the obstruction above since $`q-4\ge q/3`$. Hence consider $`D\ge6`$.

Over the algebraic closure let $`C`$ be the projective closure of this parametrized curve. The parametrization is birational since $`\gcd(a,b)=1`$. In fact it is an isomorphism on the torus by Bézout's identity. The homogeneous forms of degree $`D`$ have no base point and the image is nondegenerate, so $`C`$ is an integral space curve of degree $`D`$.

Its generic tangents are pairwise skew. If one of $`a,b`$ is even, the tangent is a ruling line with the even coordinate fixed and varying with the point. If both are odd, a general tangent is spanned by

```math
 (1,0,0,u^D),\qquad (0,u^a,u^b,0).
```

Two such lines are disjoint when their parameters have distinct $`D`$-th and distinct $`(b-a)`$-th powers. In particular the curve is not strange.

Apply [Kadets, Theorem 1.4](https://arxiv.org/pdf/1809.07293v4#page=2), on the sectional monodromy group of nonstrange curves in projective dimension at least three. We explain both possible exceptions to containment of $`A_D`$.

* The projective closure of $`(v,v^H,v^{H+1})`$, for $`H`$ a power of two, is smooth, including at infinity by reversing the coordinates. If $`a>1`$, our normalization has zero differential at zero, so the image cannot be smooth there. Projective equivalence thus forces $`a=1`$ and then $`b=H`$ by degree.
* The affine group case acts on a binary affine space in its natural action, so $`D`$ is a power of two. See case (a) of the proof in [Section 4](https://arxiv.org/pdf/1809.07293v4). This forces $`a,b`$ both odd. The tangent variety would have to be a smooth quadric. It contains $`C`$ and so would coincide with the Segre quadric, since two distinct irreducible quadrics have intersection of degree four. But the second displayed spanning point of each torus tangent lies off the Segre quadric.

Outside the stated power case the group therefore contains $`A_D`$. In particular it acts transitively on ordered quadruples of distinct intersection points, since $`D\ge6`$.

## From transitivity to a surface over the ground field

Over the algebraic closure consider ordered quadruples of nonzero parameters $`u_i`$ such that the four $`a`$-th powers are distinct and the four $`b`$-th powers are distinct. This open set contains all distinct quadruples from $`U`$. In it, coplanarity is the vanishing of the determinant with rows $`P(u_i)`$. The resulting hypersurface is irreducible as a reduced variety, as follows.

Each triple still spans a unique plane, so we can include the plane in the incidence data without changing the variety. Over the open set of planes cutting the curve transversely in the torus, ordered distinct quadruples form a finite étale cover. Its geometric generic points constitute a single orbit under sectional monodromy by the preceding argument. Hence the cover is irreducible. The projection restrictions only take an open subset. They hold generically because pairs of distinct torus parameters with either coordinate equal vary in dimension at most one and the planes through each pair form a pencil. The planes containing such a pair thus have dimension at most two.

The omitted planes form a subset of dimension at most two, and every plane section is finite by nondegeneracy. They support no further component since the determinant is a nonzero equation in an open subset of four-space, with each component of dimension three. This also covers the coplanar quadruples from nontransverse sections.

Dividing all parameters by $`u_1`$ amounts to rescaling columns. The hypersurface is thus a product of the multiplicative group and the surface obtained by fixing $`u_1=1`$. This surface is irreducible. Put $`\tau\in\mathbb F_{q^2}\setminus\mathbb F_q`$, and for $`i=2,3,4`$ change variables by

```math
 u_i=\frac{X_i+\tau}{X_i+\tau^q}.
```

This chart takes $`\mathbb F_q`$ bijectively to $`U\setminus\{1\}`$. The closure in affine three-space over the algebraic closure is a geometrically irreducible hypersurface $`S`$ defined over $`\mathbb F_q`$. Indeed coefficient conjugation inverts each parameter simultaneously. Inversion reverses the four columns of the determinant after multiplying row $`i`$ by $`u_i^D`$, and preserves the open restrictions. Thus the closure is Frobenius invariant. Normalizing one nonzero coefficient of its reduced irreducible equation to one gives an equation over the ground field.

The determinant is divisible as a polynomial by the Vandermonde product $`\prod_{i\lt j}(u_i-u_j)`$, since it vanishes whenever two rows coincide. The quotient has degree at most $`D-3`$ in each parameter. Setting $`u_1=1`$ gives a nonzero polynomial, since those four monomials remain independent and one can complete $`P(1)`$ to a basis using points of the curve. After the change of variables and clearing denominators it has total degree at most $`\Delta`$. It vanishes on $`S`$, proving $`\deg S\le\Delta`$ without needing any assertion about additional factors on the boundary.

## Counting distinct quadruples

Fix the first point at $`P(1)`$. There are $`q(q-1)`$ choices of the next two distinct points in order and exactly $`t-2`$ choices for the remaining point on the same plane. All give distinct affine points in this chart. The [Cafure–Matera estimate](https://arxiv.org/abs/math/0405302), in the form [recorded by Slavov, equation (1), item (c)](https://arxiv.org/pdf/2105.14868v2#page=1), gives

```math
 q(q-1)(t-2)
 \le |S(\mathbb F_q)|
 \le q^2+(\Delta-1)(\Delta-2)q^{3/2}+5\Delta^{13/3}q .
```

Dividing by $`q`$ proves the theorem.

The proof controls the height of a possible exceptional exponent. Every residue admits rational representations, but we have no guarantee of one small enough to meet the exclusion bound. The unrestricted conjecture remains open.
