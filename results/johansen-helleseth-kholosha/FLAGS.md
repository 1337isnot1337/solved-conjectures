# Reversing a pair of ideals at zero

This proves the even-period count used in [Section 3 of the factorization proof](FACTORS.md). We retain the notation of [the block lemma](BLOCKS.md), assume $`m`$ is even and impose $`P(0)=0`$. Let $`N=\sqrt B`$ and $`c=[t^2]P/N`$. We compare the classes for an even shift and for an odd shift. It suffices to compare shifts zero and one by the block lemma.

The distinction is local at $`t=0`$. Put $`u=t^2`$ and $`P(t)=p(u)`$. Let $`Y`$ have affine ring

```math
S=K[u,z]/(z^2+p(u)z+B).
```

Compactify as in the Gold-sum proof with degree $`m/2`$ and coordinate $`u`$. The polynomial is irreducible for the same constant-product reason. The curve has smooth ends $`A',D'`$ under $`A,D`$. The cover $`C\to Y`$ has degree two, with orders at each end doubled on functions from $`Y`$.

## 1. Graded classes as pairs

The function field of $`C`$ is the direct sum of the function field of $`Y`$ and $`t`$ times that field. The two terms are the eigenspaces of $`\partial`$ for zero and one, since $`\partial z=0`$. In particular $`t`$ cannot belong to the smaller field. A graded ideal splits as

```math
I=I_0\oplus tI_1,\qquad u I_1\subset I_0\subset I_1
```

for fractional $`S`$-ideals. Conversely any such pair defines a graded fractional $`R`$-ideal.

Use ordinary stalks at both ends for the two ideals on $`Y`$, giving sheaves $`J_0,J_1`$. The pushforward of the sheaf on $`C`$ has the two summands $`J_0`$ and $`J_1(-A'-D')`$, since $`t`$ has a simple pole at each end upstairs. Consequently

```math
1=\chi(J_0)+\chi(J_1)-2.
```

The difference $`\chi(J_1)-\chi(J_0)`$ is between zero and two because $`I_1/uI_1`$ has dimension two. Here $`I_1`$ is free of rank two over $`K[u]`$. Thus $`\chi(J_1)=2`$ and $`\chi(J_0)=1`$.

The classes correspond exactly to isomorphism classes of flags

```math
J_0\subset J_1,\qquad
\chi(J_1)=2,\qquad J_1/J_0\ \text{of length one over }u=0 .
\tag{1}
```

All sheaves here are torsion-free of rank one unless described as quotients. In (1) the quotient is killed by $`u`$, recovering the two inclusions on the affine chart. For the assertion about isomorphisms, suppose two graded presentations differ by multiplication by a rational function $`f`$ of order zero at both ends. Then $`\partial f/f`$ multiplies one fractional ideal into itself by the product rule. It is integral over $`R`$ by the determinant trick on this finite faithful module. It is regular on the normalization at every affine point and vanishes at the ends, since the derivation there is $`u_0\,d/du_0`$ for the parameter $`u_0=1/t`$. Hence it is zero. Thus $`f`$ belongs to the smaller field and acts by common scaling on the pair. Conversely any isomorphism of flags is such a common scaling by looking at the generic point.

### The two actions

Frobenius acts on both sheaves by coefficient conjugation. Twisting upstairs by $`T=A-D`$ induces the operation

```math
\mathcal R(J_0,J_1)=(J_1(-D'),J_0(A')).
\tag{2}
```

The new inclusion is multiplication by $`u`$ on the original affine ideals, from $`I_1`$ to $`I_0`$. It is an isomorphism at the ends with the stated twists. Indeed to normalize the upstairs twist divide by $`t h`$ for a function $`h`$ on $`Y`$ of orders zero and one at $`A',D'`$ respectively. The new ideals are $`I_1/h`$ and $`I_0/(u h)`$. Multiplying them by $`h`$ and $`u h`$ gives precisely (2). The operation commutes with $`F`$ and is bijective, with square the common twist by $`A'-D'`$.

Write $`E_+(Y)`$ for the number of flags fixed up to isomorphism by $`F`$, and $`E_-(Y)`$ for the number satisfying $`F(J_0,J_1)\simeq\mathcal R(J_0,J_1)`$. These count the two shift parities, even and odd respectively. Define $`V(Y)`$ to count the classes of $`J`$ with $`\chi(J)=2`$ and $`FJ\simeq J`$.

For completeness these are finite counts. The endomorphism ring of any such rank-one sheaf on the projective curve is $`K`$, by integrality as above. A Frobenius isomorphism acts semilinearly on sections, and a nonzero section exists since the Euler characteristic is two. One may choose an invariant nonzero section by finite-field descent for semilinear vector spaces over the algebraic closure, equivalently Lang's theorem for the general linear group. This identifies the sheaf with a Frobenius-stable enlargement of the structure sheaf by a quotient of fixed length $`2-\chi(\mathcal O_Y)`$. Its support belongs to finitely many Frobenius orbits of bounded degree. It lies in a fixed fractional sheaf allowing bounded poles there. Indeed the length-th power of each maximal ideal at a support point kills the local quotient. Taking the inverse of the product of these ideal powers gives such a bound. The quotient of that fixed sheaf by the structure sheaf has finite dimension and only finitely many Frobenius-stable subspaces. For the flags, the block lemma gives finiteness, which persists for the subsets used below.

## 2. A local count for quadratic orders

We will prove

```math
E_+(Y)+E_-(Y)=2V(Y).
\tag{3}
```

The same identity holds after any of the changes at zero described below. Write a local generator as $`\theta`$ with equation

```math
\theta^2+p_0(u)\theta+b_0(u)=0.
```

Initially $`\theta=z`$, $`p_0=p`$ and $`b_0=B`$. We keep both ends and all points away from zero unchanged.

**Smooth fibre points.** Suppose every point above zero is smooth, allowing ramification. Then $`J_0=J_1(-P_0)`$ for a geometric point $`P_0`$ above zero. Reversal replaces the point by its complement $`P_1`$ in the degree-two divisor of zeros of $`u`$ and replaces $`J_1`$ by $`J_1(A'-P_0)`$. This follows from (2) and $`\mathop{\mathrm{div}}(u)=P_0+P_1-A'-D'`$.

For $`E_+`$ each choice with $`FP_0=P_0`$ contributes $`V(Y)`$. For $`E_-`$ each choice with $`FP_0=P_1`$ contributes the same number. In the latter case the equation on $`J_1`$ is $`FJ_1\simeq J_1(A'-P_0)`$. Tensoring by a line bundle solving the corresponding Lang equation gives a bijection with the untwisted classes, as in [Section 5 of the Gold-sum proof](PROOF.md). Both points in the difference are smooth. For two distinct points Frobenius fixes both or interchanges them. For a double point the single choice satisfies both tests. This proves (3), and in the ramified smooth case $`E_+=E_-=V`$.

**Singular fibre point.** Here $`p_0(0)=0`$ and the unique root $`\lambda`$ at zero is in the base field. Put $`\rho=\theta+\lambda`$. Its equation has the form

```math
\rho^2+p_0(u)\rho+b_1(u)=0,\qquad u\mid p_0,\quad u^2\mid b_1.
```

The last condition is exactly the vanishing of the remaining partial derivative at the point. Adjoin $`\rho/u`$ to get an integral quadratic order defining $`Y'`$ finite over $`Y`$, identical away from zero. The new equation has coefficients $`p_0/u`$ and $`b_1/u^2`$. The construction stops after finitely many repetitions because $`p_0`$ is nonzero and its order at zero decreases by one.

A sheaf $`J`$ extends to this larger order exactly when $`\rho J\subseteq uJ`$ locally, that is, when $`\theta`$ acts as a scalar on its fibre modulo $`u`$. Extension is unique in the fractional presentation and preserves Euler characteristic by finite pushforward. Isomorphisms continue to be common rational scalings. A flag whose two ends extend is precisely a flag on $`Y'`$. Both actions in (2) and the Frobenius condition are compatible with this identification.

If $`J_1`$ does not extend, $`\rho`$ acts as a nonzero square-zero matrix on its fibre. There is just one invariant line and therefore just one lower neighbor, given locally by

```math
J_0=\rho J_1+uJ_1 .
```

It extends, since the equation on $`\rho`$ gives $`\rho J_0\subseteq uJ_0`$. So every flag has at least one extending end. A flag counted by $`E_-`$ must have both ends extending, since reversal interchanges their extension properties. An ordinary Frobenius-fixed flag with exactly one extending end can have the nonextending end in either position, with equal counts by reversal. It follows that

```math
E_-(Y)=E_-(Y'),\qquad
E_+(Y)=2(V(Y)-V(Y'))+E_+(Y').
\tag{4}
```

Induction proves (3).

We also need a second count of $`E_+`$. For an extending $`J_1`$ every line in its two-dimensional fibre is invariant under $`\theta`$. Given a Frobenius-fixed class, exactly $`q+1`$ such lines are fixed by the induced semilinear transformation, by the projective fixed-point calculation in [the companion proof](COMPANION.md). Any two Frobenius isomorphisms differ by a scalar, so the count is unambiguous. Each nonextending class gives one line. Thus in the singular case

```math
E_+(Y)=V(Y)+q V(Y').
\tag{5}
```

## 3. Applying the count to the lifting character

Return to $`\theta=z`$. If $`c\ne0`$, the derivative at zero with respect to $`u`$ is $`p'(0)N\ne0`$. We have the smooth ramified case, hence equal counts for the two parities as required.

Suppose $`c=0`$. Now $`Y`$ is singular at zero and $`\lambda=N`$. In the [block proof](BLOCKS.md) the matrix condition modulo $`t^2`$ is exactly

```math
(z+N)I\subseteq t^2 I.
```

Since $`t^2=u`$ and $`I=I_0\oplus t I_1`$, this says that **both ends extend** to $`Y'`$. By the [lift weight computation](FACTORS.md), an even shift contributes $`q-1`$ for such a flag and $`-1`$ for every other flag. Its total, apart from the common high-coefficient character, is

```math
qE_+(Y')-E_+(Y).
```

The odd shift contributes $`(q+1)E_-(Y)`$. These are negatives. Indeed (3) and (5) give $`E_-(Y)=V(Y)-q V(Y')`$. Applying (3) to $`Y'`$ and using (4) gives

```math
qE_+(Y')-E_+(Y)
=q(2V(Y')-E_-(Y))-V(Y)-qV(Y')
=-(q+1)E_-(Y).
```

This proves the sign comparison, including every singular case.
