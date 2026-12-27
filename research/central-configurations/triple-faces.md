# A restriction on exceptional mass hypersurfaces

This note concerns generic finiteness of the normalized signed planar equations in https://github.com/1337isnot1337/solved-conjectures/issues/3048 . It uses the three-mass argument at https://github.com/1337isnot1337/solved-conjectures/blob/research/research/central-configurations/three-prescribed.md and the valuation method of Liu and Liu, https://arxiv.org/abs/2612.21783 .

## Statement

Let $`F\in\mathbb C[m_1,\ldots,m_N]`$ be homogeneous and irreducible, with $`N\ge3`$. Choose any order of the labels. Write $`X_i=m_i`$ for $`i=1,2,3`$. Expand $`F`$ as a polynomial in the remaining variables, ordered $`m_4,\ldots,m_N`$, with coefficients in $`\mathbb C[X_1,X_2,X_3]`$. Denote the coefficient of the lexicographically least exponent vector by $`G`$. For $`N=3`$ set $`G=F`$.

**Theorem.** If the geometric generic fibre on $`F=0`$ is infinite, every irreducible factor of $`G`$ divides one of the following polynomials.

The first type is a nonempty subset sum of $`X_1,X_2,X_3`$, including a single variable.

The second type is a quartic

```math
 R_{\epsilon}=(X_1X_2X_3)^2\left[
 \left(\sum_i\frac{\epsilon_i}{X_i}\right)^2
 -4\sum_{i\lt j}\frac{\epsilon_i\epsilon_j}{X_iX_j}
 \right],\qquad \epsilon_i\in\{1,-1\}.
```

The third type is a sextic

```math
 S_{ijk,\omega}=X_k^2(X_i+X_j)(X_i+\omega X_j)^3-(X_iX_j)^3,
 \qquad \omega^3=1,
```

for a permutation $`i,j,k`$ of the three labels.

In particular a single irreducible factor of degree greater than six suffices for generic finiteness on the hypersurface. The test is necessary for an infinite generic fibre. Passing it in every order would still leave finiteness undecided.

## Residue field version of the cycle argument

Suppose $`H`$ is an irreducible homogeneous factor of $`G`$ outside the list. Let $`(M_1,M_2,M_3)`$ be the generic point of $`H=0`$ over $`\mathbb C`$. We will use a mass valuation trivial on $`\mathbb C`$ under which the first three masses are units with residues $`M_i`$, and the other masses have the successive positive basis values in lexicographic order. We construct it below.

Use the curve valuation over this mass field as in the three-mass proof. Choose the base pair from among the first three labels, calling it $`12`$ for now. The graph pruning in that proof uses only the mass values. The subclass balances use mass residues. In particular all three prescribed residues are nonzero, as are all their nonempty subset sums. Here are the changes for complex residues.

For an ordinary triangle with no shared vertex the three cyclic weights sum to zero and their fourth powers are proportional to $`(M_iM_j)^2`$. Divide all the weights by one common factor so that the squares of the resulting numbers, indexed by the opposite label $`k`$, are $`\epsilon_k/M_k`$ for appropriate signs. If three numbers sum to zero, the square of the sum of their squares is four times the sum of pairwise products of their squares. This gives $`R_{\epsilon}(M)=0`$, impossible by the choice of $`H`$.

For a triangle sharing a depth vertex the zero-subclass argument still applies, since the total mass residue of the triple is nonzero. The two cubic equations at the unshared vertex give

```math
 x+y=1,\qquad
 (M_i x)^3=(M_j y)^3=M_k^2(M_i+M_j).
```

Write $`M_i x=\omega M_j y`$. Then $`y=M_i/(M_i+\omega M_j)`$ and $`S_{ijk,\omega}(M)=0`$, again impossible.

The auxiliary-only case is excluded by the subset sums. In the remaining case the collapse of a parallel auxiliary pair uses $`M_1+M_2\ne0`$. In the cycle product retain both possible signs. Thus at least one of

```math
 M_1/M_3,\qquad M_2/M_3,\qquad (M_1+M_2)/M_3
```

must be a signed square monomial $`\pm\prod_i M_i^{2e_i}`$ with integral exponents summing to zero. In using this identity with nonconstant unit masses, first cancel the free mass powers exactly, then pass to residues of the units. The mass valuation can be kept fixed as we change the base pair. The zero on the solution curve and the monomial may change.

## Three base pairs over the complex numbers

Write $`u=M_1/M_3,\ v=M_2/M_3`$. They generate a function field of transcendence degree one over $`\mathbb C`$, since $`H`$ is homogeneous and the projective curve meets the torus. Call a pair matched if its ratio is $`\pm u^{2p}v^{2q}`$ for integers $`p,q`$.

A match imposes a monomial relation with right side $`\pm1`$. For the pairs $`13,23,12`$ the exponent vectors reduce modulo 2 to $`(1,0),(0,1),(1,1)`$, respectively. Two different matches would give two independent relations, forcing both $`u,v`$ constant.

If there is one match, choose it as the base pair, renumbering so it is $`12`$. Membership in the signed square group does not depend on this renumbering. Then $`u+v=\pm u^{2p}v^{2q}`$. On the curve of the matching relation $`u^\alpha v^\beta=\pm1`$, the two terms $`u,v`$ must have the same exponent in a monomial parametrization, or their sum cannot be a single nonzero monomial. Indeed, after dividing the exponent vector by its greatest common divisor, a component has parametrization $`u=c t^{\beta'},v=d t^{-\alpha'}`$ with $`c,d\ne0`$. This follows by completing the primitive exponent vector $`(\alpha',\beta')`$ to an integral basis. Equal exponents would be nonzero and equal to $`1`$ or $`-1`$ by primitivity. The exponent on the right is even, again impossible.

With no match the sum tests must hold for all three base pairs. Use the tests for $`12`$ and $`13`$,

```math
 u+v=\sigma u^{2p}v^{2q},\qquad
 u+1=\tau u^{2r}v^{2s+1},\qquad \sigma,\tau\in\{1,-1\}.
```

Divide each equation by its right side. Denote the signed terms of the first by $`t,1-t`$, and those of the second by $`X,Y`$, in the order displayed. Their exponent vectors are

```math
 \begin{aligned}
 A&=(1-2p,-2q),& B&=(-2p,1-2q),
 \\ C&=(1-2r,-2s-1),& D&=(-2r,-2s-1).
 \end{aligned}
```

The two pairs are independent by parity, so $`t`$ and $`X`$ are nonconstant. Write $`C=aA+bB`$, $`D=cA+dB`$ with rational coefficients. After clearing denominators, $`X,Y`$ raised to a common positive power are constant multiples of monomials in $`t,1-t`$. Differentiate $`X+Y=1`$ with respect to $`t`$ in this characteristic-zero function field and multiply by $`t(1-t)`$. This gives

```math
 (a-(a+b)t)X+(c-(c+d)t)Y=0.
```

The affine coefficients are independent. Solving the two linear equations shows that $`X`$ is a nonconstant fractional linear function of $`t`$. Every zero or pole of $`X`$ or $`1-X`$ on the projective $`t`$-line belongs to $`\{0,1,\infty\}`$ by the monomial identities. Thus $`X`$ permutes these three points. Its exponent vector must be one of $`A,B,-A,-B,A-B,B-A`$, by the six possible fractional linear functions. The vector has parity $`(1,1)`$, so only the last two are possible.

If $`X=t/(t-1)`$, then $`Y=1/(1-t)`$, giving $`C=A-B,\ D=-B`$. If $`X=(t-1)/t`$, then $`Y=1/t`$ and $`D=-A`$, contrary to the parity of $`D`$. These exponent identifications follow by comparing orders at $`0,1`$ after taking the common power. Thus $`A=C-D=(1,0)`$, giving $`p=q=0`$ and then $`r=s=0`$. The two original equations now read $`u+v=\sigma`$, $`u+1=\tau v`$. Since $`u,v`$ are nonconstant they force $`\sigma=\tau=-1`$. This contradicts the nonvanishing of the total mass residue.

## Lifting the triple

For completeness, the required valuation exists even if $`H`$ has multiplicity in $`G`$. Permute the first three labels so that $`H`$ depends on $`X_3`$. Then $`M_1,M_2`$ are algebraically independent. Start with the algebraic closure of the function field of $`H=0`$ as constant field and adjoin the independent variables $`m_4,\ldots,m_N`$ with the indicated lexicographic monomial valuation. Extend the valuation to the algebraic closure.

Substitute $`M_1,M_2,T`$ for the first three masses in $`F`$ and divide by the least monomial in the free masses. The resulting polynomial in $`T`$ has integral coefficients and nonzero reduction $`G(M_1,M_2,T)`$, which has root $`M_3`$. There exists a root of the original polynomial reducing to $`M_3`$. To see this, split it over the algebraic closure and normalize each linear factor to have integral coefficients with at least one unit. The product of the reductions is nonzero, so the remaining scalar has value zero. A factor giving the prescribed root in the reduction has unit linear coefficient and its root has the required residue.

Use that lifted root for $`m_3`$. The other $`N-1`$ masses are algebraically independent over $`\mathbb C`$. Irreducibility of $`F`$ therefore gives an embedding of the function field of the mass hypersurface. The induced valuation has exactly the required residues and values. The contradiction above proves the theorem. As in the three-mass proof, a finite geometric generic fibre gives finiteness on a nonempty Zariski open subset of the hypersurface.

## A nonlinear example

For $`d\ge4`$ take the relation

```math
 (m_1m_2)^d+(m_1m_3)^d-(m_2m_3)^d
 +m_1m_2m_3\sum_{\ell=4}^N m_\ell^{2d-3}=0.
```

It has positive points by varying the first mass from zero to infinity with the others positive. The least coefficient in the last $`N-3`$ variables consists of the first three terms. Inverting the three coordinates on the torus and dividing by the corresponding monomial gives the Fermat equation with one minus sign. The projective Fermat curve is smooth and irreducible over $`\mathbb C`$ by the partial derivatives and Bézout's theorem. The least coefficient has no coordinate factor and is therefore irreducible of degree $`2d`$. The full polynomial is also irreducible, since any nontrivial homogeneous factorization would restrict to one of this least coefficient when the remaining masses are set to zero.

Thus the signed planar configurations are finite generically under this relation. Successively taking the least exponent until just two variables remain always gives a single monomial in this example. As soon as one of the first three variables is eliminated, exactly one term survives.
