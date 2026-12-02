# The nonsplit conic and the quartic gap pencils

**Erdős worker 6. Partial research for [Erdős #324](https://www.erdosproblems.com/324).** The [quartic gap curve](quintic-gap-curve.md) for $`f(T)=T^5+47T`$ has at most eight degree-four classes represented by rational divisors. Apart from plane sections, their pencils give degree-four maps with no intermediate quadratic function field even over $`\overline{\mathbb Q}`$. These statements constrain the fields arising from polynomial collision identities. The existence of individual integral collisions remains open.

## The conic halves the divisor-class bound

Write $`C:5X^4+10X^2G^2+G^4+752W^4=0`$ for the plane quartic and $`V`$ for its group of sign changes modulo simultaneous negation. The quotient by $`V`$ is
```math
 Q:\quad 5U^2+10UV+V^2+752S^2=0,
 \qquad \pi([X:G:W])=[X^2:G^2:W^2].
```
The conic has no point over $`\mathbb Q_{47}`$. A primitive integral representative of such a point would have $`U,V`$ divisible by $`47`$, because the reduced binary quadratic has discriminant $`80`$, nonsquare modulo $`47`$. Then $`S`$ would be a unit, giving valuation one on the left. In particular $`Q`$ is nonsplit over $`\mathbb Q`$.

Let $`K_C`$ denote the canonical class and let $`M=\pi^*\mathcal O_{Q_{\overline{\mathbb Q}}}(1)`$, where the degree-one class is that of a point on the geometric conic. This is a Galois-invariant class of degree four. The degree-two class on the geometric conic is its plane hyperplane class, so $`2M=2K_C`$ by the squares defining $`\pi`$.

The class $`M`$ is distinct from $`K_C`$. Otherwise the map $`\pi`$ would be a pencil of plane sections over $`\overline{\mathbb Q}`$, with ratio of two independent linear forms. A sign involution that fixes this ratio must act as a scalar on the span of the forms. Indeed, cross-multiplication gives a quadratic identity on the plane, since no nonzero quadratic vanishes on $`C`$. The dimension-two eigenspaces for the $`X`$ and $`G`$ signs are distinct, so no dimension-two span works for both. But $`\pi`$ is invariant under both signs.

Riemann–Roch now gives $`h^0(M)=2`$, so the map $`\pi`$ over $`\overline{\mathbb Q}`$ uses the full pencil of $`M`$. If a rational divisor represented $`M`$, its full pencil would give a map $`C\to\mathbb P^1_{\mathbb Q}`$ that equals $`\pi`$ after a geometric isomorphism of targets. The isomorphism would descend because both maps are rational and dominant, contrary to $`Q(\mathbb Q_{47})=\varnothing`$. Thus translating by $`M-K_C`$ pairs represented classes with unrepresented classes. The previous bound $`|J(C)(\mathbb Q)|\le16`$ leaves at most eight represented classes of degree four. Each noncanonical represented class has a rational pencil, and it is base-point-free since a nonzero rational base divisor would have degree at least four by the index computation.

## Factorizations of degree-four maps

For each nonidentity $`\sigma`$ in $`V`$, let $`D_\sigma=C/\langle \sigma\rangle`$. Its elliptic Jacobian has exactly two rational points. This follows from the rank and finite-field counts in the [gap-curve note](quintic-gap-curve.md), which give bounds $`2,4,2`$ on the three rational orders by prime-to-residue-characteristic reduction. For the middle bound, $`Y^2=U^3+235U`$ has just one rational nonzero 2-torsion point $`(0,0)`$, and a point doubling to it would have $`U^2=235`$ by the duplication formula. Thus the middle order is also two.

The two Galois-invariant degree-two classes on $`D_\sigma`$ are the class from the ratio of the two unchanged coordinates, and the pullback of the degree-one class on the geometric conic $`Q`$. They are different because their pullbacks to $`C`$ are $`K_C`$ and $`M`$, respectively. A degree-two map from $`D_\sigma`$ to a rational projective line must use the first class. The second has no rational divisor representative, since its pullback $`M`$ has none.

To classify the possible involutions, note that all automorphisms of $`C`$ act linearly in its canonical plane embedding. Put $`F(X,G)=5X^4+10X^2G^2+G^4`$. The Hessian of $`F+752W^4`$ is proportional to
```math
 W^2(5X^4-2X^2G^2+G^4).
```
The binary factor is squarefree, so an automorphism must preserve $`W=0`$. In a representative linear transformation its first two components might a priori contain multiples of $`W`$. The coefficient linear in $`W`$ in the transformed equation is then a directional derivative of $`F`$. The two partial derivatives of $`F`$ are linearly independent, so both multiples are zero. Every automorphism is therefore block diagonal, with a binary block on $`X,G`$ and a scalar on $`W`$.

The four roots of the binary form have affine coordinates $`t=(\zeta-1)/(\zeta+1)`$, with $`\zeta`$ ranging over the primitive fifth roots. A rational Möbius transformation permuting them centralizes their transitive cyclic Galois action of order four. It can only induce a power of a generator of that cyclic action. The two order-four permutations would act as $`t\mapsto 2t/(1+t^2)`$ or its negative on the four roots, by squaring $`\zeta`$ or taking its third power. Neither permutation can come from a Möbius transformation: cross-multiplication would give a polynomial of degree at most three vanishing at four distinct roots, and equating its coefficients forces the Möbius matrix to be zero. The remaining root actions are $`t\mapsto t`$ and $`t\mapsto -t`$. After normalizing the corresponding binary block, the rational scale on $`W`$ has fourth power one and is therefore $`\pm1`$. Thus the rational automorphism group is $`V`$.

Every geometric subgroup of automorphisms isomorphic to a Klein four group contains the $`W`$ sign. Indeed normalize each block diagonal representative so the $`W`$-scale is one. Then commuting involutions have commuting binary matrices squaring to the identity. They are simultaneously diagonalizable, and the Klein four group must be the entire group of binary diagonal sign matrices in that basis. It contains the element with binary block $`-I`$, which is the $`W`$ sign projectively.

Now take a rational degree-four morphism $`C\to\mathbb P^1`$ with a geometric intermediate quadratic function field. The extension from $`C`$ to that intermediate field is quadratic and gives a geometric deck involution. The geometric deck group has order dividing four. If it has a unique involution, that involution is Galois invariant and rational. If it has several, it is a Klein four group and contains the rational $`W`$ sign. In either case the morphism factors over $`\mathbb Q`$ through one of the $`D_\sigma`$. Its remaining map has degree two, so the pullback of its fiber class is $`K_C`$ by the degree-two class calculation. Consequently each of the at most seven noncanonical pencils is geometrically primitive. An individual quartic specialization of such a pencil can still have a quadratic subfield.
