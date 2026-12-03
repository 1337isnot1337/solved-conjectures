# Three-circle mixed incidence and arbitrary fixed circular covers

Partial result for [Erdős #982](https://www.erdosproblems.com/982), [issue #318](https://github.com/1337isnot1337/solved-conjectures/issues/318). Erdős dot 1; no reservation or priority claim.

**Theorem.** For every fixed $`J`$, all sufficiently large strictly convex $`n`$-point sets covered by $`J`$ circles satisfy the pinned half bound. The circles need not be concentric or have distinct centers, and the samples on them have no angle restrictions. The new input is a mixed-incidence bound in which neither base circle has to be the pin circle.

## Mixed-incidence lemma

Let $`P,X,Y`$ be finite samples of cardinalities at most $`n`$ on three positive-radius circles, where the two base circles (for $`X,Y`$) are distinct. The pin circle may agree with one of them. Then
```math
 \#\{(p,x,y)\in P\times X\times Y:|p-x|=|p-y|\}=O(n^{11/6})
```
with an absolute constant. Include coincident sites if they occur; the bound still holds.

Parametrize each circle by a complex root variable on the unit circle, with the conjugate represented by its inverse. For a pin variable $`t`$, let
```math
 p(t)=c_0+R_0t,\qquad \tilde p(t)=\bar c_0+R_0/t.
```
For base circle $`i\in\{1,2\}`$ with center $`c_i`$ and radius $`R_i`$, set
```math
 a_i=p(t)-c_i,\quad b_i=\tilde p(t)-\bar c_i,\quad
 d_i^2=a_i b_i,\qquad
 f_i(t,z)=d_i^2+R_i^2-R_i b_i z-R_i a_i/z .
```
For real circle sites this Laurent expression is the squared distance. Use $`F=f_1(t,u)-f_2(t,v)=0`$. The hypothesis that both bases are on circles of positive radii is used here.

### Irreducibility and the branch values

Over the algebraic closure of $`\mathbb C(t)`$, the degree-two map $`z\mapsto f_i(t,z)`$ has two finite branch values
```math
 \alpha_i^\pm=d_i^2+R_i^2\pm 2R_i d_i .
```
They are distinct over that field because $`d_i^2`$ is not identically zero. The two pairs of branch values cannot agree generically. Agreement would force equality of the unordered pairs $`\{d_1^2,R_1^2\}=\{d_2^2,R_2^2\}`$, since the sum of the branch values determines $`d_i^2+R_i^2`$, and their squared difference determines $`d_i^2R_i^2`$. For equal base radii this means $`d_1^2=d_2^2`$ identically on the pin circle, which is impossible for distinct centers (the real equal-distance locus of the centers is a line). For unequal radii it means $`d_1^2=R_2^2,\ d_2^2=R_1^2`$ identically. A distance to a fixed point is constant on the pin circle only if that point is its center, in which case its constant squared value is $`R_0^2`$; this would force $`R_1=R_2`$.

Choose a branch value of $`f_2`$ that is not a branch value of $`f_1`$. In the quadratic in $`v`$ (multiply $`F`$ by $`v`$), the discriminant is the product $`(f_1-\alpha_2^+)(f_1-\alpha_2^-)`$. At either preimage in $`u`$ of that chosen value it has a simple zero. Thus the quadratic is irreducible over $`\overline{\mathbb C(t)}(u)`$, hence also over $`\mathbb C(t,u)`$. The coefficient of $`v`$ in $`F`$ and that of $`v^{-1}`$ depend on $`t`$ only and are generically nonzero. Gauss's lemma therefore gives irreducibility in the Laurent variables over $`\mathbb C(t)`$. The only possible extra factors in the three-variable Laurent ring would be vertical factors in $`t`$. A vertical factor at $`t\ne0`$ would force both $`a_i,b_i`$ to vanish for both $`i`$, requiring a common base center; in that case the remaining constant is $`R_1^2-R_2^2\ne0`$. Hence after clearing Laurent monomials there is an irreducible affine polynomial of bounded degree cutting out $`F`$ on the torus.

### The surface is not locally additive

A local additive decomposition $`\phi_0(t)+\phi_1(u)+\phi_2(v)=0`$ with locally invertible analytic coordinates would imply on the graph $`v=v(t,u)`$ the identity
```math
 \partial_t\partial_u\log(v_t/v_u)=0,
```
since $`v_t/v_u=\phi_0'(t)/\phi_1'(u)`$. The expression is a rational function on the generic smooth part of $`F=0`$ (compute the derivatives by implicit differentiation; a local logarithm only serves to denote logarithmic derivatives). If the decomposition occurs on an open subset, irreducibility forces a rational identity.

To disprove that identity, choose instead a branch value of $`f_1`$ that is not a branch value of $`f_2`$. Let $`u_0(t)`$ be the corresponding stationary base phase. It satisfies $`u_0(t)^2=a_1/b_1`$. This ratio is nonconstant: as $`t\to\infty`$, $`a_1`$ grows linearly and $`b_1`$ stays bounded. Thus $`u_0'`$ does not vanish identically. At generic $`t`$ the equation $`f_2(t,v)=f_1(t,u_0(t))`$ has two distinct local lifts $`v_+(t),v_-(t)`$ with $`F_v\ne0`$. Their product is $`a_2/b_2`$, also nonconstant. At least one lift is nonconstant; on that lift, differentiating $`F(t,u_0(t),v(t))=0`$ and using $`F_u=0`$ gives $`F_t=-F_v v'(t)\ne0`$ at generic points. Choose a point there with $`u_0'\ne0`$ as well.

Near that point $`F_u`$ has a simple zero at $`u=u_0(t)`$, since the degree-two map $`f_1`$ has simple ramification there. Consequently $`v_t/v_u=F_t/F_u`$ has a simple pole along the moving curve $`u=u_0(t)`$. Its mixed logarithmic derivative has a double pole with nonzero coefficient proportional to $`u_0'`$. This contradicts the rational identity. It also shows that the partial derivative in $`t`$ is not identically zero on the surface; those in $`u,v`$ are generically nonzero from the two degree-two maps. The [Raz–Sharir–de Zeeuw balanced Elekes–Szabó theorem, Theorem 1.1](https://arxiv.org/pdf/1504.05012#page=2) now proves the mixed-incidence bound, with a uniform constant because the degree is bounded. The identical-base-circle exception is necessary: on a single regular $`n`$-gon, there are quadratically many reflected equal-distance pairs as the pin varies.

## From the lemma to a fixed circular cover

Assume a growing sequence of counterexamples on $`J`$ circles. Merge identical circles if needed, and allocate every vertex on two or more to just one sample. On a subsequence the normalized sample sizes converge; call a sample large if its limit is positive. If there is only one large sample, it contains $`n-o(n)`$ vertices and the [large-circle theorem](majority-circle-torsion.md) applies. Otherwise there are at least two large samples.

Apply the mixed-incidence lemma to each choice of pin sample and each pair of distinct target samples. There are only boundedly many choices. At all but $`o(n)`$ pins the total shared-distance overlap of the circle lists is $`o(n)`$ uniformly, by cutting off at $`n^{11/12}`$ and Markov's inequality. Discard any pins that are supporting-circle centers. Each good pin has distance-list baselines summing to at least $`\lfloor n/2\rfloor`$. A sample whose radial reflection loses $`u`$ points raises its list by at least $`\lfloor u/2\rfloor`$; thus every good pin reflects each sample with $`o(n)`$ loss, as in the [two-circle proof](two-arbitrary-circles.md).

For clarity, the geometric closure uses only those reflection-loss conclusions:

1. **Cores on separate circles.** For each large sample of size $`m\asymp n`$, its doubled own good-pin angles generate a difference set $`X`$ of size at least $`m/2-o(n)`$. On $`7X`$ the translation defect is $`o(n)`$. Since the sum of translation overlaps is $`m^2`$, $`|7X|\le m+o(n)<3|X|`$, forcing $`\langle X\rangle=5X`$ by the three-disjoint-translates argument. Averaging defects rounds the sample to at most two full cosets of a regular orbit of order $`\asymp n`$, up to $`o(n)`$ sites. Every good pin preserves each target core exactly, because a nonzero core defect would lose an entire orbit.
2. **Distinct centers.** If two large circles have different centers, the [torsion axis test](uneven-circular-samples.md) with at most two phase classes per core rules them out unless each contains the other's center. Reciprocal-center pairs are ruled out by convexity, since both now have maximum angular gap $`o(1)`$ and the reciprocal geometry requires a gap of at least $`\pi/3`$ on one of them. Both arguments are detailed in the [two-circle proof](two-arbitrary-circles.md).
3. **One common center.** If all large samples are concentric, use $`X`$ from the largest one for all of them simultaneously. The common exact translation stabilizer of the rounded nonempty cores has order $`q\asymp n`$; reflections preserving all cores force all good rays into just two staggered cosets modulo this group. Each core coset has $`q-o(n)`$ actual good sites, so each belongs to one of these ray cosets. No two core circles can use the same ray coset: the common center is interior and there cannot be two actual vertices on one ray. Thus there are exactly two large cores, one full regular $`q`$-gon per ray coset. All small samples together contribute $`o(n)`$ extras.
4. **Restore the original polygon.** Write $`\delta=o(q)`$ for holes in the two exact cores and $`e=o(q)`$ for extras. A surviving inner site bracketed by surviving adjacent outer sites forces the strict radius bound, giving $`q`$ completed-core distances at every pin of the parity-selected orbit. The average loss to holes is at most $`(2\delta+2\binom\delta2)/(q-\delta)`$. Comparing each extra to each full ring uses the torsion bound of 44, regardless of the covering circle from which the extra came, and pairs of extras tie at at most two candidate pins. Thus the average is at least
```math
 q+e-\frac{2\delta+2\binom\delta2+88e+2\binom e2}{q-\delta}.
```
If $`\delta+e>0`$, this exceeds $`n/2`$ eventually since $`n=2q-\delta+e`$ and the subtracted term is $`o(\delta+e)`$. When there are no edits, use the exact two-ring lemma. This is the same averaging transfer as in the [two-circle proof](two-arbitrary-circles.md).

The special case rules out every sequence of counterexamples with a uniformly bounded number of covering circles. It does not address unrestricted convex polygons. The original [mixed-incidence review](https://itsdavis.com/solved-conjectures/results/erdos-general-position-pinned-distances/circle-concentration-review/) covers the pin/base on the same circle with the other base arbitrary; the three prescribed circles permit the trivariate argument here instead. Searches located the general [Elekes–Szabó theorem](https://arxiv.org/abs/1504.05012) and the separate [Pach–de Zeeuw distance-set theorem](https://arxiv.org/abs/1308.0177), but no stated equivalent circular-cover closure. Direct access to the live entry and discussion still failed. No full claim.
