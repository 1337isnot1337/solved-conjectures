# Simultaneous collision counts in three classical cyclic Sidon sets

[Density bounds and application](retention.md) · [Exact finite checks](check-profile.py)

## The lemma

Use one of the following sets $`S`$ in a cyclic group of order $`L`$, allowing any invertible affine change of coordinates.

* Singer, $`L=q^2+q+1`$. In $`\mathbb F_{q^3}^{\times}/\mathbb F_q^{\times}`$ take the projective classes of nonzero members of the trace-zero plane.
* Bose–Chowla, $`L=q^2-1`$. In $`\mathbb F_{q^2}^{\times}`$ take $`\theta+\mathbb F_q`$, with $`\theta\notin\mathbb F_q`$.
* Ruzsa, $`L=p(p-1)`$ for a prime $`p=q`$. In $`\mathbb F_p^{\times}\times\mathbb F_p`$ with multiplication in the first factor and addition in the second, take $`(x,x)`$ for $`x\ne0`$.

For the first two sets, $`q`$ may be any prime power. Use any isomorphism with the cyclic group. We recall that these are modular Sidon sets. In the Singer case multiplication by a nonscalar cannot preserve the plane, since it generates the whole cubic field. The plane and its distinct translate intersect in a one-dimensional space. In the Bose–Chowla case two distinct translates of the affine line meet in at most one point, and the stabilizer is trivial by comparing directions and then constant terms. For Ruzsa the sum and product determine the unordered pair.

Write $`\lambda X`$ for the integer in $`[0,L)`$ representing $`X`$, divided by $`L`$. Consider any sequence of such sets with $`L\to\infty`$. Their labels are equidistributed on $`[0,1)`$ with counting measure divided by $`q\sim\sqrt L`$, by the Fourier estimate in [Section 2](retention.md).

Let $`A`$ be an integer Sidon set of positive upper density on the square-root scale. For each fixed $`k`$, on a subsequence we can choose $`k`$ distinct **fixed** elements $`a`$ of $`A`$ whose residues lie outside $`S`$. Use the ordered triples
```math
X+Y=Z+a\pmod L,\qquad X,Y,Z\in S.
```
For each $`a`$ there is exactly one triple for each $`X`$ with boundedly many exceptions. At each $`Z`$ there are at most two. The following lists, with each tuple counted with weight $`1/q`$, converge to Lebesgue measure on the corresponding cube.

1. For each $`a`$, the pairs $`(\lambda X,\lambda Y)`$ from these triples.
2. For $`a\ne b`$, the triples $`(\lambda X,\lambda Y_a,\lambda Y_b)`$ obtained by pairing the two lists at the same first entry.
3. For $`a\ne b`$, the triples $`(\lambda Z,\lambda X_a,\lambda X_b)`$ obtained by pairing the two lists at the same third entry, with all choices included.

The choice of the $`k`$ early points is part of the assertion.

## 1. Choosing outsiders

First take a subsequence in one family, and fix the parity of the characteristic. By a diagonal subsequence every fixed integer either eventually belongs to the modular set or is eventually outside it. Infinitely many members of $`A`$ must be outside. Otherwise the [bounded recurrence theorem](../../docs/erdos-kruckeberg-research.md) would give $`|A\cap[1,N]|=O(1+\log N)`$. To apply it, choose cutoffs tending slowly to infinity so that membership has stabilized up to each cutoff. The three tests have recurrence order at most three, as verified there. That argument uses Skolem–Mahler–Lech in characteristic zero and [Derksen, Corollary 1.11](https://arxiv.org/abs/math/0510583) in positive characteristic.

Choose a pool of $`10k+10`$ such fixed outsiders. Below we discard a bounded number of exceptional indices, and avoid coincident geometric double covers and marked partners. All choices can be made constant by passage to a further subsequence.

## 2. Two projective-line calculations

Write $`x,y,z`$ for the parameters of $`X,Y,Z`$ on a projective line. The permitted parameters omit at most three geometric points. We exhibit an involution $`y=I_a(x)`$ and a degree-two map $`z=J_a(x)`$. They are defined over $`\mathbb F_q`$, since the initial correspondence is rational over that field and the other entries are unique for generic $`x`$. We can work in coordinates over the algebraic closure. All but a bounded number of rational parameters are valid, and deleting exceptional points from maps of bounded degree costs only a bounded number of pairs of triples.

### Singer and Bose–Chowla

View the group over the algebraic closure as the open torus of projective triples with no zero coordinate, with componentwise multiplication. For Singer use the three conjugate coordinates of a field element, up to common scalar. For Bose–Chowla use its two conjugate coordinates and a third coordinate one. Here conjugate coordinates on a parameterized line mean applying conjugation to the **coefficients**, with the parameter left as a variable.

The set is a projective line intersected with this torus. Its three coordinate forms are pairwise independent. For Singer this follows from the trace-zero plane after splitting the field, and for Bose–Chowla from the two distinct conjugates of $`\theta`$ and the constant coordinate. Normalize the forms, by individual nonzero scalars, to have sum zero. Use the same rescaling on each group point representing an outsider. This preserves the relation
```math
\ell(x)\ell(y)=c\,\ell(z)
```
of projective triples, where $`c=(a_0,b_0,c_0)`$ denotes that rescaled outsider. Indeed both sides acquire the same coordinatewise squares. In suitable coordinates $`\ell(x)=(x,1,-x-1)`$. All three entries of $`c`$ are nonzero and $`a_0+b_0+c_0\ne0`$ since the point is outside. Put
```math
U=a_0/b_0,\qquad V=-(a_0+c_0)/b_0,\qquad W=-(b_0+c_0)/b_0.
```
Then
```math
xy=Uz,\quad x+y=Vz+W,\quad
I_a(x)=\frac{W-x}{1-(V/U)x},\quad J_a(x)=xI_a(x)/U .
```
We have $`VW-U=c_0(a_0+b_0+c_0)/b_0^2\ne0`$. Thus the involution is invertible, and $`J_a`$ has degree two.

Let $`P_i`$ be the zero of coordinate $`i`$ of $`\ell`$. In the fiber of $`J_a`$ over $`P_i`$ the two entries are $`P_i`$ and $`P'_{i,a}=I_a(P_i)`$. At this partner the ratio of the other two forms is the ratio of the corresponding coordinates of $`c`$, by cancelling the two nonzero coordinates of $`\ell(P_i)`$. Hence $`P'_{i,a}`$ is never a different $`P_j`$. For each $`i`$ these partners are distinct across the pool for large $`q`$. Indeed the ratio of two outsiders before rescaling is a generator raised to their fixed nonzero index difference, with an invertible multiplier allowed. In Singer each ratio of two distinct conjugate coordinates of a generator has order $`q^2+q+1`$ (use a primitive field generator). In Bose–Chowla the corresponding orders are $`q+1`$ or $`q^2-1`$. These tend to infinity. Exclude at most three outsiders for which a partner equals $`P_i`$. Now each of the three fibers consists of two distinct points. In particular $`J_a`$ is separable. This exclusion also ensures that all three pairwise sums of coordinates of $`c`$ are nonzero.

For odd characteristic the cover of the $`z`$-line is defined by the square root of
```math
((a_0+c_0)z+(b_0+c_0))^2-4a_0 b_0 z.
```
This has two distinct roots by the preceding nonvanishings, or by $`VW\ne U`$. Isomorphic covers over the geometric $`z`$-line must have the same branch locus and hence proportional quadratics. Evaluation at $`0,\infty,-1`$ gives respectively the squares of $`b_0+c_0,a_0+c_0,a_0+b_0`$ in homogeneous coordinates. These sums determine the point in odd characteristic, up to at most four projective sign choices.

In characteristic two normalize $`a_0+c_0=1`$, put $`t=b_0+c_0`$, $`\mu=a_0b_0`$. Dividing the quadratic in $`x`$ by the square of its linear coefficient gives the Artin–Schreier equation
```math
v^2+v=\frac{\mu z}{(z+t)^2}
\quad\sim\quad
\frac{\mu+\sqrt{\mu t}}{z+t}.
```
The second right side is obtained by adding $`h^2+h`$ for $`h=\sqrt{\mu t}/(z+t)`$. Its coefficient is nonzero since $`\mu\ne t`$ by $`VW\ne U`$. A nonconstant $`h^2+h`$ has even pole orders, so coincident quadratic extensions require the same $`t`$ and the same simple-pole coefficient. Indeed for two generators of the same quadratic extension with trace one their difference is in the base. This leaves at most two choices for $`\mu`$, and at most two for $`c_0`$ since $`(1+c_0)(t+c_0)=\mu`$. Thus again the multiplicity is at most four.

### Ruzsa

Here $`p\to\infty`$, so assume $`p>2`$. If the outsider coordinates are $`(t,s)`$, then $`t\ne s`$, $`t\ne0`$, and
```math
xy=tz,\quad x+y=z+s,\quad
I_a(x)=t(x-s)/(x-t),\quad J_a(x)=xI_a(x)/t .
```
The two marked points are $`0,\infty`$. Their partners are $`s,t`$ respectively. The values of $`s`$ for different fixed indices are distinct for large $`p`$, as are the values of $`t`$, by invertibility of the affine change in the two cyclic factors. Remove the possible index with $`s=0`$. Both marked fibers are then unramified, with exactly the same distinctness properties as above. The quadratic discriminant $`(z+s)^2-4tz`$ has two distinct roots. Its monic coefficients recover $`s^2`$ and $`2s-4t`$. At most two outsiders yield the same geometric cover.

### Pairing over the third entry

Keep $`k`$ indices with distinct covers and disjoint sets of marked partners across the chosen indices. This is possible greedily. Each chosen index removes itself and at most three others with an isomorphic cover. Its at most three partners can each equal a partner at a different marked point for at most two further indices, by distinctness for each fixed marked point. Thus at most ten pool members are lost per choice. Two of the remaining quadratic extensions of the geometric $`z`$-field are linearly disjoint, so the curve
```math
J_a(x_a)=J_b(x_b)=z
```
is geometrically irreducible. More precisely the fiber product is finite flat over the $`z`$-line and generically integral, hence integral. Its model in $`\mathbb P^1\times\mathbb P^1`$ is of bidegree $`(2,2)`$ so its normalization has genus at most one by the arithmetic genus formula. Each marked fiber consists of all four combinations of the choices on the two covers, unramified over the base. Passing to the smooth model changes only a bounded number of points, since one can discard the fibers over the finitely many branch values. The ordinary Weil point bound gives $`q+O(\sqrt q)`$ points on this model.

## 3. Equidistribution

We give the character calculation including the test at the third entry. The associated smooth projective curves are as follows.

* For the first two lists use the projective line with parameter $`x`$ and functions $`x,I_a(x)`$ or $`x,I_a(x),I_b(x)`$.
* For the last list use the normalization of the fiber product with functions $`z,x_a,x_b`$.

In each case denote the functions by $`t_i`$. The degrees and genera are bounded independently of the field. Rational points outside bounded exceptional sets correspond to precisely the tuples being counted, so the zero Fourier mode has limit one. For any fixed nonzero integer vector $`(h_i)`$ we show that the corresponding unnormalized Fourier sum is $`O_h(\sqrt q)`$.

### The multiplicative character

Write $`d=3,2,1`$ respectively for Singer, Bose–Chowla and Ruzsa, and $`Q=q^d`$. A point with parameter $`t`$ has a multiplicative coordinate $`\alpha(t)\in\mathbb F_Q^\times`$. For Singer take a linear lift of a trace-zero line parameter divided by a rational linear denominator. For Bose–Chowla take $`\theta+t`$ in the original parameter, and for Ruzsa take $`t`$. The affine change in the integer label contributes a constant phase and a character $`\chi`$ of order respectively $`L,L,p-1`$ on this multiplicative group. For Singer the character is trivial on scalars. For Ruzsa there is in addition a fixed additive character of the second coordinate $`t`$, by the Chinese remainder theorem. All the multiplicative orders tend to infinity.

In each case the zero $`P`$ of the multiplicative coordinate is one of the marked points. The other coefficient-conjugates of this coordinate, if any, have simple zeros at the other conjugate marked points. In Singer choose the common rational pole of the linear lift away from the finitely many parameter values used in the local tests below, possible for large $`q`$. In the other two families the pole is already another marked point.

Let $`g=\gcd_i |h_i|>0`$, $`e_i=h_i/g`$, and
```math
F=\prod_i\alpha(t_i)^{e_i}.
```
The multiplicative part of our test is $`\chi^g(F)`$ up to constant phase. Here $`F`$ is a rational function with coefficients over $`\mathbb F_Q`$ on the curve defined over $`\mathbb F_q`$. We describe why the corresponding character on the **base-field** points has bounded conductor and is geometrically nontrivial.

Use the multiplicative Lang covering of the restriction of scalars of the multiplicative group, pulled back by $`F`$. Explicitly, let $`F_0=F,F_1,\ldots,F_{d-1}`$ be the coefficient conjugates, in the order in which Frobenius acts by $`(Y_i)\mapsto(Y_{i-1}^q)`$ on the split torus. The equations over the algebraic closure are
```math
Y_{i-1}^q/Y_i=F_i
```
with cyclic indices. They descend to $`\mathbb F_q`$ by cyclic conjugation. The deck group is the constant group $`\mathbb F_Q^\times`$, indexed by the first coordinate of the kernel. At a rational point off the zeros and poles, arithmetic Frobenius acts on a lift by multiplication by the tuple of values of $`F_i`$. Thus the character of its action gives the desired summand (or use the inverse character in the opposite Frobenius convention). Eliminating coordinates gives
```math
Y_0^{Q-1}=F_0 F_{d-1}^{q} F_{d-2}^{q^2}\cdots F_1^{q^{d-1}},
```
where only $`F_0`$ occurs when $`d=1`$.

For clarity, the orders of this right side at the following geometric points have greatest common divisor one.

* On the single line use the point where each tested function in turn equals $`P`$. All the other tested functions there are unmarked, because the partners were chosen disjoint and the maps are involutions. The orders are precisely $`e_i`$. All zeros are simple before taking powers.
* Over $`z=P`$ on the paired curve choose both partners, then $`P`$ and a partner, then a partner and $`P`$. The three orders are $`e_z,e_z+e_a,e_z+e_b`$ since the fibers are unramified. Their greatest common divisor is again one.

At these points the other coefficient-conjugates contribute no order. Thus the geometric Kummer cover has the full cyclic group. Indeed, at a point of order $`v`$ the inertia has order $`(Q-1)/\gcd(Q-1,v)`$, and these orders have least common multiple $`Q-1`$. All ramification is tame and supported on a bounded number of points, regardless of the large exponents on the conjugates. For large $`q`$ the character $`\chi^g`$ is nontrivial on this geometric group.

### The additive part and the estimate

In Ruzsa there is an additional additive phase of a rational function of bounded degree, a scalar multiple of $`\sum_i h_i t_i`$ over $`\mathbb F_p`$. A constant contributes only a phase. Otherwise use the Artin–Schreier covering $`Y^p-Y=H`$ for this function $`H`$. For large $`p`$ its positive pole orders are bounded and less than $`p`$. It is geometrically connected, since a function of the form $`u^p-u`$ cannot have these pole orders. The local conductor exponent at a pole of order $`j`$ is $`j+1`$ for a nontrivial additive character. The geometric extensions of degrees $`p`$ and $`p-1`$ are linearly disjoint. Hence the product character is still geometrically nontrivial with bounded conductor degree.

Now apply the classical Weil estimate for an Artin character on a curve, for example [Farashahi, Fouque, Shparlinski, Tibouchi and Voloch, Section 4, Lemma 1](https://www.normalesup.org/~tibouchi/papers/welldistributed.pdf#page=8). For a geometrically nontrivial character of conductor degree $`D`$ on a curve of genus $`g_C`$ the bound is $`(2g_C-2+D)\sqrt q`$, up to the bounded number of omitted points here. All hypotheses have been checked on the appropriate smooth model. This proves the required cancellation, and the Fourier criterion proves the three joint distribution statements.
