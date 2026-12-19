# Two supported sites and a free third site

**Research draft, 11 December 2026.** This strengthens the scope of the [algebraic-support estimate](ALGEBRAIC.md) toward [Erdős 104](https://www.erdosproblems.com/104). The exponent in that estimate is better when all three sites are supported.

## Statement

Let $`R,S,P\subset\mathbb R^2`$ each have at most $`n`$ points. Suppose $`R,S`$ lie respectively on real algebraic curves of degrees at most $`D`$. The curves can coincide. Impose **no** condition on $`P`$. Count distinct unit circles admitting three pairwise distinct sites $`r\in R`$, $`s\in S`$, $`p\in P`$. For every $`\epsilon>0`$ the number is

```math
 O_{D,\epsilon}\big(n^{15/8+\epsilon}\big). \tag{1}
```

In particular, among the unit circles spanned by an arbitrary set of $`n`$ sites, this bounds those passing through at least three sites of which **at least two** are on a specified bounded-degree curve. Equivalently, in the dual formulation with unit circles centered at the sites, only two of the three families need have algebraically constrained centers.

The method is to count ordered pairs of witnesses with the same $`r`$. For fixed $`p,p'`$ the two sites $`s,s'`$ trace a curve after projection to scalar parameters. The key is that generically this curve determines $`p,p'`$ up to bounded ambiguity. An infinitesimal variation preserving the trace would have to keep $`r`$ moving regularly at every position where $`p`$ is antipodal to $`s`$. These positions force the variation of $`p`$ to vanish.

## 1. The trace

Work over $`\mathbb C`$ with the bilinear dot product, write $`d(x,y)=(x-y)\cdot(x-y)`$, and let $`J`$ be rotation by a right angle. As in [the preliminary reductions](ALGEBRAIC.md#5-counting), we can discard $`O_D(1)`$ exceptional real sites at cost $`O_D(n)`$ circles and sum over pairs of irreducible complex support curves $`A,B`$ defined over the reals with smooth real arcs. They contain $`r,s`$, respectively. Also omit centers for which the unit circle is itself $`A`$ or $`B`$. Choose a real linear coordinate $`u`$ nonconstant on $`B`$ and injective on the finite set of second sites, and another $`t`$ nonconstant on $`A`$.

For $`p,p'`$ in the complex plane consider

```math
\begin{aligned}
&r\in A,\quad s,s'\in B,
\\ &d(r,q)=d(s,q)=d(p,q)=1,
\\ &d(r,q')=d(s',q')=d(p',q')=1.
\end{aligned} \tag{2}
```

In each row of distance equations require three distinct sites and retain the center exclusions above. The trace is the image in $`\mathbb C^2`$ with coordinates $`(u(s),u(s'))`$. For fixed $`p,p'`$ there are boundedly many choices given $`r`$. Indeed two distinct sites give at most two centers and each remaining site lies in a proper circle intersection. Conversely, given $`u(s)`$ alone, there are boundedly many $`s`$, then $`q`$, then $`r`$, then the other variables. The same applies to $`u(s')`$. Thus the trace closure consists of curves and isolated points, with all degrees, counts and fiber sizes bounded in terms of $`D`$. Both coordinates vary on every curve component.

**Trace lemma.** Outside a proper algebraic subset $`E\subset\mathbb C^2\times\mathbb C^2`$ of bounded complexity, each irreducible trace curve occurs for at most $`O_D(1)`$ parameter pairs outside $`E`$. Their coefficient points belong to an algebraic family of dimension at most four and bounded complexity.

We first prove the essential assertion at independent generic $`p,p'`$. Sections 2 and 3 apply to each curve component and any lift of it in (2).

## 2. Keeping all antipodal directions on one component

In one row of (2) first omit $`p`$. Let $`T`$ be an irreducible component of the triples $`(r,s,q)`$ dominating the center plane. Such a component is generically finite over that plane. It dominates both incidence surfaces $`(q,s)`$ and $`(q,r)`$, since these are irreducible of dimension two and the remaining site has finite choices. These surfaces are products of a curve with the affine unit circle. The image in $`A\times B`$ is also dense since distinct sites give finite center choices.

Adjoin $`p`$ on the unit circle about $`q`$ to obtain $`X`$. Before removing coincidences it is the product of $`T`$ and an affine unit circle. It dominates the $`p`$-plane. For generic $`p,p'`$ a one-dimensional lift in (2) has $`r`$ varying. Its first row comes from a dominant $`T`$ as above. Indeed a lower-dimensional component with $`q`$ restricted to a curve or a point has dimension at most one before adjoining $`p`$, so has at most finite fiber over generic $`p`$ afterwards.

We need the generic fiber of $`X\to\mathbb C^2_p`$ to be **geometrically irreducible**, even when $`T`$ has many sheets over a center. Consider two copies of $`X`$ with the same $`p`$. Over independently generic points of $`T\times T`$ with centers $`q_1,q_2`$ the two choices of $`p`$ are

```math
 p=\frac{q_1+q_2}{2}+\lambda J(q_2-q_1),
 \qquad \lambda^2=\frac{4-d(q_1,q_2)}{4d(q_1,q_2)}.
```

The discriminant is nonsquare on $`T\times T`$. In isotropic coordinates $`z=x+iy,w=x-iy`$ for the centers, take $`z_1=z_2`$ and $`w_1\ne w_2`$. Both centers can be chosen in the open set of the plane over which the map from $`T`$ is finite étale. The pullback of this divisor has multiplicity one there and $`d(q_1,q_2)`$ has a simple zero. Thus the displayed quotient has odd valuation.

There is therefore just one four-dimensional component of the fiber product. Indeed over distinct centers the choices are finite, and over equal centers the dimension is at most three since $`T`$ has finite fibers there. If the geometric generic fiber over $`p`$ had several irreducible components, its square would have two nonempty Galois-stable groups of components, those pairing equal components and those pairing different components. This would give at least two components of dimension four over the original base. This proves the claimed geometric irreducibility. Removing dense-open exceptions does not change it.

Now impose $`p=2q-s`$ on $`X`$. At a generic $`p`$ this gives **all** $`s\in B`$ with $`d(p,s)=4`$, with at least one lift for each. In fact $`T`$ dominates $`(q,s)`$, and the latter incidence surface maps generically finitely to $`p=2q-s`$. A proper exceptional set in this surface misses generic $`p`$. By the same pole count as for [unit radius](ALGEBRAIC.md#2-the-incidence-cover-of-a-site-curve), radius 2 gives $`2e_B\ge2`$ distinct intersections, where $`e_B`$ is the degree of the isotropic coordinate on $`B`$. At least two directions $`p-s`$ are linearly independent. Failure could only occur for two antipodal intersections on that radius-2 circle. Pairs in $`B\times B`$ at squared distance 16 have dimension at most one and their midpoints cannot fill the plane.

At these lifts $`r`$ is generic on $`A`$ over the original constants, since the antipodal locus is parametrized by $`T`$. In particular, we can use $`t=t(r)`$ as a local parameter. The identities

```math
 (r-q)\cdot J(s-q)\ne0,\qquad (r-q)\cdot r_t\ne0,\qquad r_t=\frac{dr}{dt}
 \tag{3}
```

hold there. For the first, the two unit vectors would otherwise be equal or opposite, excluded by distinctness and the dominance over $`A\times B`$. For the second, tangency is nongeneric in $`(q,r)`$. These arguments also show that the antipodal lifts survive the distinctness exclusions.

## 3. A trace cannot stay fixed under an infinitesimal motion

Let $`K`$ be an algebraic closure of $`\mathbb C(p,p')`$ with the four parameter coordinates algebraically independent. Take a trace curve over $`K`$, let $`L`$ be the subfield of $`K`$ generated over $`\mathbb C`$ by its normalized defining coefficients, and suppose $`\mathop{\mathrm{trdeg}}_{\mathbb C}L<4`$. In characteristic zero there is a derivation $`\partial`$ of $`K`$ killing $`L`$ with at least one of $`\partial p,\partial p'`$ nonzero. Choose a transcendence basis over $`L`$, differentiate in one member, and extend algebraically.

Extend the derivation to the function field of the trace by making both coordinates of its generic point constant. This is well defined since its equation has coefficients in $`L`$. Extend further to the finite lift in (2). Both $`s,s'`$ are then constant for the derivation by finiteness of their scalar projections. Write $`a=\partial p`$ and $`a'=\partial p'`$.

Differentiating the three unit equations in the first row gives

```math
 \partial t=
 \frac{(r-q)\cdot J(s-q)}{(r-q)\cdot r_t}
 \frac{(p-q)\cdot a}{(p-q)\cdot J(s-q)}. \tag{4}
```

Indeed $`\partial q`$ is a multiple of $`J(s-q)`$, with multiplier the second factor by the equation for $`p`$. The primed row gives the identical expression for $`\partial t`$ with $`q,s,p,a`$ replaced by $`q',s',p',a'`$.

Consider the smooth projective models of the one-row curves and of the chosen lift. The latter maps onto each one-row model by nonconstancy of $`r`$ and Section 2. At any antipodal point of the first row considered there, choose a point above it on the lift. The primed expression is regular at this point. To see this, the coefficients of $`a'`$ in that expression are rational functions on the primed one-row curve defined over the algebraic closure of $`\mathbb C(p')`$. Their finitely many possible poles have $`t`$ values algebraic over $`\mathbb C(p')`$ or infinite. The unprimed antipodal $`t`$ is finite, algebraic over $`\mathbb C(p)`$ and transcendental over $`\mathbb C`$, hence transcendental over $`\mathbb C(p')`$ by independence. The entries of $`a'`$ are constants in $`K`$ with respect to the curve valuation.

The first factor in (4) is a unit by (3). The last denominator vanishes there and is generically nonzero, since the two distinct sites can only be antipodal at finitely many positions for generic $`p`$. Consequently $`(p-q)\cdot a=0`$ at every such point, since a pole could not disappear upon finite pullback. The two independent directions give $`a=0`$. Interchanging rows gives $`a'=0`$, a contradiction. Thus every trace curve at generic parameters has coefficient field of transcendence degree four.

## 4. Uniformity and real traces

Here are details passing from generic parameters to a bounded exceptional set. In the disjoint union of projective coefficient spaces for degrees up to the Bézout bound, record $`(p,p',F)`$ when $`F`$ is irreducible of the indicated degree and its zero set is a curve component of the trace closure. This is a constructible relation of bounded complexity, uniformly in the input curves. For clarity, after choosing a coefficient chart, irreducibility is tested by excluding factorizations of bounded degrees. To recognize a component it suffices that more than the product of the degree of $`F`$ and a bound for the total trace degree are distinct trace points on $`F`$. Bézout, including the possible isolated points in that total bound, justifies the test. Conversely an image dense on a component supplies arbitrarily many such points. The test uses a bounded number of quantified coordinates in polynomial equations and inequations of bounded degrees.

All uses of bounded complexity here follow from elimination over algebraically closed fields in fixed format. One may keep the coefficients of $`A,B,t,u`$ as variables during quantifier elimination and specialize afterwards. A bounded Boolean combination of polynomial conditions has closure of bounded total degree by splitting into locally closed pieces and applying Bézout.

The projection to $`(p,p')`$ has bounded finite fibers. Its relation therefore has dimension at most four. On any part dominating the parameter space the projection to $`F`$ is generically finite by Section 3. Remove parameter pairs belonging to nondominant parts and those occurring in a positive-dimensional fiber over $`F`$. Their projection has closure of dimension at most three. Equivalently, choose a uniform bound for finite fibers over $`F`$ by the preceding elimination and degree argument, and remove pairs on fibers exceeding that bound. This last test is again of bounded format. Taking a hypersurface containing the removed set proves the trace lemma, with $`E`$ allowed to be such a hypersurface.

For the real application, a non-real irreducible component, meaning one not invariant under conjugation, has only boundedly many real points by intersection with its conjugate. For the rest use real coefficient representatives. The closure of the coefficient family has dimension at most four and bounded degree, and can be taken conjugation invariant. This supplies bounded complexity in the sense of [Sharir and Zahl, Definition 3.1](https://arxiv.org/pdf/1604.07877#page=13). If its real dimension is smaller, one may enlarge it to dimension four by adjoining a projective four-plane in a sufficiently large coefficient space.

## 5. Counting with the exceptional pairs

Choose one ordered witness for each circle under consideration, summing separately over the boundedly many assignments of $`A,B`$. For fixed $`r,p`$ there are at most two selected witnesses, since they have distinct centers.

Choose a nonzero polynomial $`G(p,p')`$ of bounded degree vanishing on $`E`$. The $`p`$ for which $`G(p,\cdot)`$ is identically zero are on a bounded-degree curve, by taking a nonzero coefficient polynomial. First set aside all these free sites. From the remaining $`P`$ repeatedly remove the sites on any curve of degree at most the bound for $`G`$ containing more than $`n^{7/8}`$ remaining sites. This removes at most $`n^{1/8}`$ further groups. Complex polynomial zero sets on real sites may be replaced by the zero set of a nonzero real or imaginary part. For each group, including the initial exceptional group, the union of its sites with $`R,S`$ is on a curve of degree $`O_D(1)`$. By the [three-supported-site bound](ALGEBRAIC.md) their total cost is

```math
 O_D\big((1+n^{1/8})n^{12/7}\big)=O_D(n^{103/56}).
```

Let $`M`$ be the remaining witness count. The number of ordered pairs of witnesses sharing $`r`$, including the diagonal, is at least $`M^2/n`$ by Cauchy–Schwarz. At most $`2Mn^{7/8}`$ of these have $`G(p,p')=0`$, by the removal and the two-center bound for fixed $`r,p'`$.

For the other pairs use incidences of the at most $`n^2`$ points $`(u(s),u(s'))`$ with the $`O_D(n^2)`$ trace curves. Isolated points and non-real components cost $`O_D(n^2)`$ in total. All multiplicities are bounded by Section 1 and the trace lemma. Deduplicate the real irreducible curves. [Sharir and Zahl, Theorem 1.3](https://arxiv.org/pdf/1604.07877#page=14), with family dimension four, bounds their incidences with $`m`$ points and $`l`$ curves by

```math
 O_{D,\epsilon}\left(m^{1/2}l^{7/8+\epsilon}
                  +m^{2/3}l^{2/3}+m+l\right).
```

Consequently

```math
 M^2/n\ \le\ 2Mn^{7/8}+O_{D,\epsilon}(n^{11/4+2\epsilon}).
```

Either the first or the second term accounts for at least half the left side. In both cases $`M=O_{D,\epsilon}(n^{15/8+\epsilon})`$. Adding the discarded circles proves (1).

The proof still uses two supported sites. If the second site is unrestricted, the scalar projection there no longer has finite fibers on the support and the plane trace argument breaks down.
