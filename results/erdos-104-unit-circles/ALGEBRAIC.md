# Three-rich unit circles on algebraic sets

**Written proof, 11 December 2026.** This is a partial result toward [Erdős 104](https://www.erdosproblems.com/104). See the [source screen](SOURCES.md) and [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1355).

## The estimate

Let $`P`$ be a set of $`n\ge 1`$ real planar points on the zero set of a nonzero polynomial of degree $`D\ge 1`$. Write $`U(P)`$ for the number of distinct unit circles that contain at least three members of $`P`$. Then

```math
 U(P) \ll_D n^{12/7}, \qquad U(P) \ll D^{39/2} n^{11/6}. \tag{1}
```

The second implicit constant is absolute. The degree exponent is a convenient uniform bound. We allow reducible and singular curves.

We consider triples of sites on the same unit circle, with its center $`q`$ varying in the plane. The three scalar parameters of the sites lie on algebraic surfaces. To use an incidence theorem one must exclude local changes of the three parameters that make their sum zero. The obstruction here comes from following one site to a tangency while keeping the other two sites regular. A permutation argument is needed when the sites lie on the same curve.

All algebraic geometry in the proof is over $`\mathbb C`$. The dot product and squared distance extend **bilinearly**. Real points enter both in the preliminary count and in choosing a supporting component with a suitable tangency.

## 1. An obstruction to local addition

This is a version on a smooth model of the boundary obstruction studied by [Makhul, Theorem 2.4 and Proposition 2.5](https://arxiv.org/pdf/2607.03366v2#page=4). We give the argument because the divisor here can be complex and the projected surface can be singular at its image.

Let $`S`$ be an irreducible algebraic surface, with rational functions $`t_1,t_2,t_3`$ that are algebraically independent in pairs. Suppose that on some complex open patch of the smooth locus there are holomorphic functions with nonvanishing derivatives such that

```math
 f_1(t_1)+f_2(t_2)+f_3(t_3)=0.
```

At a generic point of any smooth divisor on a smooth model of $`S`$ where **each** $`t_i`$ is finite and nonconstant along the divisor, the three forms $`dt_i\wedge dt_j`$ must have the same order of vanishing.

Indeed, consider the nonzero rational function

```math
 R=\frac{dt_1\wedge dt_2}{dt_3\wedge dt_2}.
```

On the patch it is $`-f_3'(t_3)/f_1'(t_1)`$. Expand the rational differential $`dR/R`$ in the basis $`dt_1,dt_3`$ as $`A\,dt_1+B\,dt_3`$. Locally $`A`$ depends only on $`t_1`$, and $`B`$ only on $`t_3`$. Hence the rational identities $`dA\wedge dt_1=dB\wedge dt_3=0`$ hold on the surface. In characteristic zero this says $`A`$ is algebraic over $`\mathbb C(t_1)`$ and $`B`$ over $`\mathbb C(t_3)`$. For example, algebraic independence of $`A,t_1`$ would make them a separating transcendence basis, with independent differentials.

Along the proposed divisor every nonzero rational function of $`t_1`$ has valuation zero, since $`t_1`$ is nonconstant there. A monic equation over $`\mathbb C(t_1)`$ therefore rules out a pole of $`A`$. The same holds for $`B`$. Thus $`dR/R`$ is regular at a generic point of this divisor. In a local parameter $`s`$, writing $`R=s^k u`$ with $`u`$ a unit shows that the residue is $`k`$, so $`k=0`$. Permuting indices proves the assertion. This argument only continues rational identities. No global continuation of the $`f_i`$ is assumed.

In particular, the following local behavior is impossible. In coordinates $`s,v`$ the projection to a base plane is $`(s,v)\mapsto(s^2,v)`$. The first parameter has nonzero $`s`$-derivative along $`s=0`$, and the other two come from regular functions on the base. All three vary along $`s=0`$. Then $`dt_1\wedge dt_2`$ is generically nonzero there, whereas $`dt_3\wedge dt_2`$ vanishes.

## 2. The incidence cover of a site curve

Let $`C`$ be a complex irreducible plane curve defined over the reals with a smooth real arc. Use isotropic coordinates $`a=x+iy`$ and $`b=x-iy`$ on the site plane and $`z,w`$ on the plane of centers. On the smooth projective normalization of $`C`$, both $`a,b`$ are nonconstant, of the same degree $`e`$ by conjugation. The equation for a site on the unit circle about $`q`$ is

```math
 (z-a)(w-b)=1. \tag{2}
```

The incidence surface is irreducible, since the affine part with finite sites is a product of the curve with the punctured line parametrized by $`z-a`$. For generic $`q`$ there are $`2e`$ sites counted without multiplicity. Indeed, the left side of (2) minus 1 has poles of total order $`2e`$ for generic $`z,w`$, adding pole orders even at a common pole. The zeros are generically simple by separability. The projection to $`q`$ is dominant, as is also seen by taking a radial direction not perpendicular to the tangent at a smooth site.

We record the exceptional behavior explicitly. After clearing the poles on the normalization, a point where exactly one of $`a,b`$ has a pole can lie over just an isotropic line in the base. A common pole contributes no finite $`q`$. A fixed finite exceptional site, for instance a singularity of the plane curve, contributes only its unit circle of possible centers. An entire component in a fiber requires $`C`$ to be the unit circle about that one center. Off these exceptions, local branches are ordinary intersections, with ramification only at tangency. The normalized projective curve ensures that no other branches disappear at a finite base point.

If $`e=1`$, the coordinate $`b`$ is a fractional linear function of $`a`$. The curve is a real line or a circle, since its equation is a linear combination of $`ab,a,b,1`$ and it has a real arc. Conversely these two types have $`e=1`$.

### Two distinct sheets on the same curve

For $`e\ge 2`$ the monodromy of (2) is transitive on ordered pairs of different sheets. Here and below, one may delete further proper algebraic subsets of the base when working with these covers.

To see this, choose two distinct sites $`p,p'`$ on $`C`$. Put $`h=p'-p`$ and $`d=h\cdot h=(a'-a)(b'-b)`$. Away from $`d=0,4`$, the possible centers are

```math
 q=\frac{p+p'}{2}+\lambda Jh,\qquad
 \lambda^2=\frac{4-d}{4d},
```

where $`J`$ is rotation by a right angle. This quadratic extension of the function field of $`C\times C`$ is irreducible. Over a generic $`a`$ there are $`e`$ distinct sites, with distinct $`b`$ values. Thus there is an off-diagonal divisor $`a'=a`$ with $`b'\ne b`$. At its generic point $`a,a'`$ are local coordinates, so $`d`$ has a simple zero and the displayed quotient has odd valuation.

This accounts for all dominating ordered pairs. Distinct sites with $`d=0`$ have no common center by (2), and $`d=4`$ forces the midpoint, so these pairs give at most a one-dimensional set of centers. Here $`d`$ is nonconstant on $`C\times C`$, as seen from the diagonal and the nonconstant coordinates. The ordered-pair cover over a suitable open set is therefore irreducible. Its complex smooth locus is connected, so path lifting permutes the ordered pairs transitively. Restriction to a nonempty Zariski open set preserves this irreducibility.

## 3. A tangency with just two coalescing sheets

Consider up to three different supporting curves as in Section 2. We first treat the case where at least one is neither a line nor a circle. Only the curves of this last, nonlinear noncircular type enter the following choice.

Take a generic real unit direction $`u`$. On each such curve take **all complex** smooth sites whose tangent is perpendicular to $`u`$. These form a finite nonempty set for a generic direction. The map from the curve to its normal direction is nonconstant for a nonlinear curve, so it is generically finite and unramified. Among the sites choose $`p`$ maximizing $`\Re(p\cdot u)`$, and call its curve $`C`$. The important consequence is that $`p+2u`$ cannot be another such site. At generic directions the chosen site lies on just one component and has just one branch.

Vary $`u`$ locally on the complex unit circle and continue the branch $`p(u)`$. The curve traced by

```math
 q(u)=p(u)+u \tag{3}
```

is nonconstant and is neither a line nor a circle. In fact its tangent, where defined, is perpendicular to $`u`$, since both derivatives on the right are. A constant $`q`$ would make $`C`$ a unit circle. A straight line would give a fixed normal. A circular image would give $`q=o+r u`$ for a constant center $`o`$ and a constant signed radius $`r`$, forcing $`p`$ to be constant or circular. The same derivative argument rules out an isotropic line. We may avoid isolated stationary points.

At a generic point of (3) there is no second tangency, either on $`C`$ or on another supporting curve. To justify this generic assertion, the loci of possible tangencies are images of the algebraic normal correspondences $`q=p+u`$, $`u\cdot u=1`$, $`u`$ perpendicular to the tangent. There are finitely many irreducible images. Different image curves meet only at finitely many points, which can be excluded in the initial choice of direction. If another tangency moves along the same image, its unit normal must be $`u`$ or $`-u`$ since it is perpendicular to that image. Its site is $`p`$ or $`p+2u`$. The first is the chosen branch and the second was excluded by maximality. Lines and circles have only linear, circular or point images, so they add no such tangency. This also explains why maximization over complex sites for one generic real direction suffices. The exceptional directions are a finite algebraic set, and an alternative branch over the same generic image would already occur at that chosen direction.

The exceptional images listed in Section 2 are avoided generically as well. The projection has an ordinary simple branch here. In local coordinates consisting of a curve parameter $`t`$ and an independent unit vector $`v`$, the map is $`(t,v)\mapsto p(t)+v`$. Its Jacobian is, up to a unit, $`p'(t)\cdot v`$. At the tangency it vanishes simply in the angular variable because $`p'(t)`$ is a nonzero multiple of $`Jv`$. The critical curve maps immersively by (3). Taking one target coordinate as a source coordinate, the remaining function therefore has a simple critical point in the transverse variable. Subtracting its critical value and taking the square root of the nonzero analytic factor gives the local model $`(s,v)\mapsto(s^2,v)`$. Its kernel varies the site to first order, since a variation of the unit vector alone does not lie in the kernel.

A small loop around this image swaps exactly two sheets of $`C`$ and fixes all the other sheets, including every sheet of every other curve. By ordered-pair transitivity, conjugating this loop in the joint monodromy gives **every transposition on $`C`$ alone**. Thus one may permute the sheets of $`C`$ arbitrarily without moving any sheet on another supporting curve.

## 4. Applying the obstruction to triples

Select three supporting components, allowing repetitions. Remove the following elementary cases before counting.

* For different parallel lines at distance 2, any unit circle meeting both has its center on their midline and is tangent to both. Each selected site on the first line gives at most one possible center. The same holds for concentric circles whose radii differ by 2, by equality in the triangle inequality. We can set aside at most $`O(D^2 n)`$ such centers over all component pairs.
* A center whose unit circle is itself a component accounts for just one circle. Set aside all such centers.

Consider a component of the variety of triples of pairwise distinct sites with common center $`q`$ that dominates the base plane. On its generic sheets each pair of sites varies independently. Indeed, once two different sites are given, there are at most two centers and, away from the exceptional centers just removed, finitely many choices of the third site. Thus the map to the product of the two site curves has two-dimensional image. Any nonconstant linear coordinate on each site curve gives three rational parameters independent in pairs.

Suppose first that some supporting curve is neither a line nor a circle. Choose $`C`$ as in Section 3. It has at least four sheets and occurs at most three times in the triple. Within the chosen irreducible component we can therefore arrange that exactly one selected sheet is in the coalescing pair. In detail, over a common unbranched open set the component corresponds to an orbit of ordered triples. Move a triple to a point near the simple branch value. The independent symmetric group on $`C`$ maps the selected labels to distinct sheets, one in the coalescing pair and the rest outside it. The resulting triple is still in the orbit.

If every supporting curve is a line or circle, a component occurring three times is impossible generically since it has only two sheets. Choose a supporting curve that occurs just once. For a line, take either parallel offset at distance 1. For a circle of radius $`r`$, take the outer concentric circle of radius $`r+1`$. These images give simple branches by the same local calculation. Another supporting curve can share the chosen branch image only if it coincides with this component or is one of the pairs set aside above. The chosen image is neither an isotropic line nor a unit circle, so the other sheets are regular at its generic point. Here both sheets of the chosen component coalesce and exactly one is selected.

In either case the triple has the local model of Section 1. Indeed, the two regular sites are holomorphic functions of the base coordinates, and adjoining them to the selected ramified site gives a smooth local sheet with the same simple branch. Every selected site varies along the branch image, since a constant site would confine the image to a unit circle. Any nonconstant linear coordinate on its curve also varies there, and the chosen coordinate of the ramified site has nonzero transverse derivative generically by separability. Section 1 rules out a local additive relation anywhere on the component.

## 5. Counting

Factor the supporting polynomial over $`\mathbb C`$ without multiplicities. Real points on components not fixed by conjugation lie on intersections with their conjugates. Real points on real components without a smooth real arc are singular. These account for $`O(D^2)`$ sites by Bézout, using a nonzero partial derivative for the singular points. Circles witnessed using one of these sites number $`O(D^2 n)`$ because a pair of distinct sites determines at most two unit circles. We may also discard the finitely many intersections and singular sites of the remaining components at the same cost.

Choose a real linear coordinate that is injective on the finite set and nonconstant on each surviving curve. Work in eight affine coordinates, the two coordinates of each of three sites and of the center. The three site equations have degrees at most $`D`$ and the three distance equations have degree 2. Restrict to distinct sites on the surviving components, omitting the exceptional centers and the pairs set aside in Section 4. This restriction can be implemented by Zariski open conditions after discarding the site intersections, so all components retained have total degree at most $`8D^3`$ by the affine Bézout inequality. Every remaining fiber over the base plane is finite. Thus every component has dimension at most two, and every two-dimensional one dominates the base.

Project to the three chosen scalar parameters. Linear projection does not increase degree of the image closure. Zero- or one-dimensional components give $`O(D^3 n)`$ parameter triples altogether, by slicing each nonconstant image curve in a coordinate that varies on it. A two-dimensional component projects onto a dense subset of an irreducible hypersurface $`F=0`$. Each variable occurs in $`F`$ by pairwise independence. The analytic alternative of [Raz, Sharir and de Zeeuw, Theorem 1.1](https://arxiv.org/pdf/1504.05012#page=2) would pull back from a generic point to the local relation excluded above. Its counting alternative therefore bounds the number of triples on this image by

```math
 O\big((\deg F)^{13/2}n^{11/6}\big).
```

Summing over the images and using $`\sum\deg F\le 8D^3`$ yields the explicit bound in (1). The parameters identify the sites, and three distinct real points on a circle determine it uniquely. We have thus counted enough triples to bound the number of distinct circles, even if some circles have many more witnesses.

For fixed degree, the complex Cartesian-product power saving just proved also excludes the additive and cylindrical alternatives of [Solymosi and Zahl, Theorems 1.3 and 1.4](https://arxiv.org/pdf/2211.13294#page=2). Their discussion after Theorem 1.3 gives quadratic complex grids in either of those exceptional cases. The real sets of scalar parameters therefore satisfy the improved bound $`O_D(n^{12/7}+n^{3/2})`$ on each surface by Theorem 1.4. There are only $`O_D(1)`$ surfaces, proving the first bound in (1).

## Covering by many curves

Suppose $`P`$ is covered by $`m`$ curves of individual degree at most $`d`$, with $`1\le m\le n`$. Assign each site to one of the curves and partition each assigned set into blocks of size at most $`\lceil n/m\rceil`$, using at most $`2m`$ blocks altogether. The union of any three blocks, repetitions allowed, is supported on a curve of degree at most $`3d`$. Applying (1) and summing gives

```math
 U(P)\ll_d m^{9/7} n^{12/7}.
```

In particular, $`m=o(n^{2/9})`$ suffices for the original little-oh estimate. This still holds if $`o(n)`$ sites lie outside the cover, by the same pair count. There is no deduction here that arbitrary near-quadratic configurations have such covers.
