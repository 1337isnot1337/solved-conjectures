# Cross-orbit labels for the two outer eigenaxes

Use the setting and coordinates of the [cross-orbit argument](two-form-cross-sign-orbits.md). In particular, in a rescaled eigenbasis the joint label on a displacement is $`\mathcal L(w)=(w_x^2+w_y^2,w_z^2+w_y^2)`$, and its palette has size $J$.

Fix any origin and let $m$ count the orbits of the two independent sign changes in $x,z$ with both coordinates nonzero that contain at least three vertices of $P$. Then, for $m\ge2$,
```math
J\gg \frac{m^{16/15}}{(\log(2m))^{8/15}}.
```
The bound is uniform in the origin and the triaxial form. In particular, under a fixed triaxial joint deficit the subgroup that changes the two outer signs independently cannot have two different nonidentity signs with macroscopic matching parameters.

## From completed sign orbits to rectangles in the palette

Use one representative $(x,y,z)$ with $x,z\gt0$ per selected orbit, and let $A$ be this representative set. As in the [two-coordinate completion argument](two-form-cross-sign-orbits.md#complete-the-selected-orbits-without-enlarging-their-label-set), all relative sign choices between these representatives occur in the original vertex set. Completing the orbits to $B$ therefore adds no joint labels. The set $B$ is contained in a union of four sign images of $P$, so its coordinate projections have fibres of size at most eight.

First, if there are $s$ representatives with $x=z$, then $J\gg s^2$. Those representatives belong to the union of four sign images of $P$. At least $s/4$ belong to one image, where their $(x,y)$ coordinates are in planar convex position, since projection of the plane $x=z$ is an affine isomorphism. The boundary of their convex polygon splits into at most four chains monotone in both coordinates, by splitting the cyclic edge directions into four quadrants. Choose a chain containing a fixed fraction of the points and keep at most one point per $x$ coordinate, losing at most a factor of two. Its $y$ coordinates are a monotone function of the distinct $x$ coordinates.

For a pair on that chain use the label with the relative $z$ sign flipped. Its two coordinates are $(x-x')^2+(y-y')^2$ and $(x+x')^2+(y-y')^2$. Their difference fixes $a=xx'$. Their mean gives $x^2+x'^2+(y-y')^2$. Order the pair with $x\ge x'$, so $x'=a/x$. As $x$ grows above $\sqrt a$, the quantity $x^2+x'^2$ strictly increases and $|y-y'|$ cannot decrease, by monotonicity of the chain. Thus each such label accounts for at most one unordered pair on the chain, proving the bound. If more than half the representatives have $x=z$, this already suffices. Otherwise discard these representatives and still have at least half of them. In the remaining argument denote their number by $m$.

For each ordered pair of representatives, the four relative sign choices in $x,z$ give the four corners of an axis-aligned rectangle in the palette. Its two first coordinates and two second coordinates are
```math
u_\pm=(x\pm x')^2+(y-y')^2,\qquad
v_\pm=(z\pm z')^2+(y-y')^2.
```
Both side lengths are positive and the upper coordinates $`u_+,v_+`$ are strictly positive. A fixed palette line is heavy when it contains more than $K$ points. Discard pairs for which the top horizontal line or right vertical line of their rectangle is heavy. Each of the two line values is a nonzero squared Euclidean distance in a planar coordinate projection of $B$, with bounded projection fibre. For each direction the distance energy is $O(m^3\log(2m))$ by [Guth and Katz, Proposition 2.2](https://annals.math.princeton.edu/wp-content/uploads/annals-v181-n1-p02-p.pdf). With at most $J/K$ heavy lines in each family, Cauchy–Schwarz bounds the discarded pairs by $O((Jm^3\log(2m)/K)^{1/2})$. Take $K=C\max(1,(J/m)\log(2m))$ for a sufficiently large absolute $C$.

At least $m^2/2$ pairs remain. They give at most $JK^2$ distinct rectangles: choose the top right corner, then one corner on its horizontal line and one on its vertical line. The fourth corner is determined. Only these three chosen corners need to be nonzero labels.

## The source curve for one rectangle

The side lengths give $a=xx'\gt0$ and $b=zz'\gt0$. The difference of the two midpoint coordinates gives $c=x^2+x'^2-z^2-z'^2$. Hence every source projection onto the $xz$ plane is on the curve
```math
x^2+a^2/x^2-z^2-b^2/z^2=c,
```
whose cleared polynomial is
```math
P_{a,b,c}(x,z)=x^4z^2+a^2z^2-x^2z^4-b^2x^2-cx^2z^2.
```
The only possible positive-quadrant line component is $x=z$. The only possible irreducible conic component meeting that quadrant in an arc is $xz=a$ when $a=b$ and $c=0$. Here and below components consisting of only finitely many real points have a uniformly bounded number of such points by Bézout.

For the line claim, an axis, horizontal line or vertical line cannot be a component, by substitution. On a line $z=\mu x+\nu$ with $\mu\ne0$, the poles of the reciprocal terms in the rational equation must coincide, giving $\nu=0$. Compare the $x^2$ terms to get $\mu^2=1$. The positive-quadrant line is then $x=z$.

For a conic divisor write its polynomial as $U x^2+Vxz+Wz^2+Dx+Ez+F$. The restrictions of $`P_{a,b,c}`$ to $x=0$ and $z=0$ are $a^2z^2$ and $-b^2x^2$, respectively. If $U,W$ are both nonzero, evaluating the divisibility on these axes gives $D=E=F=0$, making the conic homogeneous and reducible over $\mathbb C$. If $U=0,W\ne0$, then $E=F=0$ and irreducibility requires $D\ne0$. The conic gives $x=-Wz^2/(Vz+D)$, which vanishes to order two at $z=0$. The term $a^2/x^2$ has a pole of order four there, inconsistent with the rational curve equation. The case $W=0,U\ne0$ interchanges the roles of the variables. Finally if $U=W=0$, then $V\ne0$. If $F\ne0$, the axis restrictions force $D=E=0$, so the conic is $xz=\text{constant}$. Substitution gives $c=0$ and the square of that constant equal to $a^2=b^2$. If $F=0$, irreducibility requires $D,E\ne0$. The formula $x=-Ez/(Vz+D)$ has a pole at a nonzero $z$, which makes the $x^2$ term blow up in the rational curve equation while the other terms stay bounded. This excludes the last case.

## Indefinite distances on the nonlinear components

Write $Q(x,z)=x^2-z^2$. For any nonlinear irreducible component $C$ of the preceding curve and any finite set of $N$ real points on $C$, there are $\Omega(N^{4/3})$ distinct values of $Q(p-q)$. We give the argument here because the metric is indefinite.

We may take $C$ absolutely irreducible and defined over $\mathbb R$. A real component that splits into distinct complex conjugate components has only a bounded number of real points at their intersections. The preceding classification excludes every translated Lorentz hyperbola $`Q(w-w_0)=c_0\ne0`$ and every line from consideration in this step. For any fixed $p$, the function $Q(w-p)$ on $C$ is nonconstant. For every value it has only $O(1)$ inverse images, by Bézout with a conic or with the two null lines of the zero level.

The group of affine isometries of $Q$ preserving $C$ has at most four elements. There is no nonidentity translation in it, since the iterates of any such translation would put an infinite part of a line on $C$. In null coordinates, where $Q$ is a product of the coordinates, a linear isometry has the form $(u,v)\mapsto(\lambda u,\lambda^{-1}v)$ or such a map followed by swapping the coordinates. In the nonswapping case with $\lambda\ne\pm1$, the affine map has a fixed point. Translate it to the origin. The square of the linear map sends any defining irreducible polynomial to a scalar multiple of itself, so all its nonzero monomials have the same exponent difference. Indeed the monomial $u^iv^j$ scales by $\lambda^{2(i-j)}$. Such a polynomial factors as a monomial times a polynomial in $uv$. Irreducibility leaves only a coordinate line or $uv=\text{constant}$, both excluded. Thus the nonswapping class has at most two elements, since each allowed linear part has at most one affine representative by the translation bound. The swapping class is a coset and also has at most two.

Take a point set $X\subset C$ and count equalities $Q(a-q)=Q(b-r)$ for $(a,b),(q,r)\in X\times X$. Call a pair $(a,b)$ exceptional if $T(a)=b$ for one of the affine isometries preserving $C$. The $O(|X|)$ exceptional pairs on each side contribute only $O(|X|^2)$ equalities, because for each pair, fixing one point on the other side leaves at most a constant number of its partners.

For a nonexceptional pair $(a,b)$ consider the complex equality locus in $C\times C$ of $(q,r)$ satisfying $Q(q-a)=Q(r-b)$. If several such loci share a curve component, both projections of that component are nonconstant. Otherwise one coordinate point is fixed and the other is confined to a single level of a nonconstant $Q(w-p)$. Among pairs defining that component the $a$ points are distinct, and the $b$ points are distinct. For example if the same $a$ were paired to distinct $b,b'$, subtracting their equations would constrain the full second projection to a line. If more than $\deg C$ pairs define the component, choose three with noncollinear $a$ points. Subtract their equations in pairs. This gives two linear equations that solve for $q$ as an affine function of $r$. The map is invertible since a rank below two would make the first projection lie on a line. Equivalently $r=T(q)$ for an invertible real affine map $T$ preserving $C$.

The equation $Q(q-a)=Q(T(q)-b)$ then holds on $C$. If $\deg C\ge3$, its difference polynomial must vanish identically, as it has degree at most two. If $C$ is the conic $`xz=c_1\ne0`$ from the classification, the affine map preserves that conic. Comparing leading factors of its defining equation shows its linear part is diagonal or antidiagonal. In this case the same difference polynomial has no $xz$ term, whereas every nonzero multiple of $`xz-c_1`$ of degree at most two has one. Again the difference vanishes identically. Its quadratic and linear parts imply that $T$ is a $Q$-isometry and $T(a)=b$. This contradicts the nonexceptional choice. Thus more than $\deg C$ of the remaining loci have no common curve component. Their intersection is finite and uniformly bounded by Bézout, using the equations of $C\times C$ and the fixed number of quadratic distance equations.

Keep a fixed positive fraction of $X$ on one graph branch of $C$, writing a graph point using just its first coordinate. Such branches are bounded in number by the degree, after cutting at singularities, vertical critical values, and zeros of the leading coefficient in the vertical variable. The equality relation on the two sets of pairs is then a semialgebraic bipartite graph in two real coordinates on each side. Its description complexity is uniformly bounded, by quantifier elimination on the bounded-degree branch and distance equations. A branch can be identified by its index among the real roots in the vertical fibre on one of the intervals. Deleting the exceptional pairs means choosing subsets of vertices of this graph. The finite-common-intersection bound shows that the remaining graph is $`K_{k,k}`$-free for some absolute $k$. Apply the planar semialgebraic incidence theorem of Fox–Pach–Sheffer–Suk–Zahl, which bounds its edges by $O(|X|^{8/3})$. The exceptional bound gives the same order for all equalities on the branch. Cauchy–Schwarz on the branch's $\Omega(|X|^2)$ ordered pairs gives $\Omega(|X|^{4/3})$ distinct values, also a lower bound for the original set. [Fox–Pach–Sheffer–Suk–Zahl, Theorem 1.1](https://doi.org/10.4171/JEMS/705), [Basu–Pollack–Roy, *Algorithms in Real Algebraic Geometry*](https://doi.org/10.1007/3-540-33099-2).

## Finish the rectangle count and apply it to macroscopic signs

For one fixed rectangle all the source projections lie on $`P_{a,b,c}=0`$, and none lies on $x=z$ by the earlier deletion. There are only boundedly many remaining components. On each nonlinear component the distinct $Q$-values are differences of the two coordinates of joint labels realized in $B$. There are at most $J+1$ such values counting zero. The indefinite distance bound proves that there are $O(J^{3/4})$ source projections per rectangle. Each has bounded fibre, and its target projection is uniquely $(a/x,b/z)$ with another bounded fibre. Thus
```math
m^2\ll JK^2 J^{3/4}.
```
As in the middle-axis argument, if $(J/m)\log(2m)\le1$ this gives $J\gg m^{8/7}$, and otherwise it gives $J\gg m^{16/15}/(\log(2m))^{8/15}$. This proves the outer-axis bound.

If two different nonidentity signs in the outer-axis subgroup had macroscopic matching parameters, the [simultaneous triangle argument](two-form-sign-compositions.md#retain-only-the-parameters-that-can-supply-cubic-triangle-counts) would give their two maps a common domain of size $\Omega(n)$. They are commuting involutions by [anchor isolation](two-form-sign-orbits.md#a-large-overlap-isolates-one-parameter-for-its-linear-part), and averaging the generated affine group gives a common fixed point. Relative to this point they act as the two-coordinate sign subgroup. Outside the two fixed coordinate planes, every vertex of the common domain yields at least three distinct orbit members in $P$. The planes contain $O(\sqrt n)$ vertices by the nonscalar layer bound. This would give linearly many three-of-four orbits, contradicting the superlinear estimate. The other rank-two subgroup types and the intermediate affine matches remain open in this argument.
