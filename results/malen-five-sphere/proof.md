# A two-sphere of measurable chromatic number five

Greg Malen asks in [Section 5 of *Measurable Chromatic Number of Spheres*](https://arxiv.org/pdf/1412.2091v1#page=8) whether any round two-sphere has measurable chromatic number exactly five for unit chord length. The answer is **yes**.

**Theorem.** For some $`\epsilon>0`$,

```math
 \chi_{\mathrm m}(S^2(r))=5
 \qquad\big(1/\sqrt3-\epsilon\lt r\le1/\sqrt3\big).
```

In particular one can take $`r=1/\sqrt3`$. More generally, if $`r\ge1/\sqrt3`$ and $`r\ne1/\sqrt2`$, any four unit-distance-independent Borel sets on $`S^2(r)`$ leave a set of positive area uncovered. Here and below we allow a colour class to be empty. Measurability is with respect to completed surface area. The proof does not determine whether four arbitrary colours suffice at the displayed radius. Lean [verifies the theorem](README.md#verification) by a variant of this argument.

The upper bound of five at $`1/\sqrt3`$ is due to Straus, as [Simmons records on pages 473–474](https://doi.org/10.1017/S1446788700019315). Malen's Theorem 1.1 gives the lower bound of five for many larger radii. At the radius needed here each point on a circle of unit-distance neighbours has exactly one neighbour on that circle, its antipode there. Two colours work on one such circle. We show that a positive-length family of these circles cannot all use just two colours. This gives enough control of the colours around **every** point of the sphere to rule out four.

## 1. The two steps

Normalize to the unit sphere $`S^2`$ with area probability. For $`r\ge1/\sqrt3`$ and $`r\ne1/\sqrt2`$, the forbidden chord and its dot product are

```math
 d=1/r,\qquad b=1-\tfrac12d^2\in[-1/2,1)\setminus\{0\}.
```

Write $`\rho=\sqrt{1-b^2}`$. For $`p\in S^2`$, let

```math
 C_p=\{y:p\cdot y=b\},\qquad
 y_p(t)=bp+\rho u_p(t),\qquad
 u_p(t)=e_1\cos t+e_2\sin t
```

with $`e_1,e_2`$ an orthonormal frame of $`p^\perp`$. The forbidden step on $`C_p`$ is

```math
 \theta=\arccos\frac{b}{1+b}\in(0,\pi].
```

In fact $`y_p(t)\cdot y_p(t+\theta)=b^2+\rho^2\cos\theta=b`$. In particular every independent set (one with no forbidden chord) has length fraction at most $`1/2`$ on each such circle, by translating its longitudes by $`\theta`$.

Suppose disjoint independent Borel sets $`A_1,\ldots,A_4`$ cover almost all of the sphere. We may break ties in order in any cover. A measurable colouring also gives such sets by taking Borel cores. Let $`g_i(q)`$ be the length fraction of $`C_q`$ in $`A_i`$. These are Borel functions, and $`g_i(q)=0`$ for $`q\in A_i`$.

For **every** fixed $`p`$, if $`q`$ is uniform on $`C_p`$ and $`x`$ uniform on $`C_q`$, then the law of $`x`$ is absolutely continuous for area. Indeed it is invariant about $`p`$, and projecting $`p`$ onto $`q^\perp`$ gives

```math
 p\cdot x=b^2+\rho^2\cos s
```

for a uniform angle $`s`$. This height has a density, and the area element is a constant times the product of the height and longitude differentials. Thus almost every $`q\in C_p`$ has its neighbour circle covered up to length zero.

We shall prove

```math
 \text{for every }p,\qquad
 \#\{i:g_i(q)>0\}\ge3
 \quad\text{for almost every }q\in C_p.
 \tag{1}
```

If (1) fails, there is a positive-measure set of longitudes $`E`$ with the same two labels covering almost all of each $`C_{q(t)}`$, where $`q(t)=y_p(t)`$. Indeed one label cannot suffice, and there are finitely many pairs. Fix these two labels and encode them by signs. At each $`t\in E`$ write $`H_{q(t)}`$ for the signs on its circle, with arbitrary values on any missing null set. We always use the actual labels wherever one of them occurs. Then $`H_q(s+\theta)=-H_q(s)`$ almost everywhere in the longitude about $`q`$. Across two circles the signs are also opposite at any forbidden pair where the two actual labels apply. In using this fact on a curve of pairs we will check the null sets by the derivatives of the longitude maps.

## 2. Comparing two nearly tangent steps

We first prove (1) at $`b=-1/2`$, the case that answers Malen's question. Thus $`\theta=\pi`$.

We use an elementary observation. Suppose on an open interval a bounded measurable $`H`$ satisfies $`H(G_n(t))=H(t)`$ almost everywhere, where on each compact interior subinterval the increasing maps have expansion

```math
 G_n(t)=t+\eta_n V(t)+o(\eta_n)\quad\text{in }C^1,\qquad \eta_n\to0^+.
```

Here $`V`$ is smooth and nonzero on the interval, and the maps and equalities on each subinterval need hold only for sufficiently large $`n`$. Then $`H`$ is constant almost everywhere there. For a smooth compactly supported $`\psi`$ change variables in $`\int(H\circ G_n)\psi=\int H\psi`$. Using the inverse expansion with $`-V`$, subtract and divide by $`\eta_n`$ to get $`\int H(V\psi)'=0`$. Taking $`\psi`$ to be any test function divided by $`V`$ proves that the distributional derivative of $`H`$ is zero.

### The sign on one circle

Fix a density point $`t\in E`$ and put $`q=q(t)`$. Choose $`t_n\in E`$ approaching $`t`$ from above in a short interval. Write

```math
 q_n=q(t_n)=q\cos\delta_n+v_n\sin\delta_n,\qquad
 v_n\longrightarrow v=q'(t)/\rho .
```

Here $`\delta_n>0`$ is the angular distance, and $`v_n`$ is a unit vector at $`q`$. Let $`R_n`$ be the rotation taking $`q`$ to $`q_n`$ through $`\delta_n`$ in their span. Use any tangent frame at $`q`$ and transport it by $`R_n`$. Abbreviate $`y=y_q`$, $`u=u_q`$.

For a point $`R_n y(s)`$ on the second circle we seek neighbours $`y(s+\pi+w)`$ on the first. Put $`w=\sqrt{\delta_n}\,a`$. The equation is

```math
 0=\frac{y(s+\pi+\sqrt{\delta_n}\,a)\cdot R_n y(s)-b}{\delta_n}
   =\tfrac12\rho^2a^2-2b\rho\,u(s)\cdot v_n+o(1).
 \tag{2}
```

Indeed the numerator without the rotation is $`\rho^2(1-\cos w)`$ since $`b^2-\rho^2=b`$. The first variation of $`R_n y(s)`$ in the rotation angle is $`b v_n-\rho(v_n\cdot u(s))q`$. Its dot product with $`y(s+\pi)`$ is $`-2b\rho\,u(s)\cdot v_n`$. The quotient after substitution extends smoothly in $`\sqrt{\delta_n}`$ at zero with $`v_n`$ as parameter, by Taylor expansion.

On any compact subinterval of $`u(s)\cdot v\lt0`$ there are two simple limiting roots $`\pm K(s)`$, with

```math
 K(s)=2\sqrt{b\,u(s)\cdot v/\rho}>0 .
```

Consequently the implicit function theorem gives the two target longitudes

```math
 F_n^\pm(s)=s+\pi\pm\sqrt{\delta_n}\,K(s)+o(\sqrt{\delta_n})
 \quad\text{in }C^1.
```

Both derivatives tend to one, so the exceptional null sets of the actual labels remain null on pulling back to $`s`$. Both target signs must be opposite to the sign of $`R_n y(s)`$. Thus $`H_q(F_n^+(s))=H_q(F_n^-(s))`$ almost everywhere. On compact subintervals of $`u(x)\cdot v>0`$ the maps $`G_n=F_n^+\circ(F_n^-)^{-1}`$ therefore preserve $`H_q`$ almost everywhere and have first displacement $`2\sqrt{\delta_n}\,K(x-\pi)`$. The observation above shows that $`H_q`$ is constant almost everywhere on this entire open semicircle. The opposite one has the opposite sign by the step $`\pi`$.

It follows that for almost every $`t\in E`$, on almost every point $`x`$ of $`C_{q(t)}`$ the actual sign is

```math
 \sigma(t)\,\mathrm{sgn}(x\cdot q'(t)),\qquad \sigma(t)\in\{-1,1\}.
 \tag{3}
```

The orientation $`\sigma(t)`$ is measurable, for instance by integrating the sign against $`\mathrm{sgn}(x\cdot q'(t))`$ on that circle.

### Intersecting the circles

Restrict to a positive-measure subset of $`E`$ on which $`\sigma`$ is fixed and longitudes range over an interval of length less than $`\pi`$. For distinct $`t,s`$ there, $`C_{q(t)}`$ and $`C_{q(s)}`$ have a common point other than $`p`$, namely

```math
 X(t,s)=\frac{2b}{1+q(t)\cdot q(s)}(q(t)+q(s))-p.
```

It is obtained by reflecting $`p`$ through the span of the two centres. Since $`q(t)=bp+\rho u_p(t)`$,

```math
 X(t,s)\cdot q'(t)
 =\frac{2b\rho^2\sin(s-t)}{1+q(t)\cdot q(s)}
 =-X(t,s)\cdot q'(s)\ne0 .
 \tag{4}
```

For fixed $`t`$ the curve $`s\mapsto X(t,s)`$ on $`C_{q(t)}`$ has nonzero speed. Differentiate $`q(s)\cdot X(t,s)=b`$ and use (4). The same holds with $`s,t`$ exchanged. Thus by change of variables on short arcs and Fubini, for almost every pair both instances of (3) hold at this common point. The signs must agree because they refer to its **actual colour**. But (4) makes them opposite, proving (1) in the tangent case.

## 3. The other steps

For $`b>-1/2`$, $`b\ne0`$, we prove (1) by a simpler comparison. This section is unnecessary if one only wants the example at $`1/\sqrt3`$ and the interval to its left.

Suppose again that a fixed pair of labels covers almost all of each neighbour circle with centre in a positive-length subset of $`C_p`$. Use $`q,q_n,R_n,v_n,v,y,u`$ as in Section 2. Solve

```math
 y(s)\cdot R_n y(F_n(s))=b
```

for the branch close to $`s+\theta`$. At coincidence the target derivative is $`-\rho^2\sin\theta\ne0`$. The same first variation of the rotated point as in (2) gives

```math
 F_n(s)=s+\theta+\delta_n K(s)+o(\delta_n),\qquad
 K(s)=\frac{b}{\rho\sin\theta}\,v\cdot\big(u(s)-u(s+\theta)\big)
```

in $`C^1`$. These are diffeomorphisms of the longitude circle for large $`n`$. The two sign functions satisfy

```math
 H_{q_n}(F_n(s))=-H_q(s)
```

almost everywhere. Both alternate under the shift by $`\theta`$. It follows that $`H_q`$ is invariant almost everywhere under

```math
 F_n^{-1}(F_n(s)+\theta)-\theta
 =s+\delta_n\big(K(s)-K(s+\theta)\big)+o(\delta_n).
```

Here we apply the shift to the sign on the second circle, pull back to the first, and undo the shift on the first. The displacement coefficient is a nonzero first harmonic because $`b\ne0`$ and the shift acts without fixed vectors on the first harmonics. By the observation at the start of Section 2, $`H_q`$ is constant almost everywhere on each of two open semicircles. This contradicts alternation since $`0\lt\theta\lt\pi`$. This proves (1).

## 4. At most two colours near any point

Let $`V_i`$ be the essential support of $`A_i`$, meaning the closed set of points where every neighbourhood meets $`A_i`$ in positive area. We show

```math
 \#\{i:p\in V_i\}\le2\qquad\text{for every }p\in S^2.
 \tag{5}
```

Fix $`p`$. On $`C_p`$ put $`E_i=\{q:g_i(q)=0\}`$. By (1) the $`E_i`$ are pairwise disjoint up to length zero. They will determine the limiting fractions of the four colours even if $`C_p`$ itself has no coloured points.

Take **any** sequence of rotations $`R_n`$ tending to the identity with $`C_{R_n p}`$ covered almost everywhere in length. Such rotations exist, since almost every pole in area has a covered circle by invariance. Write $`\nu`$ for length probability on $`C_p`$. Then

```math
 \int_{C_p}|g_i(R_n q)-g_i(q)|\,d\nu(q)
 \le \mathbb E\big|1_{A_i}(R_n x)-1_{A_i}(x)\big|\longrightarrow0
```

with $`q,x`$ sampled as in Section 1. Indeed the law of $`x`$ has an area density, so truncate this density at a large constant and use continuity of rotations in $`L^1`$ for area. In particular, for $`B_{i,n}=\{q\in C_p:R_n q\in A_i\}`$ we have

```math
 \nu(B_{i,n}\setminus E_i)\longrightarrow0.
```

To see this, $`g_i(R_n q)=0`$ on $`B_{i,n}`$. First restrict to $`g_i(q)\ge\delta>0`$ and use the integral estimate. Then let $`\delta\downarrow0`$ to exhaust the region of positivity.

Since $`B_{i,n}`$ partition the circle up to a null set and the $`E_i`$ are disjoint up to null sets, $`\sum_i\nu(E_i)=1`$ and $`\nu(B_{i,n})\to\nu(E_i)`$ for every $`i`$. Each limit is at most $`1/2`$ by the length bound in Section 1. If $`p\in V_i`$, take poles $`R_n p\in A_i`$ with covered circles tending to $`p`$, choosing the rotations tending to the identity. This is possible by positive area in every neighbourhood. These circles contain no $`A_i`$ at all, so $`\nu(E_i)=0`$. At least two labels must have positive limiting fractions, proving (5).

## 5. The covering contradiction

Use a common random rotation $`R`$ distributed according to Haar probability conditioned on rotation angle below $`h`$ in $`SO(3)`$. Put

```math
 f_i^h(x)=\Pr(Rx\in A_i).
```

These functions are continuous in $`x`$ by translation continuity of the conditioning density in $`L^1(SO(3))`$. For fixed $`x`$ the law of $`Rx`$ has an area density bounded by $`O(h^{-2})`$ and is supported within angular distance $`h`$. Indeed the group ball has volume comparable to $`h^3`$ and the part of a fibre of $`R\mapsto Rx`$ meeting it has length $`O(h)`$, by smooth local product coordinates at the identity. The bound is uniform by conjugation invariance. In particular the four functions sum to one everywhere, and $`f_i^h(z)\to1`$ at each density-one point $`z`$ of $`A_i`$. Independence gives

```math
 f_i^h(x)+f_i^h(y)\le1\qquad(x\cdot y=b)
 \tag{6}
```

because the same rotation preserves the forbidden distance.

For small $`h`$ the open sets $`U_i^h=\{f_i^h>1/5\}`$ cover with multiplicity at most two. Otherwise along a sequence tending to zero a point of triple overlap would have a limit in three essential supports, contrary to (5). Each connected component has chord diameter at most $`d+o(1)`$ uniformly as $`h\to0`$. Suppose instead that components of $`U_i^h`$ contain $`x_h,y_h`$ at chord distance greater than $`d+\eta`$ along a sequence, for fixed $`\eta>0`$. Pass to a limit of $`x_h`$, which lies in $`V_i`$. Choose a fixed density-one point $`z`$ of $`A_i`$ within $`\min(d,\eta)/3`$ of that limit. For small $`h`$ the component crosses the distance-$`d`$ circle about $`z`$. There $`f_i^h>1/5`$, contradicting (6) since $`f_i^h(z)\to1`$.

Fix $`h`$ so small that no component contains an antipodal pair, possible since $`d\lt2`$. Take a finite subcover by these open components. A partition of unity subordinate to it maps $`S^2`$ to the nerve of the cover, which is a graph. Map that graph back to $`S^2`$ as follows.

* Choose a representative point in each component for its vertex.
* For each intersecting pair choose a point of intersection. On the corresponding edge connect the two representatives through that point by paths, the first in the first component and the second in the second. Such paths exist since connected open sets on a sphere are path connected.

For each $`x`$ the composite lies in a component containing $`x`$. It therefore avoids $`-x`$. Normalized straight interpolation is a homotopy to the identity. But a map through a graph acts trivially on second homology, a contradiction. This proves the lower bound.

## 6. A five-colouring and an interval

For completeness here is the elementary five-colouring using a cap and four sectors. In normalized coordinates take $`z`$ to be height. Give the open cap $`z>1/2`$ colour zero. Divide the complement below $`z=1/2`$, except the south pole, into four longitude sectors of width $`\pi/2`$ with distinct colours $`1,2,3,4`$, using half-open intervals. Give the south pole colour 1. On the circle $`z=1/2`$, use the corresponding sector colour except that sector 1 there gets colour zero.

In any sector the horizontal contribution to a dot product is nonnegative and the vertical product is at least $`-1/2`$. Equality in the latter would require the south pole and a point of height $`1/2`$, which never share a sector colour. In the closed cap all dot products are at least $`-1/2`$, with equality only for opposite longitudes on its boundary. The part of the boundary given colour zero contains no such pair. Thus all same-colour dot products are strictly above $`-1/2`$, giving the upper bound at $`r=1/\sqrt3`$ and for every smaller radius.

We include the compactness detail for the interval. Let $`T_c`$ average on the circle of dot product $`c`$ with the argument. On $`L^2(S^2)`$, $`T_c`$ is compact and varies continuously in operator norm for $`-1\lt c\lt1`$. Here is a short argument. Each $`T_c`$ is self-adjoint by symmetry of the uniform chord law. In two steps with dot products $`c,e`$ the height of the endpoint relative to the start is

```math
 ce+\sqrt{(1-c^2)(1-e^2)}\cos s
```

for a uniform angle $`s`$. By rotation invariance its density for area is a function only of height, twice the height density for Lebesgue measure on $`[-1,1]`$. These kernels vary continuously in row and column $`L^1`$ norms, uniformly over the base point. Indeed the height densities are translates and positive dilates of one integrable density, extended by zero to the line. Hence $`T_cT_e`$ varies in operator norm by the row and column sum bound. Truncating the density at a constant gives bounded square-integrable kernels converging in the same norm, so every such product is compact. Now $`T_c^2`$ compact implies $`T_c`$ compact by self-adjointness, and $`\|T_c-T_e\|^2=\|(T_c-T_e)^2\|`$ gives the asserted continuity.

Suppose $`c_n\to-1/2`$ and four independent Borel classes at dot product $`c_n`$ cover all but area tending to zero. Make the classes disjoint. Take simultaneous weak $`L^2`$ limits $`f_i`$ of their indicators along a subsequence. Then $`f_i\ge0`$ and $`\sum_i f_i=1`$ almost everywhere. Compactness and norm continuity give

```math
 \langle f_i,T_{-1/2}f_i\rangle=0
```

by passing to the limit in the zero pair integrals. Use Borel representatives. Each set $`\{f_i>0\}`$ contains almost surely no pair under the uniform forbidden-chord law, in the sense that the probability of both endpoints belonging to it is zero. Its density-one points form an independent Borel set. Otherwise a fixed forbidden pair of density-one points would remain in the set with positive probability under a small common random rotation by the density bound in Section 5, whereas that pair law is absolutely continuous for the uniform forbidden-chord law. These four Borel sets cover almost all the sphere by differentiation. This contradicts the result at $`b=-1/2`$.

Hence in a whole neighbourhood of this dot product, four independent Borel sets leave a uniformly positive area fraction uncovered. Continuity of $`r\mapsto1-1/(2r^2)`$ and the five-colouring give the claimed interval.
