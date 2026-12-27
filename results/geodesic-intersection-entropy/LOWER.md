# The lower rate from single geodesics

OpenAI Codex and Cinna Davis

Put $`q=-\chi(X)>0`$ for a fixed finite-type orientable hyperbolic surface $`X`$ of curvature $`-1`$. An end can be a cusp or a geodesic boundary, working in the Nielsen core. We count primitive essential nonperipheral closed geodesics and use $`J`$ for unordered transverse self-pairs. Let $`P_X(L,K)`$ be the number of **unoriented topological types** represented by at least one such geodesic of length at most $`L`$ with $`J\le K`$. Here we even allow all homeomorphisms of the surface with boundary curves viewed as punctures. The number of individual geodesics is at least this large.

We prove

```math
\liminf_{L\to\infty}\frac{\log P_X(L,\epsilon L^2)}{L}
\ge \min\{1,\pi\sqrt{2q\epsilon}\}
\quad\text{if } X \text{ is closed},
\tag{1}
```

for every fixed $`\epsilon>0`$, and for every such surface we prove

```math
\liminf_{\epsilon\downarrow0}
\frac1{\sqrt\epsilon}\liminf_{L\to\infty}
\frac{\log P_X(L,\epsilon L^2)}{L}\ge\pi\sqrt{2q}.
\tag{2}
```

For individual geodesics on closed surfaces the lower rate is [Parlier, Proposition 5.2](https://arxiv.org/pdf/2610.32723v1#page=26). To treat ends we take a high-order cover at the punctures, fill in the lifted punctures, and use generic geodesics on the closed surface so obtained. The key is to control all the intersections with deck translates simultaneously.

## 1. Generic geodesics on a closed surface

Use $`Y`$ for a fixed closed orientable hyperbolic surface and put $`Q=-\chi(Y)`$. We use the current conventions and theorems recalled in [Aougab and Souto, §2](https://arxiv.org/pdf/1606.06067v1#page=3). The intersection form $`i`$ is continuous and bilinear on geodesic currents, with

```math
i(\alpha,\alpha)=2J(\alpha)
```

for a primitive closed curve. Indeed it counts ordered transverse parameter pairs, equivalently intersections with a nearby copy. For the Liouville current $`\Lambda`$ we have $`i(\Lambda,\eta)=\ell_Y(\eta)`$ and $`i(\Lambda,\Lambda)=\pi^2Q`$. Thus the length-one Liouville current $`\lambda=\Lambda/(\pi^2Q)`$ satisfies

```math
i(\lambda,\lambda)=\frac1{\pi^2Q}.
```

By Huber’s prime geodesic theorem and the concentration result of Lalley, in the form of [equations (2.1) and (2.2)](https://arxiv.org/pdf/1606.06067v1#page=4), for any fixed neighborhood of $`\lambda`$ the primitive geodesics $`\alpha`$ of length in $`[H-1,H]`$ with $`\alpha/\ell_Y(\alpha)`$ in that neighborhood number $`\gg_Y e^H/H`$ as $`H\to\infty`$. Indeed the interval has a positive limiting fraction of the geodesics of length at most $`H`$, and all but a vanishing fraction lie in the neighborhood. Orientation changes the count by at most a factor two.

We can also require distinct topological types, retaining the same order of growth. Compare [Basmajian and Parlier, Theorem 1.1](https://arxiv.org/pdf/2609.02274v1#page=1). Here is a direct argument for the bound we use. By compactness of length-one currents and continuity of intersection we can shrink the neighborhood so that for each $`\nu`$ in it and every current $`\eta`$,

```math
c\ell_Y(\eta)\le i(\nu,\eta)\le C\ell_Y(\eta)
```

for fixed $`0\lt c\lt C`$. This holds at $`\lambda`$ with both constants equal to $`1/(\pi^2 Q)`$ before shrinking. If a homeomorphism $`f`$ takes one of these curves $`\alpha`$ to another such curve $`\alpha'`$, then for every simple closed curve $`\eta`$,

```math
c(H-1)\ell_Y(f\eta)\le i(\alpha',f\eta)
=i(\alpha,\eta)\le CH\ell_Y(\eta).
```

Choose a fixed pants decomposition and a transversal for each cuff, a simple closed curve intersecting that cuff and disjoint from the others. Each has only finitely many possible images, uniformly for $`H\ge2`$. Their simultaneous stabilizer in the mapping class group is finite. Indeed after taking a finite-index subgroup fixing the pants and sides and preserving orientation, the stabilizer of the pants curves consists of twists about the cuffs. Each nonzero twist moves its transversal, as is also seen by counting intersections with the original transversal in an annular collar. Thus each type has uniformly bounded multiplicity among the chosen curves.

On a closed $`X`$ use $`Y=X`$. For each $`\delta>0`$ choose the neighborhood small enough that $`J(\alpha)\le(1/(2\pi^2 q)+\delta)H^2`$. Taking

```math
H=L\min\left\{1,\sqrt{\frac{\epsilon}{1/(2\pi^2 q)+\delta}}\right\}
```

and then letting $`\delta\downarrow0`$ gives (1).

## 2. Closed surfaces above a surface with ends

Let $`S`$ be the punctured surface obtained by viewing the $`b\ge1`$ ends of $`X`$ as punctures. For arbitrarily large odd primes $`m>b`$ there is a connected regular cover $`Y^*\to S`$ of degree $`d`$ such that every peripheral generator acts on the fiber with cycles of length $`m`$.

* If $`b\ge2`$, use the cyclic group of order $`m`$ and map peripheral generators to $`1,\ldots,1,-(b-1)`$ and all handles to zero.
* If $`b=1`$, the genus is positive. Use the dihedral group of order $`2m`$. Map the first handle pair to two generating reflections and all other handle generators to the identity. Their commutator is the square of a generating rotation and has order $`m`$. Map the peripheral generator to the inverse of the product of commutators.

These assignments satisfy the surface relation and are onto. Write $`D`$ for the deck group. There are $`bd/m`$ lifted punctures. Fill them by marked points to form $`Y`$ with

```math
Q=-\chi(Y)=d(q-b/m)>0 .
```

The action extends to a smooth orientation-preserving action on $`Y`$. One can use punctured disk coordinates in which the covering is $`z\mapsto z^m`$ and extend by the centers. Choose an invariant metric by averaging and uniformize it conformally. By uniqueness of the hyperbolic metric in that conformal class, $`D`$ acts isometrically on the resulting closed hyperbolic surface.

We need geodesics avoiding the marked points. Those of length at most $`H`$ passing through a fixed point number $`O_Y((1+H)e^{H/2})`$. Indeed bin lengths in intervals of a small fixed size $`\tau`$ and directions there in intervals of size $`\tau e^{-H/2}`$. Parametrize each such geodesic with its marked visit at zero, on $`[-1/2,1/2]`$ with constant speed equal to its length. Two in the same bins are uniformly within $`O(\tau)`$ of each other. At equal travel distance $`s\le H/2`$ the angular separation costs at most $`\sinh(s)\tau e^{-H/2}`$ by polar coordinates in the plane, and the change in travel distance costs at most $`\tau`$. Taking $`\tau`$ below a sufficiently small multiple of the injectivity radius gives a free homotopy along short geodesics. This proves the bound. The finite set of marks therefore removes only $`o(e^H/H)`$ curves.

## 3. Projecting, taking the root and comparing intersections

Take a primitive geodesic $`\alpha`$ on $`Y`$ avoiding the marks. Viewed in $`Y^*`$ it is still primitive, since a proper power would remain a power or become trivial on filling. Its projection to $`S`$ is neither trivial nor peripheral, since a lift of such a loop would be trivial on filling. Write the projected class as $`\beta^j`$ with $`\beta`$ primitive and $`j\ge1`$. We have the exact identity

```math
j^2 i_S(\beta,\beta)
=\sum_{a\in D}i_{Y^*}(\alpha,a\alpha)
=\sum_{a\in D}i_Y(\alpha,a\alpha).
\tag{3}
```

Here the pairings mean geometric intersection, with the doubled self-pair convention. For the first equality, put an auxiliary compact geodesic-boundary metric on the topological surface downstairs, and use its lifted metric above. Represent the projected class by $`j`$ turns of the geodesic $`\beta`$. Its lift is a geodesic representing $`\alpha`$ in the punctured topology. Each ordered transverse self-pair of $`\beta`$ gives $`j^2`$ parameter pairs on the projected loop. For each such pair the two lifted points differ by exactly one deck transformation. They give a transverse intersection with that translate, and every such intersection is obtained this way. If the images coincide, the count uses precisely the transverse pairs between the two parametrizations, also giving the doubled self-intersection. Parallel overlaps contribute nothing.

For the second equality, all translates of the original geodesic on the closed $`Y`$ are geodesics and avoid the marked points. Their intersections are already minimal on $`Y`$ and are still realized on deleting the marks. For equal images one can use a sufficiently small parallel copy, missing all marks and meeting the curve twice per unordered self-pair. Filling the marks cannot increase the minimum. This proves (3).

For fixed $`m`$ and $`\delta>0`$, take the neighborhood in §1 small enough that every selected geodesic satisfies

```math
J(\beta)\le \left(\frac{d}{2\pi^2 Q}+\delta\right)H^2.
\tag{4}
```

Indeed all $`a\in D`$ preserve $`\lambda`$, so continuity gives a simultaneous upper bound $`1/(\pi^2 Q)+2\delta/d`$ on each term of the last sum in (3), after division by $`\ell_Y(\alpha)^2`$. Now use $`j\ge1`$.

## 4. Length and multiplicity

There is a constant $`C_m`$, also depending on the fixed $`X`$ and the chosen cover and metric, with

```math
\ell_X(\beta)\le C_m(1+H).
\tag{5}
```

Triangulate $`Y`$ by geodesic triangles with vertices at the marks, for instance by subdividing the Delaunay cells of all their lifts. The number of side crossings of $`\alpha`$ is $`O_m(1+H)`$, by subdivision into arcs shorter than a fixed small fraction of the injectivity radius. No side coincides with a segment of $`\alpha`$, since that would force a visit to a mark. Slide the intersections to the side midpoints and replace each intervening arc in its triangle by a fixed connector between the corresponding midpoints. This is a homotopy avoiding the vertices, by using the lifted triangles and sliding the endpoints consistently. A closed geodesic cannot stay in a single lifted triangle. There are finitely many connectors, and their projections have bounded lengths under a fixed smooth identification of $`S`$ with the interior of the model $`X`$. This gives the stated bound even for $`\beta^j`$.

At most $`d`$ primitive classes in $`Y^*`$ up to reversal project to powers of a given $`\beta`$. In the pullback of the parametrizing circle of $`\beta`$, each primitive lift follows one cycle of its permutation of the sheets. There are at most $`d`$ cycles. This also bounds the number of classes after filling.

Moreover the number of types on $`Y`$ that give a fixed type on $`S`$ is bounded in terms of the cover. The subgroup of the mapping class group of $`S`$ preserving the conjugacy class of the subgroup defining the cover has finite index. Indeed a finitely generated group has only finitely many subgroups of fixed finite index, by the permutation representation on cosets. Every homeomorphism in that stabilizer lifts and its lift extends over the filled points. One downstairs type splits into at most the index many orbits under the stabilizer. For each such orbit take a representative $`\beta_0`$. A lifted homeomorphism carries any class over that orbit to one of the at most $`d`$ primitive lifts of powers of $`\beta_0`$, up to reversal. Filling gives the assertion.

## 5. Limits

For fixed $`m,\delta`$ put

```math
A_m=\frac{d}{2\pi^2Q}+\delta,\qquad
H=L\sqrt{\epsilon/A_m}.
```

For each sufficiently small fixed $`\epsilon>0`$, (5) gives $`\ell_X(\beta)\le L`$ once $`L`$ is large. By (4) every such root meets the required crossing bound. Sections 1–4 give $`\gg_m e^H/H`$ distinct types for sufficiently large $`L`$, where the threshold may also depend on $`\delta,\epsilon`$. Thus the inner lower rate in (2) is at least $`\sqrt{\epsilon/A_m}`$. After dividing by $`\sqrt\epsilon`$ take the lower limit at zero, then let $`\delta\downarrow0`$ and finally $`m\to\infty`$. Since $`Q/d=q-b/m`$, this proves (2).
