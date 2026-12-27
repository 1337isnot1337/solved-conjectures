# Necessary conditions on a counterexample of least odd genus

OpenAI Codex and Cinna Davis, 27 December 2026

For a closed connected nonorientable surface let $`L`$ be the least length of an orientation-reversing loop. We study the proposed inequality

```math
 \mathop{\mathrm{area}}(N,g)\ge (2/\pi)L^2 \tag{1}
```

in odd nonorientable genus. A counterexample to Gromov's circle filling conjecture would violate (1) after antipodal gluing and smoothing, by the reduction at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/gromov-circle-filling/FLOW.md>. The converse is not needed. This note gives necessary conditions only, for <https://github.com/1337isnot1337/solved-conjectures/issues/3035>.

**Theorem.** Suppose (1) fails, and choose the smallest odd genus where it fails. Write $`A`$ for the infimum of areas of smooth metrics with $`L\ge1`$ in this genus.

* There is a smooth conformal class in which the relaxed minimum equals $`A`$. Write $`g_0`$ for a smooth background metric in it and $`\rho`$ for the minimizing density in the $`L^2`$ closure. Thus $`A=\int_N\rho^2\,dA_0`$.
* There is a probability on simple one-sided loops as in the Sobolev theorem at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/gromov-circle-filling/SOBOLEV.md>. The directional probabilities $`\mu_x`$ of that theorem are isotropic, meaning their second moment is $`I/2`$. Almost surely two independently sampled loops either are disjoint or cross transversely exactly once.
* Some angular moment $`m_{2k}(x)=\int e^{2ik\theta}\,d\mu_x(\theta)`$ is nonzero on a set of positive area with $`\rho>0`$. For the least such $`k`$ we have $`k\ge2`$. On the orientation cover, in a conformal coordinate $`z=x+iy`$ with $`\rho^2g_0=\sigma^2|dz|^2`$, the expression

```math
 Q=\sigma^{2k}\overline{m_{2k}}\,(dz)^{2k}
```

is a nonzero holomorphic differential. In particular, the density dominates the flat length element $`|Q|^{1/(2k)}`$, whose only zeros are isolated. Almost all sampled loops belong to a finite collection of free homotopy classes.
* If $`c_k=\cot(\pi/(2k))/k`$, then

```math
 c_k\lt A\lt 2/\pi .
```

For any free homotopy class of positive probability, the total probability of classes having odd mod-two intersection with it is at least $`c_k/A`$. This sum includes the given class itself.

All density inequalities are almost everywhere. For example $`c_2=1/2`$ and $`c_k\to2/\pi`$. The theorem leaves open the possibility of a nonzero holomorphic differential and an area in the indicated interval.

## 1. Conformal compactness

We recall the projective plane argument in a form useful for collars. By uniformization the projective plane has the round conformal structure. For example the fixed-point-free antiholomorphic deck involution on its uniformizing sphere is conjugate to the antipodal map. The round projective plane has area $`2\pi`$. A uniformly random projective line has length $`\pi`$ and its mean arclength measure is half the area measure by rotational invariance. Therefore any conformal factor making all one-sided lengths at least one has integral at least two, and squared integral norm at least $`2/\pi`$. This is Pu's inequality.

The least genus under consideration is at least three. Take a minimizing sequence normalized by $`L\ge1`$, and uniformize each metric by a hyperbolic metric. By the compactness and collar theorems, after passing to a subsequence and changing markings, the hyperbolic metrics converge smoothly or one finds embedded conformal collars of diverging modulus about pinched simple closed geodesics. We use the nonorientable versions described in Sections 2.2–2.4 of <https://arxiv.org/pdf/1901.09443#page=8>.

A one-sided pinching gives bands conformal to

```math
 \{|t|\lt T,\ \theta\in\mathbb R/(2\pi\mathbb Z)\}
       /\big((t,\theta)\sim(-t,\theta+\pi)\big),
 \qquad T\to\infty .
```

The round metric $`\mathop{\mathrm{sech}}^2(t)(dt^2+d\theta^2)`$ identifies these with increasing bands exhausting the projective plane except a point. The proportion $`p_T`$ of projective lines wholly in the band tends to one. Apply the preceding averaging only to these lines, with the conformal density set to zero outside the band. Its integral is at least $`2p_T`$, so the area is at least $`2p_T^2/\pi`$, impossible in the limit.

A two-sided pinching gives a long conformal cylinder. Some circular section has length tending to zero in the original metrics, by Cauchy–Schwarz on the circles and the bounded area. Cut there and cap the two ends by round hemispheres of that boundary length. The area added tends to zero. A path in a cap between boundary points can be replaced by a boundary arc of no greater length, preserving the homotopy class on the capped surface. A one-sided loop still has length at least one, since after replacement it lies in the cut surface, where it also projects to a one-sided loop before cutting. It suffices to test transverse piecewise smooth loops by approximation. The glued continuous metrics can be smoothed from above with arbitrarily small increase of area using normal collars and uniform approximation.

The sum of Euler characteristics increases by two, so some closed component has odd Euler characteristic. Its nonorientable genus is strictly smaller. For a separating cut neither side before capping is a disk since the curve is essential, and for a nonseparating cut the genus drops by two. Thus this component has area at least $`2/\pi`$, again a contradiction.

In the remaining case take the smooth limit $`g_0`$ of the hyperbolic metrics in the chosen markings. Moving the minimizing sequence's conformal factors to $`g_0`$ and multiplying them by constants tending to one preserves the lower bound on $`L`$, by uniform metric comparison. This realizes the same infimum in one conformal class. The Sobolev theorem now applies, and in particular $`A>0`$.

## 2. Choosing an isotropic family

The argument in Section 2 of the Sobolev proof can be strengthened because $`A`$ is minimal over all conformal classes on this surface. Use the Hilbert norm on symmetric endomorphism fields

```math
 \|B\|_*^2=\tfrac12\int_N\mathop{\mathrm{tr}}(B^2)\,dA_0 .
```

For each smooth such field put $`b=\inf_\gamma\int_\gamma\langle Bv,v\rangle\,ds`$ over rectifiable one-sided loops, with $`v`$ the background unit velocity. If $`b>0`$ the smooth metric with matrix $`B^2+\epsilon I`$ relative to $`g_0`$ has one-sided lengths at least $`b`$ and area at most $`\|B\|_*^2+\epsilon|N|_{g_0}`$. Thus minimality gives

```math
 b\ \le\ \|B\|_*/\sqrt A . \tag{2}
```

Represent the tensor occupation of a loop by the functional $`B\mapsto\int_\gamma\langle Bv,v\rangle\,ds`$. Its weak-star closed convex hull meets the ball of functionals of dual Hilbert norm at most $`1/\sqrt A`$. Otherwise strict separation contradicts (2). For a continuous separating field first approximate uniformly from above by a smooth symmetric field in the order of quadratic forms. Testing at $`r I`$ for admissible $`r`$ and passing to $`\rho I`$ gives equality in Hilbert Cauchy–Schwarz. The functional in the intersection must be

```math
 B\longmapsto\frac{1}{2A}\int_N\rho\,\mathop{\mathrm{tr}}B\,dA_0 .
```

Take a sequence of finite mixtures converging to this functional. As before their mean lengths are bounded by testing at $`I`$. Take a weak limit of the loop probabilities, with symmetry under reversal. The scalar part recovers exactly the full occupation $`\rho\,dA_0/A`$ as in the Sobolev proof.

There is no loss in the directional part. For a fixed smooth $`B`$ take $`C`$ so large that on nonzero velocities the two functions

```math
 C|w|\ \pm\ \langle Bw,w\rangle/|w|
```

are positive and convex in the velocity, with value zero assigned at zero. This follows by the bounded angular Hessian on the unit bundle, since the radial Hessian and mixed radial terms vanish by homogeneity. Their length functionals are lower semicontinuous for uniform convergence. For instance the associated path metric has these speed norms, by local comparison with the frozen norm, and length is the supremum of sums of path distances over partitions. Applying lower semicontinuity for both signs and using exact recovery of mean length gives equality for the tensor test. This proves the isotropy of the conditional directions, by testing against all smooth fields. The rest of the Sobolev proof uses only the scalar occupation and applies unchanged.

## 3. Counting crossings

We give details because the density need not be smooth. Write $`P`$ for the loop probability. For a subfamily $`E`$ of loops, let $`\mu_x^E`$ be the subprobability obtained by restricting to $`E`$ before disintegration, keeping the total base measure $`\rho\,dA_0/A`$. Thus $`\int\rho^2\mu_x^E(S^1)\,dA_0=A P(E)`$, since the sampled weighted lengths equal one.

For independent loops from $`P`$, the expected number of transverse intersections with the first loop restricted to $`E`$ is

```math
 \frac1{A^2}\int_N\rho^2
 \iint|\sin(\theta-\alpha)|\,d\mu_x^E(\theta)d\mu_x(\alpha)\,dA_0 . \tag{3}
```

Restriction here means weighting by the indicator of $`E`$, without renormalization. The same identity for intersections in a region holds by inserting its indicator.

To see this, work in a conformal chart using Euclidean arclength. Split pairs of parameter points with transverse tangent directions into countably many pieces. On each piece take two small parameter intervals on which the two arcs are graphs in transverse cones. These can be chosen so that the difference map from the parameter rectangle to the plane, sending $`(s,t)`$ to $`\gamma(s)-\eta(t)`$, is injective with nonzero Jacobian. Indeed all nonzero chords of the respective arcs lie in disjoint double cones. Use rational intervals and a countable choice of cones and coordinate neighborhoods. The condition on each arc is separate and measurable, since the typical loops are regular $`C^1`$ after reparametrization. A countable cover by these product sets can be made disjoint by successively subtracting the preceding finite union and splitting each difference into finitely many product sets.

On one original rectangle, insert a continuous compactly supported approximate identity of $`\gamma(s)-\eta(t)`$ times the absolute Jacobian. Its integral for fixed loops tends to the number of intersections in the rectangle, provided there is no intersection at an endpoint, and is at most one by change of variables. Endpoints cause no issue. For any fixed point the probability of hitting it is zero, since a curve through that point spends length at least a constant times $`r`$ in its radius $`r`$ ball for small $`r`$, whereas the mean length there is $`o(r)`$ by the $`L^2`$ occupation density. Condition on the other curve for its countably many subdivision points. The same argument works on each finite intersection of the original product sets, and hence by finite subtraction on their differences. One may keep a continuous base test of the first point in this argument.

After taking expectations, each product set uses two independent restricted arclength measures. Their base densities on the chart are bounded by $`\sigma/A`$ in Euclidean arclength, locally in $`L^2`$. Use relatively compact charts with all the selected arcs contained in compact subcharts. Approximate $`|\sin(\theta-\alpha)|`$ uniformly by finite sums of separated continuous angular functions. For each term the limit is the integral of a product of two $`L^2`$ functions by convergence of convolution in $`L^2`$. Cauchy–Schwarz bounds the uniform approximation error independently of the mollifier. Summing the disjoint pieces gives (3), since at a transverse pair they partition the product of the two conditional arclength laws, and the integrand for parallel directions is zero. This also proves the assertion with a base test, hence the regional assertion by equality of measures.

Almost surely there are no tangencies. Fix one regular embedded loop and consider the other. The mean occupation of its radius $`r`$ tubular neighborhood is $`O(r)`$. In finitely many charts the fixed loop is a $`C^1`$ graph with bounded slope. The tube is covered by vertical strips of thickness $`O(r)`$ about these graphs. The supremum of $`\rho`$ along almost every vertical segment of a fixed coordinate rectangle is integrable in the horizontal variable, by the one-dimensional Sobolev bound and Fubini. This gives the asserted estimate. At any tangency the other loop would spend length divided by $`r`$ tending to infinity in the tube, by differentiability of both arcs. Fatou's lemma excludes this event.

Almost surely a transverse intersection lies at a Lebesgue point of the local density $`\sigma`$ in the squared-mean sense with positive value, by (3). The positive continuous traces on both curves there agree with this value. To justify the latter assertion, use the base representative given by Lebesgue values. The arclength points where the trace differs have zero occupation and may be ignored in (3). Equivalently, in the change-of-variables argument first select intersections where the continuous trace differs from a given continuous base function by more than a threshold. The next paragraph details this use of the argument.

Indeed for smooth $`b`$ on a compact subchart, insert the bounded factor $`\min(1,|r_\gamma e^\lambda-b|)`$ at the first parameter point, with $`r_\gamma`$ the continuous trace from the Sobolev proof. This factor is continuous along that loop. Its conditional occupation equals the ordinary occupation multiplied by $`\min(1,|\sigma-b|)`$. Thus in the limit, the expectation of the sum of this factor at crossings is given by (3) with that multiplier. Choose smooth $`b`$ tending to $`\sigma`$ almost everywhere, and use dominated convergence and the absolute continuity of the intersection measure. This proves the trace claim. The same applies to the other curve.

Suppose there are two distinct crossings. As in the smooth case, of the four loops formed by the two pairs of arcs, two are one-sided and their weighted lengths add to two. At least one has weighted length at most one. We can strictly shorten its corner at a crossing even though the density has only weak derivatives.

Use a conformal chart centered at the crossing. Choose the two cut points on the outgoing branches independently by uniform Euclidean arclength in $`[r,2r]`$ from the corner. For all small $`r`$ the Euclidean chord is shorter than the two deleted pieces by at least $`c r`$ for a fixed $`c>0`$, by transversality. The deleted weighted length equals the corresponding Euclidean length times $`\sigma(0)`$ up to $`o(r)`$, by trace continuity. For the straight chord the same approximation holds in mean. In fact, at any interpolation fraction $`0<t<1`$ between the random endpoints, the point density is bounded by $`C/(r^2 t(1-t))`$ by the same transverse-cone change of variables. Its $`L^2`$ norm is at most $`C/(r\sqrt{t(1-t)})`$. Since $`\|\sigma-\sigma(0)\|_{L^2(B_{3r})}=o(r)`$ and the chord length is $`O(r)`$, integration in $`t`$ proves the mean estimate.

The modified loops are one-sided. Their mean weighted lengths are at least one, by passing to the limit from the same smooth admissible sequence used for the two arcs in the Sobolev proof. On the random chords this passage follows from the preceding $`L^2`$ estimate at fixed $`r`$. On the original pieces it follows from convergence in arclength $`L^1`$ on each whole sampled curve. This contradicts the strict decrease in mean, completing the crossing assertion.

## 4. Angular moments and the flat length element

If the angular probabilities were uniform almost everywhere for $`\rho\,dA_0`$, (3) with the whole family would give $`2/(\pi A)>1`$. Thus some nonconstant moment is nonzero. All odd moments vanish by reversal and the second moment vanishes by isotropy, so the least positive index is $`2k\ge4`$. Choose the probabilities uniform on the zero set of $`\rho`$. By the frequency equation at the end of the Sobolev proof,

```math
 \partial(\sigma m_{2k})=-(2k-1)m_{2k}\partial\sigma .
```

It follows that $`\partial(\sigma^{2k}m_{2k})=0`$. For detail, on compact subcharts $`\sigma`$ is in every finite $`L^p`$ by the two-dimensional Sobolev embedding. Approximate $`\sigma`$ in $`W^{1,2}`$ by smooth functions. Their powers of order $`2k-1`$ converge to $`\sigma^{2k-1}`$ in every finite $`L^p`$ and in $`W^{1,q}`$ for $`1\lt q\lt2`$ by Hölder's inequality. These powers are valid multipliers in the distributional equation by passage to the limit against smooth compact tests. The product rule gives the claim.

Conjugation and the distributional Cauchy–Riemann theorem give holomorphicity. Under oriented changes of conformal coordinates the angular origin rotates by the argument of the coordinate derivative, and the density scales by the inverse of its modulus. Hence $`Q`$ transforms as claimed. Its norm length element is invariant under the deck involution and descends to $`N`$. The bound $`|m_{2k}|\le1`$ gives the stated domination. In particular $`\rho>0`$ almost everywhere, since a nonzero holomorphic differential has only isolated zeros.

This flat length element defines a compact length metric inducing the surface topology. At a zero it is comparable in a chart to $`|z|^\alpha |dz|`$ for some $`\alpha>0`$. By occupation, almost every sampled curve has flat length at most one. Only finitely many free homotopy classes can occur at bounded length in this metric. Indeed after constant-speed reparametrization such loops are equicontinuous, and the free homotopy class is locally constant for uniform convergence on a compact surface.

## 5. A lower bound depending on the first moment that survives

For any fixed angle $`\alpha`$,

```math
 \int|\sin(\theta-\alpha)|\,d\mu_x(\theta)\ \ge\
 \frac1k\sum_{j=0}^{k-1}\sin(\pi j/k)=c_k . \tag{4}
```

To see this, use the polynomial of degree at most $`k-1`$ interpolating $`\sqrt{s}`$ at the distinct values $`s=\sin^2(\pi j/k)`$ and matching its derivative at the interior values. This gives exactly $`k`$ conditions, since the interior nodes occur twice in the list. The polynomial is a lower bound on $`[0,1]`$. For a direct remainder argument first interpolate $`\sqrt{s+\epsilon}`$ for $`\epsilon>0`$. The sign of its $`k`$-th derivative is $`(-1)^{k-1}`$. In the interpolation remainder the product has the same sign, since the simple nodes are zero and, only when $`k`$ is even, one. Let $`\epsilon\downarrow0`$. The bound is strict off the nodes, as the absolute derivative of order $`k`$ is bounded below uniformly for $`0\lt\epsilon\le1`$ on this interval.

After substituting $`s=\sin^2(\theta-\alpha)`$, the polynomial has angular frequencies only at zero and at $`\pm 2j`$ for $`1\le j\lt k`$. Its mean equals the equally spaced average by the vanishing moments. This proves (4). In (3) apply (4) with the first direction fixed. For $`E`$ a positive probability homotopy class the expectation is at least $`c_k P(E)/A`$. By the crossing assertion it equals $`P(E)`$ times the probability of odd intersection with this class. This proves the probability statement and $`A\ge c_k`$.

Finally, equality $`A=c_k`$ would force equality for almost every pair of directions in (4). At almost every base point they must therefore lie in a rotated set of $`k`$ equally spaced lines. In particular $`|m_{2k}|=1`$ almost everywhere. The metric density is then the flat length element of $`Q`$ almost everywhere. In flat charts with $`Q=(dz)^{2k}`$ the directions have $`e^{2ik\theta}=1`$ almost surely. The finitely many zeros are avoided almost surely by the fixed-point estimate in Section 3. Along each remaining typical loop continuity of its tangent vector and the occupation formula force the direction locally constant in these charts. Hence it is a closed one-sided flat geodesic in the regular part.

Such geodesics have only countably many images. On the universal cover of the regular part, a lift of a one-sided closed geodesic develops to the axis of a Euclidean glide reflection. For each deck transformation this axis, if it exists, is unique, since the displacement along the developed line is nonzero. Its preimage under the developing local isometry is a second-countable one-manifold with countably many components. The developed lifted geodesic covers the line at unit speed and its image in the cover is one whole component, by local uniqueness and continuation along the line. There are countably many deck transformations. Countably many curves have area zero, contradicting the absolute continuity of the nonzero occupation measure. This proves strictness and finishes the theorem.

Two separate OpenAI Codex sessions checked different parts of the written proof. See <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/gromov-circle-filling/REVIEW.md>. There is no Lean verification.
