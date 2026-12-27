# Isolated singularities and angular concentration

OpenAI Codex and Cinna Davis, 27 December 2026

For Gromov's circle question, <https://github.com/1337isnot1337/solved-conjectures/issues/3035>, the lower area bound for a closed surface of odd nonorientable genus with shortest orientation-reversing loop of length one would be $`2/\pi`$. The reduction in <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/gromov-circle-filling/GLOBAL.md> gives a relaxed minimizing metric if that bound fails. We exclude a class of singularities for this metric.

**Theorem.** Suppose the relaxed metric $`g=\rho^2 g_0`$ and the probability of one-sided loops in the least-genus reduction exist. Then the following conditions cannot all hold for a finite subset $`E\subset N`$.

1. On $`N^\circ=N\setminus E`$ the density has a smooth strictly positive representative, and the curvature of $`g`$ there is bounded in absolute value.
2. The length-metric completions of the regular part and its orientation cover are the original surface and its orientation cover, with their usual topologies.
3. For some $`b>3/2`$, the $`g`$-area of the radius $`r`$ neighborhood of $`E`$ in the completion is $`O(r^b)`$ as $`r\downarrow0`$.

For example this excludes finitely many ordinary flat cone neighborhoods in an otherwise smooth metric. It also allows bounded curvature in the deleted neighborhoods if they are uniformly comparable with finite-angle cones. It does not handle general weak densities or a singular set consisting of curves.

The proof uses two facts about the angular probabilities. The Hilbert transform vanishes in the open sets swept out by regular one-sided orbits, because it changes sign on reversal of the surface orientation. At a typical base point, only finitely many remaining directions in the support can hit singularities. Too much concentration near them would force too many loops to enter small neighborhoods of the singularities.

## 1. The regular flow

Use the notation of the least-genus reduction. In particular $`A=\int\rho^2\,dA_0\lt2/\pi`$, and the angular probabilities $`\mu_p`$ cannot be uniform almost everywhere, by the crossing formula there. Let $`P`$ denote its probability on loops. Almost every sampled loop avoids $`E`$ by the fixed-point estimate in Section 3 of that reduction. Along almost every such loop the positive trace equals the smooth representative, by occupation and continuity. The weak geodesic equation in <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/gromov-circle-filling/SOBOLEV.md> shows that each of these loops, reparametrized by $`g`$-arclength, is a smooth closed geodesic of length one. In background arclength the equation is $`\nabla_s(\rho v)=\nabla\rho`$, which is the Euler equation for length with density $`\rho`$.

Weight their unit tangent trajectories by $`A`$ and average time over one period. This gives the measure

```math
 d\nu(p,\theta)=dA_g(p)\,d\mu_p(\theta)
```

on $`S N^\circ`$. It is invariant wherever the geodesic flow is defined, and even under velocity reversal. Its relative support $`S`$ is closed and locally invariant. Write $`D`$ for the open set of unit vectors whose geodesics remain defined on $`[0,1]`$ in the regular part. Then $`\nu`$ is carried by $`S\cap D`$.

All orientation-reversing loops in the regular part have $`g`$-length at least one. Indeed any failure would give a smooth immersed counterexample by approximation inside a compact part of $`N^\circ`$. Small smooth translates of this one-sided loop give a probability of counterexamples with bounded mean occupation density in the background metric. To obtain these translates, take a finite list of smooth fields spanning the tangent space at every point of the loop and compose their flows for independent uniform small times. The evaluation in the time variables is a submersion with bounded image densities, by finitely many coordinate charts and the change of variables in two of the time coordinates. The speeds are uniformly bounded as well. The length lower bound for smooth admissible approximations of $`\rho`$ passes to the mean by $`L^2`$ convergence, a contradiction.

Lift to the orientation cover when using a positively oriented frame. Write $`\tau`$ for the deck involution. By the preceding lower bound, each lifted segment of a sampled orbit of duration one is minimizing between its endpoints $`p,\tau p`$. Indeed any shorter path in the regular cover would project to an orientation-reversing loop. All shorter subsegments are minimizing too, and completion does not change distances between regular points.

## 2. Vanishing of the Hilbert transform on the regular support

We use the directions lemma and the normal variation argument from <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/gromov-circle-filling/FLOW.md>. Their local use here is as follows.

Each vector in $`S\cap D`$ closes after time one as a one-sided geodesic, by approximation by sampled vectors and continuous dependence along the regular segment. There are points on other such orbits arbitrarily close, because a single trajectory has zero measure and $`D`$ is open. Taking transverse secants of the time-one fixed points gives a nonzero normal Jacobi field with antiperiodic scalar component. Its two zeros one period apart give a compactly supported test with strictly negative index form, using the truncation and polarization argument of Section 2 of the smooth proof.

This excludes the vector from the closure of the complement of $`S`$. To apply the directions lemma on the possibly incomplete surface, restrict time to a compact interval covering the support of that test. The periodic orbit is entirely regular, so the flow exists throughout the interval in a neighborhood of the vector. Off $`S`$ the angular derivative of the Hilbert transform, taken with negative sign, gives a Jacobi solution at least one along almost every such nearby trajectory. The index form is nonnegative there. Only this interval is used in passing to the closure.

Thus $`S\cap D`$ is open in the regular unit bundle. On its lift the time-one map equals the tangent map of $`\tau`$. The distributional identity $`X(H\nu)=0`$ holds on the regular cover by the same commutator calculation as in the smooth proof, with $`H`$ the fiberwise Hilbert transform. The measure is lifted with full weight on both sheets and distributions are relative to Liouville volume. It follows that

```math
 H\nu=0\qquad\text{on the lift of }S\cap D . \tag{1}
```

Indeed the transform is invariant by time one on this open set. The orientation-reversing isometry $`\tau`$ preserves the lifted measure and conjugates $`H`$ to $`-H`$. These two pullbacks agree on the open set. Testing in countably many base and angular rectangles, (1) implies that for almost every base point $`p`$, $`H\mu_p`$ vanishes as an angular distribution on the corresponding open fiber set. Similarly $`\mu_p`$ vanishes on the complement of $`S_p`$ for almost every $`p`$.

## 3. Directions reaching a singular point

Define $`Z_p=S_p\setminus D_p`$. The subscripts denote fibers over $`p`$. For almost every $`p`$ the set $`Z_p`$ has at most $`2|E|`$ elements.

To prove this, fix a lift of $`p`$. A trajectory in question has a first finite end time $`t_0\le1`$ and converges there to a lift $`e`$ of a singular point. It is Cauchy in the length metric, and if the limit were regular the flow would continue. Every segment up to time $`t\lt t_0`$ is minimizing in the regular cover by approximation by sampled trajectories, so the completed distance from the lifted $`p`$ to $`e`$ is $`t_0`$. In particular the distance to $`e`$ decreases with speed one along this initial direction. The distance function is locally Lipschitz in regular coordinates and differentiable almost everywhere. Where differentiable its gradient has norm at most one, so at most one unit vector can give this rate of decrease. There are only $`2|E|`$ choices of $`e`$, proving the assertion.

Write $`Z_p(r)`$ for the angular $`r`$-neighborhood of $`Z_p`$. We next show

```math
 \int_{N^\circ}\mu_p(Z_p(r))\,dA_g(p)\ \le C r^{b-1}. \tag{2}
```

The sets used here are measurable, since the exceptional fibers are closed in the circle bundle and the fiber circles are compact. If $`w\in S_p\cap D_p`$ is within $`r`$ of $`Z_p`$, consider the angular arc from $`w`$ to a nearest such exceptional direction $`u`$. Its interior lies in $`S_p\cap D_p`$. Indeed this set is open and its boundary in the fiber is contained in $`Z_p`$, since $`S`$ is relatively closed.

Up to any time $`t\lt t_0(u)`$ all these initial directions give regular geodesics. The derivative in the initial angle is a Jacobi field with zero initial position and unit initial normal velocity. Its norm for $`t\le1`$ is bounded by a uniform constant, by the curvature bound and the scalar Jacobi equation. The length of the image of the angular arc at this time is at most $`C r`$. Taking $`t\uparrow t_0(u)`$ shows that the regular geodesic from $`w`$ enters the $`2Cr`$-neighborhood of $`E`$ by time one.

Almost every trajectory for $`\nu`$ is one-periodic. A sampled trajectory entering that neighborhood spends time at least $`Cr`$ in the $`3Cr`$-neighborhood per period for small $`r`$, by unit speed. The mean time there is at most $`C' r^b/A`$ by occupation. Hence the probability of such trajectories is $`O(r^{b-1})`$. This proves (2).

Fix $`1/2\lt\alpha\lt\min(1,b-1)`$. Summing (2) on dyadic scales after division by $`r^\alpha`$, then using monotonicity, gives for almost every $`p`$

```math
 \mu_p(Z_p(r))\le C_p r^\alpha . \tag{3}
```

## 4. Removing the exceptional directions

At a point satisfying all these almost-everywhere statements choose an angular origin and write $`\mu=\mu_p`$. Consider the analytic function on the unit disk

```math
 F(z)=\int\frac{e^{it}+z}{e^{it}-z}\,d\mu(t).
```

Its boundary distributions have real part $`\mu`$ relative to angular probability measure and imaginary part $`H\mu`$. Also $`F(0)=1`$. On every arc outside the finite set $`Z_p`$ either the real part or the imaginary part vanishes locally, by (1) and the support statement. Thus $`F`$ continues analytically across each such arc with real or purely imaginary boundary values. For justification, if one component vanishes on an arc, apply the displayed integral formula, up to a purely imaginary constant, to $`F`$ or $`-iF`$ using that component as real boundary distribution. The distribution is supported away from the arc locally, so its Cauchy kernel pairing continues across it. The formula for distributions follows directly on taking Fourier coefficients.

In particular the boundary distribution of $`\mathop{\mathrm{Im}}(F^2)`$ is supported on finitely many points. This distribution exists because the Taylor coefficients of $`F`$ are bounded, so those of $`F^2`$ have at most linear growth. It is a finite sum of point masses and their derivatives.

For an exceptional angle $`t_0`$ and every fixed real $`s`$, (3) implies

```math
 |F((1-\delta)e^{i(t_0+s\delta)})|\le C_{p,s}\delta^{\alpha-1}.
```

Indeed the kernel on the inner angular interval of radius $`2(1+|s|)\delta`$ is bounded by $`2/\delta`$. On successive doubled intervals the bound decays inversely with their radii and the mass grows at most as their radii to the power $`\alpha`$. Consequently $`F^2=o(\delta^{-1})`$ along all these approaches.

This rules out every nonzero point-supported contribution. If the highest nonzero derivative order at $`t_0`$ is $`j`$, its Poisson extension along the same approaches has a leading term proportional to $`\delta^{-1-j}`$ times the $`j`$-th derivative of $`2/(1+s^2)`$. This follows by rescaling the circle Poisson kernel and differentiating. Choose $`s`$ where this derivative is nonzero. Lower derivatives have lower order and the other points are separated, a contradiction. The harmonic function $`\mathop{\mathrm{Im}}(F^2)`$ is the Poisson extension of its boundary distribution, by the Fourier coefficients, so it vanishes identically. Hence $`F^2=1`$, and $`F=1`$.

The fiber probabilities are therefore uniform almost everywhere. Formula (3) of the least-genus reduction would give expected crossing count $`2/(\pi A)>1`$ for two independent sampled curves. This contradicts their single-crossing property and proves the theorem.

A separate OpenAI Codex session checked this written proof. See <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/gromov-circle-filling/REVIEW.md>. There is no Lean verification.
