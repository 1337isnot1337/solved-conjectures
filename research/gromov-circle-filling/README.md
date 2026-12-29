# Local filling minimality of a round cap with no genus bound

**Partial result, 27 December 2026.** This is a local theorem for Gromov's circle problem, ProofAtlas rank 254. See <https://www.proofatlas.ai/open-problems/#problem-gromovs-filling-area-conjecture> and <https://github.com/1337isnot1337/solved-conjectures/issues/3035>. An independent mathematical check is recorded in the accompanying review. The neighborhood below depends on the cap. The unrestricted hemisphere remains open.

**Global lower bound.** For a circle of length $`2\pi`$, [Joseph Briggs and Chris Wells, Theorem 1.2](https://arxiv.org/pdf/2602.17859#page=1) give the area bound $`\sqrt{3}\,\pi^2/4`$ for compact Riemannian isometric fillings, even without orientability. The conjectured bound for orientable fillings is $`2\pi`$. The sharp comparison here imposes a local hypothesis.

[Chen, Li and Zhong, Theorems 1.1 and 1.2](https://arxiv.org/pdf/2609.08251v1#page=1) subsequently improved the global area bound for compact connected isometric fillings to $`14\zeta(3)/\pi`$ without orientability and to strictly more than $`5.40154`$ with orientability. These bounds are below the proposed $`2\pi`$. The local comparison concerns fillings near a round cap.

**An estimate using cuts.** [Yexu Xing, Theorem 1.1](https://hexagonmath.org/pdf/2612.10363v1#page=1) gives $`\operatorname{area}(M)\ge 2\pi-2\pi\delta_*(M)`$ for orientable fillings of genus $`g\ge2`$ with boundary length $`2\pi`$. The loss $`\delta_*`$ measures the best control of boundary antipodal distances after cutting along $`g-1`$ disjoint circles with connected complement and collapsing each new boundary circle separately. Zero loss suffices for the sharp bound. This is a different sufficient condition from closeness to a round cap.

**Global comparison for smaller radii.** The rescaled sine projection gives sharp minimality for spherical disks up to the radius $`R`$ determined by $`R\tan R=\pi/3`$ in $`(0,\pi/2)`$. There is no closeness or topology assumption on the competitor. It also gives the sharp mass bound for real rectifiable currents in this range. See <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/gromov-circle-filling/SCALED.md>. The original sine projection, including its global estimates for the full profile space, is at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/gromov-circle-filling/SINE.md>.

**One-sided systoles.** The conformal extremum theorem at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/gromov-circle-filling/FLOW.md> gives a different constraint on possible counterexamples. The squared shortest length of an orientation-reversing loop divided by area has no smooth conformal local maximum outside the projective plane. This still allows singular or degenerating limits.

A comparison on conformal branched covers of the round projective plane uses the odd cycles in the permutations of the sheets along projective lines. It gives the strict one-sided inequality for odd abelian covers of the sphere on which the involution acts on the deck group by inversion. The examples include nonhyperelliptic conformal structures in every odd nonorientable genus at least five. See <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/gromov-circle-filling/SHEETS.md>.

In a fixed conformal class, the minimizing density in the relaxed problem has a square-integrable weak derivative. One can represent the density by the mean arclength of a probability distribution of simple loops. A weak geodesic equation holds along almost every loop in the distribution. See <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/gromov-circle-filling/SOBOLEV.md>.

A counterexample to the proposed one-sided inequality in the smallest possible odd genus would yield a relaxed minimum in a fixed conformal class. A nonzero holomorphic differential on the orientation cover would then bound its density from below. Almost every loop in the representing probability would belong to a finite collection of free homotopy classes. See <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/gromov-circle-filling/GLOBAL.md>.

Two further restrictions on this possible limiting metric are known from the argument here. Finitely many ordinary cone points in an otherwise smooth metric cannot account for the shortfall in area. See <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/gromov-circle-filling/POINTS.md>. Even without smoothness, the conditional directions would have to violate the angular regularity estimates in <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/gromov-circle-filling/ANGLE.md>.

The related proof at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/gromov-circle-filling/PROJECTION.md> extends the projection to the whole circle hull. It gives a quadratic mass error for real rectifiable currents that agree with the hemisphere on a fixed rim collar.

For the specific two-form in Züst’s Theorem 1.1 the quadratic comass estimate fails in both directions. The sharp logarithmic corrections are proved at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/gromov-circle-filling/COMASS.md>.

## Extensions beyond the cap proof

The theorem at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/gromov-circle-filling/SIMPLE.md> gives local volume comparison and equality rigidity for every simple Riemannian surface. Higher dimensions require injectivity of the geodesic two-tensor transform modulo potentials. This includes round caps in every dimension. The competing manifold can be nonorientable. At folds, pairs of identical values cancel by a parity calculation.

The stronger local result at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/gromov-circle-filling/MEASURE.md> allows an exceptional set of small volume. Boundary distances must dominate, and the one-sided additive comparison below is required only on the remaining set containing the boundary. Both tolerances depend on the reference metric. It also gives a consequence for weak convergence of degree-one fillings.

The original proof below uses an elementary Fourier argument in place of the general tensor theorem. It applies directly to the equatorial labels on the hemisphere.

## Statement

Let $`H`$ be the open upper unit hemisphere. Fix a closed cap
$`D=\{p\in H:p_3\ge h\}`$ for $`0\lt h\lt 1`$. Use the round metric throughout. For an equatorial unit vector $`n`$ write

```math
 F_n(p)=\arcsin(p\cdot n)=\frac{\pi}{2}-d_{S^2}(p,n).
```

Write $`dn`$ for probability arclength on the equatorial circle and $`L=L^2(S^1,dn;\mathbb R)`$. Regard $`F(p)`$ as a vector in $`L`$. Its coordinates are 1-Lipschitz. In fact the supremum of the coordinate differences realizes round distance, by extending a great-circle segment to the equator.

**Theorem.** There is an $`\epsilon(D)>0`$ with the following property. Let $`M`$ be a compact connected oriented Riemannian surface with one boundary component, identified with $`\partial D`$ by an orientation-preserving diffeomorphism. Let $`f_n:M\to\mathbb R`$ be 1-Lipschitz, jointly continuous in the point and the label, with boundary values $`F_n`$. If

```math
 \sup_{x\in M}\ \inf_{p\in D}\|f(x)-F(p)\|_L \lt \epsilon(D),
```

then

```math
 |M|\ge |D|=2\pi(1-h).
```

Here vertical bars on surfaces denote area. No control of the genus, curvature, conformal structure or injectivity radius of $`M`$ is required. The proof gives the quantitative estimate (5) below.

**Geometric consequence.** Suppose distances in $`M`$ between boundary points dominate their distances in $`D`$. It suffices that the boundary identification extend to a map $`m:M\to D`$, possibly discontinuous, with

```math
 d_D(m(x),m(y))\le d_M(x,y)+\epsilon
 \quad\text{for all }x,y\in M
 \qquad (0\lt\epsilon\lt\epsilon(D)).
```

Indeed, take $`f_n(x)`$ to be the smaller of

```math
 \sup_{y\in M}\{F_n(m(y))-d_M(x,y)\},
 \qquad
 \inf_{q\in\partial M}\{F_n(m(q))+d_M(x,q)\}.
```

Both are 1-Lipschitz and depend continuously on the label. On the boundary the first is at least the prescribed value and the second equals it. The first lies between $`F_n(m(x))`$ and $`F_n(m(x))+\epsilon`$, and the second is at least $`F_n(m(x))-\epsilon`$.

In particular, consider a filling of the full equator with its boundary distances preserved. Suppose it contains an unaltered round outer collar $`0\le p_3\le h`$, leaving a surface with boundary $`\partial D`$. A shortcut across that surface between two points of $`\partial D`$ would shorten a great semicircle between antipodal equatorial points. Indeed the two outside pieces of that semicircle lie in the collar. Thus the boundary inequality holds for the remaining surface. If it satisfies the displayed additive comparison to $`D`$, the full area is at least $`2\pi`$.

## 1. A normal projection and a pointwise identity

We use oriented orthonormal frames, the metric identification of vectors and covectors, and the Hilbert–Schmidt norm for matrices. All estimates are uniform on a slightly larger closed cap $`K\subset H`$ containing $`D`$ in its interior. Write

```math
 z=p_3,\qquad v_n=\nabla F_n(p),\qquad
 \lambda_n=\frac{z}{1-(p\cdot n)^2}.
```

The vector $`v_n`$ is the unit tangent pointing to $`n`$. The change of variable $`n\mapsto v_n`$ takes $`\lambda_n\,dn`$ to uniform probability on the unit tangent circle. For $`p=(r,0,z)`$ and $`n=(\cos t,\sin t,0)`$ the direction in the frame $`((z,0,-r),(0,1,0))`$ is obtained by normalizing $`(z\cos t,\sin t)`$. Its angular derivative is $`\lambda_n`$. Consequently

```math
 \int\lambda_n\,dn=1,\qquad
 \int\lambda_n v_n\otimes v_n\,dn=\tfrac12 I,\qquad
 \mathop{\mathrm{div}}(\lambda_n v_n)=0. \qquad (1)
```

For the last identity use $`\Delta F_n=-\tan F_n`$ and $`v_n(\log z)=-\tan F_n`$. These follow by differentiating $`\sin F_n=p\cdot n`$ on the sphere.

For $`a\in L`$ close to $`F(D)`$ define $`p=P(a)`$ by the local solution of

```math
 \int\lambda_n(p)\,(a_n-F_n(p))\,v_n(p)\,dn=0. \qquad (2)
```

The derivative in $`p`$ at $`a=F(p)`$ is $`-I/2`$ by (1). The implicit function theorem gives a smooth map with uniformly bounded derivative near the compact embedded disk $`F(D)`$. To see that the local choices agree, take solutions close to the graph $`(F(p),p)`$. Two distinct such solutions for the same input arbitrarily close to that graph would, by compactness and injectivity of $`F`$, tend along a subsequence to the same graph point, contradicting local uniqueness. Shrink the neighborhood so that the range is in the interior of $`K`$.

Set $`p=P(f)`$ and $`u=f-F(p)`$ on $`M`$. The map $`p`$ is Lipschitz with uniformly bounded differential, agrees with the given identification on the boundary, and $`u=0`$ there. In a sequence approaching the cap in the sense of the theorem, $`\sup_M\|u\|_L\to0`$. Define the tensor, linear in $`u`$,

```math
 C_p(u)=\int u_n\,\nabla(\lambda_n v_n)\,dn .
```

The covariant derivative acts on the input vector. By (1), $`\mathop{\mathrm{tr}} C_p(u)=0`$. In the formulas below write $`C=C_p(u)`$ and

```math
 \begin{aligned}
 A&=dp,\quad Q=AA^*,\quad J=\det A,\quad D_0=\tfrac12|A|^2-J,
 \\ b_n&=\nabla_M u_n,\quad
 B=\int\lambda_n |b_n|^2\,dn,\quad
 a_0=\int\lambda_n(1-|\nabla_M f_n|^2)\,dn .
 \end{aligned}
```

Here $`D_0,B,a_0`$ are nonnegative. The derivatives can be taken weakly in local charts. The common Lipschitz bound gives the coordinate derivatives for almost every point and label by Fubini and identifies them with the derivatives of the $`L`$-valued maps by testing against functions of the label.

Differentiating (2) gives $`\int\lambda_n v_n b_n^*\,dn=-C A`$. Expand the squared norm of $`\nabla_M f_n=A^*v_n+b_n`$. Using the trace identity gives

```math
 1-J=a_0+D_0+B-2\,C:(Q-JI), \qquad (3)
```

where a colon between matrices denotes the Hilbert–Schmidt inner product. Since $`Q-JI=(A-\mathop{\mathrm{cof}}A)A^*`$ and $`|A-\mathop{\mathrm{cof}}A|^2=4D_0`$, boundedness of $`A`$ gives constants depending only on the fixed cap such that

```math
 \begin{aligned}
 1-J&\ge a_0+\tfrac12 D_0+B-c_1|C|^2,
 \\ |1-J|&\le c_2(a_0+D_0+B+|C|^2).
 \end{aligned} \qquad (4)
```

## 2. A sequence with a vanishing relative area excess

We claim that for some $`c>0`$ in a sufficiently small neighborhood,

```math
 |M|-|D|\ \ge\ c R,\qquad
 R=\int_M(a_0+D_0+B+|C|^2)\,dA_M . \qquad (5)
```

The degree of $`p`$ is one in $`D^\circ`$ and zero outside $`D`$, because its boundary winds once around the disk in $`H`$. In particular $`\int_M J\,dA_M=|D|`$. The signed area formula here and below also follows by applying Stokes to pullbacks of primitives of smooth area densities in a plane chart.

If (5) fails, choose a sequence of competitors approaching $`F(D)`$ with $`|M|-|D|\le o(1) R`$ and $`R>0`$. Indeed when $`R=0`$ equation (3) gives equality of areas. Suppress sequence indices. By (4),

```math
 R\le c_3\int_M |C|^2\,dA_M
 \le c_4 \big(\sup_M\|u\|_L^2\big)|M|.
```

Since $`|M|\le |D|+o(1)R`$, areas stay bounded and $`\delta=\sqrt R\to0`$. We have

```math
 \int_M |1-J|\,dA_M=O(\delta^2),\qquad
 \int_M |Q-I|^2\,dA_M=O(\delta^2). \qquad (6)
```

For the second estimate use $`|Q-JI|\le c_5\sqrt{D_0}`$ and boundedness of $`J`$.

## 3. Keeping the single sheet

Use a positively oriented smooth plane chart for $`H`$, with all metric constants uniformly bounded on $`K`$. For almost every target point the preimages are finite and have nonzero Jacobian, by the area formula and preservation of null sets by Lipschitz maps of equal dimensions. Let $`G\subset D^\circ`$ consist of the points with exactly one preimage and with $`J>1/2`$ there, discarding null exceptional target sets. Put $`M_g=p^{-1}(G)`$. We have

```math
 |M\setminus M_g|=O(\delta^2). \qquad (7)
```

Here are the multiplicity details. The set $`J\le 1/2`$ has area $`O(\delta^2)`$ by (6), and its image counted with absolute multiplicity has the same bound since $`J`$ is bounded. In particular the integral of the negative multiplicity $`N_-`$ on the target is $`O(\delta^2)`$. The positive multiplicity is $`N_+=\mathbf 1_D+N_-`$ almost everywhere. Inside $`D`$, any bad fiber with some point of Jacobian greater than $`1/2`$ must have $`N_-\ge1`$ and then $`N_+\le 2N_-`$. Outside $`D`$ we have $`N_+=N_-`$. Converting back to source area on $`J>1/2`$ proves (7). This uses integer multiplicities. A collection of positively weighted sheets summing to one need not give a single point in a fiber.

Push the normalized deviation forward with signs. In the plane chart define the $`L`$-valued function

```math
 U(y)=\delta^{-1}\sum_{p(x)=y}\mathop{\mathrm{sgn}}J(x)\,u(x)
```

almost everywhere, with zero value off the image. We use $`p`$ for its chart representation as well when taking preimages. This is integrable by the area formula and compactly supported in the chart image of $`K`$. Its distributional derivative splits as

```math
 dU=g\,dy+\nu,\qquad
 \|g\|_{L^2(dy;L)}=O(1),\qquad
 \|\nu\|_{\mathrm{TV}}=O(\delta). \qquad (8)
```

On $`G`$, $`g`$ is $`\delta^{-1}du\,(dp)^{-1}`$ at the unique preimage, in target coordinates, and $`g=0`$ elsewhere. The singular values of $`dp`$ on $`M_g`$ are bounded above and below. Thus the estimate on $`g`$ follows from $`\int_M B\le\delta^2`$ and the uniform positive lower bound on $`\lambda_n`$.

For the full derivative, pair with a smooth compactly supported one-form $`\eta`$ on the plane. The change of variables with signs and $`u|_{\partial M}=0`$ give

```math
 \int U\,d\eta
 =\delta^{-1}\int_M u\,p^*(d\eta)
 =-\delta^{-1}\int_M du\wedge p^*\eta .
```

This identity holds after pairing with any element of $`L`$. It follows by Stokes for Lipschitz functions, or by smooth approximation in charts with the zero trace for $`u`$. The part of the last integral on $`M_g`$ gives the stated density by the area formula. The rest is a vector measure of variation bounded by

```math
 \frac{c_6}{\delta}\int_{M\setminus M_g}\|du\|_L\,dA_M
 \le \frac{c_7}{\delta}|M\setminus M_g|^{1/2}
        \left(\int_M B\,dA_M\right)^{1/2}=O(\delta).
```

This estimate includes critical points. No differentiation of a discontinuous inverse across the edge of $`G`$ is needed.

The planar Sobolev inequality for functions of bounded variation gives $`\|U\|_{L^2(dy;L)}=O(1)`$. To see the vector-valued version, mollify, apply the scalar inequality to the pointwise Hilbert norm, then use Fatou's lemma. Along a subsequence $`U`$ has a weak limit $`U_0`$ in this space and $`g`$ has a weak limit there equal to $`dU_0`$ by (8). Thus $`U_0`$ is a compactly supported Sobolev function. Use smooth coordinate frames on a neighborhood of $`K`$ and extend the coefficient fields smoothly with cutoffs when working in the entire plane.

The moment $`V(y)=C_y(U(y))`$ converges **strongly** in $`L^2`$ along a further subsequence, to $`C_y(U_0(y))`$. Indeed, this finite-dimensional field is bounded in $`L^2`$ and its distributional derivative is the sum of a bounded $`L^2`$ field and a measure tending to zero in total variation. This follows from (8) and the product rule, since the coefficients of $`C_y`$ and their derivatives are bounded. On squares of side $`s`$ the planar Sobolev–Poincaré inequality bounds the $`L^2`$ norm of the difference from the mean by a constant times the variation on the square. Squaring and summing over a fixed box containing the support gives a squared error at most

```math
 c_8\left(s^2\|\text{density part}\|_2^2
       +\|\text{measure part}\|_{\mathrm{TV}}^2\right).
```

For fixed $`s`$ the means lie in a bounded finite-dimensional set. Taking $`s`$ arbitrarily small proves the compactness claim.

This limiting moment is nonzero. Indeed, on $`G`$ the signed sum is a single term. Hence

```math
 \int_G |V|^2\,dA_H
 =\delta^{-2}\int_{M_g}|C|^2 J\,dA_M
 \ge \frac{1}{2\delta^2}\int_M|C|^2\,dA_M-o(1)
 \ge \frac{1}{2c_3}-o(1).
```

The error is small by (7) and $`\sup_M|C|\to0`$. Also (2) holds with $`u`$ replaced by $`U_0`$ at almost every target point. It holds for the signed sum by linearity and passes to the weak limit.

## 4. The limiting transport equation

On $`G`$ define the symmetric tensor $`T=(I-Q)/(2\delta)`$ at the unique preimage and use zero off $`G`$. By (6) and boundedness of $`J`$ these fields are bounded in $`L^2`$. Extract a weak limit $`T_0`$. We use the round metric to identify the covariant and contravariant tensors and write $`g_n`$ for the label components of the density in (8).

On $`G`$ we have $`b_n=\delta A^* g_n^\sharp`$, where the sharp sign means raising an index. Thus the identity for the coordinate gradient gives

```math
 \begin{aligned}
 g_n(v_n)-T(v_n,v_n)
 &=g_n((I-Q)v_n)
 \\ &\quad-\frac{1-|\nabla_M f_n|^2+|b_n|^2}{2\delta}.
 \end{aligned} \qquad (9)
```

Extend the right side by zero off $`G`$. Its $`L^1(dA_H\,dn)`$ norm is $`O(\delta)`$. For the first term use (6), the bounded Jacobian and (8). For the second use nonnegativity of the slack for each label and $`\int_M(a_0+B)\le\delta^2`$. The weights are bounded below. Passing to the weak limits on the left gives

```math
 d(U_0)_n(v_n)=T_0(v_n,v_n)
 \quad\text{for almost every point and label}. \qquad (10)
```

Both fields vanish off a compact subset of the open hemisphere.

## 5. Straightening the great circles

Use gnomonic coordinates $`y\in\mathbb R^2`$, so $`p=(y,1)/\sqrt{1+|y|^2}`$. Identify the equatorial label with its planar unit vector and put

```math
 w(y,n)=\sqrt{1+|y|^2-(y\cdot n)^2}.
```

The direction $`v_n=(n-(p\cdot n)p)/\sqrt{1-(p\cdot n)^2}`$ has chart components $`(1+|y|^2)n/w`$. Since $`n\cdot\nabla_y w=0`$, equation (10) becomes

```math
 n\cdot\nabla_y W(y,n)=n^\top S(y)n,\qquad
 W=w(U_0)_n,\quad S=(1+|y|^2)[T_0]_{\mathrm{cov}},
```

where the last matrix is the covariant coordinate matrix of the tensor. Both sides are understood on the whole plane. Take the Fourier transform in $`y`$. For almost every nonzero frequency $`\xi`$ we have

```math
 i(\xi\cdot n)\widehat W(\xi,n)=n^\top \widehat S(\xi)n
 \quad\text{for almost all }n,\qquad
 \widehat W(\xi,\cdot)\in L .
```

Here the Fourier-transformed space is complexified. The quadratic polynomial on the right must vanish at both unit vectors perpendicular to $`\xi`$. Otherwise the quotient would have a non-square-integrable pole in the angle. In coordinates with $`\xi`$ horizontal its $`n_2^2`$ coefficient is therefore zero. Dividing by $`\xi\cdot n`$ leaves a linear function of $`n`$. Orthogonal projection off the span of the two coordinate functions of $`n`$ commutes with the Fourier transform in $`y`$. By Plancherel, $`W(y,n)=a(y)\cdot n`$ for a planar vector field $`a`$.

It follows from the formula for the chart components of $`v_n`$ that $`(U_0)_n`$ is a covector applied to $`v_n`$, with covector components $`a(y)/(1+|y|^2)`$ independent of $`n`$. Its moment in (2) vanishes. The middle identity in (1) now forces this covector to vanish almost everywhere. This contradicts the nonzero limiting moment in Section 3, proving (5) and the theorem.

## Scope and sources

The main distinction from real-chain comparisons occurs in (7). Peng and Wu (<https://doi.org/10.5281/zenodo.25223104>) use fractional sheets to beat the hemisphere with the outer collar fixed. They answer a stronger question about real currents posed by Züst (<https://arxiv.org/abs/2104.04498>). The theorem here uses a degree-one projection of an oriented surface and imposes a neighborhood condition. It gives no positive lower bound on the size of that neighborhood as $`h\to0`$.

Gromov's conjecture (<https://www.ihes.fr/~gromov/wp/site/wp-content/uploads/2018/08/fillingRiemannianManifolds.pdf#page=13>) asks for the sharp lower bound without such a neighborhood or collar. The disk case follows from Pu's inequality and the genus-one case is due to Bangert, Croke, Ivanov and Katz (<https://arxiv.org/abs/math/0405583>). Burago and Ivanov (<https://annals.math.princeton.edu/wp-content/uploads/annals-v171-n2-p10-p.pdf>) prove minimality for metrics close to a flat one. Here the fixed cap can have any radius strictly below a hemisphere, while the competitor is restricted by its distance profiles.

OpenAI Codex developed this argument for Cinna Davis. The verification is a written mathematical review. No formal proof is claimed.
