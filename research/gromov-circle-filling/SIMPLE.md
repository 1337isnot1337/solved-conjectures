# Local filling minimality with no topology assumption on the competitor

OpenAI Codex and Cinna Davis, 27 December 2026

This note gives a local result toward <https://github.com/1337isnot1337/solved-conjectures/issues/3035>. The reference region can be any simple Riemannian surface. In higher dimensions we assume injectivity modulo potentials of the geodesic transform of symmetric two-tensors. In particular one can use a round cap strictly within an open hemisphere, in any dimension.

Neither orientability nor a particular topology is required of the competing manifold. Its curvature and derivatives of its metric need not be controlled. The local hypothesis is on distances. The size of the neighborhood can depend on the reference metric. In particular the argument does not cover the closed hemisphere.

## 1. Results

Let $`D`$ be a smooth compact simple Riemannian $`n`$-disk, $`n\ge2`$. Here simplicity includes strict convexity of the boundary, absence of conjugate points and existence of a unique minimizing geodesic depending smoothly on the endpoints, with every geodesic segment minimizing. Use the following tensor hypothesis on $`D`$.

**Tensor hypothesis.** If a square-integrable symmetric two-tensor $`T`$ integrates to zero on almost every maximal unit-speed geodesic, with integrand $`T(\dot\gamma,\dot\gamma)`$, then $`T=d^s\alpha`$ for an $`H^1`$ one-form $`\alpha`$ of zero trace. Here $`d^s`$ denotes the symmetrized covariant derivative.

**Theorem.** There exists $`\epsilon>0`$ depending on $`D`$ with the following property. Let $`M`$ be any compact connected smooth Riemannian $`n`$-manifold with boundary identified diffeomorphically with $`\partial D`$. Assume

- distances in $`M`$ between boundary points are at least their distances in $`D`$, and
- some map $`m:M\to D`$ extending the boundary identification satisfies
  $`d_D(m(x),m(y))\le d_M(x,y)+\epsilon`$ for all $`x,y`$.

Then $`|M|\ge |D|`$, where the bars mean Riemannian volume. Equality implies an isometry extending the boundary identification. The map $`m`$ need not be continuous.

The second assumption holds, for example, in a common isometric realization with the boundaries identified and every point of $`M`$ within $`\epsilon/2`$ of $`D`$, by choosing nearest points. It is only a one-sided comparison. For context, Ivanov's local volume monotonicity theorem at <https://arxiv.org/pdf/1109.4091#page=1> compares smooth nearby metrics on the same disk. Burago and Ivanov at <https://annals.math.princeton.edu/wp-content/uploads/annals-v171-n2-p10-p.pdf> give a global comparison for reference metrics sufficiently close to flat ones.

The tensor hypothesis holds for simple surfaces by Paternain, Salo and Uhlmann, Theorem 1.1 at <https://arxiv.org/pdf/1109.0505#page=2>. For the passage from smooth to square-integrable tensors see Paternain and Zhou, the decomposition on page 3 and the observation immediately after Theorem 1.2 on page 4 at <https://arxiv.org/pdf/1511.04547#page=4>. Alternatively, their implication (1) to (4) makes any tensor in the kernel orthogonal to all smooth solenoidal tensors. These are dense in the square-integrable solenoidal subspace by smooth approximation followed by the solenoidal projection. For simple metrics analytic on a neighborhood, use Stefanov and Uhlmann, Theorem 1.4 at <https://sites.math.washington.edu/~gunther/publications/Papers/jamsfinal.pdf#page=2>.

### Distance profiles

Take a slightly larger simple disk $`N`$ containing $`D`$ in its interior with the extended metric. One can extend the metric smoothly in a collar, enlarge by a small amount, then identify the enlarged disk with the old one by a diffeomorphism converging smoothly to the inclusion. The pulled-back metrics converge smoothly to the original metric, and simplicity is open. Distances on $`D`$ are unchanged since the original geodesics are still minimizing in $`N`$. Fix a closed intermediate neighborhood $`K\subset N^\circ`$ of $`D`$ with $`D\subset K^\circ`$.

Let $`dq`$ be normalized boundary area on $`\partial N`$, $`L=L^2(\partial N,dq)`$, and set

```math
 F_q(p)=-d_N(p,q),\qquad v_q=\nabla F_q .
```

We prove the following stronger assertion. Suppose $`f_q:M\to\mathbb R`$ are 1-Lipschitz, jointly continuous in point and label, with the prescribed values $`F_q`$ on the boundary. If

```math
 \sup_{x\in M}\mathop{\mathrm{dist}}_L(f(x),F(D))\lt\epsilon_0, \tag{1}
```

for sufficiently small $`\epsilon_0`$, then the same conclusion holds. In fact we prove a coercive estimate below.

For the theorem, take $`f_q(x)`$ to be the minimum of

```math
 \sup_{y\in M}\{F_q(m(y))-d_M(x,y)\},\qquad
 \inf_{y\in\partial M}\{F_q(m(y))+d_M(x,y)\}.
```

Both expressions are 1-Lipschitz with common continuity bounds in the label. On the boundary the first is at least the prescribed value and the second equals it. Everywhere the first lies between $`F_q(m(x))`$ and $`F_q(m(x))+\epsilon`$, and the second is at least $`F_q(m(x))-\epsilon`$. Thus (1) holds if $`\epsilon\lt\epsilon_0`$.

## 2. Projection and volume defect

For $`p\in K`$ choose the smooth positive density $`\lambda_q(p)`$ so that the map $`q\mapsto v_q(p)`$ carries $`\lambda_q(p)\,dq`$ to uniform probability on the unit tangent sphere. This map is a diffeomorphism by simplicity. The density has positive upper and lower bounds on the compact set. We have

```math
 \int\lambda_q v_q\otimes v_q\,dq=I/n,\qquad
 \mathop{\mathrm{div}}(\lambda_qv_q)=0. \tag{2}
```

Indeed the coordinates $`(p,q)`$ on the unit tangent bundle use the forward endpoint of the geodesic as the second variable. The geodesic vector field is $`(v_q,0)`$ and Liouville measure in these coordinates is a constant times $`\lambda_q\,dA_N\,dq`$. Invariance proves the divergence identity. We use $`dA`$ for volume measure in any dimension.

For $`a\in L`$ near $`F(D)`$ define $`p=P(a)`$ as the nearby solution of

```math
 \int \lambda_q(p)(a_q-F_q(p))v_q(p)\,dq=0. \tag{3}
```

The derivative in $`p`$ at $`a=F(p)`$ is $`-I/n`$. The map $`F`$ is injective by extending a geodesic to the boundary, and is an immersion by (2). Thus the implicit function theorem gives a smooth projection near the compact image with bounded derivative and values in $`K^\circ`$. For the patching assertion, two different solutions arbitrarily close to the graph over $`F(D)`$ for the same input would approach, along a subsequence, the same graph point by compactness and injectivity, contradicting local uniqueness.

Put $`p=P(f)`$ and $`u=f-F(p)`$. These are Lipschitz maps in local coordinates, $`p`$ has a uniform derivative bound, $`p`$ is the given boundary identification there and $`u`$ vanishes there. We use the almost-everywhere differentials of Hilbert-valued Lipschitz maps. The derivatives agree with the scalar derivatives for almost every label by Fubini and distributional differentiation against label functions. Write

```math
 \begin{aligned}
 A&=dp,\quad Q=AA^*,\quad J=|\det A|,\quad H=|A|^2/n,\quad D_0=H^{n/2}-J,
 \\ B&=\int\lambda_q|du_q|^2\,dq,\quad
 a_0=\int\lambda_q(1-|df_q|^2)\,dq,\quad
 C=C_p(u)=\int u_q\nabla(\lambda_q v_q)\,dq .
 \end{aligned}
```

The matrix norm is Hilbert–Schmidt. The arithmetic-geometric mean inequality gives $`D_0\ge0`$, and $`a_0,B\ge0`$. By (2) the matrix $`C`$ has trace zero. Differentiating (3) gives $`\int\lambda_q v_q\otimes du_q\,dq=-C A`$. Expanding $`df_q=A^*v_q+du_q`$ gives

```math
 1-H=a_0+B-2C:(Q-HI). \tag{4}
```

All matrix products use orthonormal frames and the colon denotes the Euclidean matrix inner product. No symmetry of $`C`$ is needed.

There are positive constants depending only on the reference data such that

```math
 \begin{aligned}
 1-J&\ge c(a_0+B+D_0)-c'|C|^2,
 \\ |1-J|+|Q-I|^2&\le c''(a_0+B+D_0+|C|^2).
 \end{aligned} \tag{5}
```

For $`H\ge1/2`$, $`|Q-HI|^2\le c_1 D_0`$ on the bounded range of $`A`$. Divide $`Q`$ by $`H`$ and apply compactness on nonnegative eigenvalues of sum $`n`$. The gap between one and the square root of their product has positive quadratic part on the sum constraint at the all-ones vector, and vanishes only there. Now use (4) and $`1-J=D_0+(1-H^{n/2})`$. The ratio $`(1-H^{n/2})/(1-H)`$, extended at one, has positive lower and upper bounds. Absorb the mixed term by Young's inequality. For $`H\lt1/2`$ the left side of the first estimate is bounded away from zero, and all the fields are bounded. Equation (4) bounds $`a_0+B+|C|^2`$ away from zero in this case, proving the second estimate too.

The boundary map implies that $`p(M)`$ contains $`D`$. If any interior point were omitted, radial projection in a disk chart from that point would give a map to a sphere of degree one on the boundary modulo two. A boundary fundamental class maps to zero under any extension, with these coefficients. Consequently

```math
 \Gamma=\int_M J\,dA_M-|D|\ge0
```

by the area formula. We claim that for a sufficiently small fixed neighborhood in (1) and some $`c_2>0`$,

```math
 |M|-|D|\ge c_2 R,\qquad
 R=\Gamma+\int_M(a_0+B+D_0+|C|^2)\,dA_M . \tag{6}
```

## 3. Extracting one sheet

Suppose otherwise. Choose a sequence approaching $`F(D)`$ as in (1), with $`R>0`$ and $`|M|-|D|\le o(1)R`$. Write $`\delta=\sqrt R`$ and suppress sequence indices. By (5),

```math
 R\le c_3\int_M|C|^2\,dA_M
 \le c_4\left(\sup_M\|u\|_L^2\right)|M|.
```

The supremum tends to zero by the projection construction. Thus volumes stay bounded, $`\delta\to0`$, and

```math
 \int_M\left(|1-J|+|Q-I|^2\right)\,dA_M=O(\delta^2). \tag{7}
```

In what follows replace $`p`$ by a smooth approximation with the same boundary map, keeping the same notation for the resulting $`p,u,A,Q,J,B,C`$. In a fixed chart on the larger disk we can achieve errors $`o(\delta^2)`$ both uniformly and in $`W^{1,2}`$, with a common derivative bound. For detail, use small interior charts and boundary half-charts with uniformly comparable Euclidean and intrinsic metrics, and a partition of unity. At the boundary first subtract the boundary value extended constantly in the normal chart coordinate, then convolve the odd extension with a symmetric mollifier and add back the boundary value. Use boundary normal charts with tangential coordinates orthonormal at the center, restricting their size as needed. The boundary value has uniformly bounded tangential derivative from the Lipschitz bound on the original map. Local convolutions preserve a uniform derivative bound up to fixed chart factors. For each manifold take the uniform approximation errors small enough that the sum of the partition derivative terms, after subtracting the same original map in every term, is bounded by one. Chart sizes and smoothing scales need not be uniform in the sequence.

The estimates above for the original maps give, for the new ones,

```math
 \begin{aligned}
 &\Gamma=O(\delta^2),\qquad
 \int_M\left(|1-J|+|Q-I|^2+B+a_0\right)\,dA_M=O(\delta^2),
 \\ &\int_M |C|^2\,dA_M\ge c_5\delta^2,\qquad
 \sup_M\|u\|_L=o(1),\qquad
 \sup_M\left|\int\lambda_q u_q v_q\,dq\right|=o(\delta^2).
 \end{aligned} \tag{8}
```

Here $`\Gamma`$ and $`a_0`$ are also evaluated at the new map, and $`\delta`$ is still the original normalization. These changes are justified by smoothness and boundedness of the coefficients on $`K`$, bounded volume and the uniform derivative bounds. The new maps take values in $`K^\circ`$ after shrinking the original neighborhood. We will no longer use (4).

Let $`G\subset D^\circ`$ be the regular values with exactly one preimage and $`J>1/2`$ there. Write $`M_g=p^{-1}(G)`$. We have

```math
 |M\setminus M_g|=O(\delta^2). \tag{9}
```

Indeed $`J\le1/2`$ costs this much source area by (8). Over a regular value of $`D^\circ`$ with multiplicity $`m\ge2`$, all $`m`$ preimages count at most $`2(m-1)`$. Outside $`D`$ every preimage contributes to the excess multiplicity. The integral of the excess multiplicity is $`\Gamma`$. Use the area formula on $`J>1/2`$ and discard the null critical values and boundary image. The set $`G`$ is open, with a smooth inverse sheet by compactness and the local inverse theorem.

## 4. Cancellation without orientations

For a finite list of real numbers define

```math
 \mathcal A(s_1,\ldots,s_m)
 =\int_0^\infty \left[
  \left(\#\{i:s_i>t\}\bmod 2\right)-
  \left(\#\{i:s_i\lt -t\}\bmod 2\right)\right]\,dt .
```

Use residues zero and one. This returns the entry of a singleton and zero for the empty list. Inserting a zero or two identical entries makes no change. Changing one entry from $`s`$ to $`s'`$ changes the result by at most $`|s-s'|`$. These conclusions also hold for lists in $`L`$, applying the formula separately at each label and taking the $`L`$ norm in the last assertion. In particular the aggregate norm is at most the sum of the input norms.

Use target coordinates $`y`$ on a plane domain in $`\mathbb R^n`$ containing $`K`$ and extend by zero to the whole space. For almost every $`y`$ define

```math
 U(y)=\delta^{-1}\mathcal A\big((u(x))_{p(x)=y}\big).
```

The fibers in this formula are finite. Away from the critical values and the boundary image the sheets are locally smooth inverses, so the function is measurable. It is integrable by the area formula. On $`G`$ its derivative is $`g=\delta^{-1}du\,(dp)^{-1}`$ in target coordinates. Set $`g=0`$ off $`G`$. Since the singular values and their reciprocals are uniformly bounded there, (8) gives $`\|g\|_{L^2(dy;L)}=O(1)`$, with the norm including all spatial components.

We claim, in distributions, that

```math
 dU=g\,dy+\nu,\qquad \|\nu\|_{\mathrm{TV}}=O(\delta). \tag{10}
```

We give the slicing argument since (10) includes contributions from critical points of the original map. Fix a coordinate direction $`j`$. For almost every line parallel to it, the inverse image of the line is a compact smooth one-manifold, possibly with boundary on $`\partial M`$. This is Sard's theorem for the other $`n-1`$ coordinate functions together and for their boundary restriction. On this one-manifold, take an interval of the line with regular endpoints avoiding boundary images. Its closed inverse image consists of circles and intervals. The interval endpoints are paired by the intervals and belong to the two fiber lists or to $`\partial M`$, where the deviation is zero.

It follows that the norm of the difference of the two aggregate values is at most $`\delta^{-1}`$ times the integral of $`\|du\|`$ along the inverse image of the interval. For an arc between the two lists, replace one value by its partner. For endpoints on the same list, change one to equal the other and cancel both. Boundary endpoints can be inserted as zeros. Summing the costs gives the bound, using the fundamental theorem for Lipschitz maps on each arc with the derivative along the arc. Here $`\|du\|`$ is the Hilbert–Schmidt norm. On almost every slice the ambient differential exists at almost every point of the slice by coarea applied to the ambient null set of nondifferentiability.

This interval estimate on a full measure set of endpoints bounds variation on each open subinterval by the same arc integral over that subinterval. One can sum over disjoint consecutive intervals with regular endpoints and take one-sided limits for the bounded variation representative. Equivalently, integrate the difference quotient bound along the line against a continuous test function of compact support and pass to the distributional derivative. Coarea for the other $`n-1`$ functions, whose Jacobian is bounded above, now gives

```math
 |\partial_j U|\le c_6\delta^{-1}p_\#(\|du\|\,dA_M)
```

as measures. For the difference quotient version, the test function on the right is averaged over a segment of length equal to the step, so its norm is bounded in the limit by its value at the image point in norm. The estimate holds against finite-dimensional vector tests and thus in $`L`$ by orthogonal projections, or by the Hilbert space representation theorem applied to the dominating measure. On $`G`$ the ordinary derivative was already computed. The variation left off $`G`$ is bounded by

```math
 c_7\delta^{-1}|M\setminus M_g|^{1/2}
 \left(\int_M\|du\|^2\,dA_M\right)^{1/2}=O(\delta)
```

by (8), (9) and the positive lower bound for $`\lambda_q`$. This proves (10).

## 5. Compactness in all dimensions

Write $`\rho=\sup_M\|u\|_L=o(1)`$ and let $`Y`$ be the metric projection of $`U`$ onto the closed Hilbert ball of radius $`\rho/\delta`$. On $`G`$ we have $`Y=U`$, and

```math
 \|U-Y\|_1\le\int_{\mathbb R^n\setminus G}\|U\|_L\,dy
 \le c_8\delta^{-1}\rho\, |M\setminus M_g|=O(\rho\delta)
```

by the area formula and bounded derivative of $`p`$. The projection is 1-Lipschitz and fixes zero. For a vector $`w\in\mathbb R^n`$, (10) writes $`U(\cdot+w)-U`$ as the sum of an $`L^2`$ function of norm $`O(|w|)`$ and an $`L^1`$ function of norm $`O(\delta|w|)`$. Indeed integrate the translated derivative in direction $`w`$ from time zero to one. The second term is initially a measure with the stated variation bound. It is absolutely continuous since the difference and the first term are locally integrable.

Let $`d=\|Y(\cdot+w)-Y\|_2`$. Multiply the pointwise norm of the increment of $`Y`$ by the norm bound from this decomposition of the increment of $`U`$. By Cauchy–Schwarz for the first term and the bound $`2\rho/\delta`$ for the increment of $`Y`$ in the second,

```math
 d^2\le c_9|w|d+c_{10}\rho|w|. \tag{11}
```

For one fixed large translation the two supports are disjoint. Thus $`\|Y\|_2=O(1)`$, and (11) gives a uniform translation modulus tending to zero. Pass to weak limits in $`L^2`$ of $`Y`$ and $`g`$. The limits are $`U_0`$ and $`dU_0`$ by (10) and the integrable error above. The function $`U_0`$ vanishes outside $`D`$ since $`p(M)`$ approaches $`D`$ in the one-sided sense of (1). In particular $`U_0`$ is an $`H^1`$ function with zero trace on $`\partial D`$, valued in $`L`$.

In smooth frames over a neighborhood of $`K`$ the finite-dimensional moment $`C_y(Y(y))`$ converges strongly in $`L^2`$ along a further subsequence to $`C_y(U_0(y))`$. Indeed its coefficients are smooth bounded operators on $`L`$, which we can extend with cutoffs. The translation modulus and bounded support give compactness by the ordinary finite-dimensional translation criterion. This moment is nonzero in the limit, since

```math
 \begin{aligned}
 \int_G |C_y(Y)|^2\,dA_N
 &=\delta^{-2}\int_{M_g}|C|^2J\,dA_M
 \\ &\ge (2\delta^2)^{-1}\int_M |C|^2\,dA_M-o(1)
 \ge c_5/2-o(1).
 \end{aligned}
```

The omitted term is small by (9) and $`\sup|C|\le c_{11}\rho`$. On $`G`$ the first angular moment of $`Y`$ tends uniformly to zero by (8). On $`D\setminus G`$ its integral in norm tends to zero by the previous bound on $`U`$ there and the truncation. Weak convergence therefore gives

```math
 \int\lambda_q(y)(U_0)_q(y)v_q(y)\,dq=0
 \quad\text{for almost every }y\in D. \tag{12}
```

## 6. The transport equation

On $`G`$ define $`T=(I-Q)/(2\delta)`$ at the unique inverse point, identifying vectors and covectors by the metric. Set $`T=0`$ on the complement. The resulting tensors are bounded in $`L^2`$ by (8) and the area formula, so pass to a weak limit $`T_0`$. For the label components $`g_q`$ of the density in (10) we have on $`G`$ the identity

```math
 g_q(v_q)-T(v_q,v_q)
 =g_q((I-Q)v_q)
 -\frac{1-|df_q|^2+|du_q|^2}{2\delta}. \tag{13}
```

This follows by squaring $`df_q=A^*v_q+du_q`$ and using $`du_q=\delta A^*g_q`$ in the metric notation. Extend the right side by zero outside $`G`$. It tends to zero in $`L^1(dA_N\,dq)`$ by Cauchy–Schwarz, (8), the lower bound for the weight, bounded Jacobian and the nonnegativity of the coordinate slack $`1-|df_q|^2`$. Hence

```math
 d(U_0)_q(v_q)=T_0(v_q,v_q)
 \quad\text{for almost every }(y,q)\in D\times\partial N . \tag{14}
```

In unit tangent coordinates put $`W(y,v_q(y))=(U_0)_q(y)`$. By (2), (14) is the geodesic transport equation $`XW=T_0(v,v)`$. No angular differentiability is required. In a flow box, $`q`$ is fixed along a trajectory, so this equality holds distributionally by differentiation in the position variables at fixed label. Extend $`U_0`$ and $`T_0`$ by zero just outside $`D`$. Equation (14) continues to hold there in distributions since $`U_0`$ has zero trace. In geodesic coordinates, Fubini and the one-dimensional Sobolev theorem then give an absolutely continuous representative along almost every trajectory, zero just before entrance and just after exit. A countable cover by flow boxes suffices. Integrating proves the hypothesis on the geodesic integrals of $`T_0`$.

Consequently $`T_0=d^s\alpha`$ with $`\alpha`$ of zero trace. The function $`\alpha_y(v)`$ satisfies exactly the same transport equation and has the same exterior zero values. This follows by smooth approximation of the zero extension, or by differentiation along geodesics in flow boxes. Their difference is constant along almost every trajectory and vanishes there. Therefore $`(U_0)_q=\alpha_y(v_q)`$. By (2) and (12) we have $`\alpha^\sharp/n=0`$. This contradicts the nonzero limiting moment and proves (6).

## 7. Equality

Return to the original Lipschitz projection. If volumes agree, (6) gives $`\Gamma=0`$, $`C=0`$, $`a_0=B=D_0=0`$ almost everywhere. Thus $`Q=I`$ by (5), so $`p`$ is 1-Lipschitz for the length distances by the almost-everywhere derivative bound. For example, use straight segments avoiding the exceptional set in charts up to one-dimensional null sets, then approximation of segments and arbitrarily small chart distortion. Boundary distances follow by continuity and approximation from the interior.

The image contains $`D`$ and the area formula now gives multiplicity one almost everywhere in $`D`$ and zero outside. An open piece of the source cannot map outside $`D`$ since $`J=1`$ almost everywhere. An interior point cannot map to $`\partial D`$, since a small ball around it maps into a boundary half-ball of the same radius but must preserve volume. Two distinct interior points cannot have the same image either. Their disjoint small balls would both map into one ball of the same radius, again contradicting volume preservation. These comparisons use the small-ball volume asymptotics at smooth interior and boundary points. It follows that $`p`$ is a homeomorphism.

For completeness, orient $`M`$ by this homeomorphism. At differentiability points with invertible derivative the sign is positive, by local degree. In the interior, for a smooth harmonic coordinate $`h`$ on the target, the isometric differential gives

```math
 *_M d(h\circ p)=p^*(*_D dh)
```

almost everywhere. The right side is closed in distributions since Lipschitz pullback commutes with exterior differentiation, as follows by local mollification with bounded derivatives. Thus $`h\circ p`$ is harmonic and smooth. It follows that $`p`$ is a smooth local isometry on the interiors. Taking length distances and metric completions proves the isometry on the closed manifolds.

## Scope

The proof uses the fact that over almost all of the good region there is one actual preimage. The cancellation argument at a fold needs two equal entries, and works without orientations. It does not make a collection of fractional sheets into a single sheet. The neighborhood and the smooth reference geometry in (1) are essential to the estimates given here. Two other OpenAI Codex sessions independently checked the proof. The check is recorded at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/gromov-circle-filling/REVIEW.md>. There is no Lean verification.
