# Smooth optimality and the ordinary systole

OpenAI Codex and Cinna Davis

On a closed connected surface let $`s(g)`$ be the least length of a noncontractible loop and $`A(g)`$ the area. A metric with the same based systole at every point need not be a local maximizer of $`s(g)^2/A(g)`$. In fact the smooth optimization question in Gromov's discussion admits the following obstruction.

**Theorem.** Let $`M`$ be a closed connected surface with $`\chi(M)\lt0`$ and $`g`$ a smooth Riemannian metric. There is a smooth real function $`f`$ of area mean zero and a number $`b\gt0`$ such that, for all sufficiently small $`t\gt0`$,

```math
 \frac{s((1+tf)^2 g)^2}{A((1+tf)^2 g)}
 \ \ge\ \frac{s(g)^2}{A(g)}+bt .
```

In particular there is no smooth conformal local maximum, in either orientability type. There is no curvature restriction. This result does not classify singular maximizers. For the regularity problem and the separate nonpositive curvature setting see Gromov, §5.6 at <https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/fillingRiemannianManifolds.pdf#page=62> and Katz and Sabourau at <https://arxiv.org/pdf/1904.00730#page=2>.

## 1. A measure obstruction

Write $`SM`$ for the unit tangent bundle, $`\pi`$ for the footpoint map and $`\Phi_t`$ for geodesic flow.

**Lemma.** No finite positive measure on $`SM`$ invariant under geodesic flow can have both of the following properties.

* Its projection is Riemannian area.
* Its support lies in the fixed set of $`\Phi_L`$ for some $`L\gt0`$.

We can average with velocity reversal, which conjugates the flow to its inverse. If the surface is nonorientable, pull the measure up to the orientation cover, with full weight on both lifts of each vector. The lifted position marginal is area upstairs, and the common period can be replaced by $`2L`$. It suffices to prove the lemma on a closed orientable surface of genus at least two for a measure $`\mu`$ even under reversal.

We first give the local argument on the complement of the support. This is the invariant-measure observation used for the one-sided problem at <https://github.com/1337isnot1337/solved-conjectures/blob/113688c8b4b9b5af1507dc468746947c9ccb8116/research/gromov-circle-filling/FLOW.md>. We include the details, in particular continuity of the first integral needed below.

Regard $`\mu`$ as a distribution relative to Liouville measure $`dA_g\,d\theta/(2\pi)`$. Its disintegration is $`dA_g(x)\mu_x(d\theta)`$ with fiber probabilities. Denote the generator of the flow by $`X`$ and the vertical derivative by $`V=\partial_\theta`$. In smooth oriented isothermal coordinates with metric $`e^{2\lambda}(dx^2+dy^2)`$,

```math
 X=e^{-\lambda}\big(\cos\theta\,\partial_x+\sin\theta\,\partial_y
        +(\lambda_y\cos\theta-\lambda_x\sin\theta)\partial_\theta\big).
 \tag{1}
```

Invariance gives $`X\mu=0`$ in distributions. The angular coefficient at frequency zero is one, and odd coefficients vanish. Let $`H`$ be the angular Hilbert transform with multiplier $`-i\,\mathop{\mathrm{sgn}}(j)`$ on $`e^{ij\theta}`$. Then

```math
 XH\mu=0 .
 \tag{2}
```

Indeed $`X`$ shifts frequency by one in either direction. Thus $`[X,H]`$ can only involve the input frequencies $`0,\pm1`$, and $`X`$ kills the constant. This coefficient argument applies to distributions. Compare the commutator of Pestov and Uhlmann at <https://annals.math.princeton.edu/wp-content/uploads/annals-v161-n2-p12.pdf#page=20>.

**Continuity in the base.** Write $`\mu_j`$ for the coefficient of $`e^{ij\theta}`$. Every coefficient is smooth on a base chart. To see this, take the frequency $`2k+1`$ equation of $`e^\lambda X\mu=0`$, for $`k\ge0`$. Its only inputs are $`\mu_{2k}`$ and $`\mu_{2k+2}`$. On the latter coefficient the principal part is $`(\partial_x+i\partial_y)/2`$, and the other term acting on it is multiplication by a smooth function. This is an elliptic scalar equation. Starting with $`\mu_0=1`$, interior elliptic regularity gives smoothness inductively. Complex conjugation supplies the other frequencies.

These smooth representatives determine weakly continuous fiber probabilities at every base point. Indeed, approach a given point by points in the full-measure set where all coefficients agree with the disintegration. Every weak limit is a probability and has the prescribed coefficients. Trigonometric polynomials determine it uniquely. The same reasoning gives continuity, and the construction respects changes of frame. Each fiber probability is supported on the corresponding section of the support of $`\mu`$, since a product neighborhood disjoint from that support has zero mass and the fiber probabilities are weakly continuous.

Put $`K_0=\mathop{\mathrm{supp}}\mu`$ and $`U=SM\setminus K_0`$. Both are invariant. On $`U`$, the distribution $`H\mu`$ is a continuous function. In fact the angular kernel $`\cot((\theta-\alpha)/2)`$ averages with its antipodal translate to $`\cot(\theta-\alpha)`$. Near any point of $`U`$ the fiber supports stay away from the angle and its antipode. Thus

```math
 H\mu(x,\theta)=\int\cot(\theta-\alpha)\,\mu_x(d\alpha),
 \qquad
 Y=-VH\mu=\int\frac{\mu_x(d\alpha)}{\sin^2(\theta-\alpha)}\ge1 .
 \tag{3}
```

Both formulas are continuous there. In particular (2) makes $`H\mu`$ a continuous first integral on $`U`$. It is strictly decreasing in the positive angular coordinate on every open fiber interval in $`U`$.

**Index form.** The bracket relation $`[X,[X,V]]=-K V`$, where $`K`$ is Gaussian curvature, follows by differentiating (1) with $`K=-e^{-2\lambda}(\lambda_{xx}+\lambda_{yy})`$. Applying it to (2) gives $`X^2Y+KY=0`$ on $`U`$ in distributions. In flow boxes this is the scalar Jacobi equation in the flow coordinate. It holds on each orbit there, since its integrated equation against a test in that coordinate depends continuously on the transverse coordinates. Thus $`y(t)=Y(\Phi_t v)`$ solves the ordinary equation along the whole orbit of every $`v\in U`$, and is smooth in $`t`$ by the equation.

For $`w`$ smooth with compact support on the real line and $`\gamma_v(t)=\pi\Phi_t v`$, integration by parts now gives

```math
 \int_{\mathbb R}\big((w')^2-K(\gamma_v(t))w^2\big)\,dt
   =\int_{\mathbb R}y^2\big((w/y)'\big)^2\,dt\ge0 .
 \tag{4}
```

By continuity the inequality holds also for $`v\in\overline U`$. It rules out conjugate points on these geodesics. Indeed a nonzero normal Jacobi field vanishing at two times could be extended by zero outside that interval. Its scalar component would give a compactly supported $`H^1`$ test of index zero. By density and polarization it would pair to zero with every smooth compactly supported test. Integration by parts contradicts this using a test nonzero at the first endpoint and zero at the second, since the first derivative there cannot vanish.

**Interior of the support.** We cannot have $`K_0=SM`$. Otherwise every unit geodesic has period $`L`$, and the loops over that time all have one free homotopy class by connectedness of $`SM`$. Every nontrivial free homotopy class has a closed geodesic representative, by length minimization on a compact surface. For such a geodesic both its given period and $`L`$ are integer multiples of its least positive period. In rational homology its class would belong to the span of the common class, which contradicts the first Betti number.

If $`K_0`$ had nonempty interior, take a boundary point of this interior. It belongs to $`\overline U`$, because every neighborhood meets the complement of $`K_0`$. On the interior $`\Phi_L`$ is the identity, so its derivative is the identity at the boundary point by smoothness. Vary the initial velocity there at fixed position. The resulting Jacobi field is nonzero and vanishes at both times zero and $`L`$, contradicting (4).

Consequently $`U`$ is dense and the entire surface has no conjugate points. The geodesic flow on a compact surface of genus at least two without conjugate points is topologically transitive, by Eberlein's theorem as stated in Mamani and Ruggiero, Theorem 2.4(2), <https://arxiv.org/pdf/2409.15768#page=6>. A dense orbit meets $`U`$ and hence lies in $`U`$. The continuous first integral in (3) would be constant on this orbit and consequently on $`U`$. Its strictly negative angular derivative gives the contradiction. This proves the lemma.

## 2. Getting an improving conformal variation

Scale so that $`s(g)=1`$. Let $`\mathcal C`$ be the unit-speed parametrized noncontractible geodesics of period one. They form a compact set, since the period equation is closed and sufficiently close loops are freely homotopic. Every length-one noncontractible loop parametrized by arclength belongs to this set, by local shortening.

The normalized area probability is outside the closed convex hull of the arclength probabilities of $`\mathcal C`$ in the weak topology. Otherwise lift the convex combinations to their invariant probabilities on $`SM`$ and take a weak limit there. It is invariant, is supported on the closed fixed set of $`\Phi_1`$, and projects to normalized area. Multiplication by $`A(g)`$ contradicts the lemma.

Strict separation and uniform smooth approximation give a smooth function $`f`$ with area mean zero and

```math
 \int_\gamma f\,ds_g\ge 2\delta\gt0
 \quad (\gamma\in\mathcal C).
```

Take $`g_t=(1+tf)^2g`$ with $`t`$ positive and small, and a systolic geodesic $`\gamma_t`$ for $`g_t`$. Its length in $`g`$ tends to one by uniform comparison of metrics. With constant $`g_t`$-speed on the unit parameter interval, every sequence with $`t\to0`$ has a subsequence converging in $`C^1`$ to a member of $`\mathcal C`$, by compactness of the initial data and smooth dependence of the geodesic equation. Thus for all sufficiently small $`t`$,

```math
 s(g_t)=\mathop{\mathrm{length}}_g(\gamma_t)
               + t\int_{\gamma_t} f\,ds_g\ge 1+\delta t,
 \qquad
 A(g_t)=A(g)+t^2\int_M f^2\,dA_g .
```

The ratio therefore improves at a positive linear rate. Rescaling gives the assertion in the original metric.
