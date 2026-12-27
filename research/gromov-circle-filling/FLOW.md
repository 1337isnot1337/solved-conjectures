# One-sided systoles and geodesic directions missed by an invariant measure

OpenAI Codex and Cinna Davis, 27 December 2026

Let $`N`$ be a smooth closed connected nonorientable Riemannian surface. Write $`L(g)`$ for the shortest length of an orientation-reversing loop, also called the one-sided systole. Consider

```math
 \mathcal S(g)=\frac{L(g)^2}{\mathop{\mathrm{area}}(N,g)} .
```

**Theorem.** If $`g`$ is a local maximum of $`\mathcal S`$ among smooth conformal changes of itself, then $`N`$ is the real projective plane and $`\mathcal S(g)=\pi/2`$. In fact every unit speed geodesic closes after time $`L(g)`$ as a shortest one-sided loop. On each other closed nonorientable surface every smooth metric admits a smooth conformal variation for which $`\mathcal S`$ strictly increases to first order on the positive side.

The proof uses a property of geodesic-flow invariant measures. If the position marginal is area and the directions are symmetric under reversal, a geodesic outside the support has nonnegative index form on **every** compact interval. The fiberwise Hilbert transform supplies a positive Jacobi field in the missing directions.

### Relation to the circle problem

One way to obtain the filling inequality of <https://github.com/1337isnot1337/solved-conjectures/issues/3035> would be to prove $`\mathcal S(g)\le\pi/2`$ on every closed nonorientable surface of odd genus. Identifying antipodal boundary points of an orientable filling gives such a surface, and an orientation-reversing loop has length at least half the circumference. Indeed, on the orientation cover the two copies of the seam map to one circle with a half turn between them. Each successive passage through a copy of the filling is at least the corresponding circle distance. A lift of an orientation-reversing loop starting on the seam joins antipodal points in this circle. One can use transverse loops since the glued metric is continuous in boundary normal coordinates and can be approximated uniformly by smooth metrics. See also the relative systole approach in <https://arxiv.org/abs/math/0405583>.

The theorem rules out attaining a larger ratio by a smooth maximizer. A sequence of metrics on a fixed surface can have a singular limit, and topology can also vary. No bound on the supremum in higher genus follows from this theorem alone.

## 1. Directions outside the support

Let $`S N`$ be the unit tangent bundle, $`\pi`$ its projection and $`X`$ the geodesic vector field. Let $`\mu`$ be a finite positive measure on $`S N`$, invariant under geodesic flow and under $`v\mapsto-v`$, with $`\pi_*\mu=dA_g`$. Write $`K_0=\mathop{\mathrm{supp}}\mu`$. For a unit vector $`v`$ let $`\gamma_v`$ be its geodesic.

**Lemma.** For any $`v`$ in the closure of $`S N\setminus K_0`$ and any smooth compactly supported real function $`a`$ on $`\mathbb R`$,

```math
 \int_{\mathbb R}
    \left(|a'(t)|^2-K(\gamma_v(t))a(t)^2\right)\,dt\ \ge\ 0, \tag{1}
```

where $`K`$ is Gaussian curvature.

Work on the orientation cover with the pulled-back measure, using both lifts with full weight. The asserted inequality is unchanged. Regard the measure as a distribution relative to Liouville volume $`dA_g\,d\theta/(2\pi)`$. It disintegrates as $`dA_g(x)\,\mu_x(d\theta)`$ with fiber probabilities. Invariance gives $`X\mu=0`$ in distributions, since Liouville volume is invariant. The angular mean is one and all odd Fourier coefficients vanish.

Let $`V=\partial_\theta`$ and let $`H`$ be the fiberwise Hilbert transform with Fourier multiplier $`-i\,\mathop{\mathrm{sgn}}(j)`$ at frequency $`j`$. We have

```math
 X(H\mu)=0 . \tag{2}
```

This is the special case needed here of the Hilbert transform commutator of Pestov and Uhlmann, <https://annals.math.princeton.edu/wp-content/uploads/annals-v161-n2-p12.pdf#page=20>. To see it directly, the geodesic field changes frequency by one in either direction. In oriented conformal coordinates for $`g=e^{2\lambda}(dx^2+dy^2)`$ it is

```math
 X=e^{-\lambda}\big(\cos\theta\,\partial_x+\sin\theta\,\partial_y
      +(\lambda_y\cos\theta-\lambda_x\sin\theta)\partial_\theta\big).
```

Thus the commutator can only involve inputs of frequencies $`0,\pm1`$. Here the degree-zero part is the constant one and the degree-one parts vanish. This argument works for distributions by the individual Fourier coefficients.

Put $`U=S N\setminus K_0`$, using the lift when on the cover. On $`U`$ both $`H\mu`$ and its angular derivative are locally bounded functions. Indeed, near any given point of $`U`$, after shrinking the base and angular neighborhoods, the supports in the fibers stay a positive angular distance from the chosen directions and their negatives, for almost every base point. For an even measure the Hilbert kernel $`\cot((\theta-\alpha)/2)`$ averages with its antipodal translate to $`\cot(\theta-\alpha)`$. Consequently on $`U`$ we have almost everywhere

```math
 Y=-V H\mu=\int\frac{1}{\sin^2(\theta-\alpha)}\,\mu_x(d\alpha)
 \ \ge\ 1 .
```

By (2) and $`[X,[X,V]]=-K V`$,

```math
 X^2Y+K Y=0\qquad\text{on }U \tag{3}
```

in distributions. The bracket identity follows by differentiating the displayed conformal-coordinate formula, with $`K=-e^{-2\lambda}(\lambda_{xx}+\lambda_{yy})`$.

Here (3) is an ordinary Jacobi equation along almost every orbit in $`U`$. For clarity, let $`\Phi_t`$ be the geodesic flow. Both $`K_0`$ and $`U`$ are invariant. Pull (3) back to $`\mathbb R\times U`$ by $`(t,v)\mapsto\Phi_t(v)`$. This change is legitimate by first taking the product with the time variable and then the diffeomorphism $`(t,v)\mapsto(t,\Phi_t(v))`$. In the resulting equation the two derivatives are in time alone. On any fixed bounded time interval use Fubini and a countable dense set of time tests. For almost every $`v\in U`$, $`y(t)=Y(\Phi_t(v))`$ then has a smooth representative solving $`y''+K(\gamma_v)y=0`$, with $`y\ge1`$. Smoothness follows from the scalar equation by integration and bootstrapping. Countably many intervals suffice.

For every such $`v`$, integration by parts turns the left side of (1) into $`\int y^2|(a/y)'|^2\,dt`$. These $`v`$ are dense in $`U`$. By continuity in $`v`$ of the left side for each $`a`$ we obtain (1) on the closure, proving the lemma.

## 2. Nonisolated one-sided orbits

Suppose in addition that every vector in $`K_0`$ has a one-sided geodesic closing with the same period $`L>0`$. We claim that $`K_0=S N`$.

Fix $`v\in K_0`$. The periodic orbit of $`v`$ has measure zero since its projection has area zero. Thus there are points of $`K_0`$ tending to $`v`$ on different orbits from that of $`v`$. Flow them slightly to put them on a smooth local cross section through $`v`$. They remain fixed by $`\Phi_L`$. Taking the normalized secants in coordinates and passing to a subsequence gives a nonzero vector $`w`$ transverse to the flow with $`d\Phi_L(w)=w`$.

The Jacobi field from $`w`$ has nonzero normal part. Indeed on the unit tangent bundle a variation with zero normal position and normal velocity is in the flow direction. In a parallel unit normal along the geodesic, this normal component is a real scalar solution $`j`$ of

```math
 j''+K(\gamma_v)j=0,\qquad j(t+L)=-j(t).
```

The sign follows because the initial position and velocity variations return under $`d\Phi_L`$ while the parallel normal reverses along a one-sided geodesic. In particular $`j`$ has a zero $`t_0`$, and another at $`t_0+L`$.

Inequality (1) cannot hold for this geodesic. Otherwise it holds also on compactly supported $`H^1`$ tests by density. The function agreeing with $`j`$ on $`[t_0,t_0+L]`$ and zero elsewhere has index form zero by integration by parts. For a nonnegative quadratic form it must then pair to zero with every test by polarization. But pairing with a smooth function equal to one at the first endpoint and zero at the second gives $`-j'(t_0)\ne0`$, by uniqueness for the Jacobi equation.

By the lemma no such $`v`$ can lie in the closure of the complement. The support is therefore open as well as closed. Since the unit tangent bundle is connected and the measure is nonzero, the claim follows.

## 3. The conformal variation

Let $`L=L(g)`$. The shortest orientation-reversing loops are simple closed geodesics, by ordinary length minimization and splitting at a repeated point. They exist by compactness and the positive injectivity radius. Their unit tangent vectors form a compact set. Indeed they are fixed by $`\Phi_L`$, and the orientation character of a loop is locally constant under uniform perturbations.

Give each such geodesic its normalized arclength probability on $`N`$. If the normalized area probability lies outside the closed convex hull of these probabilities in the weak topology, separation and smooth approximation give a smooth $`f`$ and $`\eta>0`$ with

```math
 \int_N f\,dA_g=0,\qquad
 \frac1L\int_\gamma f\,ds_g\ge\eta
 \quad\text{for every shortest one-sided geodesic }\gamma .
```

For $`g_t=(1+tf)^2g`$, the area changes by $`O(t^2)`$. For positive $`t`$ tending to zero the shortest one-sided $`g_t`$-geodesics have $`g`$-lengths tending to $`L`$ and converge along subsequences to shortest ones for $`g`$, with their arclength integrals converging as well. This follows from smooth dependence of the geodesic equation, compactness of initial unit vectors and uniform comparison of the metrics. Thus each has $`f`$-integral in $`g`$-arclength at least $`L\eta/2`$ for small positive $`t`$. Its $`g_t`$-length is at least $`L+tL\eta/2`$. This gives the claimed first-order improvement.

In the other case, take limits of convex combinations of the corresponding probabilities on $`S N`$, using equal weights for the two orientations of each geodesic. Multiplication by the total area gives an invariant even measure with position marginal $`dA_g`$. Its support consists of shortest one-sided geodesics by compactness. Section 2 now gives that all geodesics are shortest one-sided loops at time $`L`$.

## 4. Topology and area in the remaining case

Every free homotopy class of nonconstant essential loops has a length-minimizing closed geodesic. All oriented unit speed trajectories of period $`L`$ give the same free homotopy class, since their initial vectors vary in a connected space. Thus every nontrivial class is a power of one fixed class, up to conjugacy. In particular $`H_1(N;\mathbb Z/2)`$ is generated by one element. By the classification of closed surfaces $`N`$ is the real projective plane.

Any two distinct geodesic images there intersect, by their mod-two intersection number. They intersect at most once. Indeed, if they meet twice, split each at two common points into two arcs. Among the four loops formed from one arc of each geodesic, replacing either arc by its complement changes the orientation character. The two one-sided combinations thus use complementary arcs, so their lengths sum to $`2L`$. Each has a transverse corner which could be shortened in a disk, and therefore each must have length strictly greater than $`L`$. This is impossible.

Fix one such geodesic $`C`$. Every oriented geodesic off $`C`$ meets it once per period, so the unit vectors based on $`C`$ transverse to it form a section with return time $`L`$. For Liouville volume $`dA_g\,d\theta`$ its flux element is $`|\sin\theta|\,ds\,d\theta`$ with $`\theta`$ measured from the tangent, by taking the normal component of velocity. Flowing this section for one period covers the bundle up to null sets with multiplicity one. Consequently

```math
 2\pi\,\mathop{\mathrm{area}}(N,g)
   = L\int_C\int_0^{2\pi}|\sin\theta|\,d\theta\,ds
   =4L^2 .
```

This proves the theorem.

Two separate OpenAI Codex sessions checked this written argument. See <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/gromov-circle-filling/REVIEW.md>. There is no Lean verification.
